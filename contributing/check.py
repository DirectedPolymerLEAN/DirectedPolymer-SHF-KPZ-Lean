"""Offline checks for a contribution form or an unpacked copy of Directed Polymer, SHF and KPZ."""
import argparse
import contextlib
import hashlib
import io
import json
from pathlib import Path
import re
import sys
import unicodedata
from collections import defaultdict

# Load the adjacent trusted reader checker. Never import code from a proposed tree.
sys.path.insert(0,str(Path(__file__).resolve().parent))
import check_reader_guide as reader

GUIDE='docs/guide/'
PINS={'lean-toolchain','lakefile.toml','lake-manifest.json'}
AXIOMS={'propext','Classical.choice','Quot.sound'}
LOCAL=re.compile(r'(?i)(?:file:[/]|/(?:users|home|private/tmp|volumes)/|[A-Z]:[\\/]users[\\/]|localhost[:]|127\.0\.0\.1[:/])')
class Problem(ValueError): pass

class CommandParser(argparse.ArgumentParser):
    """Reserve 2 exclusively for a completed comparison with differences."""
    def error(self,message):
        self.print_usage(sys.stderr)
        if message.startswith('the following arguments are required:'):
            missing=message.split(':',1)[1].strip()
            reason='Supply the proposal filename.' if missing=='proposal' and self.prog.endswith(' form') else 'Supply '+missing+'.'
        else:
            # Do not echo unknown arguments, which may contain private paths.
            reason='Check the command and options.'
        self.exit(64,'Command did not run. '+reason+' Use --help for instructions.\n')

def require(ok,why):
    if not ok: raise Problem(why)

def sha(data):return hashlib.sha256(data).hexdigest()

def unique(pairs):
    row=dict(pairs)
    require(len(pairs)==len(row),'Duplicate JSON key')
    return row

def parse(data):
    return json.loads(data,object_pairs_hook=unique,parse_constant=lambda x:require(False,'Invalid JSON number'))

def number(x):
    require(isinstance(x,str) and re.fullmatch(r'[1-9][0-9]*\.[1-9][0-9]*',x),
            'Use a permanent number as text, such as "4.1"')
    return x

def fields(obj,keys):
    for k in keys.split():
        value=obj.get(k)
        require(isinstance(value,str) and value.strip().lower() not in {'','todo','tbd','?','...'},
                'Supply '+k)

def rows(items,key):
    require(isinstance(items,list),'Expected a list for '+key)
    result={v[key]:v for v in items}
    require(len(result)==len(items),'Duplicate '+key)
    return result

def safe_text(x):
    if isinstance(x,str):require(not LOCAL.search(x),'Possible local address. Inspect privately before sharing.')
    if isinstance(x,dict):
        for k,v in x.items():safe_text(k);safe_text(v)
    if isinstance(x,list):
        for v in x:safe_text(v)

def search_key(text):
    # A conservative hint, never a substitute for running the website search.
    return ' '.join(unicodedata.normalize('NFKC',text).casefold().split())

def form(data,edition=None):
    require(isinstance(data,dict),'Expected a JSON object')
    safe_text(data)
    common='kind edition reason'
    fields(data,common)
    kind=data['kind']
    types={'correction':'number proposed_change','search':'number phrase',
           'result':'statement assumptions uniformity example comparison proof_method lean_name import application reuse implementation_credit permission'}
    require(kind in types,'Choose correction, search or result')
    extra=types[kind]
    allowed=set((common+' '+extra).split())
    if kind=='result':
        require('number' not in data,'Leave new results unnumbered')
        allowed.add('references')
        refs=data.get('references')
        require(isinstance(refs,list) and refs,'Supply the closest references')
        for r in refs:
            require(isinstance(r,dict) and set(r)<=set('work version locator scope'.split()),'Check reference fields')
            fields(r,'work version locator scope')
        fields(data,extra)
        # Check ordinary spelling only. The library root is a valid module.
        piece=r"[^\W\d][\w']*"
        require(re.fullmatch(piece+r"(?:\."+piece+r")+",data['lean_name']),
                'Give a qualified Lean name, including the namespace.')
        require(re.fullmatch(piece+r"(?:\."+piece+r")*",data['import']),
                'Give one module name, such as DirectedPolymer, without the import keyword.')
        require(data['lean_name'].split('.')[-1] in data['application'],'Show a use of the proposed declaration')
    else:
        number(data.get('number'))
        fields(data,extra)
        if kind=='search':
            phrase=data['phrase']
            require(phrase==phrase.strip() and len(phrase)<=200 and phrase.isprintable() and
                    not re.search(r'<[/!a-zA-Z]|\]\(|@@DP',phrase),'Supply one plain search phrase')
    require(not set(data)-allowed,'Unrecognized form field. Check the form instructions.')
    if edition is not None:
        require(edition['version']==data['edition'],'Wrong edition. Use the version in docs/guide/numbers.json.')
        if kind=='result':
            name=data['lean_name']
            require(name not in edition['names'],'Existing Lean name in the numbered index. Check the existing entry first.')
            require(name not in edition['path_names'],
                    'This name already occurs in a recorded proof or dependency path. Check it in Lean before proposing another name.')
            print('No match in',len(edition['names']),'indexed names or',len(edition['path_names']),
                  'additional names in the maps. Check name availability, the import and application in Lean.')
        else:
            require(data['number'] in edition['items'],'Unknown result number in this edition. Check docs/guide/numbers.json.')
            if kind=='search':
                item=edition['items'][data['number']]
                terms=item['search_terms']+edition['search'][item['lean_name']][5]
                require(data['phrase'] not in terms,'Phrase already present for this result.')
                if any(search_key(data['phrase'])==search_key(t) for t in terms):
                    print('Warning. A similar search phrase already exists for',data['number']+
                          '. Try both spellings in the guide before submitting.')
    print('Form complete for local review.' if edition else 'Form structure checked. Edition and name have not been compared.')
    if kind=='result':
        if edition is None:print('Use --library to check indexed names and names recorded in dependency maps.')
        print('No Lean code was run. Mathematical claims, citations, credits and permissions still need review.')

def inventory(root):
    """Inventory the complete unpacked tree except top-level Git and Lake state."""
    result={}
    def visit(directory):
        for p in directory.iterdir():
            if directory==root and p.name in {'.git','.lake'}:continue
            require(not p.is_symlink(),'Linked input. Use an ordinary unpacked copy.')
            if p.is_dir():visit(p)
            else:
                require(p.is_file(),'Unexpected file type')
                relative=p.relative_to(root).as_posix()
                require(relative.isprintable() and '\\' not in relative,'Unusual filename')
                result[relative]=sha(p.read_bytes())
    visit(root)
    return result

def expected_routes(plan,registered,source_files):
    reverse=defaultdict(set)
    for module,names in plan.items():
        require(module.replace('.','/')+'.lean' in source_files,'Missing import module')
        require(isinstance(names,list) and len(set(names))==len(names)>0,'Check names for an import')
        for k in names:reverse[k].add(module)
    require(reverse.keys()==registered.keys(),'Different import and reader selections')
    return reverse

class RecordedPaths:
    """Compare the two descriptions of each route, including shared helpers."""
    def __init__(self,entries):
        self.numbers={name:number(row['number']) for name,row in entries.items()}
        self.names=set()
        self.forward={}
        self.reverse={}
        self.shared={}
        self.alternatives=0

    def label(self,start,end):
        return ' from '+self.numbers[start]+' to '+self.numbers[end]

    def chain(self,path,start,end,label):
        message='Invalid dependency path'+label+'. Check the sequence of names and edge descriptions.'
        require(isinstance(path,dict),message)
        names=path.get('names')
        tags=path.get('at')
        require(isinstance(names,list) and len(names)>=2 and names[0]==start and names[-1]==end
                and all(isinstance(n,str) and n.strip() for n in names) and len(set(names))==len(names)
                and isinstance(tags,list) and len(tags)==len(names)-1
                and all(t in (['type'],['body'],['type','body']) for t in tags),message)
        self.names.update(names)
        return names,tags

    def add(self,name,graph,record):
        n=self.numbers[name]
        require(graph['root']==name,'Map has a different root at '+n)
        for side,endpoint,table in [('dependencies','end',self.forward),('used_by','start',self.reverse)]:
            edges=graph[side]
            linked=record[side]
            require(len(edges)==len(linked)==len(set(linked)) and set(linked)=={v[endpoint] for v in edges},
                    'Inconsistent dependency map endpoints at '+n)
            for edge in edges:
                other=edge[endpoint]
                require(other in self.numbers and other!=name,'Unknown dependency endpoint at '+n)
                start,end=(name,other) if side=='dependencies' else (other,name)
                label=self.label(start,end)
                chain=self.chain(edge,start,end,label)
                alt=None
                if 'path_without_intervening_indexed' in edge:
                    alt=self.chain(edge['path_without_intervening_indexed'],start,end,label+' (alternative)')
                    require(not any(k in self.numbers for k in alt[0][1:-1]),'Indexed intermediate on alternative path'+label)
                    if side=='dependencies':self.alternatives+=1
                direct=len(chain[0])==2
                no_index=not any(k in self.numbers for k in chain[0][1:-1])
                require(edge['direct'] is direct and edge['without_intervening_indexed'] is (no_index or alt is not None),
                        'Inconsistent dependency path flags'+label)
                table[start,end]=(chain,alt)
        for shared in graph['shared_proof_steps']:
            other=shared['other']
            helper=shared['shared_helper']
            require(other in self.numbers and other!=name and isinstance(helper,str),'Invalid shared proof at '+n)
            label=self.label(name,other)+' (shared proof)'
            require((name,other,helper) not in self.shared,'Duplicate shared proof'+label)
            self.shared[name,other,helper]=(self.chain(shared['root_path'],name,helper,label),
                                           self.chain(shared['other_path'],other,helper,label))

    def verify(self):
        mismatch=self.forward.keys()^self.reverse.keys()
        if mismatch:
            raise Problem('Missing reciprocal dependency path'+self.label(*min(mismatch)))
        for pair,description in self.forward.items():
            reverse=self.reverse[pair]
            if description!=reverse:
                which='alternative path' if description[0]==reverse[0] else 'dependency path'
                raise Problem('The two maps disagree on the '+which+self.label(*pair)+
                              '. Compare all names and type or body references in both listings.')
        for (start,end,helper),chains in self.shared.items():
            require(self.shared.get((end,start,helper))==chains[::-1],
                    'Shared proof paths disagree between '+self.numbers[start]+' and '+self.numbers[end])
        return self.names-self.numbers.keys()

def inspect(root,prior=None):
    require(root.is_dir(),'Library folder not found. Supply the directory containing the Lean sources and docs/guide.')
    root=root.resolve(strict=True)
    files=inventory(root)
    def contents(p):
        require(p in files,'Missing registered input or referenced file')
        b=(root/p).read_bytes()
        require(sha(b)==files[p],'Input changed while checking it')
        return b
    def load(p):return parse(contents(p))
    def guide(p):return load(GUIDE+p)
    require(GUIDE+'numbers.json' in files,'This checker needs the numbered guide in docs/guide.')
    registered=load('checks/reader.json')
    source=load('checks/sources.json')
    physical={p:h for p,h in files.items() if p.endswith('.lean')}
    require(source and physical==source,'Lean files differ from the source list. Ask for technical review.')
    plan=load('checks/imports.json')
    routes=expected_routes(plan,registered,source)
    reg=guide('numbers.json')
    entries=rows(reg['entries'],'lean_name')
    cat=rows(guide('catalogue.json')['entries'],'lean_name')
    maps=guide('dependencies.json')['entries']
    book=guide('bibliography.json')
    require(entries.keys()==registered.keys()==cat.keys()==maps.keys() and entries,'Selections disagree')
    html=contents(GUIDE+'index.html').decode()
    start=html.find('const rows=')
    require(start>=0,'Missing search data')
    index=json.JSONDecoder(object_pairs_hook=unique).raw_decode(html[start+len('const rows='):])[0]
    search={r[0]:r for r in index}
    require(len(index)==len(search) and search.keys()==entries.keys(),'Incomplete search index')
    # Compare the site with the recorded distribution, including unnumbered Lean files.
    snap=guide('catalogue.json')['snapshot']
    packages=rows(load('lake-manifest.json')['packages'],'name')
    revision=packages['mathlib']['rev']
    require(contents('lean-toolchain').decode().strip()==snap['lean'] and
            re.fullmatch('[0-9a-f]{40}',revision) and revision==snap['mathlib_revision'] and
            revision in contents('lakefile.toml').decode(),
            'Guide and dependency versions differ')
    items={}
    sources=defaultdict(set)
    questions={}
    expected_files=set()
    paths=RecordedPaths(entries)
    for k,row in entries.items():
        n=number(row['number'])
        require(n not in items,'Repeated result number')
        require(re.fullmatch(r"[\w'.]+",k),'Unexpected declaration name')
        for ext in ['md','html','json']:
            result='results/'+k+'.'+ext
            dep='maps/'+k+'.'+ext
            require(result==row['pages'][ext] and dep==cat[k]['dependency_map'][ext]==maps[k]['pages'][ext]
                    and GUIDE+result in files and GUIDE+dep in files,'Missing or redirected result or map at '+n)
            expected_files.update([GUIDE+result,GUIDE+dep])
        item=guide(row['pages']['json'])
        items[n]=item
        v=item['verification']
        src=item['defining_module'].replace('.','/')+'.lean'
        require(src in source and source[src]==v['source_file_sha256']==item['attribution']['source_file_sha256']
                and row['registered_sha256']==v['registered_sha256'],'Source or interface mismatch at '+n)
        decl=item['declaration'].strip()
        require(decl and k.split('.')[-1] in decl and decl in contents(src).decode(),'Check statement excerpt at '+n)
        rec=registered[k]
        require(set(rec['axioms'])==set(v['axioms'])<=AXIOMS and len(set(rec['axioms']))==len(rec['axioms']),
                'Unexpected or inconsistent axiom record at '+n)
        require(rec['import']==row['recommended_import'] and rec['import'] in routes[k] and
                set(item['available_imports'])==routes[k]==set(cat[k]['available_imports']) and
                item['lookup']=='import '+rec['import']+'\n#check '+k,'Check advertised imports at '+n)
        require(item['search_terms']==cat[k]['terms'] and item['search_terms'] and
                search[k][1:5]==[item[a] for a in ['title','topic','kind','recommended_import']] and
                set(search[k][9])==routes[k],'Inconsistent search records at '+n)
        require(item['implementation_credit'] and item['qualifications'] and
                (row['kind']!='theorem' or item['proof_idea']),'Missing credit, qualifications or proof at '+n)
        attr=item['attribution']
        for cite in attr['citations']:sources[cite['work']].add(k)
        if attr['review_status']=='open':questions[n]=attr
        graph=guide(maps[k]['pages']['json'])
        paths.add(k,graph,maps[k])
    path_names=paths.verify()
    if not reg.get('retired'):
        actual={p for p in files if p.startswith((GUIDE+'maps/',GUIDE+'results/')) and p.endswith(('.json','.md','.html'))}
        require(actual==expected_files,'Unregistered guide result or map')
    require(sources=={k:set(v) for k,v in book['results'].items()},'Bibliography links disagree')
    previous=(prior['root'] if prior else root)/GUIDE/'numbers.json'
    try:
        with contextlib.redirect_stdout(io.StringIO()):reader.check(root/GUIDE,previous)
    except ValueError as exc:
        match=re.search(r' ([1-9][0-9]*[.][1-9][0-9]*)$',str(exc))
        where=' at '+match[1] if match else ''
        raise Problem('Review reader register, displayed citation or source comparison'+where) from None
    print(len(items),'entries,',len(physical),'Lean files,',sum(map(len,plan.values())),'name and import pairs across',
          len(plan),'imports,',len(questions),'open source records.')
    print('Both listings agree on',len(paths.forward),'dependency paths,',paths.alternatives,
          'alternative paths and',len(paths.shared)//2,'shared proof comparisons.')
    print('Checked stored records only. No Lean proof or import was run.')
    return dict(root=root,names=set(entries),version=reg['version'],items=items,questions=questions,
                path_names=path_names,search=search,files=files,register=reg)

def compare(base,new,declared=None):
    a=base['files']
    b=new['files']
    changed={n for n in set(a)|set(b) if a.get(n)!=b.get(n)}
    if declared is not None:
        require(isinstance(declared,list) and all(isinstance(v,str) for v in declared) and
                len(set(declared))==len(declared) and set(declared)==changed,
                'The file list differs from the actual change. Include additions and deletions.')
    if not changed:
        print('The two file inventories agree.')
        return 0
    print(len(changed),'changed paths, including',len(set(b)-set(a)),'additions and',len(set(a)-set(b)),'deletions.')
    for name in changed:
        require(not LOCAL.search(name),'Check filenames for local addresses before sharing')
        if name in b:
            raw=(new['root']/name).read_bytes()
            require(sha(raw)==b[name],'File changed during comparison')
            text=raw.decode('utf-8',errors='replace')
            safe_text(text)
            if name.endswith('.json'):safe_text(parse(raw))
    require(not changed.intersection(PINS),'Dependency change. Obtain separate review before proceeding.')
    if any(n.endswith('.lean') or n.startswith('checks/') for n in changed):
        print('Technical review needed. Recheck proofs, callers, imports, applications, downstream uses and credits.')
    if any(n.startswith('.github/') or n.endswith(('.py','.sh','.cjs')) for n in changed):
        print('Review changes to checks under the previous trusted rules.')
    if any(not n.startswith(GUIDE) and n not in PINS for n in changed):
        print('Review all changed package files, including helpers, notices and unindexed material.')
    aitems,bitems=base['items'],new['items']
    for n in set(aitems)&set(bitems):
        previous=aitems[n]
        current=bitems[n]
        name=previous['lean_name']
        require(previous['lean_name']==current['lean_name'] and
                previous['declaration']==current['declaration'],'Declaration changed under a permanent number at '+n)
        terms=previous['search_terms']
        revised=current['search_terms']
        require(set(terms)<=set(revised),'Earlier search terms lost at '+n)
        old_search=base['search'][name][5]
        new_search=new['search'][name][5]
        require(set(old_search)<=set(new_search) and set(revised)-set(terms)<=set(new_search),
                'Check old or newly advertised search entries at '+n)
    left,right=base['questions'],new['questions']
    for label,ns in [('no longer open',set(left)-set(right)),('newly open',set(right)-set(left)),
                     ('changed while open',{n for n in set(left)&set(right) if left[n]!=right[n]})]:
        if ns:print('Source review needed for records '+label+', '+', '.join(sorted(ns)))
    amended={n for n in set(aitems)|set(bitems) if aitems.get(n)!=bitems.get(n)}
    if amended:
        print('Changed result records',', '.join(sorted(amended,key=lambda x:tuple(map(int,x.split('.'))))))
        if any(n not in aitems or n not in bitems or
               {k:v for k,v in aitems[n].items() if k!='search_terms'}!=
               {k:v for k,v in bitems[n].items() if k!='search_terms'} for n in amended):
            print('Check the affected statements, proofs, credits and sources with a mathematical reviewer.')
    if any(n.startswith(GUIDE) for n in changed):
        print('Guide review needed. Regenerate and check all affected pages, links, citations, search and accessibility.')
    if declared is None:print('No change list supplied. Reconcile every path before acceptance.')
    print('Changes found. Maintainer review is required.')
    return 2

def read_input(path,label):
    try:
        return parse(path.read_bytes())
    except FileNotFoundError:
        raise Problem(label+' file not found. Check the filename and working directory.') from None
    except OSError:
        raise Problem('Cannot read the '+label.lower()+' file. Supply a readable file, not a directory.') from None
    except json.JSONDecodeError as err:
        raise Problem('Invalid JSON in the '+label.lower()+' file at line '+str(err.lineno)+
                      ', column '+str(err.colno)+'.') from None
    except UnicodeError:
        raise Problem('Save the '+label.lower()+' file as UTF-8 JSON.') from None

def main(argv=None):
    p=CommandParser(description=__doc__,allow_abbrev=False)
    sub=p.add_subparsers(dest='action',required=True)
    f=sub.add_parser('form',help='Check a draft form with an optional library copy',allow_abbrev=False)
    f.add_argument('proposal',type=Path)
    f.add_argument('--library',type=Path)
    i=sub.add_parser('inspect',help='Check one unpacked library and its numbered guide')
    i.add_argument('library',type=Path)
    c=sub.add_parser('compare',help='Compare a trusted library and a proposed working copy',allow_abbrev=False)
    c.add_argument('base',type=Path)
    c.add_argument('proposal',type=Path)
    c.add_argument('--files',type=Path,help='JSON list of changed relative paths outside both trees')
    args=p.parse_args(argv)
    try:
        if args.action=='form':
            form(read_input(args.proposal,'Proposal'),inspect(args.library) if args.library else None)
        elif args.action=='inspect':
            inspect(args.library)
        else:
            declared=read_input(args.files,'Change list') if args.files else None
            require(not args.files or isinstance(declared,list),'Use a JSON array of changed relative paths.')
            old=inspect(args.base)
            require(old['root']!=args.proposal.resolve(),'Supply two separate directories')
            return compare(old,inspect(args.proposal,old),declared)
        return 0
    except Problem as exc:
        print('Stopped.',exc,file=sys.stderr)
    except json.JSONDecodeError as exc:
        print('Stopped. Invalid JSON at line',exc.lineno,'column',exc.colno,file=sys.stderr)
    except (KeyError,TypeError,IndexError,AttributeError,UnicodeError,ValueError,OSError,RecursionError):
        print('Stopped. Missing or inconsistent file, guide field, permanent reference or citation. Check the local copy.',file=sys.stderr)
    return 1

if __name__=='__main__':sys.exit(main())
