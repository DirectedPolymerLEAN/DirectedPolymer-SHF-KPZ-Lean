"""Check a generated reader's guide against a preserved register, entirely offline."""
import argparse
import html
import json
from pathlib import Path
import re
import sys

def require(ok, message):
    if not ok:
        raise ValueError(message)

def unique(rows, key):
    table = {x[key]: x for x in rows}
    require(len(rows) == len(table), 'Duplicate ' + key)
    return table

def continuity(old, new):
    saved = unique(old['entries'] + old.get('retired', []), 'number')
    active = unique(new['entries'], 'number')
    retired = unique(new.get('retired', []), 'number')
    all_rows = unique(list(active.values()) + list(retired.values()), 'number')
    unique(list(active.values()), 'lean_name')
    require(saved and active and set(saved) <= set(all_rows), 'Missing register or number')
    require(not any(x['number'] in active for x in old.get('retired', [])), 'Reused retired number')
    for n, row in retired.items():
        require(row.get('reason') and row.get('pages') and
                (not row.get('successor') or row['successor'] in active), 'Invalid retirement ' + n)
    maxima = {}
    for n, row in saved.items():
        topic, serial = map(int, n.split('.'))
        maxima[topic] = max(maxima.get(topic, 0), serial)
        now = all_rows[n]
        for k in ['kind', 'lean_name', 'registered_sha256']:
            require(now[k] == row[k], 'Changed registered identity ' + n)
        require({row['title'], *row.get('previous_titles', [])} <=
                {now['title'], *now.get('previous_titles', [])}, 'Lost title ' + n)
        require(now['pages'] == row['pages'], 'Changed permanent paths ' + n)
    highest = max(maxima)
    for n in sorted(all_rows, key=lambda x: tuple(map(int, x.split('.')))):
        require(re.fullmatch(r'[1-9]\d*\.[1-9]\d*', n), 'Invalid number ' + n)
        if n in saved:
            continue
        t, s = map(int, n.split('.'))
        require((t in maxima or t == highest + 1) and s == maxima.get(t, 0)+1, 'Out of sequence ' + n)
        highest = max(t, highest)
        maxima[t] = s
    return active

LIBRARY = "Directed Polymer, SHF and KPZ"


def check_library_title(register, bib):
    # A prefix match also accepts the previous title. Only check the software entry.
    fields = re.findall(r"(?im)^\s*title\s*=\s*(.*?)\s*,?\s*$", bib)
    require(register.get("library") == LIBRARY and fields == ["{{"+LIBRARY+"}}"],
            "Check the full library title in the register and BibTeX")


def check(root, previous):
    def read(file):
        path = (root/file).resolve()
        require(root.resolve() in path.parents, 'Nonlocal file ' + str(file))
        return path.read_text(encoding='utf-8')
    def load(file):
        return json.loads(read(file))
    register = load('numbers.json')
    records = continuity(json.loads(previous.read_bytes()), register)
    for x in register.get('retired', []):
        for path in x['pages'].values():
            read(path)
    index = unique(load('catalogue.json')['entries'], 'number')
    labels = load('comparisons.json')['categories']
    directory = read('comparisons.html')
    search = read('index.html')
    comparisons = unique(load('comparisons.json')['entries'], 'number')
    works = load('bibliography.json')['works']
    require(records.keys() == index.keys(), 'Different catalogue selection')
    require(comparisons.keys() == {n for n,x in records.items() if x['kind']=='theorem'},
            'Different theorem selection')
    bib = read('citations/library.bib').strip()
    check_library_title(register, bib)
    require(register['version'] in bib and
            not re.search(r'(?i)\bauthor\s*=', bib), 'Check library citation')
    # Read each comparison from its own article and search entry, even for shared prose.
    articles = dict(re.findall(r'<article id="n([0-9.]+)"[^>]*>(.*?)</article>', directory, re.S))
    require(set(articles)==set(comparisons), 'Missing comparison article')
    found = re.search(r'const dpCompare=([^\n]+?), dpFacets=',search)
    require(found, 'Missing search records')
    search_rows = json.loads(found.group(1))
    require(search_rows.keys()==comparisons.keys(), 'Missing search entry')
    opened = 0
    for n, x in records.items():
        rec = load(x['pages']['json'])
        cite = rec['cite_this_result']
        require(cite.get('software_title') == rec['snapshot']['library'] == LIBRARY,
                'Check the software citation title at '+n)
        for k in ['number','lean_name','title','reference']:
            require(x[k] == rec[k] == index[n][k] == cite[k], 'Disagreement on ' + k + ' at ' + n)
        for k in ['kind','recommended_import','pages']:
            require(x[k] == rec[k] == index[n][k], 'Incorrect ' + k + ' at ' + n)
        require(n == str(x['topic_number']) + '.' + str(x['ordinal']), 'Invalid register position ' + n)
        require(rec['recommended_import'] in rec['available_imports'] and rec['assumptions']
                and re.fullmatch('[0-9a-f]{64}',x['registered_sha256']), 'Missing import, reading or digest ' + n)
        ref = x['kind'].capitalize() + ' ' + n
        require(x['reference'] == ref and x['citation'] == cite['citation'] == '[DP, '+ref+']'
                and x['citation_latex'] == cite['citation_latex'] and ref.replace(' ', '~') in cite['citation_latex']
                and cite['software_bibtex'].strip() == bib and cite['version'] == register['version'],
                'Incorrect citation ' + n)
        require(bib in read(cite['bibliography']), 'Missing software bibliography ' + n)
        graph = load(index[n]['dependency_map']['json'])
        require(graph['root'] == x['lean_name'] and graph['number'] == n and graph['title'] == x['title'],
                'Inconsistent dependency map ' + n)
        require(cite['citation'] in read(x['pages']['md']) and cite['citation'] in read(x['pages']['html'])
                and cite['citation_latex'] in read(x['pages']['html']), 'Printed citation ' + n)
        attr = rec['attribution']
        cites = attr['citations']
        require(rec['statement'] and rec['declaration'] and attr['relationship']
                and (cites or attr.get('no_external_source')), 'Missing reading or sources ' + n)
        status = attr['review_status']
        require(status in ['checked','open'] and bool(attr.get('questions')) == (status=='open'),
                'Check unresolved questions ' + n)
        opened += status=='open'
        for c in cites:
            require(c['work'] in works and all(c[k] for k in ['version','scope','role','locator']),
                    'Incomplete citation ' + n)
        if n not in comparisons:
            continue
        review = comparisons[n]
        require(review == rec['comparison_review'] and review['status']==status
                and review['questions']==attr['questions'] and review['citations']==cites
                and review['relationship']==attr['relationship'] and review['lean_name']==x['lean_name']
                and review['title']==x['title'] and review['pages']==x['pages'], 'Inconsistent comparison ' + n)
        tags = review['categories']
        require(tags and tags==index[n]['comparison_categories'] and status==index[n]['source_status']
                and all(t in labels and labels[t] for t in tags), 'Categories ' + n)
        require(review['summary'] == index[n]['comparison_summary'] and review['summary'] in html.unescape(articles[n])
                and review['summary']==search_rows[n][1] and all(t in search_rows[n][0] for t in tags + [status])
                and (x['pages']['html']+'#comparison') in articles[n],
                'Missing comparison in search or directory ' + n)
        require(review['summary'] and review['summary'] in html.unescape(read(x['pages']['html']))
                and review['summary'] in read(x['pages']['md']), 'Different comparison text ' + n)
        if review.get('featured'):
            detail = rec['literature_comparison']
            require(review['work']==detail['work'] and review['locator']==detail['locator']
                    and review['bibliography']==cite['bibliography'] and review['comparison']==detail.get('comparison', detail.get('here')),
                    'Different paper or passage ' + n)
            require(review['work'] in {c['work'] for c in cites if c['version']!='indirect'}
                    and all(cite.get(k) for k in ['prose','latex','article_bibtex'])
                    and cite['article_bibtex'].strip() in read(cite['bibliography'])
                    and cite['citation'] in cite['prose'] and cite['citation_latex'] in cite['latex'],
                    'Unsubstantiated comparison or citation ' + n)
    print(f'{len(records)} entries, {len(comparisons)} theorem comparisons, {opened} open source records')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('guide', type=Path)
    parser.add_argument('previous_register', type=Path)
    args = parser.parse_args()
    try:
        check(args.guide, args.previous_register)
    except (ValueError, TypeError, KeyError, OSError, IndexError) as error:
        sys.exit('Guide check failed: ' + str(error))
