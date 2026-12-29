"""Exercise path agreement and name checks using small invented records."""
from copy import deepcopy
from pathlib import Path
import contextlib
import io
import json
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from check import Problem, RecordedPaths, form

def main():
    a,b,c='Example.A','Example.B','Example.C'
    middle='Example.Support'
    alternative='Example.Alternative'
    shared='Example.Shared'
    numbers={a:{'number':'4.1'},b:{'number':'1.5'},c:{'number':'2.1'}}
    path={'names':[a,c,middle,b],'at':[['body'],['type'],['type','body']],
          'direct':False,'without_intervening_indexed':True,
          'path_without_intervening_indexed':{'names':[a,alternative,b],'at':[['type'],['body']]}}
    def helper(left,right):
        return dict(other=right,shared_helper=shared,
                    root_path=dict(names=[left,shared],at=[['body']]),
                    other_path=dict(names=[right,shared],at=[['body']]))
    graphs={
        a:dict(root=a,dependencies=[dict(deepcopy(path),end=b)],used_by=[],shared_proof_steps=[helper(a,b)]),
        b:dict(root=b,dependencies=[],used_by=[dict(deepcopy(path),start=a)],shared_proof_steps=[helper(b,a)]),
        c:dict(root=c,dependencies=[],used_by=[],shared_proof_steps=[])}
    records={a:dict(dependencies=[b],used_by=[]),b:dict(dependencies=[],used_by=[a]),c:dict(dependencies=[],used_by=[])}
    def verify(data):
        paths=RecordedPaths(numbers)
        for key in (b,c,a):paths.add(key,data[key],records[key])
        return paths.verify()
    checks=0
    def expect(action,message=''):
        nonlocal checks
        out=io.StringIO()
        try:
            with contextlib.redirect_stdout(out):action()
        except Problem as error:
            if not message or message not in str(error):raise
        else:
            if message:raise RuntimeError('Missed fault. Expected '+message)
        checks+=1
        return out.getvalue()
    known=verify(graphs)
    if known!={middle,alternative,shared}:raise RuntimeError('Incomplete name coverage')
    def wrong(mutator,message='4.1 to 1.5'):
        data=deepcopy(graphs)
        mutator(data[a]['dependencies'][0])
        expect(lambda:verify(data),message)
    wrong(lambda p:p['names'].__setitem__(2,'Example.Misspelled'))
    wrong(lambda p:p['at'].__setitem__(0,['type']))
    wrong(lambda p:p['at'].pop())
    wrong(lambda p:p['at'].__setitem__(0,['unknown']))
    wrong(lambda p:p.update(direct=True))
    wrong(lambda p:p['path_without_intervening_indexed']['names'].__setitem__(1,'Example.New'))
    wrong(lambda p:p['path_without_intervening_indexed']['at'].__setitem__(0,['body']))
    for mutate in [lambda g:g[b]['shared_proof_steps'].clear(),
                   lambda g:g[a]['shared_proof_steps'][0]['root_path'].update(at=[['type']])]:
        data=deepcopy(graphs)
        mutate(data)
        expect(lambda:verify(data),'Shared proof paths')
    data=deepcopy(graphs)
    data[b]['used_by'].append(data[b]['used_by'][0])
    expect(lambda:verify(data),'dependency map endpoints')
    edition=dict(names=set(numbers),path_names=known,version='0.1.0',
                 items={'4.1':dict(lean_name=a,search_terms=['second moment criterion','L² boundedness'])},
                 search={a:[None]*5+[['earlier wording']]})
    example=json.loads((here/'result-example.json').read_bytes())
    def propose(name):
        return form(dict(example,lean_name=name,application='exact '+name),edition)
    for name in (middle,alternative,shared):
        expect(lambda:propose(name),'already occurs')
    expect(lambda:propose(a),'Existing Lean name')
    if 'Check name availability' not in expect(lambda:propose('Example.Other')):
        raise RuntimeError('Missing scope of name check')
    sample=json.loads((here/'search-example.json').read_bytes())
    for term in ('SECOND MOMENT CRITERION','second  moment criterion','L2 boundedness','Earlier Wording'):
        if 'Warning.' not in expect(lambda:form(dict(sample,phrase=term),edition)):
            raise RuntimeError('Missing similar phrase warning')
    expect(lambda:form(dict(sample,phrase='earlier wording'),edition),'Phrase already present')
    if 'Warning.' in expect(lambda:form(dict(sample,phrase='strict inequality'),edition)):
        raise RuntimeError('Unexpected warning')
    print(checks+1,'path, name and search checks passed on invented records.')

if __name__=='__main__':main()
