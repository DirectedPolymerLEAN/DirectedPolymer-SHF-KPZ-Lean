"""Exercise the local form checker with invented examples. No project needed."""
import json
import subprocess
from pathlib import Path
import sys
import tempfile

here=Path(__file__).resolve().parent
def main():
    sample=json.loads((here/'search-example.json').read_text())
    example=json.loads((here/'result-example.json').read_text())
    blank=json.loads((here/'result-template.json').read_text())
    placeholder='Illustration only'
    filled={k:v or placeholder for k,v in blank.items()}
    filled.update(edition='0.1.0',lean_name='Example.identity',
                  application='exact Example.identity x',**{'import':'Example.Result'},
                  references=[{k:placeholder for k in blank['references'][0]}])
    with tempfile.TemporaryDirectory() as temp:
        p=Path(temp)/'form.json'
        count=0
        def command(args,code,message):
            nonlocal count
            result=subprocess.run([sys.executable,'-IB',here/'check.py',*args],text=True,capture_output=True,cwd=temp)
            out=result.stdout+result.stderr
            if result.returncode!=code or message not in out or 'invented-user' in out or temp in out:
                raise RuntimeError('Unexpected answer for '+message)
            count+=1
        def run(data,code,message):
            p.write_text(data if isinstance(data,str) else json.dumps(data),encoding='utf-8')
            command(['form',p],code,message)
        run(sample,0,'Form structure checked')
        run(dict(kind='correction',number='4.10',edition='0.1.0',reason='Clarity',proposed_change='Explain the notation.'),0,'Form structure checked')
        run(filled,0,'Form structure checked')
        run(blank,1,'edition')
        run(dict(sample,number=4.1),1,'as text')
        run(dict(sample,number='4.01'),1,'permanent number')
        run(dict(sample,reason=(Path(temp).resolve() / 'invented-user' / 'draft').as_uri()),1,'local address')
        run(dict(sample,phrase='<b>text</b>'),1,'plain search phrase')
        run(dict(sample,unexpected=True),1,'Unrecognized form field')
        run('{"kind":"result","kind":"result"}',1,'Duplicate JSON key')
        run(dict(filled,number='4.35'),1,'unnumbered')
        run(dict(filled,assumptions=''),1,'assumptions')
        run(dict(filled,implementation_credit=''),1,'implementation_credit')
        run(dict(filled,application='Unrelated'),1,'proposed declaration')
        run(dict(filled,references=[dict(filled['references'][0],locator='')]),1,'locator')
        run(example,0,'No Lean code was run')
        run(dict(filled,**{'import':'DirectedPolymer'}),0,'Form structure checked')
        for bad in ['.Root','Root.','Root..Result','import Root','9Root','Root.42']:
            run(dict(filled,**{'import':bad}),1,'one module name')
        run(dict(filled,lean_name='identity'),1,'qualified Lean name')
        run('{"kind": }',1,'Invalid JSON in the proposal file at line 1')
        command(['form'],64,'proposal filename')
        command(['compare'],64,'Command did not run')
        command(['form','missing.json'],1,'Proposal file not found')
        command(['form',p,'--unknown','invented-user'],64,'Command did not run')
        command(['compare','base','copy','--files','missing.json'],1,'Change list file not found')
        command(['form',here/'search-example.json','--library','absent'],1,'Library folder not found')
        print(count,'form and command checks passed. All examples were local.')
if __name__=='__main__':main()
