"""Emit explicit rows for kernel reduction instead of native string operations."""
if not __debug__:
    raise RuntimeError('enable assertions (do not pass -O)')
import re
from pathlib import Path
text=Path(__file__).with_name('Detours.lean').read_text();a=text.index('def ins');b=text.index('def step');u=text.index('def p :=');v=text.index('set_option');tm={k:s for k,s in re.findall(r'^def ([pr]) := "([A-Z_01]+)"',text,re.M)}
for var,base in [('m','p'),('v','r')]:
 val=tm[base];line=re.search('^def '+var+r' := (.*)$',text,re.M)[1]
 for src,dst in re.findall(r'replace "([A-Z_01]+)" "([A-Z_01]+)"',line):assert val.count(src)==1;val=val.replace(src,dst)
 tm[var]=val
new=''
for name,s in tm.items():
 rows=s.split('_');new+=f'def {name} : Char → Bool → Char × Char × Bool\n'
 for i,r in enumerate(rows):
  for j in (0,1):
   w,d,q=r[3*j:3*j+3];new+=f"  | '{chr(65+i)}', {str(bool(j)).lower()} => ('{q}','{d}',{str(w=='1').lower()})\n"
 new+="  | _, _ => ('Z','R',false)\n"
print((text[:a]+'abbrev Table := Char → Bool → Char × Char × Bool\ndef ins (tm : Table) := tm\n'+text[b:u]+new+text[v:]).replace('(tm : String)','(tm : Table)').replace('by native_decide','by decide +kernel').replace('end Detours','#print axioms splice12\n#print axioms splice14\n#print axioms terminal14\nend Detours'))
