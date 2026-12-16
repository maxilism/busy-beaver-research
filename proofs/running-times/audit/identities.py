if not __debug__:
    raise RuntimeError('enable assertions (do not pass -O)')
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from hashlib import sha256
from machines import machine,BASE
# UTF-8/ASCII, no final newline. Compared independently against the revision
# 12384 rows and aligned original comparison tables when making this packet.
want={19:('a05c20952fb4882d556afdde44d593ce19b533105da9522a73ce00bbb87d7e67','6f0c2053da7b3a65786a8db96b0aabbea1fe32ef1e9cb751dd48ba5b71fd4e39'),20:('6bdfaeaa2f1d023d1e96165e5781319ad52b2bbc1c11ccb026aa8cce43d2160e','903d036e218fa7092894183ec533574fc79933206bdbfdd8dfe2ac52b05c458d'),21:('8302ac1f87fdf93f22767a008154995009feef7f06d1f1d1617026fb805090b2','c257e39db49b885b0ca8172a5ff304fd679c4b1d8c8bb15ab92cda03f66bd624')}
for n,pair in want.items():
    for changed,digest in enumerate(pair):
        m=machine(n,changed)
        text='_'.join(''.join(str(w)+'LR'[d>0]+r for w,d,r in (m[chr(i),s] for s in (0,1))) for i in range(65,65+n))
        assert sha256(text.encode('ascii')).hexdigest()==digest
        if not changed: assert text==BASE[n]
    print(n,'literal identities OK')
