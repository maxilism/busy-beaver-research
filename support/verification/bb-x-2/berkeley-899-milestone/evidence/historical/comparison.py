"""Join the old/new witness data and transport 1170's exact prefix to the 1301 machine."""
from pathlib import Path
import gzip,hashlib,json
here=Path(__file__).resolve().parent
oldpath=here/'1301-reader.json.gz'
old=json.load(gzip.open(oldpath)); other=json.load(gzip.open(here/'1170-radix.json.gz'))
assert hashlib.sha256(oldpath.read_bytes()).hexdigest()=='5dcbf8727b9a0bb3cfc3ab1d3c0fe2e257f601995fc1ea5e4ea6747e58492aa2'
assert old['blc_std']==other['blc_std'] and old['logical_word']==other['word'] and old['payload']==other['payload']

for record in (old, other):
    rows = json.dumps(record['full_table'], separators=(',', ':')).encode('ascii')
    assert hashlib.sha256(rows).hexdigest() == record['table_sha256']
assert old['physical_bits_sha256'] == other['physical_sha256']

def receiver(record):
    off=record['boot_states']; return [[[w,d,q if q=='Z' else q-off] for w,d,q in row] for row in record['full_table'][off:]]
assert receiver(old)==receiver(other) and old['handoff_state']-old['boot_states']==other['entry']-other['boot_states']==6
records=[json.loads(path.read_text()) for path in (here.parent/'bound.json', here/'1170-bound.json')]
m899,m1170=records;assert m1170['table_sha256']==other['table_sha256']
assert len(receiver(old)) == len(receiver(other)) == 51
for entry in records:
    returns = entry['full_returns_before_walk'] - entry['canonical_prefix_returns']
    assert entry['handoff_steps'] + entry['prefix_moves_from_entry'] == entry['prefix_moves_from_blank']
    assert entry['prefix_moves_from_blank'] + 7*returns + 3 == entry['lower_bound_constant']
    assert entry['cost_per_demand'] == 547
old_constant=old['handoff_steps']+7*old['first_walk']+3
assert old['first_walk']==m1170['full_returns_before_walk']
actual_difference=m1170['handoff_steps']-old['handoff_steps']
strengthened=m1170['lower_bound_constant']-actual_difference
assert (old_constant,strengthened)==(6566406453,32159669603)
result = dict(N='identical Scott numeral',published1301=old_constant,transported1301=strengthened,packed1170=m1170['lower_bound_constant'],packed899=m899['lower_bound_constant'],
    bound899_minus_published1301=m899['lower_bound_constant']-old_constant,
    bound899_minus_transported1301=m899['lower_bound_constant']-strengthened,
    bound899_minus_1170=m899['lower_bound_constant']-m1170['lower_bound_constant'],
    actual1170_minus_1301=actual_difference)
assert result == json.loads((here/'historical.json').read_text())
print(json.dumps(result, indent=2))
