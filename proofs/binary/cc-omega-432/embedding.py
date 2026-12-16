"""Finite checks for the CCω occurrence embedding and its sort convention."""
from collections import Counter
import stages as d1
import substitution as other


def embed(term):
    tag = term[0]
    if tag == "S":
        return ("S", {d1.C_STAR: 0, d1.C_BOX: 1}[term])
    if tag == "V":
        return term
    return tag, embed(term[1]), embed(term[2])


def extend(domain, context):
    def shift(term):
        return d1.c_hsub(lambda i: ("V", i + 1), term)

    return [(("V", 0), shift(domain)), *((shift(v), shift(t)) for v, t in context)]


def run():
    type_context = extend(d1.C_STAR, [])
    dependent = extend(("V", 0), type_context)
    contexts = [([], 4), (type_context, 3), (dependent, 3),
                (extend(d1.C_STAR, dependent), 3)]
    total = 0
    for context, max_depth in contexts:
        target = [(embed(v), embed(t)) for v, t in context]
        prev, prev_target = Counter(), Counter()
        for depth in range(max_depth + 1):
            coc = d1.coc_derive(depth, context)
            ccw = d1.ccw_derive(depth, target)
            image = Counter((embed(v), embed(t)) for v, t in coc)
            target_counts = Counter(ccw)
            assert prev <= image <= target_counts and prev_target <= target_counts
            prev, prev_target = image, target_counts
            # The second CCω recurrence uses full normalization after substitution.
            assert Counter(other.ccw_derive(depth, target)) == target_counts
            total += len(coc)
            if depth >= 2:
                extra = target_counts - image
                assert extra[(("S", 1), ("S", 2))] > 0
            if not context:
                weights = tuple(sum(d1.ast_leaves(v) for v, _ in rows) for rows in [coc, ccw])
                print(f"depth {depth}: CoC/CCω lengths {len(coc)}, {len(ccw)}, weights {weights}")
                assert weights == [(0, 0), (1, 1), (7, 10), (97, 222), (5304, 31263)][depth]
    print(f"Checked multiplicities for {total} source occurrences across four contexts.")


if __name__ == "__main__":
    run()
