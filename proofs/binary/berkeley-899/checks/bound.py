"""Disjoint physical-time accounting for the released 899-state Berkeley table."""


def check(handoff_steps, prefix_moves, prewalk_returns, demand_cost):
    """Return the constant in ``runtime >= constant + 547*(N_A + 1)``.

    ``prefix_moves`` starts at evaluator entry and ends at return 132.
    The caller supplies the four observations from the physical and symbolic
    verifiers. The semantic totality assumption is stated in evidence/BOUND.md.
    """
    observed = (handoff_steps, prefix_moves, prewalk_returns, demand_cost)
    if any(type(value) is not int for value in observed):
        raise TypeError('The four observations must be integers.')
    expected_demand_cost = 31 * 7 + 30 * 11
    expected = (11_489_221_436, 18_520_944_410, 863_532, expected_demand_cost)
    if observed != expected:
        raise ValueError('The observations differ from the audited 899-state trace.')
    remaining_returns = prewalk_returns - 132
    terminal_moves = 3
    return handoff_steps + prefix_moves + 7 * remaining_returns + terminal_moves
