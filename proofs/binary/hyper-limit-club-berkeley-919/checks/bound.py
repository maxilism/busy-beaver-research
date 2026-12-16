# maxilism | CC BY 4.0
"""Disjoint physical-time accounting for the 919-state limit HLCB table."""


def check(handoff_steps, prefix_moves, prewalk_returns, demand_cost):
    """Return the constant in runtime >= constant + 547 * (N_A + 1)."""
    observed = (handoff_steps, prefix_moves, prewalk_returns, demand_cost)
    if any(type(value) is not int for value in observed):
        raise TypeError("The four observations must be integers.")
    expected_demand_cost = 31 * 7 + 30 * 11
    expected = (12397603842, 18784363034, 822597, expected_demand_cost)
    if observed != expected:
        raise ValueError("The observations differ from the audited 919-state trace.")
    remaining_returns = prewalk_returns - 132
    terminal_moves = 3
    return handoff_steps + prefix_moves + 7 * remaining_returns + terminal_moves
