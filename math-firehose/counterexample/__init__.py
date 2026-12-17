"""Parallel counterexample hunter for bounded finite claims.

Expose the ``PREDICATES`` registry (name -> predicate factory) mapping:

- ``ramsey`` / ``ramsey5`` -- every colouring of K5 has a mono triangle
- ``ramsey6`` / ``ramsey6exhaustive`` -- same claim for K6
- ``sidon12`` -- no Sidon subset of {1..12} of size >= 4 exists
- ``sumfree10`` -- every 6-subset of {1..10} is not sum-free
- ``erdos64`` -- min-degree >= 3 forces a cycle of length 2^k, k >= 2
- ``erdos19`` -- every EFLConfig graph has chromatic number n

See ``predicates`` for the predicate design and ``harness.search`` for
the serial/parallel search contract.  ``holds(instance) is False``
marks a counterexample/witness for the coded claim.
"""

from .predicates import (
    PREDICATES,
    Erdos19Predicate,
    Erdos64Predicate,
    RamseyPredicate,
    SidonPredicate,
    SumFreePredicate,
    get_predicate,
    has_monochromatic_triangle,
    is_sidon,
    is_sumfree,
    make_ramsey,
)

__all__ = [
    "PREDICATES",
    "Erdos19Predicate",
    "Erdos64Predicate",
    "RamseyPredicate",
    "SidonPredicate",
    "SumFreePredicate",
    "get_predicate",
    "has_monochromatic_triangle",
    "is_sidon",
    "is_sumfree",
    "make_ramsey",
]
