"""Math Firehose swarm package (Track B: Parallel Proof Orchestrator)."""

from .orchestrator import Swarm, candidate_branch, lint_candidate, write_receipt

__all__ = ["Swarm", "candidate_branch", "lint_candidate", "write_receipt"]
