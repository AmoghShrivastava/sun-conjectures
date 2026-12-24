# AI process summary

**Models.** Claude (Anthropic): Claude Fable 5.2 and Claude Opus 5.5, run as agents in Claude (claude.ai) and Claude Code, directed by the author.

**Process.**
1. Agents scouted open conjectures and attacked them with computation and proof attempts. Sun's conjectures were identified as targets by the agents.
2. A proving agent produced each proof (Beta-integral telescoping and Hermite reduction for the C(4k,k) harmonic series; dilogarithm five-term relations for Conjectures 4.19 and 4.3(i); reduction to level-10 and level-6 Ramanujan-Sato evaluations for the type X series).
3. Each proof was audited by a separate AI referee agent that was told to assume it was wrong and wrote its own verification code. Conjecture 4.23 also received a blind, independent re-derivation by an agent that never saw the original proof.
4. Novelty was checked against Google Scholar citation lists of both Sun papers, arXiv searches, MathOverflow, Sun's homepage, and the papers of R. Le Lan, Jiang-Sun and others (as of 8 December 2026). No prior proofs were found.
5. Conjectures 4.23, 4.21, 4.19 and 4.3(i) were then fully formalised in Lean 4 + Mathlib (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only). The three type X series were not formalised.

**Verification.** Lean 4 for six identities; for all nine, exact computer-algebra verification of every certificate and high-precision numerics (40-100 digits) of each intermediate step. Scripts are in the repository.

**Not done.** No human mathematician has reviewed the proofs. The type X proofs are computer-assisted (sympy, python-flint/Arb) and rest on a single AI referee plus the verification scripts.

**Negative results.** In the same effort, agents found nothing on: Ramsey numbers of book graphs (FrontierMath open problem), six small Diophantine equations (FrontierMath open problem), and several graph-theory and combinatorics conjectures beyond extended computational verification.
