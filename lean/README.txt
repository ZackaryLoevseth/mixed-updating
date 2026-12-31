Proofs in Lean 4 for the paper
"More mutants, or fitter mutants, can lose: the mixed Birth-death/death-Birth Moran process"

Statements (namespace Mixed)

exponential_absorption         Theorem 1.5, both parts.  gamma is "growth lam"; one_lt_growth says that it is larger than 1.
absorptionTime_zero            Theorem 1.6 for lambda = 0: at most N^6/8.
absorptionTime_one             Theorem 1.6 for lambda = 1: at most N^6/8.
absorptionTime_half            Theorem 1.6 for lambda = 1/2: at most N^4/8.
absorptionTime_le_exp          Theorem 1.6, the exponential upper bound: at most (N^4/8) exp(18N/e) for every lambda.
one_more_mutant_can_hurt       Theorem 1.3(a).
monotone_near_one              Theorem 1.3(b).
fp_expand                      Lemma 4.1.
absorptionTime_le_of_peak      Lemma 4.2.

"Theorem 1", "Theorem 2" and "Proposition 8" in the comments of the files are Theorem 1.5, Theorem 1.6 and Theorem 1.3(b) of the paper.
Not covered: Theorems 1.1, 1.2 and 1.7, Corollary 1.4, Lemma 4.3 and Propositions 10.1 and 10.2.

Where the definitions are

Mixed/Model.lean   one step of the process (birthDeath, deathBirth, step), the absorption time and the fixation probability.
Mixed/Chain.lean   the law of the sequence of states (chain), hitting times (hitTime) and the event that a state is reached (reach).

There is no "sorry" and there are no added axioms: axioms.txt has the output of Mixed/AxiomReport.lean, which lists only propext,
Classical.choice and Quot.sound.

To build it (Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1, fixed in lean-toolchain and lake-manifest.json):
    lake exe cache get
    lake build
    lake env lean Mixed/AxiomReport.lean
