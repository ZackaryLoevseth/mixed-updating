import Mixed

/-! Prints the axioms that the main results rest on.  Not part of the build. -/

-- Theorem 1: exponential absorption time at equal fitness, and that the growth rate is above 1
#print axioms Mixed.exponential_absorption
#print axioms Mixed.one_lt_growth
-- Theorem 2: polynomial bounds for the mixes 0, 1/2, 1, and an exponential ceiling for every mix
#print axioms Mixed.absorptionTime_zero
#print axioms Mixed.absorptionTime_half
#print axioms Mixed.absorptionTime_one
#print axioms Mixed.absorptionTime_le_exp
-- one more mutant can lower the fixation probability
#print axioms Mixed.one_more_mutant_can_hurt
-- on a single graph, fitness close enough to 1 behaves as expected (Proposition 8)
#print axioms Mixed.monotone_near_one
-- the main steps
#print axioms Mixed.absorptionTime_le_of_peak
#print axioms Mixed.fp_expand
#print axioms Mixed.exists_stationary
-- checks of the definitions
#print axioms Mixed.step_isProbabilityMeasure
#print axioms Mixed.fixationProb_eq
#print axioms Mixed.fp_one
