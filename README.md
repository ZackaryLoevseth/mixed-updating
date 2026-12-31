# More mutants, or fitter mutants, can lose: programs and Lean proofs

Programs, recorded output and formal proofs for the paper "More mutants, or fitter mutants, can lose: the mixed Birth-death/death-Birth Moran process" by Zackary Loevseth (December 2026). The paper is on Hexagon: [hexagon:2612.13448](https://hexagonmath.org/abs/2612.13448). The numbers of theorems below are the paper's.

In the mixed Moran process on a graph, every step is a Birth-death step with probability λ and a death-Birth step otherwise. Mutants have fitness r ≥ 1, residents fitness 1. The model is from Brewster, Huang, Mitzenmacher and Nowak ([arXiv:2511.18252](https://arxiv.org/abs/2511.18252)). They wrote that they believe the chance of the mutants to take over grows with r and with the set of mutants they start from, and asked how long it takes until one type is left. The paper shows that for every fixed λ other than 0, 1/2 and 1 both kinds of monotonicity fail: on one graph a few more mutants, or a higher fitness, turn an almost certain win into an almost certain loss. It also shows that the time until one type is left can be exponential in the number of vertices for a whole range of r.

## Earlier work

Sebastian Senge was the first to publish that absorption can take exponentially long at r = 1 and for r in a small interval around 1, on trees of maximum degree 4, with a dichotomy by degrees ([note of 28 December 2026](https://github.com/ssenge/LAIF/tree/main/laif/mixed-moran-process-time)). That covers Theorems 1.5 and 1.6 below, which were found here on 22 December 2026 without knowledge of his note; the priority is his. Shawn Zeng proved that monotonicity does hold on complete bipartite graphs and on complete multipartite graphs with equal parts ([note](https://github.com/ArtificialZeng/AI-Biology-Lab/tree/main/projects/multipartite-moran-order)). The paper has the full references.

## What is proved in Lean

All of it is in [lean/](lean/), and [lean/README.txt](lean/README.txt) names the Lean statement for each result.

| Paper | Statement | In Lean |
|---|---|---|
| Theorem 1.3(a) | For r as close above 1 as one likes, one more mutant can lower the fixation probability, on trees with all degrees at most 4 | yes |
| Theorem 1.3(b) | On each single graph, for r close enough to 1, the fixation probability grows with every added mutant and with r | yes |
| Theorem 1.5 | r = 1: exponentially long absorption on trees with all degrees at most 4 (first published by Senge) | yes |
| Theorem 1.6 | r = 1: at most N⁶/8 steps for λ = 0 and 1, at most N⁴/8 for λ = 1/2, at most (N⁴/8)·e^(18N/e) for every λ | yes |
| Lemmas 4.1, 4.2 | First-order expansion of the fixation probability near r = 1; one peak gives polynomial time | yes |
| Theorem 1.1 | More mutants can lose: a near-certain win becomes a near-certain loss | no |
| Theorem 1.2 | Both failures on one graph: more mutants, or fitter mutants, lose | no |
| Theorem 1.7 | Exponentially slow absorption for all 1 ≤ r < R(λ) | no |
| Corollary 1.4, Lemma 4.3, Propositions 10.1, 10.2 | Strong suppression; second-order bound; large fitness; λ = 1/2 | no |

So Lean covers the failure of monotonicity in the starting set near r = 1 and the results at r = 1. The large effects (Theorems 1.1, 1.2 and 1.7) are proved in the paper only; nothing in Lean shows that the fixation probability can fall when r grows.

There is no `sorry`, no added axiom and no `native_decide`. The only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`): [lean/axioms.txt](lean/axioms.txt). A build from a fresh copy and a second checker, [nanoda](https://github.com/ammkrn/nanoda_lib), which is separate from Lean's kernel, are recorded in [lean/logs/](lean/logs/). GitHub builds everything again at every change (Actions, "Build").

```
cd lean
lake exe cache get
lake build
lake env lean Mixed/AxiomReport.lean
```

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (`lean/lean-toolchain`, `lean/lake-manifest.json`).

## Programs

[README.txt](README.txt) says what each program does, which statement of the paper it belongs to and how to run it. `strip_inequalities.py` and `random_graph_checks.py` work in exact rational arithmetic. `tree_2671.py` gives rigorous bounds for Example 4.4 (floating point only proposes solutions; residuals and bounds are exact). `monotone_small_graphs.py` is the search on all connected graphs with 2 to 8 vertices, in double precision. `start_set_simulation.py` with `layered_simulation.c` is the simulation of Remark 8.1; it only illustrates the mechanism, and no proof depends on it. The recorded output is in [output/](output/).

## Credit

Anthropic's Claude found most of the constructions and wrote most of the proofs, the Lean proofs, the programs and the text. OpenAI's GPT found Theorem 1.3(b), Proposition 10.2, the proof of Lemma 4.3 and the tree of Example 4.4, checked all proofs in the text, and confirmed the search on small graphs with its own programs. Google's Gemini checked the proofs of the statements that are not in Lean. Zackary Loevseth designed and ran the workflow.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
