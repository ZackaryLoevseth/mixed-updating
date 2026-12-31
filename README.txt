Programs and recorded output for the paper
"More mutants, or fitter mutants, can lose: the mixed Birth-death/death-Birth Moran process"
The numbers of statements are the paper's.

EXACT CHECKS (Python 3, rational arithmetic, no packages)

strip_inequalities.py
    The inequalities (S1), (S2), (S3) of Section 5, layer by layer, on complete strips of the kind used in Section 9, for two choices of
    all parameters (lambda = 1/50 and lambda = 99/100).  The proofs in the paper do not depend on it.
    Output: output/strip_inequalities.txt.
random_graph_checks.py
    The bound on the drift in Lemma 2.2 on 1,000 random cases, the two drift inequalities behind Proposition 10.1, and the bound (3.3).
    Output: output/random_graph_checks.txt.

RIGOROUS BOUNDS (Python 3 with numpy and scipy)

tree_2671.py
    Example 4.4: the tree with 2671 vertices on which one more mutant lowers the fixation probability.  Floating point is used only to
    find approximate solutions; their residuals and all bounds are computed with integers and fractions.  About 20 seconds.
    Output: output/tree_2671.txt.

NUMERICAL PROGRAMS (Python 3 with numpy; double precision)

monotone_small_graphs.py
    The search on all connected graphs with 2 to 8 vertices.  It calls nauty-geng, which belongs to nauty
    (https://pallini.di.uniroma1.it).
        L=0.01,0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.9,0.99;  R=1,1.01,1.1,1.25,1.5,2,3,5,10
        for n in 2 3 4 5 6 7; do python3 monotone_small_graphs.py $n $L $R; done
        python3 monotone_small_graphs.py 8 0.01,0.25,0.5,0.75,0.99 1,1.1,1.5,3,10
    About five minutes on one core.  Two more arguments "k m" split the list of graphs into m parts.
    Output: output/monotone_small_graphs.txt (n = 7 and n = 8 in four parts each).
start_set_simulation.py, layered_simulation.c
    The simulation on a weighted graph with 454,510 vertices described in the introduction and in Remark 8.1.
        gcc -O3 -march=native -shared -fPIC layered_simulation.c -o layered_simulation.so
        python3 start_set_simulation.py
    Output: output/start_set_simulation.txt.

FORMAL PROOFS

lean/   proofs in Lean 4 with Mathlib of Theorem 1.3, Theorem 1.5, the upper bounds of Theorem 1.6, and Lemmas 4.1 and 4.2.
        See lean/README.txt.
