# Surjectivity throughout Gallagher's canonical family and fibres of two maps of Gao

Research draft by **kjh-32c**, 30 November 2026. [Read the paper (PDF)](paper/fibre_generalization.pdf) · [LaTeX source](paper/fibre_generalization.tex)

Gallagher's canonical three-dimensional Keller map reaches every complex target in every geometric degree $n\geq 5$. In degrees 3 and 4 the paper exhibits missed targets. For $n\geq 9$, every target with nonzero first coordinate has at least $n-8$ distinct preimages. The paper also determines all possible fibre sizes for a second infinite family and for Gao's two maps $F_4$ and $F_6$.

An August 2026 study of the same coefficients reported surjectivity in every odd degree from 5 and every even degree from 6 through 26. The quartic identity in Section 1 also covers every even degree from 28 onward. A July note had already used differential cancellation for a different sequence. [Prior results on the canonical family](https://github.com/dasjoms/jacobian-conjecture-counterexample-exploration/blob/main/corollary-s/docs/review_packet.md) · [Earlier cancellation argument](https://gist.github.com/trevor050/d460aecef73931964802dd14e442c86d)

## Lean proofs

With Git and elan installed, run the following from this repository.

~~~sh
cd lean
lake exe cache get
lake --wfail build
lake env lean FibreResults.lean
~~~

The project pins Lean 4.24.0 and mathlib. The kernel checks that each inverse polynomial in the two families has a simple root for $n\geq 5$, and checks the surjectivity of both coordinate evaluators over every algebraically closed field of characteristic zero. Section 2 identifies these evaluators with the polynomial extensions. The quantitative bound, multiplicity counts and Gao classifications have proofs in the manuscript. [Canonical-family theorems](lean/FibreResults.lean) · [Second-family theorems](lean/SimpleFibres.lean) · [Build transcript](checks/lean.txt)

## Exact computations

From the repository root, with Python 3.10 or later, run

~~~sh
python -m pip install -r requirements.txt
python verify.py
~~~

The verifier checks the small-degree certificates and boundary formulas in exact arithmetic. It also compares forward enumeration with inverse-polynomial counts over finite fields. To count distinct **complex** preimages for a particular rational target, run, for example,

~~~sh
python verify.py --map canonical --degree 28 --target 1 0 0
~~~

This example has 26 distinct preimages. [Verification script](verify.py) · [Expected full output](checks/sympy.txt)

The manuscript and proof code were prepared with AI assistance. The draft has not undergone independent peer review.
