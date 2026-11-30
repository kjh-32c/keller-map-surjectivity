# Images and iterates of polynomial maps

Research manuscripts by **kjh-32c**, 30 November 2026.

## Complements of iterated images of polynomial maps

Which sequences count the points missed by successive iterates of a polynomial map? The main manuscript gives a construction for every eventually constant sequence starting from zero whose increments are nonnegative and nonincreasing. It treats determinant-one plane maps in positive characteristic and quasi-finite plane maps in every characteristic. These are Question (4) of the introduction and Problem P5 of Borisov, Gabber and Vasiu. [Read the paper (PDF)](paper/iterate_gaps.pdf) · [LaTeX source](paper/iterate_gaps.tex) · [Original problems](https://arxiv.org/html/2609.05746v1)

For an explicit map over an algebraically closed field of characteristic two, Lean proves that exactly three points disappear, one per iteration, and that every other point is attained at every iteration. The formalization also proves the conditional chain lemma and a fibre identity. The general interpolation construction and classification are proved in the manuscript. [Lean proofs](lean/Rigidity.lean) · [Kernel output](checks/rigidity.txt) · [Exact computation](experiments/verify_iterates.py)

### Companion manuscripts

| Manuscript | Result | Files |
| --- | --- | --- |
| Prescribed images of polynomial Keller maps | For every finite subset of complex three-space, a determinant-one polynomial map of geometric degree 15 misses exactly that subset. A separate construction realizes prescribed real algebraic sets inside the real omitted locus. | [PDF](paper/prescribed_images.pdf) · [LaTeX](paper/prescribed_images.tex) · [Code](experiments/verify_images.py) |
| Prescribing the real exceptional lines of a polynomial graph | Realizes arbitrary prescribed nonvertical lines and odd contact orders and proves the minimum degree. Over an algebraically closed field of characteristic zero, a graph of degree at least three has at most one exceptional line. | [PDF](paper/prescribed_lines.pdf) · [LaTeX](paper/prescribed_lines.tex) · [Code](experiments/verify_lines.py) |

## Surjectivity throughout Gallagher's canonical family and fibres of two maps of Gao

[Read the paper (PDF)](paper/fibre_generalization.pdf) · [LaTeX source](paper/fibre_generalization.tex)

Gallagher's canonical three-dimensional Keller map reaches every complex target in every geometric degree $n\geq 5$. In degrees 3 and 4 the paper exhibits missed targets. For $n\geq 9$, every target with nonzero first coordinate has at least $n-8$ distinct preimages. The paper also determines all possible fibre sizes for a second infinite family and for Gao's two maps $F_4$ and $F_6$.

An August 2026 study of the same coefficients reported surjectivity in every odd degree from 5 and every even degree from 6 through 26. The quartic identity in Section 1 also covers every even degree from 28 onward. A July note had already used differential cancellation for a different sequence. [Prior results on the canonical family](https://github.com/dasjoms/jacobian-conjecture-counterexample-exploration/blob/main/corollary-s/docs/review_packet.md) · [Earlier cancellation argument](https://gist.github.com/trevor050/d460aecef73931964802dd14e442c86d)

## Lean proofs

With Git and elan installed, run the following from this repository.

~~~sh
cd lean
lake exe cache get
lake --wfail build
lake env lean Rigidity.lean
lake env lean FibreResults.lean
~~~

The project pins Lean 4.24.0 and mathlib. For the Gallagher–Gao manuscript, the kernel checks that each inverse polynomial in the two families has a simple root for $n\geq 5$, and checks the surjectivity of both coordinate evaluators over every algebraically closed field of characteristic zero. Section 2 identifies these evaluators with the polynomial extensions. The quantitative bound, multiplicity counts and Gao classifications have proofs in the manuscript. [Canonical-family theorems](lean/FibreResults.lean) · [Second-family theorems](lean/SimpleFibres.lean) · [Original build transcript](checks/lean.txt)

## Exact computations

From the repository root, with Python 3.10 or later, run

~~~sh
python -m pip install -r requirements.txt
python experiments/verify_iterates.py
python experiments/verify_images.py
python experiments/verify_lines.py
python verify.py
~~~

The iterate verifier computes geometric omitted sets and checks the chain-length encoding for 3,003 profiles. The prescribed-image verifier compares the full sets of preimages for 62,572 target fibres over five finite fields. The prescribed-line verifier checks a rational interval certificate for three specified lines and exact Sturm counts in degrees 5 through 52. [Iterate output](checks/iterate_gaps.txt) · [Prescribed-image output](checks/prescribed_images.txt) · [Prescribed-line output](checks/prescribed_lines.txt)

The original verifier checks the small-degree certificates and boundary formulas in exact arithmetic. It also compares forward enumeration with inverse-polynomial counts over finite fields. To count distinct **complex** preimages for a particular rational target, run, for example,

~~~sh
python verify.py --map canonical --degree 28 --target 1 0 0
~~~

This example has 26 distinct preimages. [Verification script](verify.py) · [Expected full output](checks/sympy.txt)

The manuscripts and proof code were prepared with AI assistance. The drafts have not undergone independent peer review.
