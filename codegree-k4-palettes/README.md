# Codegree barriers for two-part and binary tetrahedron-free palettes

Matthew Teschke, December 2026. [Paper](main.pdf) · [LaTeX source](main.tex)

Can dense mixed triples compensate for weak interiors and raise minimum
pair codegree above half? The paper rules this out for two parts with
at most four cross-colors and for several classes of binary palettes.
The arguments use constraints on repeated parts. Section 5 shows that
with distinct indices alone the asymptotic problem is equivalent to the
unrestricted Czygrinow–Nagle conjecture, which remains open.

## Results

- Section 2 determines the attainable mixed densities, the positive
  boundary cases and the resulting vanishing of both interiors. It also
  proves the independent-class and fractional-cover bounds.
- Section 3 proves the two-part product inequality. Lemma 3.1 uses one
  test for all auxiliary masks at a fixed cross law and heavy pair.
- Section 4 proves the half bound for fair cross bits through four parts
  of arbitrary weights and through 18 equal parts. For any number of
  equal parts, an improvement would require an induced four-vertex path
  and an unmarked star opposite a mask of size at most one in every
  simultaneous maximizing selection. The small-interior diagonal test
  allows arbitrary alphabets, weights and cross laws.
- The 27-block example passes the local marked tests. Four blocks force
  a transversal tetrahedron, and the cheapest possible loss is at least
  200 against slack 50 at the displayed lengths. The linear midpoint
  bound 51057/133003 applies to the displayed mask table or where its
  selected cells remain row maximizers after reweighting.
- Appendix A gives the finite census, distinct-index comparisons,
  additional two-part estimates, the sharp factor seven for flat
  codegrees, the 15/29 apex example and complement-link obstructions.

## Replay

Run `./verify.sh` here, or invoke it by path from another directory.
The default run checks every certificate, including the four-color
simplex subdivision. `./verify.sh --fast` skips only that subdivision.
The four-vertex binary check runs in both modes. A full run must exit
with status zero and print `All exact certificates passed.`

Use a POSIX shell, Python 3.9 or newer with its standard library and a
C++17 compiler with 128-bit integers and GCC or Clang bit operations.
Set `CXX` to select the compiler executable. The script uses Python
`-IB` and compiles with `-std=c++17 -O3 -Wall -Wextra -ftrapv`.
The directory must be writable for a temporary build directory, which
is removed on exit. All inputs are in [cert/](cert/). The replay uses
integer and rational arithmetic and needs no network, optimization
software, cached enumerations or external data.

| Results | Files in `cert/` | Scope of checks |
| --- | --- | --- |
| Theorems 1–2, Section 5, A.3 | `verify_core.py` | Cut identities, boundary block forms, opposite-edge identifications, fractional-cover algebra and small-excess examples |
| Theorem 3, Lemma 3.1 | `two_checks.py`, `c3_three.cpp`, `c4_simplex.cpp`, `relations.hpp`, `c4_thresholds.inc` | Reversal example, test table, 319 and 25,223 closed simplices, ratio family and three-atom obstructions |
| Theorem 4 | `verify_binary.py` | Stars, four-part tournaments, perturbation estimates, biased loop bounds and seven-part conditional rates |
| Sections 4.2–4.6 and 4.9 | `verify_binary_profiles.py` | 102,152 marked profiles, degree bounds, 27-block table, all midpoint rows and exact reweighting certificates |
| Lemma 4.3, Sections 4.5 and 4.9 | `verify_binary_p4.py` | Independent cube enumeration, induced paths, triangle charges and four-block obstruction |
| A.1–A.2 | `verify_reduced.cpp`, `weighted4.hpp`, `weighted5.cpp`, `ternary4.cpp` | Ordinary edge counts, distinct-index optima and bounds, four-index averaged threshold |
| A.2 | `internal.cpp`, `verify_variants.py` | Internal projection and row tests, finite witnesses, four-vertex pairwise independence and additional upper bounds |
| A.3 and A.5 | `c4_binary.cpp`, `relations.hpp`, `verify_apex.py` | Binary interiors, tournament apex rates, optimization and finite existence estimate |
| A.4 | `verify_flat.py` | Flat-codegree tensor identities and sharpness calculations |
| A.1 and A.6 | `verify_dual.py` | Cyclic examples, ordinary codegrees through 11, complement links, the −3/56 correction and rational moment laws |

To run the new check alone, use `python3 -IB cert/verify_binary_p4.py`.
It expands 52 potentially negative ordered patterns to 6,656 assignments.
The 2,304 negative assignments give 2,560 maximizing cube tuples. Testing
all 64 edge words per tuple leaves 640 tuples in 12 ordered patterns.
The separate four-block test finds eight completing words, including
`010000`, in pair order `ab, ac, ad, bc, bd, cd`.

The programs verify finite cases and algebraic identities. The paper
supplies the measure arguments and the deduction of the global triangle
count from the local charges. The external uniform Turán theorem and
Correia’s reported flag algebra bound are outside this replay.

## Typesetting

Run `pdflatex main.tex` twice and repeat if TeX requests another pass.
The source uses Latin Modern, geometry, the AMS packages, booktabs and
hyperref. Typesetting is independent of the certificate replay.
