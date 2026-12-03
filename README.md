# Lifting of HV3 and HV4

Computer verifications for the paper on the liftings of the Nichols algebras
**B(HV3)** and **B(HV4)** over epimorphic images of the group Γ3
(Omar Steven Gutiérrez — *add co-authors and the arXiv link here*).

HV3 and HV4 are Weyl-equivalent braided vector spaces; both Nichols algebras
have dimension 2304. Each folder contains independent scripts that check the
computational steps of the lifting method for one of them.

## Repository structure

```
Lifting-HV3-and-HV4/
├── README.md            this file
├── HV3/                 scripts for HV3  (see HV3/README.md)
│   └── outputs/         output of every script (see HV3/outputs/README.md)
└── HV4/                 scripts for HV4  (see HV4/README.md)
    └── outputs/         output of every script (see HV4/outputs/README.md)
```

The scripts are numbered in the order of the paper:

| # | Step of the lifting method |
|---|---|
| 01 | The relations hold in the Nichols algebra |
| 02 | Presentation: dimension 2304 and minimality of the relations |
| 03 | Action of the group on the relations and on the strata |
| 04 | Correction terms in the cleft objects |
| 05 | Non-vanishing and dimension of the cleft objects E(λ) |
| 06 | Normality of the top relation u |
| 07 | Deformed relations â_k of the liftings |

## Requirements

* [GAP](https://www.gap-system.org) 4.13 or later, with the package
  [GBNP](https://www.gap-system.org/Packages/gbnp.html) (non-commutative Gröbner bases).
* [SageMath](https://www.sagemath.org), used only as an interface to GAP.

## How to run a script

Every script talks to GAP through `gap.eval(...)`, so it runs as it is inside SageMath:

```
sage -python 01_relations_in_J.py
```

or, in a Sage session or notebook,

```python
exec(open("HV3/01_relations_in_J.py").read())
```

Some scripts depend on the value of q1 (the parameters λ can be non-zero only
for special values of q1). In those scripts the case is chosen by changing a
single line near the top, `CASE = ...`; the possible values are listed in a
comment right above it.

## Design of the scripts

* **Independent:** each script contains all the definitions it needs; no
  shared module.
* **Generic parameters:** q1 and the λ's are indeterminates (function fields
  in GAP). Each script also checks that the result specializes to every
  admissible value (only powers of q1, or no denominators at all, appear in
  the Gröbner bases).
* **Readable output:** every check prints a YES/NO line, and formulas are
  printed in LaTeX.

## License

*(choose one, e.g. MIT or CC BY 4.0)*
