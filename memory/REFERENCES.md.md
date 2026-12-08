# memory: REFERENCES.md

## Purpose
Literature and code references. §A (lean_dft#5): Lieb 1989 PRL 62, 1201 (A1, the source of K1),
Lieb–Mattis 1962 (A2), Tasaki 1998 review (A3, Thm 5.2), Tasaki 2020 book (A4), Tian 2004 review (A5),
and the repository lemmas K1 builds on. Later sections (lean_dft#1): Matsubara 1955, Kubo 1957,
Martin–Schwinger 1959, Baym–Mermin 1961, textbooks, Mathlib cotangent series.

## Invariants & Conventions
- DOIs checked against Crossref (literature tool): §A on 2026-12-08, Matsubara part on 2026-12-03.
- Volume/page only where Crossref/the DOI confirms them (Lieb 1989 yes; A2–A5 DOI and year only).
- Textbooks cited by chapter title only.

## Decisions & Reasons
- A1 content (theorem 1 / theorem 2, PH-symmetry remark) and A3 Thm 5.2 were read in full text during
  the spec work; A2, A4, A5 are context only, no spec statement depends on them.
- Kennedy–Lieb–Shastry 1988 dropped: not needed for K1.
- Repository lemma names (`ph_ann_ph`, `spinExchange_induction`, `Marshall.real_ground_data`,
  `ann_mul_cre_add`, `spinOneBody_mulVec_tens`) verified to exist on main 6ecf21d.

## Pitfalls
- Do not add section/equation numbers or page numbers without checking a copy.
- Lieb's theorem 2 is for constant U; the site-dependent version needs the PH form (SPEC D1).
