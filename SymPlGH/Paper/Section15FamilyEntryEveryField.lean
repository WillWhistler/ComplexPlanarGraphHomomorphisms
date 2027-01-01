module

public import SymPlGH.Paper.Section15FamilyPrinted
public import SymPlGH.Paper.Section15Theorem1520TreeMapsAll
public import SymPlGH.Paper.Section15RootsPresentation

/-!
# Lemma 15.19 and Theorem 15.20 with no condition on the field

The statements of Section 15 fix a number field that contains the entries; the computation moves to a number field
closed under complex conjugation that contains the needed square roots. Every cyclic datum of finite type is
presented, with the same weighted matrix, over such a field, with finite type (`exists_rootsPresentation`), as in
Lemma 15.17 (`lemma_15_13_full`).

* `OddWeightEveryInstance.lemma_15_19_everyField`: **Lemma 15.19** at that presentation of every two-power cyclic
  datum of finite raw type.
* `EntryForm.theorem_15_20_everyField`: **Theorem 15.20** at that presentation of every two-power cyclic datum of
  finite raw type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open SymPlGH.TwoSorted SymPlGH.Paper.Section15

/-- **Lemma 15.19 (Family)** with no condition on the field: every two-power cyclic presentation of entry period
`2^s`, `s ≥ 2`, of finite raw type is presented, with the same weighted matrix, over a field with a conjugation and the
square roots, with finite raw type (`RootsPresentationOf`), and at that presentation, for every support pair with flat
normalizations, there is one closed family of finite type as in Lemma 15.19 (`lemma_15_19_printed`): for
every instance the table, with its labels expanded on the label set, is zero or a nonzero multiple of a member of the
family, and the kernels of Lemma 15.23 lie in the same family. -/
theorem lemma_15_19_everyField_core {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (p ^ 1) (p ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (roots' : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧ type_of% (lemma_15_19_printed C' hs finite' roots') := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  exact ⟨P', R', D', C', finite', roots', rep, lemma_15_19_printed C' hs finite' roots'⟩

end SymPlGH.Paper.OddWeightEveryInstance

namespace SymPlGH.Paper.EntryForm

open SymPlGH.TwoSorted SymPlGH.Paper.Section15

set_option maxHeartbeats 3000000 in
/-- **Theorem 15.20** with no condition on the field: every two-power cyclic presentation of entry period `2^s`,
`s ≥ 2`, of finite raw type is presented, with the same weighted matrix, over a field with a conjugation and the
square roots, with finite raw type (`RootsPresentationOf`), and at that presentation Theorem 15.20 holds at the tests of
the cuts of every cell, at every record frame of the codes of the verification component at the placement of the cell
(`theorem_15_20_printed_all`). -/
theorem theorem_15_20_everyField_core {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (roots' : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧ type_of% (theorem_15_20_printed_all C' hs finite' roots') := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', finite', roots', rep, ?_⟩
  kernel_exact theorem_15_20_printed_all C' hs finite' roots'

end SymPlGH.Paper.EntryForm
