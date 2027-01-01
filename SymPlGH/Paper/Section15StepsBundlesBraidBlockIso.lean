module

public import SymPlGH.Paper.Section15StepsBundlesBraidGradeZero
public import SymPlGH.Paper.Section15StepsBundlesBraidBlock

/-!
# Section 15.11, Lemmas 15.57 and 15.59: the block braid renumbers the lists

The block braid `β : 𝒪_s ⊗ 𝒪_t → 𝒪_t ⊗ 𝒪_s` is a renumbering of the lists (`ListIso`) natural for the passages of all
wires through the lists (`ListPassNatural`). For two bundles (`s = t = (row, column)`, the lists of two numbers of each
kind of the proof of Lemma 15.57) it carries the place at the first numbers, constant on the second, to the place at
the second numbers, constant on the first (`bundleBraid_place_eq`, `bundleBraid_isPlace`).

* `blockBraid_listIso`, `blockBraid_listPassNatural`;
* `bundleSort4`: the sorts `(row, column, row, column)`;
* `bundleBraid_place_eq`, `bundleBraid_isPlace`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Iso

variable (F : CodeFamily Bool) {N : ℕ} (s t : Fin N → Bool)

/-- **The block braid is a renumbering of the lists.** -/
theorem blockBraid_listIso : ListIso (blockBraid F s t) :=
  ⟨blockBraid_iso F s t, blockBraid_coiso F s t, blockBraid_mul F s t, blockBraid_unit F s t⟩

/-- **The block braid is natural for the passages of all wires through the lists.** -/
theorem blockBraid_listPassNatural : ListPassNatural (blockBraid F s t) :=
  fun P => blockBraid_pass F P s t

end Iso

section Bundles

variable (F : CodeFamily Bool)

/-- The sorts `(row, column, row, column)` of the lists of two numbers of each kind. -/
abbrev bundleSort4 : Fin (2 + 2) → Bool := CodeFamily.appendSort bundleSort bundleSort

/-- **The block braid of two bundles carries the place at the first numbers to the place at the second numbers.** -/
theorem bundleBraid_place_eq (a : F.X false) (b : F.X true) :
    blockBraid F bundleSort bundleSort *ᵥ F.appendedConst bundleSort bundleSort (place F bundleSort 0 1 a b) =
      place F bundleSort4 2 3 a b := by
  rw [blockBraid_appendedConst]
  funext Z
  rw [place_apply F bundleSort (l := 0) (r := 1) (by decide) a b,
    place_apply F bundleSort4 (l := 2) (r := 3) (by decide) a b]
  rfl

end Bundles

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)

/-- **The place at the first numbers of two bundles, braided, is a place**: the place at the second numbers. -/
theorem bundleBraid_isPlace {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) :
    IsPlace M bundleSort4
      (blockBraid (shoreFamily M) bundleSort bundleSort *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) := by
  obtain ⟨l, r, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have hl0 : l = 0 := by fin_cases l <;> simp_all
  have hr1 : r = 1 := by fin_cases r <;> simp_all
  subst hl0 hr1
  refine ⟨2, 3, rfl, rfl, a, b, ha, hb, ?_⟩
  exact bundleBraid_place_eq (shoreFamily M) a b

end Shore

end SymPlGH.Paper.Section15Steps
