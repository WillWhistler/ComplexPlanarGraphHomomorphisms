module

public import SymPlGH.Paper.Choices.SheetMoments
public import SymPlGH.Paper.Choices.Sheets
public import SymPlGH.Paper.Choices.Relations
public import SymPlGH.Paper.Choices.RankTest
public import SymPlGH.Paper.Choices.Adjacency
public import SymPlGH.Paper.Choices.Symmetric

@[expose] public section

attribute [local simp] Function.swap

/-!
# Independence of the construction choices

Section 47. Fix a zero-free table `A` (the complex
image of a zero-free block) in two-shore mode (`Run`) or, symmetric, in
ordinary mode (`OrdinaryRun`). A run chooses a purification `B` of `A`, a
lift of `B` (power, denominator clearing, endpoint normalization) and, when
it passes, a reduced presentation of the lift. The tests of the class stage
use no choices (canonical representatives, every residue). Then:

1. **Passing does not depend on the choices** (`Run.passes_iff`,
   `OrdinaryRun.passes_iff`).
2. **The partitions are fixed**: for two passing runs with reduced
   presentations `G`, `G'`, read on the original colours through one copy of
   each colour, the word partitions and the core partitions on each shore
   agree (`Run.leftWord_iff`, `Run.rightWord_iff`, `Run.leftCore_iff`,
   `Run.rightCore_iff`), the reduced dimension and the core order agree
   (`Run.card_axis_eq`, `Run.card_core_eq`), and the words change by one
   permutation of the axes and a translation on each shore
   (`Run.exists_affine`).
3. **The sheets have finite raw type simultaneously**: the sheet of `G` at
   any words and the sheet of `G'` at any words (`Run.sortedFRT_sheet_iff`;
   in ordinary mode one word at both ends, `OrdinaryRun.ordinaryFRT_sheet_iff`).

The proof transports the presentation of the first lift to the second lift
(`TransportInput.presentation`), compares two reduced presentations of one
lift (`leftWord_iff`, `exists_affine`) and compares sheets with one core and
proportional moments as open tensors (`GridPresentation.sortedFRT_sheet_iff`).
-/

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure SymPlGH.FiniteType SymPlGH.Paper.Formula
open scoped BigOperators

variable {l r q : ℕ}

/-! ## Two-shore mode -/

namespace Run

variable {A : Fin l → Fin r → ℂ}

/-- The comparison of Section 47 between two runs, at a presentation of the
lift of the first. -/
abbrev input (R R' : Run A) (pass : M1Pass R.B) (hl : 0 < l) (hr : 0 < r)
    (G : GridPresentation R.lift.table) : TransportInput R.B R'.B where
  T := Classical.choice (nonempty_relationTransport R.purification R'.purification)
  L := R.lift
  L' := R'.lift
  pass := pass
  live := R.purification.1
  hl := hl
  hr := hr
  G := G

/-- **Passing is independent of the choices** (Section 47): if one
run passes, every run passes. -/
theorem passes_of_passes (hl : 0 < l) (hr : 0 < r) {R : Run A} (h : R.Passes) (R' : Run A) :
    R'.Passes := by
  obtain ⟨pass, G, red⟩ := h
  let I := input R R' pass hl hr G
  exact ⟨I.m1_pass' I.presentation.rank_test, I.presentation, I.presentation_reduced red⟩

/-- **Passing is independent of the choices**. -/
theorem passes_iff (hl : 0 < l) (hr : 0 < r) (R R' : Run A) : R.Passes ↔ R'.Passes :=
  ⟨fun h => passes_of_passes hl hr h R', fun h => passes_of_passes hl hr h R⟩

section Comparison


theorem uniform_rows (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) : ∀ i i', rowClassSize R'.lift.table i =
    rowClassSize R'.lift.table i' :=
  LiftData.rowClassSize_eq R'.lift (input R R' pass hl hr G).row_profile_law'

theorem uniform_cols (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) : ∀ j j', rowClassSize (transposeTable R'.lift.table) j =
    rowClassSize (transposeTable R'.lift.table) j' := by
  have h := LiftData.rowClassSize_eq R'.lift.transpose
    (input R R' pass hl hr G).transpose.row_profile_law'
  rw [LiftData.transpose_table] at h
  exact h

theorem presentation_leftWord (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (x : Fin l) :
    (input R R' pass hl hr G).presentation.leftWord (Function.surjInv R'.lift.onto x) =
      G.leftWord (Function.surjInv R.lift.onto x) := by
  change G.leftWord (Function.surjInv R.lift.onto
    (R'.lift.E (Function.surjInv R'.lift.onto x))) = _
  rw [Function.surjInv_eq R'.lift.onto x]

theorem presentation_leftCore (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (x : Fin l) :
    (input R R' pass hl hr G).presentation.leftCore (Function.surjInv R'.lift.onto x) =
      G.leftCore (Function.surjInv R.lift.onto x) := by
  change G.leftCore (Function.surjInv R.lift.onto
    (R'.lift.E (Function.surjInv R'.lift.onto x))) = _
  rw [Function.surjInv_eq R'.lift.onto x]

theorem presentation_rightWord (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (y : Fin r) :
    (input R R' pass hl hr G).presentation.rightWord (Function.surjInv R'.lift.onto' y) =
      G.rightWord (Function.surjInv R.lift.onto' y) := by
  change G.rightWord (Function.surjInv R.lift.onto'
    (R'.lift.E' (Function.surjInv R'.lift.onto' y))) = _
  rw [Function.surjInv_eq R'.lift.onto' y]

theorem presentation_rightCore (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (y : Fin r) :
    (input R R' pass hl hr G).presentation.rightCore (Function.surjInv R'.lift.onto' y) =
      G.rightCore (Function.surjInv R.lift.onto' y) := by
  change G.rightCore (Function.surjInv R.lift.onto'
    (R'.lift.E' (Function.surjInv R'.lift.onto' y))) = _
  rw [Function.surjInv_eq R'.lift.onto' y]

/-- **The word partition on the rows is fixed** (Section 47):
two original colours have copies of equal word in one passing run exactly
when they do in another. -/
theorem leftWord_iff (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (G' : GridPresentation R'.lift.table)
    (hG : G.Reduced) (hG' : G'.Reduced) (x x' : Fin l) :
    G.leftWord (Function.surjInv R.lift.onto x) = G.leftWord (Function.surjInv R.lift.onto x') ↔
      G'.leftWord (Function.surjInv R'.lift.onto x) =
        G'.leftWord (Function.surjInv R'.lift.onto x') := by
  have h := SymPlGH.Paper.Choices.leftWord_iff (input R R' pass hl hr G).presentation G'
    ((input R R' pass hl hr G).presentation_reduced hG) hG' (uniform_rows hl hr R R' pass G)
    (uniform_cols hl hr R R' pass G) (Function.surjInv R'.lift.onto x)
    (Function.surjInv R'.lift.onto x')
  rwa [presentation_leftWord, presentation_leftWord] at h

/-- **The word partition on the columns is fixed** (Section 47). -/
theorem rightWord_iff (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (G' : GridPresentation R'.lift.table)
    (hG : G.Reduced) (hG' : G'.Reduced) (y y' : Fin r) :
    G.rightWord (Function.surjInv R.lift.onto' y) =
        G.rightWord (Function.surjInv R.lift.onto' y') ↔
      G'.rightWord (Function.surjInv R'.lift.onto' y) =
        G'.rightWord (Function.surjInv R'.lift.onto' y') := by
  have h := SymPlGH.Paper.Choices.rightWord_iff (input R R' pass hl hr G).presentation G'
    ((input R R' pass hl hr G).presentation_reduced hG) hG' (uniform_rows hl hr R R' pass G)
    (uniform_cols hl hr R R' pass G) (Function.surjInv R'.lift.onto' y)
    (Function.surjInv R'.lift.onto' y')
  rwa [presentation_rightWord, presentation_rightWord] at h

/-- **The core partition on the rows is fixed** (Section 47). -/
theorem leftCore_iff (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (G' : GridPresentation R'.lift.table)
    (hG : G.Reduced) (hG' : G'.Reduced) (x x' : Fin l) :
    G.leftCore (Function.surjInv R.lift.onto x) = G.leftCore (Function.surjInv R.lift.onto x') ↔
      G'.leftCore (Function.surjInv R'.lift.onto x) =
        G'.leftCore (Function.surjInv R'.lift.onto x') := by
  have h := SymPlGH.Paper.Choices.leftCore_iff (input R R' pass hl hr G).presentation G'
    ((input R R' pass hl hr G).presentation_reduced hG) hG' (uniform_rows hl hr R R' pass G)
    (uniform_cols hl hr R R' pass G) (Function.surjInv R'.lift.onto x)
    (Function.surjInv R'.lift.onto x')
  rwa [presentation_leftCore, presentation_leftCore] at h

/-- **The core partition on the columns is fixed** (Section 47). -/
theorem rightCore_iff (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (G' : GridPresentation R'.lift.table)
    (hG : G.Reduced) (hG' : G'.Reduced) (y y' : Fin r) :
    G.rightCore (Function.surjInv R.lift.onto' y) =
        G.rightCore (Function.surjInv R.lift.onto' y') ↔
      G'.rightCore (Function.surjInv R'.lift.onto' y) =
        G'.rightCore (Function.surjInv R'.lift.onto' y') := by
  have h := SymPlGH.Paper.Choices.rightCore_iff (input R R' pass hl hr G).presentation G'
    ((input R R' pass hl hr G).presentation_reduced hG) hG' (uniform_rows hl hr R R' pass G)
    (uniform_cols hl hr R R' pass G) (Function.surjInv R'.lift.onto' y)
    (Function.surjInv R'.lift.onto' y')
  rwa [presentation_rightCore, presentation_rightCore] at h

/-- **The core order is fixed** (Section 47). -/
theorem card_core_eq (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (G' : GridPresentation R'.lift.table)
    (hG : G.Reduced) (hG' : G'.Reduced) : Fintype.card G.Core = Fintype.card G'.Core :=
  SymPlGH.Paper.Choices.card_core_eq (input R R' pass hl hr G).presentation G'
    ((input R R' pass hl hr G).presentation_reduced hG) hG' (uniform_rows hl hr R R' pass G)
    (uniform_cols hl hr R R' pass G)

/-- **The reduced dimension is fixed** (Section 47). -/
theorem card_axis_eq (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (G' : GridPresentation R'.lift.table)
    (hG : G.Reduced) (hG' : G'.Reduced) : Fintype.card G.Axis = Fintype.card G'.Axis :=
  SymPlGH.Paper.Choices.card_axis_eq (input R R' pass hl hr G).presentation G'
    ((input R R' pass hl hr G).presentation_reduced hG) hG' (uniform_rows hl hr R R' pass G)
    (uniform_cols hl hr R R' pass G) (Function.surjInv R'.lift.onto ⟨0, hl⟩)

/-- **The word coordinates change by a permutation and translations**
(Section 47): one permutation `σ` of the axes and one translation
on each shore carry the words of `G` to the words of `G'`, on the copies of
every original colour. -/
theorem exists_affine (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (G' : GridPresentation R'.lift.table)
    (hG : G.Reduced) (hG' : G'.Reduced) :
    ∃ (σ : G.Axis ≃ G'.Axis) (b b' : G'.Axis → Bool),
      (∀ x j, G'.leftWord (Function.surjInv R'.lift.onto x) (σ j) =
        xor (G.leftWord (Function.surjInv R.lift.onto x) j) (b (σ j))) ∧
      ∀ y j, G'.rightWord (Function.surjInv R'.lift.onto' y) (σ j) =
        xor (G.rightWord (Function.surjInv R.lift.onto' y) j) (b' (σ j)) := by
  obtain ⟨σ, b, b', hL, hR⟩ := SymPlGH.Paper.Choices.exists_affine
    (input R R' pass hl hr G).presentation G'
    ((input R R' pass hl hr G).presentation_reduced hG) hG' (uniform_rows hl hr R R' pass G)
    (uniform_cols hl hr R R' pass G) (Function.surjInv R'.lift.onto ⟨0, hl⟩)
  refine ⟨σ, b, b', fun x j => ?_, fun y j => ?_⟩
  · have h := hL (Function.surjInv R'.lift.onto x) j
    rwa [presentation_leftWord] at h
  · have h := hR (Function.surjInv R'.lift.onto' y) j
    rwa [presentation_rightWord] at h

/-- **The sheets have finite raw type simultaneously** (Section 47): the sheet of a reduced presentation of the lift
of one passing run at any words, and the sheet of a reduced presentation of the lift of any
other run at any words. -/
theorem sortedFRT_sheet_iff (hl : 0 < l) (hr : 0 < r) (R R' : Run A) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (G' : GridPresentation R'.lift.table)
    (hG : G.Reduced) (hG' : G'.Reduced) (s u : G.Axis → Bool) (s' u' : G'.Axis → Bool) :
    SortedFRT (G.sheet s u) ↔ SortedFRT (G'.sheet s' u') := by
  let I := input R R' pass hl hr G
  let P := I.presentation
  have red : P.Reduced := I.presentation_reduced hG
  have rows := uniform_rows hl hr R R' pass G
  have cols := uniform_cols hl hr R R' pass G
  obtain ⟨i₀, -, hi₀⟩ := G'.left_onto (G'.leftCore (Function.surjInv R'.lift.onto ⟨0, hl⟩))
    (fun _ => false)
  obtain ⟨j₀, -, hj₀⟩ := G'.right_onto (G'.leftCore (Function.surjInv R'.lift.onto ⟨0, hl⟩))
    (fun _ => false)
  let eL : {i // G'.leftWord i = fun _ => false} ≃ {i // P.leftWord i = P.leftWord i₀} :=
    Equiv.subtypeEquivRight fun i => by
      rw [← hi₀]
      exact (SymPlGH.Paper.Choices.leftWord_iff P G' red hG' rows cols i i₀).symm
  let eR : {j // G'.rightWord j = fun _ => false} ≃ {j // P.rightWord j = P.rightWord j₀} :=
    Equiv.subtypeEquivRight fun j => by
      rw [← hj₀]
      exact (SymPlGH.Paper.Choices.rightWord_iff P G' red hG' rows cols j j₀).symm
  have same : G'.sheet (fun _ => false) (fun _ => false) =
      (P.sheet (P.leftWord i₀) (P.rightWord j₀)).submatrix eL eR := rfl
  have first : SortedFRT (G.sheet s u) ↔ SortedFRT (P.sheet (P.leftWord i₀) (P.rightWord j₀)) :=
    G.sortedFRT_sheet_iff P (Equiv.refl _) (fun _ _ => rfl) s u (P.leftWord i₀) (P.rightWord j₀)
      (fun d => by
        obtain ⟨c, hc, h⟩ := I.leftMoment_proportional (P.leftWord i₀) d
        obtain ⟨c', hc', h'⟩ := momentLaw_word_ratio G.leftMoment s (P.leftWord i₀) d
        exact ⟨c * c', mul_ne_zero hc hc', fun a => (h a).trans (by
          change c * labelMoment G.leftCore G.leftWord G.leftPhase a (P.leftWord i₀) d = _
          rw [h' a]
          exact (mul_assoc _ _ _).symm)⟩)
      (fun d => by
        obtain ⟨c, hc, h⟩ := I.transpose.leftMoment_proportional (P.rightWord j₀) d
        obtain ⟨c', hc', h'⟩ := momentLaw_word_ratio G.rightMoment u (P.rightWord j₀) d
        exact ⟨c * c', mul_ne_zero hc hc', fun a => (h a).trans (by
          change c * labelMoment G.rightCore G.rightWord G.rightPhase a (P.rightWord j₀) d = _
          rw [h' a]
          exact (mul_assoc _ _ _).symm)⟩)
  rw [first, ← sortedFRT_submatrix_iff _ eL eR, ← same,
    G'.sortedFRT_sheet_word_iff (fun _ => false) (fun _ => false) s' u']

end Comparison

end Run

/-! ## Ordinary mode -/

namespace OrdinaryRun

variable {A : Fin q → Fin q → ℂ}

/-- The comparison of Section 47 between two ordinary runs. -/
abbrev input (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (R R' : OrdinaryRun A)
    (pass : M1Pass R.B) (hq : 0 < q) (G : GridPresentation R.lift.table) :
    TransportInput R.B R'.B :=
  TransportInput.ofOrdinary
    (Classical.choice (nonempty_relationTransport R.purification R'.purification)) R.lift R'.lift
    (transposeTable_eq_of_purification hA symm R.purification)
    (transposeTable_eq_of_purification hA symm R'.purification) pass R.purification.1 hq G

/-- **Passing is independent of the choices in ordinary mode**. -/
theorem passes_of_passes (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    {R : OrdinaryRun A} (h : R.Passes) (R' : OrdinaryRun A) : R'.Passes := by
  obtain ⟨pass, G, ord, red⟩ := h
  let I := input hA symm R R' pass hq G
  exact ⟨I.m1_pass' I.presentation.rank_test, I.presentation,
    TransportInput.ofOrdinary_isOrdinary _ _ _ _ _ _ _ _ _ ord, I.presentation_reduced red⟩

/-- **Passing is independent of the choices in ordinary mode**. -/
theorem passes_iff (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) : R.Passes ↔ R'.Passes :=
  ⟨fun h => passes_of_passes hA symm hq h R', fun h => passes_of_passes hA symm hq h R⟩

section Comparison


theorem uniform_rows (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) (pass : M1Pass R.B) (G : GridPresentation R.lift.table) :
    ∀ i i', rowClassSize R'.lift.table i = rowClassSize R'.lift.table i' :=
  LiftData.rowClassSize_eq (R'.lift.toLiftData
    (transposeTable_eq_of_purification hA symm R'.purification))
    (input hA symm R R' pass hq G).row_profile_law'

theorem uniform_cols (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) (pass : M1Pass R.B) (G : GridPresentation R.lift.table) :
    ∀ j j', rowClassSize (transposeTable R'.lift.table) j =
    rowClassSize (transposeTable R'.lift.table) j' := by
  have hsym : transposeTable R'.lift.table = R'.lift.table := by
    funext j i
    simp only [transposeTable, OrdinaryLiftData.table, copyTable]
    rw [show R'.B (R'.lift.E i) (R'.lift.E j) = R'.B (R'.lift.E j) (R'.lift.E i) from
      congrFun (congrFun (transposeTable_eq_of_purification hA symm R'.purification)
        (R'.lift.E j)) (R'.lift.E i)]
    ring
  rw [hsym]
  exact uniform_rows hA symm hq R R' pass G

theorem presentation_leftWord (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) (pass : M1Pass R.B) (G : GridPresentation R.lift.table) (x : Fin q) :
    (input hA symm R R' pass hq G).presentation.leftWord (Function.surjInv R'.lift.onto x) =
      G.leftWord (Function.surjInv R.lift.onto x) := by
  change G.leftWord (Function.surjInv R.lift.onto
    (R'.lift.E (Function.surjInv R'.lift.onto x))) = _
  rw [Function.surjInv_eq R'.lift.onto x]

theorem presentation_leftCore (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) (pass : M1Pass R.B) (G : GridPresentation R.lift.table) (x : Fin q) :
    (input hA symm R R' pass hq G).presentation.leftCore (Function.surjInv R'.lift.onto x) =
      G.leftCore (Function.surjInv R.lift.onto x) := by
  change G.leftCore (Function.surjInv R.lift.onto
    (R'.lift.E (Function.surjInv R'.lift.onto x))) = _
  rw [Function.surjInv_eq R'.lift.onto x]

/-- **The word partition is fixed in ordinary mode** (Section 47). -/
theorem word_iff (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) (pass : M1Pass R.B) (G : GridPresentation R.lift.table)
    (G' : GridPresentation R'.lift.table) (hG : G.Reduced) (hG' : G'.Reduced) (x x' : Fin q) :
    G.leftWord (Function.surjInv R.lift.onto x) = G.leftWord (Function.surjInv R.lift.onto x') ↔
      G'.leftWord (Function.surjInv R'.lift.onto x) =
        G'.leftWord (Function.surjInv R'.lift.onto x') := by
  have h := SymPlGH.Paper.Choices.leftWord_iff (input hA symm R R' pass hq G).presentation G'
    ((input hA symm R R' pass hq G).presentation_reduced hG) hG'
    (uniform_rows hA symm hq R R' pass G) (uniform_cols hA symm hq R R' pass G)
    (Function.surjInv R'.lift.onto x) (Function.surjInv R'.lift.onto x')
  rwa [presentation_leftWord, presentation_leftWord] at h

/-- **The core partition is fixed in ordinary mode** (Section 47). -/
theorem core_iff (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) (pass : M1Pass R.B) (G : GridPresentation R.lift.table)
    (G' : GridPresentation R'.lift.table) (hG : G.Reduced) (hG' : G'.Reduced) (x x' : Fin q) :
    G.leftCore (Function.surjInv R.lift.onto x) = G.leftCore (Function.surjInv R.lift.onto x') ↔
      G'.leftCore (Function.surjInv R'.lift.onto x) =
        G'.leftCore (Function.surjInv R'.lift.onto x') := by
  have h := SymPlGH.Paper.Choices.leftCore_iff (input hA symm R R' pass hq G).presentation G'
    ((input hA symm R R' pass hq G).presentation_reduced hG) hG'
    (uniform_rows hA symm hq R R' pass G) (uniform_cols hA symm hq R R' pass G)
    (Function.surjInv R'.lift.onto x) (Function.surjInv R'.lift.onto x')
  rwa [presentation_leftCore, presentation_leftCore] at h

/-- **The core order is fixed in ordinary mode** (Section 47). -/
theorem card_core_eq (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) (pass : M1Pass R.B) (G : GridPresentation R.lift.table)
    (G' : GridPresentation R'.lift.table) (hG : G.Reduced) (hG' : G'.Reduced) :
    Fintype.card G.Core = Fintype.card G'.Core :=
  SymPlGH.Paper.Choices.card_core_eq (input hA symm R R' pass hq G).presentation G'
    ((input hA symm R R' pass hq G).presentation_reduced hG) hG'
    (uniform_rows hA symm hq R R' pass G) (uniform_cols hA symm hq R R' pass G)

/-- **The reduced dimension is fixed in ordinary mode** (Section 47). -/
theorem card_axis_eq (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) (pass : M1Pass R.B) (G : GridPresentation R.lift.table)
    (G' : GridPresentation R'.lift.table) (hG : G.Reduced) (hG' : G'.Reduced) :
    Fintype.card G.Axis = Fintype.card G'.Axis :=
  SymPlGH.Paper.Choices.card_axis_eq (input hA symm R R' pass hq G).presentation G'
    ((input hA symm R R' pass hq G).presentation_reduced hG) hG'
    (uniform_rows hA symm hq R R' pass G) (uniform_cols hA symm hq R R' pass G)
    (Function.surjInv R'.lift.onto ⟨0, hq⟩)

/-- **The word coordinates change by a permutation and a translation in
ordinary mode** (Section 47). -/
theorem exists_affine (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) (pass : M1Pass R.B) (G : GridPresentation R.lift.table)
    (G' : GridPresentation R'.lift.table) (hG : G.Reduced) (hG' : G'.Reduced) :
    ∃ (σ : G.Axis ≃ G'.Axis) (b : G'.Axis → Bool),
      ∀ x j, G'.leftWord (Function.surjInv R'.lift.onto x) (σ j) =
        xor (G.leftWord (Function.surjInv R.lift.onto x) j) (b (σ j)) := by
  obtain ⟨σ, b, -, hL, -⟩ := SymPlGH.Paper.Choices.exists_affine
    (input hA symm R R' pass hq G).presentation G'
    ((input hA symm R R' pass hq G).presentation_reduced hG) hG'
    (uniform_rows hA symm hq R R' pass G) (uniform_cols hA symm hq R R' pass G)
    (Function.surjInv R'.lift.onto ⟨0, hq⟩)
  refine ⟨σ, b, fun x j => ?_⟩
  have h := hL (Function.surjInv R'.lift.onto x) j
  rwa [presentation_leftWord] at h

/-- **The ordinary sheets have finite raw type simultaneously** (Section 47): the sheet of a reduced ordinary
presentation of the lift of one passing run at any word, and that of any other run at any word. -/
theorem ordinaryFRT_sheet_iff (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (hq : 0 < q)
    (R R' : OrdinaryRun A) (pass : M1Pass R.B) (G : GridPresentation R.lift.table)
    (G' : GridPresentation R'.lift.table) (ord : G.IsOrdinary) (ord' : G'.IsOrdinary)
    (hG : G.Reduced) (hG' : G'.Reduced) (s : G.Axis → Bool) (s' : G'.Axis → Bool) :
    OrdinaryFRT (G.ordinarySheet s) ↔ OrdinaryFRT (G'.ordinarySheet s') := by
  let I := input hA symm R R' pass hq G
  let P := I.presentation
  have ordP : P.IsOrdinary := TransportInput.ofOrdinary_isOrdinary _ _ _ _ _ _ _ _ _ ord
  have red : P.Reduced := I.presentation_reduced hG
  have rows := uniform_rows hA symm hq R R' pass G
  have cols := uniform_cols hA symm hq R R' pass G
  obtain ⟨i₀, -, hi₀⟩ := G'.left_onto (G'.leftCore (Function.surjInv R'.lift.onto ⟨0, hq⟩))
    (fun _ => false)
  let e : {i // G'.leftWord i = fun _ => false} ≃ {i // P.leftWord i = P.leftWord i₀} :=
    Equiv.subtypeEquivRight fun i => by
      rw [← hi₀]
      exact (SymPlGH.Paper.Choices.leftWord_iff P G' red hG' rows cols i i₀).symm
  have same : G'.ordinarySheet (fun _ => false) = (P.ordinarySheet (P.leftWord i₀)).submatrix e e :=
    rfl
  have first : OrdinaryFRT (G.ordinarySheet s) ↔ OrdinaryFRT (P.ordinarySheet (P.leftWord i₀)) :=
    G.ordinaryFRT_ordinarySheet_iff P ord ordP (Equiv.refl _) (fun _ _ => rfl) s (P.leftWord i₀)
      (fun d => by
        obtain ⟨c, hc, h⟩ := I.leftMoment_proportional (P.leftWord i₀) d
        obtain ⟨c', hc', h'⟩ := momentLaw_word_ratio G.leftMoment s (P.leftWord i₀) d
        exact ⟨c * c', mul_ne_zero hc hc', fun a => (h a).trans (by
          change c * labelMoment G.leftCore G.leftWord G.leftPhase a (P.leftWord i₀) d = _
          rw [h' a]
          exact (mul_assoc _ _ _).symm)⟩)
  rw [first, ← ordinaryFRT_submatrix_iff _ e, ← same,
    G'.ordinaryFRT_ordinarySheet_word_iff ord' (fun _ => false) s']

end Comparison

end OrdinaryRun

end SymPlGH.Paper.Choices
