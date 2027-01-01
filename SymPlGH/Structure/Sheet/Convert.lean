module

public import SymPlGH.Structure.Sheet.Presentation
public import SymPlGH.Structure.Cross.Defs

/-!
# The grids of the Grid theorem are presentations

See Theorem 24.2 and Section 25. The
conclusions of the Grid theorem, `CrossGrid` with its moment law in sorted
mode and `SymmetricGrid` in ordinary mode, are presentations in the sense of
`GridPresentation`, ordinary in the second case. Words in `Fin 2` become
Boolean words by `c ↦ (c = 1)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open SymPlGH.Structure.Grid
open scoped BigOperators

/-- A bit as a Boolean. -/
def bitBool (c : Fin 2) : Bool := decide (c = 1)

/-- A Boolean as a bit. -/
def boolBit (b : Bool) : Fin 2 := if b then 1 else 0

/-- Converting a bool to a bit and back is the identity. -/
@[simp] theorem bitBool_boolBit (b : Bool) : bitBool (boolBit b) = b := by
  cases b <;> rfl

/-- Converting a bit to a bool and back is the identity. -/
@[simp] theorem boolBit_bitBool (c : Fin 2) : boolBit (bitBool c) = c := by
  fin_cases c <;> rfl

/-- The bit to Boolean map is injective. -/
theorem bitBool_injective : Function.Injective bitBool :=
  Function.LeftInverse.injective boolBit_bitBool

variable {e : ℕ}

/-- Converted bit words agree exactly when the words agree. -/
theorem boolWord_eq_iff (w : Fin e → Fin 2) (s : Fin e → Bool) :
    (fun j => bitBool (w j)) = s ↔ w = fun j => boolBit (s j) := by
  constructor
  · rintro rfl
    funext j
    simp
  · rintro rfl
    funext j
    simp

/-- The word factor of converted words is the grid factor. -/
theorem wordFactor_bitBool (κ : Fin e → ℂ) (s u : Fin e → Fin 2) :
    wordFactor κ (fun j => bitBool (s j)) (fun j => bitBool (u j)) = gridFactor κ s u := by
  unfold wordFactor gridFactor
  apply Finset.prod_congr rfl
  intro j _
  simp only [bitBool_injective.eq_iff]

/-- The sign character of converted words is the word sign. -/
theorem signCharacter_boolBit (b s : Fin e → Bool) :
    signCharacter (K := ℂ) b (fun j => boolBit (s j)) = wordSign b s := by
  unfold signCharacter wordSign
  apply Finset.prod_congr rfl
  intro j _
  cases b j <;> cases hs : s j <;> simp [spin, boolBit, hs]

/-- The label moment of converted words is the moment over matching rows. -/
theorem labelMoment_bitBool {n m : ℕ} (label : Fin n → Fin m) (word : Fin n → Fin e → Fin 2)
    (θ : Fin n → ℂ) (a : Fin m) (s : Fin e → Bool) (d : ℕ) :
    labelMoment label (fun x j => bitBool (word x j)) θ a s d =
      ∑ x ∈ Finset.univ.filter (fun x => label x = a ∧ word x = fun j => boolBit (s j)),
        θ x ^ d := by
  classical
  unfold labelMoment
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [boolWord_eq_iff]

/-- The moment law holds for converted words. -/
theorem momentLaw_of_bits {n m : ℕ} (label : Fin n → Fin m) (word : Fin n → Fin e → Fin 2)
    (θ : Fin n → ℂ) (character : ℕ → Fin e → Bool)
    (law : ∀ l a s,
      (∑ x ∈ Finset.univ.filter (fun x => label x = a ∧ word x = s), θ x ^ l) =
        (∑ x ∈ Finset.univ.filter (fun x => label x = a ∧ word x = 0), θ x ^ l) *
          signCharacter (character l) s) :
    MomentLaw label (fun x j => bitBool (word x j)) θ := by
  intro d
  refine ⟨character d, fun a s => ?_⟩
  rw [labelMoment_bitBool, labelMoment_bitBool, law d a, ← signCharacter_boolBit]
  have zero : (fun _ : Fin e => boolBit false) = 0 := rfl
  rw [zero]

/-- Torsion elements have finite order. -/
theorem isOfFinOrder_of_isTorsion {z : ℂ} (h : IsTorsion z) : IsOfFinOrder z :=
  isOfFinOrder_iff_pow_eq_one.mpr h

/-- Every class of a grid with positive class sizes is inhabited. -/
theorem exists_of_card {n m : ℕ} (label : Fin n → Fin m) (word : Fin n → Fin e → Fin 2)
    (size : ℕ) (pos : 0 < size)
    (card : ∀ a s, Fintype.card {x // label x = a ∧ word x = s} = size) (a : Fin m)
    (s : Fin e → Bool) : ∃ x, label x = a ∧ (fun j => bitBool (word x j)) = s := by
  have h := card a (fun j => boolBit (s j))
  rw [← h] at pos
  obtain ⟨⟨x, hx, hw⟩⟩ := Fintype.card_pos_iff.mp pos
  exact ⟨x, hx, (boolWord_eq_iff _ _).mpr hw⟩

variable {l r : ℕ}

/-- Section 22 and Theorem 23.3: a rectangular grid with its two moment laws is
a presentation. -/
def CrossGrid.toPresentation {D : Fin l → Fin r → ℂ} (G : CrossGrid D)
    {left right : ℕ → Fin G.bits → Bool} (law : G.MomentLaw left right) :
    GridPresentation D where
  Core := Fin G.classes
  Axis := Fin G.bits
  leftCore := G.leftLabel
  leftWord x j := bitBool (G.leftWord x j)
  rightCore := G.rightLabel
  rightWord y j := bitBool (G.rightWord y j)
  left_onto := exists_of_card G.leftLabel G.leftWord G.leftSize G.leftSize_pos G.left_card
  right_onto := exists_of_card G.rightLabel G.rightWord G.rightSize G.rightSize_pos G.right_card
  scale := G.scale
  scale_ne_zero := G.scale_ne_zero
  leftPhase := G.leftPhase
  rightPhase := G.rightPhase
  leftPhase_torsion x := isOfFinOrder_of_isTorsion (G.leftPhase_torsion x)
  rightPhase_torsion y := isOfFinOrder_of_isTorsion (G.rightPhase_torsion y)
  core := G.core
  core_torsion a b := isOfFinOrder_of_isTorsion (G.core_torsion a b)
  hadamard := by rw [Fintype.card_fin]; exact G.hadamard
  axis := G.coupling
  axis_ne_zero := G.coupling_ne_zero
  axis_ne_one := G.coupling_ne_one
  axis_ne_neg_one := G.coupling_ne_neg_one
  entry x y := by rw [wordFactor_bitBool]; exact G.entry x y
  leftMoment := momentLaw_of_bits G.leftLabel G.leftWord G.leftPhase left law.1
  rightMoment := momentLaw_of_bits G.rightLabel G.rightWord G.rightPhase right law.2

/-- Theorems 22.8, 23.3 and 24.2: a symmetric grid is an ordinary presentation. -/
def SymmetricGrid.toPresentation {q : ℕ} {D : Fin q → Fin q → ℂ} (G : SymmetricGrid D) :
    GridPresentation D where
  Core := Fin G.classes
  Axis := Fin G.bits
  leftCore := G.label
  leftWord x j := bitBool (G.word x j)
  rightCore := G.label
  rightWord y j := bitBool (G.word y j)
  left_onto := exists_of_card G.label G.word G.size G.size_pos G.card
  right_onto := exists_of_card G.label G.word G.size G.size_pos G.card
  scale := G.scale
  scale_ne_zero := G.scale_ne_zero
  leftPhase := G.phase
  rightPhase := G.phase
  leftPhase_torsion x := isOfFinOrder_of_isTorsion (G.phase_torsion x)
  rightPhase_torsion y := isOfFinOrder_of_isTorsion (G.phase_torsion y)
  core := G.core
  core_torsion a b := isOfFinOrder_of_isTorsion (G.core_torsion a b)
  hadamard := by rw [Fintype.card_fin]; exact G.hadamard
  axis := G.coupling
  axis_ne_zero := G.coupling_ne_zero
  axis_ne_one := G.coupling_ne_one
  axis_ne_neg_one := G.coupling_ne_neg_one
  entry x y := by rw [wordFactor_bitBool]; exact G.entry x y
  leftMoment := momentLaw_of_bits G.label G.word G.phase G.character G.moment_law
  rightMoment := momentLaw_of_bits G.label G.word G.phase G.character G.moment_law

/-- The presentation of a symmetric grid is ordinary. -/
theorem SymmetricGrid.toPresentation_isOrdinary {q : ℕ} {D : Fin q → Fin q → ℂ}
    (G : SymmetricGrid D) : G.toPresentation.IsOrdinary :=
  ⟨rfl, rfl, rfl, G.core_symmetric⟩

end SymPlGH.Structure

end
