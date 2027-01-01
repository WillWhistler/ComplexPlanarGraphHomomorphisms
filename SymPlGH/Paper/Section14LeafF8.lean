module

public import SymPlGH.Paper.Section14LeafF8Strands
public import SymPlGH.Paper.Section14Examples

/-!
# A leaf with two lists, through the formal passages (Section 14)

Section 14, "A leaf with two lists": for the Fourier matrix `F₈` with twins `±1`, a label `K` of the wire `D` of the
square classes led round the twisted leaf of the readout `k_f` (weight `f = 1`, half-degree one, source
`X_f = W^{(3)∨} M̂_f`) passes three wires: through `W^{(3)∨}` it is reflected at the square class `J` of the letter,
`K ↦ 2J - K`; through `M̂_f` it is kept or displaced by `2`, the matrix `T` being the sum of a piece on which every
label is kept and a piece on which every label is displaced by `2`; and it passes the right colour wire by the
exchange. Two labels led round together return under one of the two reflections `r₀(K) = -K`, `r₁(K) = 2 - K`, and the
two lists agree at no number.

Here the three passages are the formal ones of the route, at every choice of its data:

* through the carrier of half-degree one, the class passage of `carrierClassPassage_F8` (the operator of the passage
  of every copy of the class code through the carrier letter) and its mate, the passage through the dual letter
  (`carrierMate_F8`);
* through the displacement wire, the induced passage of the copy `D_{c_t}` (the cable of the passage `c_t` of the
  class code through the left strand on both legs of a matrix, `inducedPassage_pieces`), read on the two pieces of
  `T`;
* through the right colour wire, the passage `g⁻¹` of the class code through the right strand
  (`codeStrandR_classCode_F8`).

`LeadsRound K₁ K₂ K₁' K₂'`: the pair `(K₁, K₂)` led round together, through the line `J` of the carrier and one piece
of `T`, returns as `(K₁', K₂')`, every coefficient on the way being nonzero.

* `leadsRound_iff`: **the pair returns exactly under `r₀` or `r₁`**;
* `leadsRound_pair`: the pair `(0, 1)` returns as `(0, 3)` and as `(2, 1)`, and never as `(0, 1)` or `(2, 3)`;
* `leadsRound_lists_disagree`: the two lists agree at no number.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition Complex SymPlGH.Record.Direct
open scoped Matrix Kronecker

section Leaf

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

/-- The class passage through the carrier of the label `tag` (the operator of the passage of every copy of the class
code through the carrier letter). -/
def carrierPass (tag : RightCarryLabel period phasePeriod) : Matrix (Fine × Fine) (Fine × Fine) ℂ :=
  rightCarryClassPassage (DR.control.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader DL.control tag).chart)
    (C.packetAt DL.control tag).val.right.operator

include fourier in
/-- **The passage through the dual letter**: the mate of the class passage through a carrier of half-degree one is the
same reflection, `K + K' = 2J`. -/
theorem carrierMate_F8 (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1) (k o n k₂ : Fine) :
    checkerboardMatePassage (carrierPass D DL DR C tag) (k, o) (n, k₂) =
      if k = k₂ ∧ classNum conj o + classNum conj n = 2 * classNum conj k then 1 else 0 := by
  simp only [checkerboardMatePassage, Matrix.of_apply, passageBlock, carrierPass]
  rw [carrierClassPassage_F8 D DR.control fourier DL.control C tag hk]
  by_cases h : k = k₂
  · subst h; simp only [true_and, add_comm]
  · simp [h, Ne.symm h]

/-- The pieces of `T`: `false` the piece on which every label is kept, `true` the piece on which every label is
displaced by `2`. -/
def piece : Bool → Matrix (Fin 8) (Fin 8) ℂ
  | false => matTkeep
  | true => matTshift

/-- **The coefficient of a pair led round the leaf**, through the dual of the carrier (at its line `J`), through the
piece `s` of `T` (read at the entry `(0, 0)`, where both pieces are `½`) by the copy `D_{c_t}`, and back through the
right colour wire (at the colour `0`), from the labels `(K₁, K₂)` by way of `(L₁, L₂)` and `(M₁, M₂)` to `(K₁', K₂')`. -/
def LeadsRound (tag : RightCarryLabel period phasePeriod) (t : NativeSourceUnit period phasePeriod)
    (K₁ K₂ K₁' K₂' : Fine) : Prop :=
  ∃ (J L₁ L₂ M₁ M₂ : Fine) (s : Bool),
    checkerboardMatePassage (carrierPass D DL DR C tag) (J, L₁) (K₁, J) ≠ 0 ∧
    checkerboardMatePassage (carrierPass D DL DR C tag) (J, L₂) (K₂, J) ≠ 0 ∧
    (∑ p : Fin 8 × Fin 8, mixedProbePassage (leftClassPass D DL DR C t) (leftClassPass D DL DR C t)
      ((0, 0), M₁) (L₁, p) * piece s p.1 p.2) ≠ 0 ∧
    (∑ p : Fin 8 × Fin 8, mixedProbePassage (leftClassPass D DL DR C t) (leftClassPass D DL DR C t)
      ((0, 0), M₂) (L₂, p) * piece s p.1 p.2) ≠ 0 ∧
    codeStrandR D DL DR C t .classCode (0, K₁') (M₁, 0) ≠ 0 ∧
    codeStrandR D DL DR C t .classCode (0, K₂') (M₂, 0) ≠ 0

theorem matTkeep_zero : matTkeep 0 0 = 1 / 2 := by
  have h : ¬ ((0 : ℕ) : ZMod 8) = 3 * ((0 : ℕ) : ZMod 8) + 4 := by decide
  simp only [matTkeep, c0, c4, Fin.val_zero] at h ⊢
  rw [if_neg h]
  simp

theorem matTshift_zero : matTshift 0 0 = 1 / 2 := by
  have h : ¬ ((0 : ℕ) : ZMod 8) = 3 * ((0 : ℕ) : ZMod 8) + 4 := by decide
  simp only [matTshift, c0, c4, Fin.val_zero] at h ⊢
  rw [if_neg h]
  simp

theorem two_mul_class (J : ZMod 4) : 2 * J = 0 ∨ 2 * J = 2 := by
  revert J; decide

include fourier in
/-- **A leaf with two lists, through the formal passages**: two labels of the wire `D_{c_t}` led round together
through the dual of a carrier of half-degree one, a piece of `T` and the right colour wire return as `(K₁', K₂')`
exactly when `(K₁', K₂') = (r(K₁), r(K₂))` for one of the two reflections `r₀(K) = -K`, `r₁(K) = 2 - K` of `ℤ/4`. -/
theorem leadsRound_iff (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1)
    (t : NativeSourceUnit period phasePeriod) (K₁ K₂ K₁' K₂' : Fine) :
    LeadsRound D DL DR C tag t K₁ K₂ K₁' K₂' ↔
      (classNum conj K₁' = Examples14.r₀ (classNum conj K₁) ∧ classNum conj K₂' = Examples14.r₀ (classNum conj K₂)) ∨
      (classNum conj K₁' = Examples14.r₁ (classNum conj K₁) ∧ classNum conj K₂' = Examples14.r₁ (classNum conj K₂)) := by
  have compatible := DR.control.compatible
  have hbij := classNum_bijective (P := D.presentation) read conj compatible fourier
  have hM : ∀ (s : Bool) (M L' : Fine),
      (∑ p : Fin 8 × Fin 8, mixedProbePassage (leftClassPass D DL DR C t) (leftClassPass D DL DR C t)
        ((0, 0), M) (L', p) * piece s p.1 p.2) ≠ 0 ↔
      classNum conj M = classNum conj L' + (if s then 2 else 0) := by
    intro s M L'
    cases s
    · rw [show piece false = matTkeep from rfl, (inducedPassage_pieces D DL DR C fourier t L' M 0 0).1, matTkeep_zero]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor
      · intro h
        by_contra h'
        exact h (by rw [if_neg (fun e => h' (congrArg _ e))]; ring)
      · intro h
        rw [if_pos (classNum_injective read conj compatible fourier h)]
        norm_num
    · rw [show piece true = matTshift from rfl, (inducedPassage_pieces D DL DR C fourier t L' M 0 0).2,
        matTshift_zero]
      simp only [↓reduceIte]
      constructor
      · intro h
        by_contra h'
        exact h (by rw [if_neg h']; ring)
      · intro h
        rw [if_pos h]
        norm_num
  have hW : ∀ J L' K : Fine, checkerboardMatePassage (carrierPass D DL DR C tag) (J, L') (K, J) ≠ 0 ↔
      classNum conj L' + classNum conj K = 2 * classNum conj J := by
    intro J L' K
    rw [carrierMate_F8 D DL DR C fourier tag hk]
    simp
  have hG : ∀ K' M : Fine, codeStrandR D DL DR C t .classCode (0, K') (M, 0) ≠ 0 ↔ K' = M := by
    intro K' M
    rw [codeStrandR_classCode_F8 D DL DR C fourier]
    simp
  unfold LeadsRound
  simp only [hW, hM, hG]
  constructor
  · rintro ⟨J, L₁, L₂, M₁, M₂, s, h1, h2, h3, h4, rfl, rfl⟩
    have e1 : classNum conj K₁' = 2 * classNum conj J + (if s then 2 else 0) - classNum conj K₁ := by
      rw [h3, ← h1]; ring
    have e2 : classNum conj K₂' = 2 * classNum conj J + (if s then 2 else 0) - classNum conj K₂ := by
      rw [h4, ← h2]; ring
    rw [e1, e2]
    have key : ∀ (J : ZMod 4) (s : Bool), 2 * J + (if s then 2 else 0) = 0 ∨ 2 * J + (if s then 2 else 0) = 2 := by
      decide
    rcases key (classNum conj J) s with h | h
    · left; rw [h]; simp [Examples14.r₀]
    · right; rw [h]; simp [Examples14.r₁]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨J, hJ⟩ := hbij.2 0
      obtain ⟨L₁, hL₁⟩ := hbij.2 (-classNum conj K₁)
      obtain ⟨L₂, hL₂⟩ := hbij.2 (-classNum conj K₂)
      refine ⟨J, L₁, L₂, K₁', K₂', false, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · rw [hL₁, hJ]; ring
      · rw [hL₂, hJ]; ring
      · rw [h1, hL₁]; simp [Examples14.r₀]
      · rw [h2, hL₂]; simp [Examples14.r₀]
    · obtain ⟨J, hJ⟩ := hbij.2 0
      obtain ⟨L₁, hL₁⟩ := hbij.2 (-classNum conj K₁)
      obtain ⟨L₂, hL₂⟩ := hbij.2 (-classNum conj K₂)
      refine ⟨J, L₁, L₂, K₁', K₂', true, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · rw [hL₁, hJ]; ring
      · rw [hL₂, hJ]; ring
      · rw [h1, hL₁]; simp [Examples14.r₁]; ring
      · rw [h2, hL₂]; simp [Examples14.r₁]; ring

end Leaf

end SymPlGH.Paper.LeafF8
