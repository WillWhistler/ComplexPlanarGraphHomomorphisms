module

public import SymPlGH.Evaluation.Odd.Record.PinCable
public import SymPlGH.Evaluation.Frames.CarrierUnit
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairRegroup

/-!
# A pinned reading with the pin moved past the first letter (Section 15)

Lemma 15.17 (old naturality),
Lemma 13.19 (the unit object passes every code literally; maps of carriers natural for the codes).

A map `M` from the pinned word `A · (Y₁ V) Y₂` to the pinned word `A · Y₁ Y₂`, natural for the codes, is read with
the pin placed between `Y₁` and `V` (`pinMovedRead`): the pin is brought back before `Y₁` by the inverse of a natural
passage `B` of the pins through `Y₁`, and the pin of the target is forgotten by the counit. When the passages of the
codes through the pins have the carrier row sums, the reading is natural for the codes passing `Y₁`, the pins, `V` and
`Y₂` (`pinMovedRead_hom`). The passages through two lines have the carrier row sums
(`carrierRowUnit_successive`, `carrierRowUnit_lineCarrier`), so do the passages through the pins of the one-slot
algebra (`pinCarrier_rowUnit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section RowUnit

variable {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **Successive passages with the carrier row sums have them.** -/
theorem carrierRowUnit_successive {P : Matrix (X × U) (U × X) ℂ} {Q : Matrix (Y × U) (U × Y) ℂ}
    (hP : CarrierRowUnit P) (hQ : CarrierRowUnit Q) : CarrierRowUnit (successiveCarrierPassage P Q) := by
  intro u w a
  obtain ⟨a₁, a₂⟩ := a
  have key : ∀ (x₁ : X) (x₂ : Y), passageBlock (successiveCarrierPassage P Q) w u (x₁, x₂) (a₁, a₂) =
      ∑ h, P (x₁, h) (u, a₁) * Q (x₂, w) (h, a₂) := fun x₁ x₂ =>
    successiveCarrierPassage_apply P Q x₁ x₂ w u a₁ a₂
  have h₁ : ∀ h, ∑ x, P (x, h) (u, a₁) = if u = h then 1 else 0 := fun h => hP u h a₁
  have h₂ : ∀ h, ∑ y, Q (y, w) (h, a₂) = if h = w then 1 else 0 := fun h => hQ h w a₂
  rw [Fintype.sum_prod_type]
  simp only [key]
  calc ∑ x₁ : X, ∑ x₂ : Y, ∑ h, P (x₁, h) (u, a₁) * Q (x₂, w) (h, a₂)
      = ∑ x₁ : X, ∑ h, ∑ x₂ : Y, P (x₁, h) (u, a₁) * Q (x₂, w) (h, a₂) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h, ∑ x₁ : X, ∑ x₂ : Y, P (x₁, h) (u, a₁) * Q (x₂, w) (h, a₂) := Finset.sum_comm
    _ = ∑ h, (∑ x₁, P (x₁, h) (u, a₁)) * ∑ x₂, Q (x₂, w) (h, a₂) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        simp only [h₁, h₂, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **The crossings into a line have the carrier row sums**: the blocks are self-adjoint and fix the constant vector
of the passed-through code. -/
theorem carrierRowUnit_cross (F : CodeFamily σ) (t s : σ) : CarrierRowUnit (F.cross t s) := by
  intro u w a
  have hh := ((F.magic t s).hermitian w u).eq
  have e := congrFun (F.unitFlip t s w u) a
  simp only [Matrix.mulVec, dotProduct, mul_one] at e
  have e' := congrArg star e
  rw [star_sum] at e'
  calc ∑ x, passageBlock (F.cross t s) w u x a = ∑ x, star (passageBlock (F.cross t s) w u a x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_lhs => rw [← hh]
        rfl
    _ = _ := by
        rw [e']
        by_cases h : w = u
        · subst h; simp
        · simp [h, Ne.symm h]

/-- The passages through a line have the carrier row sums. -/
theorem carrierRowUnit_lineCarrier (F : CodeFamily σ) (s t : σ) : CarrierRowUnit ((F.lineCarrier s).pass t) :=
  carrierRowUnit_cross F t s

end RowUnit

section Assoc

variable {W X Y Z Y₂ : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] [Fintype Y₂] [DecidableEq Y₂]

/-- Multiplying by the associator tensored with the identity reads `N` at the reassociated index. -/
theorem mul_assocMat_kron_apply (N : Matrix W (((X × Y) × Z) × Y₂) ℂ) (w : W) (x : X) (y : Y)
    (z : Z) (y₂ : Y₂) :
    (N * (CodeFamily.Carrier.assocMat X Y Z ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) w ((x, (y, z)), y₂) = N w (((x, y), z), y₂) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (((x, y), z), y₂)]
  · simp [CodeFamily.Carrier.assocMat]
  · rintro ⟨⟨⟨x', y'⟩, z'⟩, y₂'⟩ _ h
    simp only [kroneckerMap_apply, CodeFamily.Carrier.assocMat, of_apply, Matrix.one_apply]
    by_cases e : x' = x ∧ y' = y ∧ z' = z
    · obtain ⟨rfl, rfl, rfl⟩ := e
      have : y₂' ≠ y₂ := fun e => h (by rw [e])
      simp [this]
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' e]; simp
  · simp

/-- Multiplying by the adjoint associator reads `N` at the reassociated index. -/
theorem mul_assocMat_adj_apply (N : Matrix W (X × (Y × Z)) ℂ) (w : W) (x : X) (y : Y) (z : Z) :
    (N * (CodeFamily.Carrier.assocMat X Y Z)ᴴ) w ((x, y), z) = N w (x, (y, z)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x, (y, z))]
  · simp [CodeFamily.Carrier.assocMat]
  · rintro ⟨x', ⟨y', z'⟩⟩ _ h
    simp only [conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply]
    have : ¬ (x = x' ∧ y = y' ∧ z = z') := by
      rintro ⟨rfl, rfl, rfl⟩; exact h rfl
    simp [this]
  · simp

/-- Multiplying by the adjoint associator tensored with the identity reads `N` at the reassociated
index. -/
theorem mul_assocMat_adj_kron_apply (N : Matrix W ((X × (Y × Z)) × Y₂) ℂ) (w : W) (x : X) (y : Y)
    (z : Z) (y₂ : Y₂) :
    (N * ((CodeFamily.Carrier.assocMat X Y Z)ᴴ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) w (((x, y), z), y₂) =
      N w ((x, (y, z)), y₂) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x, (y, z)), y₂)]
  · simp [CodeFamily.Carrier.assocMat]
  · rintro ⟨⟨x', ⟨y', z'⟩⟩, y₂'⟩ _ h
    simp only [kroneckerMap_apply, conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply, Matrix.one_apply]
    by_cases e : x = x' ∧ y = y' ∧ z = z'
    · obtain ⟨rfl, rfl, rfl⟩ := e
      have : y₂' ≠ y₂ := fun e => h (by rw [e])
      simp [this]
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' e]; simp
  · simp

end Assoc

section Reindex

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X X' : Type} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X']

end Reindex

section Moved

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {A Y₁ V Y₂ : Type} [Fintype A] [DecidableEq A] [Fintype Y₁] [DecidableEq Y₁] [Fintype V] [DecidableEq V]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **The reading with the pin moved past the first letter**: the entry from `((y₁, (t, v)), y₂)` to `y'` is
`Σ_(s', s, ỹ) M_((s', y'), (s, ((ỹ, v), y₂))) B̄_((y₁, t), (s, ỹ))`. -/
def pinMovedRead (M : Matrix (A × (Y₁ × Y₂)) (A × ((Y₁ × V) × Y₂)) ℂ) (B : Matrix (Y₁ × A) (A × Y₁) ℂ) :
    Matrix (Y₁ × Y₂) ((Y₁ × (A × V)) × Y₂) ℂ :=
  fun y' z => ∑ s', ∑ s, ∑ y, M (s', y') (s, ((y, z.1.2.2), z.2)) * star (B (z.1.1, z.1.2.1) (s, y))

/-- Multiplying by the adjoint passage is the sum of entries of `N` against the conjugate entries of
`B`. -/
theorem mul_passAdj_apply {W : Type} [Fintype W] (N : Matrix W (((A × Y₁) × V) × Y₂) ℂ)
    (B : Matrix (Y₁ × A) (A × Y₁) ℂ) (w : W) (y₁ : Y₁) (t : A) (v : V) (y₂ : Y₂) :
    (N * ((Bᴴ ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) w (((y₁, t), v), y₂) =
      ∑ s, ∑ y, N w (((s, y), v), y₂) * star (B (y₁, t) (s, y)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The counit row tensored with the identity times `M` sums `M` over the first index. -/
theorem counit_mul_apply (M : Matrix (A × (Y₁ × Y₂)) (A × ((Y₁ × V) × Y₂)) ℂ) (y' : Y₁ × Y₂)
    (z : A × ((Y₁ × V) × Y₂)) :
    (CodeFamily.Carrier.leftUnitorMat (Y₁ × Y₂) *
      (CodeFamily.Carrier.onesRow A ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * M) y' z = ∑ s', M (s', y') z := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single ((), y')]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [CodeFamily.Carrier.leftUnitorMat, of_apply, ite_true, one_mul, kroneckerMap_apply,
      CodeFamily.Carrier.onesRow, Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  · rintro ⟨⟨⟩, b⟩ _ hb
    have : b ≠ y' := fun e => hb (by rw [e])
    simp [CodeFamily.Carrier.leftUnitorMat, this]
  · simp

/-- The reading with the pin moved as a product of maps of carriers. -/
theorem pinMovedRead_eq (M : Matrix (A × (Y₁ × Y₂)) (A × ((Y₁ × V) × Y₂)) ℂ) (B : Matrix (Y₁ × A) (A × Y₁) ℂ) :
    pinMovedRead M B = CodeFamily.Carrier.leftUnitorMat (Y₁ × Y₂) *
      (CodeFamily.Carrier.onesRow A ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * M *
      (CodeFamily.Carrier.assocMat A (Y₁ × V) Y₂)ᴴ *
      ((CodeFamily.Carrier.assocMat A Y₁ V)ᴴ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) *
      ((Bᴴ ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) *
      (CodeFamily.Carrier.assocMat Y₁ A V ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
  ext y' ⟨⟨y₁, ⟨t, v⟩⟩, y₂⟩
  rw [mul_assocMat_kron_apply, mul_passAdj_apply]
  simp only [mul_assocMat_adj_kron_apply, mul_assocMat_adj_apply, counit_mul_apply, Finset.sum_mul]
  unfold pinMovedRead
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

end Moved

section Pins

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- **The passages through the pins of the one-slot algebra have the carrier row sums.** -/
theorem pinCarrier_rowUnit (o : Bool) : CarrierRowUnit ((pinCarrier S).pass o) :=
  carrierRowUnit_successive (carrierRowUnit_lineCarrier S.outer false o) (carrierRowUnit_lineCarrier S.outer true o)

end Pins

end SymPlGH.Evaluation.Odd.Record
