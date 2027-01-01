module

public import SymPlGH.Paper.Section15StepsStrings
public import SymPlGH.Evaluation.Odd.Fine.CellPositionSeparate

/-!
# Section 15.11, group D10: the lists restricted to numberings

Lemma 15.60 restricts the lists to numberings. On the list algebra `𝒩` of the code family `F` on the
slots `sort`, the restriction to the numberings is the compression by the orthonormal coordinates `ι`
of the regular range (a slot resolution `R` of the frame), with the compressed product. A place
`c = (𝔩, 𝔯)` is a number `𝔩` of the left kind and a number `𝔯` of the right kind, and its projection is
`p_c = γ_𝔩(e_rsup) γ_𝔯(e_csup)` (`place`).

* `place_compress`: the restriction of the place projection to the numberings is the position of the
  cell `(𝔩, 𝔯)` of the two distinguished classes.
* `numbering_place_idem`, `numbering_place_orth`, `numbering_place_sum`, `numbering_place_central`:
  **for numberings the place projections are orthogonal with the sum `1`** (Lemma 15.60), and central.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

section Numberings

variable {F : CodeFamily Bool} {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : F.SlotResolution sort k)

/-- A function on the tuples as a column. -/
def tupCol (η : F.Tup sort → ℂ) : Matrix (F.Tup sort) Unit ℂ := Matrix.of fun τ _ => η τ

/-- **The restriction of the place projection to the numberings is the position of the cell** of the
two distinguished classes at the two numbers. -/
theorem place_compress {l r : Fin (n + 2)} (hlr : l < r) (a : F.X (sort l)) (b : F.X (sort r)) :
    R.ιᴴ * tupCol (place F sort l r a b) = cellPosition R ⟨sort l, a⟩ ⟨sort r, b⟩ l r := by
  rw [cellPosition_eq_literal R hlr]
  congr 1
  ext τ u
  simp only [tupCol, Matrix.of_apply, place_apply F sort hlr, slotPtCol, CodeFamily.sectorEmb,
    Sigma.mk.inj_iff, heq_eq_eq, true_and]

/-- The left multiplication of the compressed algebra. -/
local notation "numLeft" R:max x:max => frobeniusLeftAction (CodeFamily.compMulOf _ _ (SlotResolution.ι R)) x

/-- **A place projection restricted to the numberings is an idempotent**, the distinguished class of
the left kind being carried by the point flips. -/
theorem numbering_place_idem (full : Fintype.card F.Pt = n + 2) {rsup : F.X false} (csup : F.X true)
    (flips : F.PointFlips false rsup) (l r : Fin (n + 2)) :
    numLeft R (cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l r) * cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l r =
      cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l r := by
  have laws := R.specialDaggerFrobenius
  set e₀ := F.compSlotImage sort R ⟨false, rsup⟩ l
  set e₁ := F.compSlotImage sort R ⟨true, csup⟩ r
  have hc₀ : numLeft R e₁ * e₀ = numLeft R e₀ * e₁ :=
    leftAction_comm_of_central R (R.compSlotImage_central full flips l) e₁
  have hswap : numLeft R e₁ * numLeft R e₀ = numLeft R e₀ * numLeft R e₁ := by
    rw [← leftAction_leftAction laws, ← leftAction_leftAction laws, hc₀]
  have h0 : numLeft R e₀ * e₀ = e₀ := by
    rw [frobeniusLeftAction_mul_eq_columnTensor, R.compSlotImage_mul_slot]
    exact if_pos rfl
  have h1 : numLeft R e₁ * e₁ = e₁ := by
    rw [frobeniusLeftAction_mul_eq_columnTensor, R.compSlotImage_mul_slot]
    exact if_pos rfl
  show numLeft R (numLeft R e₀ * e₁) * (numLeft R e₀ * e₁) = numLeft R e₀ * e₁
  rw [leftAction_leftAction laws]
  calc numLeft R e₀ * numLeft R e₁ * (numLeft R e₀ * e₁)
      = numLeft R e₀ * (numLeft R e₁ * numLeft R e₀) * e₁ := by simp only [Matrix.mul_assoc]
    _ = numLeft R e₀ * numLeft R e₀ * (numLeft R e₁ * e₁) := by rw [hswap]; simp only [Matrix.mul_assoc]
    _ = numLeft R e₀ * e₁ := by
        rw [h1, ← leftAction_leftAction laws, h0]

/-- **Place projections at two different places, restricted to the numberings, have product zero.** -/
theorem numbering_place_orth (full : Fintype.card F.Pt = n + 2) {rsup : F.X false} (csup : F.X true)
    (flips : F.PointFlips false rsup) (l r l' r' : Fin (n + 2)) (h : (l, r) ≠ (l', r')) :
    numLeft R (cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l' r') * cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l r =
      0 := by
  have laws := R.specialDaggerFrobenius
  have h' : l ≠ l' ∨ r ≠ r' := by
    by_contra hc
    push_neg at hc
    exact h (Prod.ext hc.1 hc.2)
  have := cellPosition_orth R full (p₁ := csup) flips l r l' r' h'
  rw [← leftAction_leftAction laws] at this
  have inj : ∀ x : Matrix (Fin k) Unit ℂ, numLeft R x = 0 → x = 0 := by
    intro x hx
    have e := R.mul_unitCol_right x
    have e' : frobeniusLeftAction (F.compMulOf sort R.ι) x * R.unitCol = x := by
      rw [frobeniusLeftAction_mul_eq_columnTensor]; exact e
    rw [← e', hx, Matrix.zero_mul]
  exact inj _ this

/-- **The place projections restricted to the numberings add up to the unit**: every place is a number
of the left kind and a number of the right kind, and the positions of the cells of other sorts vanish. -/
theorem numbering_place_sum (full : Fintype.card F.Pt = n + 2) (rsup : F.X false) (csup : F.X true) :
    ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
      cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l r = R.unitCol := by
  have hp : ∀ c : F.Pt, ∑ i, F.compSlotImage sort R c i = R.unitCol := fun c => by
    rw [R.sum_compSlotImage_point full c]
    rfl
  have hall : ∑ l, ∑ r, cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l r = R.unitCol := by
    unfold cellPosition
    simp only [frobeniusLeftAction_mul_eq_columnTensor]
    rw [show (∑ l, ∑ r, F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R ⟨false, rsup⟩ l)
        (F.compSlotImage sort R ⟨true, csup⟩ r)) = F.compMulOf sort R.ι *
          columnTensor (∑ l, F.compSlotImage sort R ⟨false, rsup⟩ l) (∑ r, F.compSlotImage sort R ⟨true, csup⟩ r) by
      rw [columnTensor_sum_left, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [columnTensor_sum_right, Matrix.mul_sum]]
    rw [hp, hp, R.mul_unitCol_left]
  rw [← hall, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => sort l = false)]
  have z1 : ∑ l ∈ Finset.univ.filter (fun l => ¬ sort l = false), ∑ r,
      cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l r = 0 := by
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun r _ => ?_
    have hl' : (⟨false, rsup⟩ : F.Pt).1 ≠ sort l := fun e => (Finset.mem_filter.mp hl).2 e.symm
    unfold cellPosition
    rw [R.compSlotImage_eq_zero hl', frobeniusLeftAction_zero_any]
  rw [z1, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => sort r = true)]
  have z2 : ∑ r ∈ Finset.univ.filter (fun r => ¬ sort r = true),
      cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l r = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr' : (⟨true, csup⟩ : F.Pt).1 ≠ sort r := fun e => (Finset.mem_filter.mp hr).2 e.symm
    unfold cellPosition
    rw [R.compSlotImage_eq_zero hr', Matrix.mul_zero]
  rw [z2, add_zero]

/-- **The place projections restricted to the numberings are central**, both distinguished classes being
carried by the point flips. -/
theorem numbering_place_central (full : Fintype.card F.Pt = n + 2) {rsup : F.X false} {csup : F.X true}
    (flipsL : F.PointFlips false rsup) (flipsR : F.PointFlips true csup) (l r : Fin (n + 2))
    (x : Matrix (Fin k) Unit ℂ) :
    numLeft R x * cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l r =
      numLeft R (cellPosition R ⟨false, rsup⟩ ⟨true, csup⟩ l r) * x := by
  have laws := R.specialDaggerFrobenius
  set e₀ := F.compSlotImage sort R ⟨false, rsup⟩ l
  set e₁ := F.compSlotImage sort R ⟨true, csup⟩ r
  have c₀ : ∀ y, numLeft R y * e₀ = numLeft R e₀ * y := fun y =>
    leftAction_comm_of_central R (R.compSlotImage_central full flipsL l) y
  have c₁ : ∀ y, numLeft R y * e₁ = numLeft R e₁ * y := fun y =>
    leftAction_comm_of_central R (R.compSlotImage_central full flipsR r) y
  have cc₀ : ∀ y, numLeft R y * numLeft R e₀ = numLeft R e₀ * numLeft R y := fun y => by
    rw [← leftAction_leftAction laws, ← leftAction_leftAction laws, c₀]
  show numLeft R x * (numLeft R e₀ * e₁) = numLeft R (numLeft R e₀ * e₁) * x
  rw [leftAction_leftAction laws, ← Matrix.mul_assoc, cc₀, Matrix.mul_assoc, c₁, Matrix.mul_assoc]

end Numberings

end SymPlGH.Paper.Section15Steps
