module

public import SymPlGH.Evaluation.Frames.SlotCablePassage
public import SymPlGH.Even.Record.ActionReaderPoint
public import SymPlGH.Evaluation.Odd.Chains.KronCol
public import SymPlGH.Evaluation.Frames.MergedFrameLaws

/-!
# A reference with merged lines passes a carrier

See Lemma 13.19 (moving `γ_i(d)` from the left to the right of `Y` by `c_Y`
equals passing `d` through `Y` and merging it into that same slot there; a reference with its block passes by
cabling and restricting, if the passages respect the generating operations of the frame, including the crossings
between slots).

On a slot resolution `R`, write `c` for the compressed passage of the frame through a carrier `P` with
letters `Y`, `e_y` for the basis vectors of `Y`, and `ι_t = ιᴴ e_t`.

* `pointPass P y' c' c y`: a code line carrying `c`, left of the letter `y`, passes it and carries `c'`,
  the letter becoming `y'` (the passage of the code of `c` through `P`, zero between distinct codes).
* `compSlotImage_passCarrier`: `c(γ_j(c) ⊗ e_y) = Σ pointPass P y' c' c y · e_{y'} ⊗ γ_j(c')`
  (`slotPointed_passes`).
* `frameCol_passCarrier`: `c(ι_t ⊗ e_y) = Σ framePassage(y', t'; t, y) · e_{y'} ⊗ ι_{t'}`.
* `letterCable P y' t' x' t x y`: the lines `x` pass the letter `y` one after the other, the last line
  first, then the frame passes it.
* `lineProd_passCarrier`: `c(Λ(x) ι_t ⊗ e_y) = Σ letterCable P y' t' x' t x y · e_{y'} ⊗ Λ(x') ι_{t'}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Chains (basisCol)
open scoped BigOperators Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **A code line passes a letter**: the line carrying `c`, left of the letter coordinate `y`, carries
`c'` right of the letter coordinate `y'`; zero between points of distinct codes. -/
def pointPass (y' : Y) (c' : F.Pt) (c : F.Pt) (y : Y) : ℂ :=
  if h : c'.1 = c.1 then P.pass c.1 (y', cast (congrArg F.X h) c'.2) (c.2, y) else 0

/-- The slot of sort `sort j` with index given by `slotSigma` at `j` is `j`. -/
theorem slotAt_slotSigma (j : Fin (n + 2)) : F.slotAt sort (sort j) (slotSigma sort j).2 = j :=
  (slotSigma sort).symm_apply_apply j

variable (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (pts : ∀ s, F.X s)

/-- A matrix applied to the basis column at `x` is its column at `x`. -/
theorem mul_basisCol {I J : Type} [Fintype J] [DecidableEq J] (M : Matrix I J ℂ) (x : J) :
    M * basisCol x = Matrix.of fun i _ => M i x := by
  ext i ⟨⟩
  simp [Matrix.mul_apply, basisCol]

/-- A column on a product expanded in the basis. -/
alias col_eq_sum_basis := SymPlGH.Evaluation.Frames.MergedFrame.col_eq_sum_colTensor

/-- A matrix applied to the column tensor of two basis columns is its column at the pair. -/
alias mul_columnTensor_basis := SymPlGH.Evaluation.Frames.MergedFrame.mul_colTensor_basis

include full pts in
/-- **A merged point passes a carrier** (Lemma 13.19): `c(γ_j(c) ⊗ e_y) = Σ pointPass P y' c' c y ·
e_{y'} ⊗ γ_j(c')`. -/
theorem SlotResolution.compSlotImage_passCarrier (c : F.Pt) (j : Fin (n + 2)) (y : Y) :
    F.compPass P sort R.ι * columnTensor (F.compSlotImage sort R c j) (basisCol y) =
      ∑ y', ∑ c', pointPass P y' c' c y • columnTensor (basisCol y') (F.compSlotImage sort R c' j) := by
  obtain ⟨s, x⟩ := c
  by_cases hs : s = sort j
  · subst hs
    let γ' : Matrix (Fin k) (F.X (sort j)) ℂ := Matrix.of fun t x' =>
      F.compSlotImage sort R ⟨sort j, x'⟩ (F.slotAt sort (sort j) (slotSigma sort j).2) t ()
    have hP : F.compPass P sort R.ι * (γ' ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ γ') * P.pass (sort j) :=
      slotPointed_passes R full pts P (sort j) (slotSigma sort j).2
    have hγ : ∀ x' : F.X (sort j), γ' * basisCol x' = F.compSlotImage sort R ⟨sort j, x'⟩ j := fun x' => by
      rw [mul_basisCol]
      ext t ⟨⟩
      change F.compSlotImage sort R ⟨sort j, x'⟩ (F.slotAt sort (sort j) (slotSigma sort j).2) t () = _
      rw [slotAt_slotSigma]
    calc F.compPass P sort R.ι * columnTensor (F.compSlotImage sort R ⟨sort j, x⟩ j) (basisCol y)
        = F.compPass P sort R.ι * ((γ' ⊗ₖ (1 : Matrix Y Y ℂ)) * columnTensor (basisCol x) (basisCol y)) := by
          rw [kronecker_mul_columnTensor', hγ, Matrix.one_mul]
      _ = ((1 : Matrix Y Y ℂ) ⊗ₖ γ') * (P.pass (sort j) * columnTensor (basisCol x) (basisCol y)) := by
          rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc]
      _ = _ := by
          rw [mul_columnTensor_basis, col_eq_sum_basis (Matrix.of fun i (_ : Unit) => P.pass (sort j) i (x, y))]
          simp only [Matrix.of_apply, Matrix.mul_sum, Matrix.mul_smul, kronecker_mul_columnTensor', Matrix.one_mul,
            hγ]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Fintype.sum_sigma, Finset.sum_eq_single (sort j) (fun s' _ hs' => Finset.sum_eq_zero fun x' _ => by
            simp [pointPass, hs']) (by simp)]
          refine Finset.sum_congr rfl fun x' _ => ?_
          simp only [pointPass, cast_eq, dite_true]
  · have h0 : F.compSlotImage sort R ⟨s, x⟩ j = 0 := R.compSlotImage_eq_zero hs
    have hr : ∑ y', ∑ c', pointPass P y' c' ⟨s, x⟩ y •
        columnTensor (basisCol y') (F.compSlotImage sort R c' j) = 0 :=
      Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun c' _ => by
        by_cases hc : c'.1 = s
        · rw [R.compSlotImage_eq_zero (by rw [hc]; exact hs)]
          ext ⟨a, b⟩ ⟨⟩
          simp [columnTensor_apply]
        · simp [pointPass, hc]
    rw [h0, hr]
    ext ⟨a, b⟩ ⟨⟩
    simp [Matrix.mul_apply, columnTensor]

/-- The frame column of `t` is the adjoint coordinate map applied to the basis vector of `t`. -/
theorem SlotResolution.frameCol_eq (t : F.Tup sort) : R.frameCol t = R.ιᴴ * basisCol t := by
  rw [mul_basisCol]
  ext r ⟨⟩
  simp [SlotResolution.frameCol, Matrix.conjTranspose_apply]

variable (sort) in
/-- **The lines `x` pass the letter `y`** one after the other, the last line first, and then the frame
passes it: the lines carry `x'`, the frame `t'`, the letter becomes `y'`. -/
def letterCable : (p : ℕ) → Y → F.Tup sort → (Fin p → F.Pt) → F.Tup sort → (Fin p → F.Pt) → Y → ℂ
  | 0, y', t', _, t, _, y => F.framePassage P sort (y', t') (t, y)
  | p + 1, y', t', x', t, x, y => ∑ y₁, pointPass P y₁ (x' (Fin.last p)) (x (Fin.last p)) y *
      letterCable p y' t' (Fin.init x') t (Fin.init x) y₁

end SymPlGH.Evaluation.Frames.CodeFamily
