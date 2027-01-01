module

public import SymPlGH.Evaluation.Odd.Record.RealizedOrbitSum
public import SymPlGH.Evaluation.Frames.SlotPointed
public import SymPlGH.Evaluation.Odd.Structure.CornerIdentityWire

/-!
# The positions of the cells are orthogonal (Lemma 15.17 and Section 13)

See Lemma 15.17.

The position of the cell `(l, r)` for two copied points `c₀`, `c₁` is the product `z = e_(c₀,l) e_(c₁,r)` of their
images at the two slots (`cellPosition`). The slot action moves it to the position of the moved cell
(`slotAct_cellPosition`). For points carried by the point flips the images are central
(`compSlotImage_central`), and on the regular lists a point occupies one slot of its sort
(`compSlotImage_mul_point`), so the left multiplications by the positions of two different cells have zero product
(`cellPosition_orth`). Hence the slot twists of a map cut on the left by the position of the cell `c₀` are orthogonal
for permutations carrying `c₀` to different cells (`slotTwistBim_cell_orth`), the orthogonality input of the orbit sum
over the cells (`realizedOrbitSum_idem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Positions

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k)

/-- **The position of the cell `(l, r)`** for the points `c₀`, `c₁`: the product of their images at the two slots. -/
def cellPosition (c₀ c₁ : F.Pt) (l r : Fin (n + 2)) : Matrix (Fin k) Unit ℂ :=
  frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R c₀ l) * F.compSlotImage sort R c₁ r

/-- **The slot action moves the position of a cell to the position of the moved cell** (Section 13). -/
theorem slotAct_cellPosition (g : SlotPerm (F.slotCount sort)) (c₀ c₁ : F.Pt) (l r : Fin (n + 2)) :
    R.α g * cellPosition R c₀ c₁ l r = cellPosition R c₀ c₁ (slotPerm sort g l) (slotPerm sort g r) := by
  unfold cellPosition
  rw [← R.compSlotImage_moves g c₀ l, ← R.compSlotImage_moves g c₁ r,
    ← leftAction_conj (R.α_unitary g) (slotAct_mul_hom R g) (F.compSlotImage sort R c₀ l)]
  calc R.α g * (frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R c₀ l) *
        F.compSlotImage sort R c₁ r)
      = R.α g * frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R c₀ l) *
          ((R.α g)ᴴ * R.α g) * F.compSlotImage sort R c₁ r := by
        rw [slotAct_adj_mul R g, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem frobeniusLeftAction_zero' : frobeniusLeftAction (F.compMulOf sort R.ι) (0 : Matrix (Fin k) Unit ℂ) = 0 := by
  ext i j
  simp [frobeniusLeftAction, insertLeftUnit, Matrix.mul_apply]

/-- A central element commutes with every element: `L_x e = L_e x`. -/
theorem leftAction_comm_of_central {e : Matrix (Fin k) Unit ℂ}
    (he : F.compMulOf sort R.ι * insertLeftUnit e = F.compMulOf sort R.ι * insertRightUnit e)
    (x : Matrix (Fin k) Unit ℂ) :
    frobeniusLeftAction (F.compMulOf sort R.ι) x * e = frobeniusLeftAction (F.compMulOf sort R.ι) e * x := by
  rw [leftAction_mul_eq_frobRight_mul, frobRight_eq_mul_insertRightUnit, ← he]
  rfl

/-- **The left multiplications by the positions of two different cells have zero product** (Lemma 15.17 and Section 13):
the images of the points are central, and on the regular lists a point occupies one slot of its sort. -/
theorem cellPosition_orth (full : Fintype.card F.Pt = n + 2) {s₀ s₁ : σ} {p₀ : F.X s₀} {p₁ : F.X s₁}
    (flips₀ : F.PointFlips s₀ p₀) (l r l' r' : Fin (n + 2)) (h : l ≠ l' ∨ r ≠ r') :
    frobeniusLeftAction (F.compMulOf sort R.ι) (cellPosition R ⟨s₀, p₀⟩ ⟨s₁, p₁⟩ l' r') *
      frobeniusLeftAction (F.compMulOf sort R.ι) (cellPosition R ⟨s₀, p₀⟩ ⟨s₁, p₁⟩ l r) = 0 := by
  have laws := R.specialDaggerFrobenius
  set e₀ := F.compSlotImage sort R ⟨s₀, p₀⟩ l
  set e₁ := F.compSlotImage sort R ⟨s₁, p₁⟩ r
  set e₀' := F.compSlotImage sort R ⟨s₀, p₀⟩ l'
  set e₁' := F.compSlotImage sort R ⟨s₁, p₁⟩ r'
  have hc₀ : frobeniusLeftAction (F.compMulOf sort R.ι) e₁' * e₀ = frobeniusLeftAction (F.compMulOf sort R.ι) e₀ * e₁' :=
    leftAction_comm_of_central R (R.compSlotImage_central full flips₀ l) e₁'
  have hswap : frobeniusLeftAction (F.compMulOf sort R.ι) e₁' * frobeniusLeftAction (F.compMulOf sort R.ι) e₀ =
      frobeniusLeftAction (F.compMulOf sort R.ι) e₀ * frobeniusLeftAction (F.compMulOf sort R.ι) e₁' := by
    rw [← leftAction_leftAction laws, ← leftAction_leftAction laws, hc₀]
  have hprod : frobeniusLeftAction (F.compMulOf sort R.ι) (cellPosition R ⟨s₀, p₀⟩ ⟨s₁, p₁⟩ l' r') *
      cellPosition R ⟨s₀, p₀⟩ ⟨s₁, p₁⟩ l r =
      frobeniusLeftAction (F.compMulOf sort R.ι) (frobeniusLeftAction (F.compMulOf sort R.ι) e₀' * e₀) *
        (frobeniusLeftAction (F.compMulOf sort R.ι) e₁' * e₁) := by
    unfold cellPosition
    rw [leftAction_leftAction laws, leftAction_leftAction laws]
    calc frobeniusLeftAction (F.compMulOf sort R.ι) e₀' * frobeniusLeftAction (F.compMulOf sort R.ι) e₁' *
          (frobeniusLeftAction (F.compMulOf sort R.ι) e₀ * e₁)
        = frobeniusLeftAction (F.compMulOf sort R.ι) e₀' *
            (frobeniusLeftAction (F.compMulOf sort R.ι) e₁' * frobeniusLeftAction (F.compMulOf sort R.ι) e₀) * e₁ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hswap]; simp only [Matrix.mul_assoc]
  have h0 : frobeniusLeftAction (F.compMulOf sort R.ι) (cellPosition R ⟨s₀, p₀⟩ ⟨s₁, p₁⟩ l' r') *
      cellPosition R ⟨s₀, p₀⟩ ⟨s₁, p₁⟩ l r = 0 := by
    have h0' : frobeniusLeftAction (F.compMulOf sort R.ι) e₀' * e₀ = if l' = l then e₀' else 0 := by
      rw [frobeniusLeftAction_mul_eq_columnTensor, R.compSlotImage_mul_point full]
    have h1' : frobeniusLeftAction (F.compMulOf sort R.ι) e₁' * e₁ = if r' = r then e₁' else 0 := by
      rw [frobeniusLeftAction_mul_eq_columnTensor, R.compSlotImage_mul_point full]
    rw [hprod, h0', h1']
    rcases h with hl | hr
    · rw [ite_eq_right (Ne.symm hl), frobeniusLeftAction_zero', Matrix.zero_mul]
    · rw [ite_eq_right (Ne.symm hr), Matrix.mul_zero]
  rw [← leftAction_leftAction laws, h0, frobeniusLeftAction_zero']

end Positions

section Twists

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {k : ℕ} (R : (F.restrictSorts e).SlotResolution old k)
  {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y}

/-- **The slot twists of a map cut by the position of the cell are orthogonal** for slot permutations carrying the
cell, the last two slots, to different cells (Lemma 15.17): the orthogonality input of `realizedOrbitSum_idem`. -/
theorem slotTwistBim_cell_orth (full : Fintype.card (F.restrictSorts e).Pt = n + 2) {s₀ s₁ : σ}
    {p₀ : (F.restrictSorts e).X s₀} {p₁ : (F.restrictSorts e).X s₁}
    (flips₀ : (F.restrictSorts e).PointFlips s₀ p₀) {f : Chains.BimHom (oldOpening R P) (oldOpening R P)}
    (hcut : (frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι)
        (cellPosition R ⟨s₀, p₀⟩ ⟨s₁, p₁⟩ (Fin.natAdd n 0) (Fin.natAdd n 1)) ⊗ₖ (1 : Matrix Y Y ℂ)) * fmat R f =
      fmat R f)
    (g g' : SlotPerm ((F.restrictSorts e).slotCount old))
    (h : ∃ j : Fin 2, slotPerm old g (Fin.natAdd n j) ≠ slotPerm old g' (Fin.natAdd n j)) :
    fmat R (slotTwistBim R g f) * fmat R (slotTwistBim R g' f) = 0 := by
  refine slotTwistBim_orth_of_cut R _ hcut g g' ?_
  rw [slotAct_cellPosition, slotAct_cellPosition]
  refine cellPosition_orth R full flips₀ _ _ _ _ ?_
  obtain ⟨j, hj⟩ := h
  refine Fin.cases (motive := fun j => slotPerm old g (Fin.natAdd n j) ≠ slotPerm old g' (Fin.natAdd n j) →
    slotPerm old g (Fin.natAdd n 0) ≠ slotPerm old g' (Fin.natAdd n 0) ∨
      slotPerm old g (Fin.natAdd n 1) ≠ slotPerm old g' (Fin.natAdd n 1)) (fun h0 => Or.inl h0)
    (fun i hi => Or.inr (by rw [Fin.fin_one_eq_zero i] at hi; exact hi)) j hj

end Twists

end SymPlGH.Evaluation.Odd.Fine
