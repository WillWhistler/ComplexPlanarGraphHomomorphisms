module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCable
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws

/-!
# The presentation carries the passage of the regular frame to the passages of the codes (Section 15)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a
bundle, and its embedding respects the passage of `X^c`; the passage of `X^c` through this object
uses its passage through
`A` and then through `T`), Section 15 (the passages of a bundle through the letters, read at its pair).

For a carrier `W` of the family of the old and the new codes whose old codes pass it as a carrier `V` of the old
family, and for each new code `t` a passage `Q t` of the carrier back through the opened coordinates of the code
natural for the isometry of the code, `MatrixPassNatural (W.pass (inr t)) (Q t) (emb t)`:

* `presentedPass`: the old regular frame passing `V`, then the regrouped opened coordinates of the new codes, each
  by `Q t`, carried by the regrouping, in the coordinates of the presentation;
* `presentedPass_natural`: **the presentation `i_R` carries the compressed passage of the regular frame through `W`
  to `presentedPass`** (step A, `carrierPass_presentOld`; the regrouping is an isometry, `regroupMat_iso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes.FrameChain

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame SymPlGH.Evaluation.Odd
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of a carrier back through the presented coordinates** (Section 15): the old regular frame passing
`V`, then the regrouped opened coordinates of the new codes, each by `Q t`, carried by the regrouping, read in the
coordinates of the presentation (`presentRegroupEquiv`). -/
def presentedPass (V : F.Carrier Y) (Q : ∀ t, Matrix (Y × I t) (I t × Y) ℂ) :
    Matrix (Y × ((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) ×
        Fine.wordTy Yl (newCellWord F G M C lw)))
      (((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw)) × Y)
      ℂ :=
  (successiveCablePassage (F.compPass V O.sort O.res.ι)
    (((1 : Matrix Y Y ℂ) ⊗ₖ regroupMat Pcar I lw eI (newSorts F G M C)) * listPass Q (newSorts F G M C) *
      (regroupMat Pcar I lw eI (newSorts F G M C) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ)).submatrix
    ((Equiv.refl _).prodCongr (presentRegroupEquiv F G M C O lw).symm)
    ((presentRegroupEquiv F G M C O lw).symm.prodCongr (Equiv.refl _))

/-- **The presentation carries the passage of the regular frame to the passages of the codes** (Section 15): through
`i_R`, the compressed passage of the regular frame through `W` is `presentedPass`, when the old codes pass `W` as `V`
and every new code passes `W` naturally for its isometry and `Q t`. -/
theorem presentedPass_natural {k' : ℕ} (R'' : C.FrameResolution k') (V : F.Carrier Y)
    (W : (F.toFrob.sum G M).Carrier Y) (hW : ∀ s, W.pass (Sum.inl s) = V.pass s)
    (Q : ∀ t, Matrix (Y × I t) (I t × Y) ℂ) (hT : ∀ t, MatrixPassNatural (W.pass (Sum.inr t)) (Q t) (emb t)) :
    MatrixPassNatural (R''.carrierPass W) (presentedPass F G M C O Pcar lw eI V Q)
      (adjoinedPresentReg F G M C O Pcar emb lw eI R'') := by
  have hA := carrierPass_presentOld F G M C O R'' hW
  have hB : MatrixPassNatural
      (successiveCablePassage (F.compPass V O.sort O.res.ι)
        (listSrc (G := G) (fun t => W.pass (Sum.inr t)) (newSorts F G M C)))
      (successiveCablePassage (F.compPass V O.sort O.res.ι)
        (((1 : Matrix Y Y ℂ) ⊗ₖ regroupMat Pcar I lw eI (newSorts F G M C)) * listPass Q (newSorts F G M C) *
          (regroupMat Pcar I lw eI (newSorts F G M C) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ))
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
        (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) :=
    (MatrixPassNatural.one _).kronecker ((conj_passNatural _ _ (regroupMat_iso Pcar I lw eI _)).mul
      (listPass_natural _ _ emb hT _))
  have hP := (hB.mul hA).reindex (Equiv.refl (Fin k')) (presentRegroupEquiv F G M C O lw).symm
  have hc : reindexMatrixPassage (Equiv.refl (Fin k')) (R''.carrierPass W) = R''.carrierPass W := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rfl
  rw [hc] at hP
  rw [adjoinedPresentReg_eq]
  exact hP

end SymPlGH.Evaluation.Odd.Codes.FrameChain
