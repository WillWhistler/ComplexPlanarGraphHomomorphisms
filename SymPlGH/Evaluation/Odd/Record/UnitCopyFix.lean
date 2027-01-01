module

public import SymPlGH.Evaluation.Odd.Record.UnitCopyCons
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassMovesColumns

/-!
# Maps of the factors at their pairs fixing the unit copies (Section 15)

Lemmas 15.16 and 15.17 (the presentation of the regular frame over the old slots with the
pairs).

For maps `A t x` of the openings of the cell words of the codes, left-linear, natural for the right actions through
the passages of the old regular frame and fixing the unit copy of the code at its pair, the map `unitCopyHom ts xs` of
the factors at their pairs side by side (the right tensor rule of the first factor after the left tensor rule of the
others) is left-linear and fixes the unit copy of the codes at their pairs (`unitCopyHom_fix`), by the tensor product of
the unit copies over the reference (`unitCopy_cons`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

section UnitHom

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (A : ∀ t, PositionPair F O → Matrix (Fin O.k × Fine.wordTy Yl (lw t)) (Fin O.k × Fine.wordTy Yl (lw t)) ℂ)
  (A₀ : Matrix (Fin O.k × Fine.wordTy Yl (regroupWord lw [])) (Fin O.k × Fine.wordTy Yl (regroupWord lw [])) ℂ)

/-- **The maps of the factors at their pairs side by side**: the right tensor rule of the map of the first factor at
its pair after the left tensor rule, through the passage of the old regular frame, of the maps of the others. -/
def unitCopyHom : (ts : List τ) → (Fin ts.length → PositionPair F O) →
    Matrix (Fin O.k × Fine.wordTy Yl (regroupWord lw ts)) (Fin O.k × Fine.wordTy Yl (regroupWord lw ts)) ℂ
  | [], _ => A₀
  | t :: ts, xs => Fine.rtensorMat (A t (xs 0)) (Fine.wordTy Yl (regroupWord lw ts)) *
      Fine.ltensorMat (F.compPass (Fine.wordCar Pcar (lw t)) O.sort O.res.ι) (unitCopyHom ts (fun j => xs j.succ))

/-- The unit copy of `t :: ts` is the unit copy of `t` beside that of `ts`. -/
theorem unitCopyHom_cons (t : τ) (ts : List τ) (xs : Fin (ts.length + 1) → PositionPair F O) :
    unitCopyHom F O Pcar lw A A₀ (t :: ts) xs = Fine.rtensorMat (A t (xs 0)) (Fine.wordTy Yl (regroupWord lw ts)) *
      Fine.ltensorMat (F.compPass (Fine.wordCar Pcar (lw t)) O.sort O.res.ι)
        (unitCopyHom F O Pcar lw A A₀ ts (fun j => xs j.succ)) :=
  rfl

include M in
/-- **The maps of the factors at their pairs fix the unit copy of the codes at their pairs**
(Section 15), and they are left-linear: for maps of the factors that are left-linear, natural for the right actions
through the passages of the old frame and fix the unit copy of their code at every pair. -/
theorem unitCopyHom_fix (hL : ∀ t x, Fine.LeftLin (F.compMulOf O.sort O.res.ι) (A t x))
    (hR : ∀ t x b, A t x * Fine.ptRight (F.compMulOf O.sort O.res.ι)
        (F.compPass (Fine.wordCar Pcar (lw t)) O.sort O.res.ι) b =
      Fine.ptRight (F.compMulOf O.sort O.res.ι) (F.compPass (Fine.wordCar Pcar (lw t)) O.sort O.res.ι) b * A t x)
    (hU : ∀ t x, A t x * unitCopyOne F G O emb lw eI t x = unitCopyOne F G O emb lw eI t x)
    (hL₀ : Fine.LeftLin (F.compMulOf O.sort O.res.ι) A₀)
    (hU₀ : ∀ xs, A₀ * unitCopy F G O Pcar emb lw eI [] xs = unitCopy F G O Pcar emb lw eI [] xs)
    (ts : List τ) : ∀ xs, unitCopyHom F O Pcar lw A A₀ ts xs * unitCopy F G O Pcar emb lw eI ts xs =
      unitCopy F G O Pcar emb lw eI ts xs ∧
        Fine.LeftLin (F.compMulOf O.sort O.res.ι) (unitCopyHom F O Pcar lw A A₀ ts xs) := by
  induction ts with
  | nil => exact fun xs => ⟨hU₀ xs, hL₀⟩
  | cons t ts ih =>
    intro xs
    obtain ⟨hfix, hlin⟩ := ih (fun j => xs j.succ)
    have hu := compPass_old_unitary F O (Fine.wordCar Pcar (lw t))
    refine ⟨?_, ?_⟩
    · have e1 := Fine.ltensorMat_mul_tensK (F.compMulOf O.sort O.res.ι) hu.2 hlin
        (unitCopyOne F G O emb lw eI t (xs 0)) (unitCopy F G O Pcar emb lw eI ts (fun j => xs j.succ))
      rw [hfix] at e1
      have e2 := Fine.rtensorMat_mul_tensK (F.compMulOf O.sort O.res.ι) _ _ (hR t (xs 0))
        (unitCopyOne F G O emb lw eI t (xs 0)) (unitCopy F G O Pcar emb lw eI ts (fun j => xs j.succ))
      rw [hU] at e2
      rw [unitCopyHom_cons, unitCopy_cons F G M O Pcar emb lw eI t ts xs]
      exact (Matrix.mul_assoc _ _ _).trans ((congrArg _ e1).trans e2)
    · rw [unitCopyHom_cons]
      refine Fine.leftLin_mul ?_ ?_
      · rw [Record.ltensorMat_eq_openWhiskerLeft]
        exact Fine.leftLin_openWhiskerLeft O.res.specialDaggerFrobenius hu.1 hu.2
          (O.res.compPass_mul' (Fine.wordCar Pcar (lw t))) hlin
      · rw [← Record.openWhiskerRight_eq_rtensorMat]
        exact Fine.leftLin_openWhiskerRight (hL t (xs 0))

end UnitHom

section CopyJ

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The copy of the codes `ts` at the position pairs `xs`**: the merge of the pairs into the old slots after the
regrouped isometries of the codes beside the old regular frame. -/
def copyJList (ts : List τ) (xs : Fin ts.length → PositionPair F O) :
    Matrix (Fin O.k × Fine.wordTy Yl (regroupWord lw ts)) (Fin O.k × G.word ts) ℂ :=
  ((mergeCoordOn F O ts.length xs)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts))
    (Fine.wordTy Yl (regroupWord lw ts)) ℂ)) *
    Matrix.of fun i j => (1 : Matrix (Fin O.k) (Fin O.k) ℂ) i.1.1 j.1 * (regroupMat Pcar I lw eI ts * listEmb emb ts)
      (i.1.2, i.2) j.2

include M in
/-- **The copy of the codes is the left multiplication of the old reference on the unit copy**: its column at a
point `o` of the old reference is `(L_o ⊗ 1)` of the unit copy. -/
theorem copyJList_col (ts : List τ) (xs : Fin ts.length → PositionPair F O) (i : Fin O.k × Fine.wordTy Yl
    (regroupWord lw ts)) (o : Fin O.k) (h : G.word ts) :
    copyJList F G O Pcar emb lw eI ts xs i (o, h) =
      ((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (Fine.ptCol o) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts)) (Fine.wordTy Yl (regroupWord lw ts)) ℂ)) *
        unitCopy F G O Pcar emb lw eI ts xs) i h := by
  have hL := mergeCoordOn_adjoint_leftAction F G M O ts.length xs (Fine.ptCol o)
  have hu : frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (Fine.ptCol o) * O.res.unitCol = Fine.ptCol o :=
    Fine.leftAction_unit O.res.specialDaggerFrobenius (Fine.ptCol o)
  have e : (Matrix.of fun i j => (1 : Matrix (Fin O.k) (Fin O.k) ℂ) i.1.1 j.1 *
      (regroupMat Pcar I lw eI ts * listEmb emb ts) (i.1.2, i.2) j.2 :
        Matrix ((Fin O.k × (Fin ts.length → F.X false × F.X true)) × Fine.wordTy Yl (regroupWord lw ts))
          (Fin O.k × G.word ts) ℂ).submatrix id (fun h => (o, h)) =
      ((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (Fine.ptCol o) ⊗ₖ
        (1 : Matrix (Fin ts.length → F.X false × F.X true) (Fin ts.length → F.X false × F.X true) ℂ)) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts)) (Fine.wordTy Yl (regroupWord lw ts)) ℂ)) *
        unitPresentList F G O Pcar emb lw eI ts := by
    ext ⟨⟨a, p⟩, w⟩ h'
    have h1 := congrFun (congrFun hu a) ()
    rw [Matrix.mul_apply] at h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.submatrix_apply, id, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply,
      unitPresentList, Fine.unitPairsBeside, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fine.ptCol] at h1 ⊢
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← mul_assoc]
    rw [← Finset.sum_mul, h1, ite_mul, zero_mul]
  have hk : ∀ {A B C : Type} [Fintype B] (X : Matrix A B ℂ) (Y : Matrix B C ℂ),
      (X * Y) ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts)) (Fine.wordTy Yl (regroupWord lw ts)) ℂ) =
      (X ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts)) (Fine.wordTy Yl (regroupWord lw ts)) ℂ)) *
        (Y ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts)) (Fine.wordTy Yl (regroupWord lw ts)) ℂ)) := by
    intros
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unfold copyJList unitCopy
  calc (((mergeCoordOn F O ts.length xs)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts))
        (Fine.wordTy Yl (regroupWord lw ts)) ℂ)) *
        Matrix.of fun (i : (Fin O.k × (Fin ts.length → F.X false × F.X true)) × Fine.wordTy Yl (regroupWord lw ts))
          (j : Fin O.k × G.word ts) => (1 : Matrix (Fin O.k) (Fin O.k) ℂ) i.1.1 j.1 *
          (regroupMat Pcar I lw eI ts * listEmb emb ts) (i.1.2, i.2) j.2) i (o, h)
      = (((mergeCoordOn F O ts.length xs)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts))
        (Fine.wordTy Yl (regroupWord lw ts)) ℂ)) *
        (Matrix.of fun (i : (Fin O.k × (Fin ts.length → F.X false × F.X true)) × Fine.wordTy Yl
          (regroupWord lw ts)) (j : Fin O.k × G.word ts) => (1 : Matrix (Fin O.k) (Fin O.k) ℂ) i.1.1 j.1 *
          (regroupMat Pcar I lw eI ts * listEmb emb ts) (i.1.2, i.2) j.2).submatrix id (fun h => (o, h))) i h := rfl
    _ = _ := by
        rw [e, ← Matrix.mul_assoc, ← hk, hL, hk, Matrix.mul_assoc]

include M in
/-- **A left-linear matrix fixing the unit copy fixes the copy of the codes.** -/
theorem copyJList_fix (ts : List τ) (xs : Fin ts.length → PositionPair F O)
    {H : Matrix (Fin O.k × Fine.wordTy Yl (regroupWord lw ts)) (Fin O.k × Fine.wordTy Yl (regroupWord lw ts)) ℂ}
    (hH : Fine.LeftLin (F.compMulOf O.sort O.res.ι) H)
    (hU : H * unitCopy F G O Pcar emb lw eI ts xs = unitCopy F G O Pcar emb lw eI ts xs) :
    H * copyJList F G O Pcar emb lw eI ts xs = copyJList F G O Pcar emb lw eI ts xs := by
  ext i ⟨o, h⟩
  rw [Matrix.mul_apply]
  simp only [copyJList_col F G M O Pcar emb lw eI ts xs]
  rw [← Matrix.mul_apply, ← Matrix.mul_assoc, hH (Fine.ptCol o), Matrix.mul_assoc, hU]

end CopyJ

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
