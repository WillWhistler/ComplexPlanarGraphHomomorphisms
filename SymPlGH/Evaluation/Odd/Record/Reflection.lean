module

public import SymPlGH.Evaluation.Odd.Record.PhysicalActionUnit
public import SymPlGH.Evaluation.Odd.Record.WordAlgebra
public import SymPlGH.Evaluation.Odd.Record.LiveMaps
public import SymPlGH.Evaluation.Odd.Overlap.SignSquare
public import SymPlGH.Evaluation.Odd.Phase.CheckEntries

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reflection of a neutral state

Lemma 15.24 (the endomorphism algebra of a word is a `*`-algebra), Lemma 15.16 (the fibre is a `*`-functor).

The reflection of a state `p` of `H_U` is `p♯ = (p^* ⊗ 1_U) Δ_U η_U`, with `Δ_U` the adjoint of the product
`wordMul U` and `η_U` the unit state. In the fibre it is the conjugate transpose: if
`ω(p) = opCoords U X` then `ω(p♯) = opCoords U Xᴴ` (`VerificationData.ω_reflect`). The coordinate `z` of
`ω(p♯)` is the conjugate of `tr(X W_z)` with `opCoords U W_z` the coordinate vector of `z`, by the product
rule `opCoords_mul`, and the unit state reads as the diagonal indicator (`ω_unitState`), on which the
Koszul sign vanishes. Both read words of live pieces; at a word with a dead piece the state, its reflection and
its coordinates vanish.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj sgn)
open RecordDatum
open scoped Kronecker

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ## Coordinates of a word of sites from rows and columns -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The site index built from the row and column of a site index is the index. -/
theorem mkSite_rowOf_colOf : ∀ {U : List (Fin V.pieces)} (y : Overlap.WordSiteIdx (pieceSites V.spin V.parity) U),
    V.mkSite (spinorDensity.rowOf y) (spinorDensity.colOf y) = y
  | [], _ => rfl
  | _ :: _, y => by
    change ((y.1.1, y.1.2), V.mkSite (spinorDensity.rowOf y.2) (spinorDensity.colOf y.2)) = y
    rw [mkSite_rowOf_colOf]

/-- The coordinates of a word of sites are pairs of rows and columns. -/
def siteRC (U : List (Fin V.pieces)) :
    Overlap.WordSiteIdx (pieceSites V.spin V.parity) U ≃ WordIdx V.spin U × WordIdx V.spin U where
  toFun y := (spinorDensity.rowOf y, spinorDensity.colOf y)
  invFun rc := V.mkSite rc.1 rc.2
  left_inv y := V.mkSite_rowOf_colOf y
  right_inv rc := by simp [rowOf_mkSite, colOf_mkSite]

/-- The site index of a diagonal pair has parity zero. -/
theorem wordParity_mkSite_diag : ∀ {U : List (Fin V.pieces)} (r : WordIdx V.spin U),
    Overlap.wordParity (pieceSites V.spin V.parity) (V.mkSite r r) = 0
  | [], _ => rfl
  | a :: _, r => by
    change Overlap.siteParity (pieceSites V.spin V.parity) (r.1, r.1) +
      Overlap.wordParity (pieceSites V.spin V.parity) (V.mkSite r.2 r.2) = 0
    rw [wordParity_mkSite_diag]
    simp only [Overlap.siteParity, add_zero]
    exact CharTwo.add_self_eq_zero _

/-- The sign exponent of a diagonal site index is zero. -/
theorem signExp_mkSite_diag : ∀ {U : List (Fin V.pieces)} (r : WordIdx V.spin U),
    spinorDensity.signExp (V.mkSite r r) = 0
  | [], _ => rfl
  | a :: _, r => by
    change V.parity a r.1.val * Overlap.wordParity (pieceSites V.spin V.parity) (V.mkSite r.2 r.2) +
      spinorDensity.signExp (V.mkSite r.2 r.2) = 0
    rw [wordParity_mkSite_diag, signExp_mkSite_diag]
    simp

/-- The diagonal indicator of a word of sites. -/
def stateDiag (U : List (Fin V.pieces)) : SiteMatrix ℂ (pieceSites V.spin V.parity) [] U :=
  Matrix.of fun y _ => if spinorDensity.rowOf y = spinorDensity.colOf y then 1 else 0

end VerShared

namespace VerificationData
open VerShared (colOf_mkSite opCoords rowOf_mkSite signExp_mkSite_diag stateDiag)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The unit state of a word of live pieces reads as the diagonal indicator.** -/
theorem ω_unitState : ∀ U : List (Fin V.pieces), V.LiveWord U → (V.unitState U).ω = V.stateDiag U
  | [], _ => by
    rw [unitState, NMor.ω_id [] (VerComp.liveWord_nil _)]
    ext y u
    simp [stateDiag]
  | a :: U, h => by
    have ha : V.Live a := h a (by simp)
    have hU : V.LiveWord U := fun p hp => h p (by simp [hp])
    rw [unitState, NMor.ω_tensor, ω_unitState U hU, NMor.ω_unit a ha]
    ext ⟨y₁, y⟩ u
    change Overlap.siteUnit (S := pieceSites V.spin V.parity) a (y₁, ()) () * V.stateDiag U y () =
      V.stateDiag (a :: U) (y₁, y) u
    simp only [Overlap.siteUnit, stateDiag, Matrix.of_apply]
    change (if y₁.1 = y₁.2 then (1 : ℂ) else 0) * (if spinorDensity.rowOf y = spinorDensity.colOf y then 1 else 0) =
      if ((y₁.1, spinorDensity.rowOf y) : WordIdx V.spin (a :: U)) = (y₁.2, spinorDensity.colOf y) then 1 else 0
    by_cases h₁ : y₁.1 = y₁.2 <;> by_cases h₂ : spinorDensity.rowOf y = spinorDensity.colOf y <;> simp [h₁, h₂]

/-- The coordinate vector of a coordinate `z`, as a matrix of the spin space. -/
def unitOp {U : List (Fin V.pieces)} (z : Overlap.WordSiteIdx (pieceSites V.spin V.parity) U) :
    Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ :=
  Matrix.of fun r c => if r = spinorDensity.rowOf z ∧ c = spinorDensity.colOf z then
    sgn ℂ (spinorDensity.signExp z) else 0

/-- The square of a sign is one. -/
alias sgn_mul_self_C := SymPlGH.Evaluation.Odd.Record.sgn_mul_self

/-- The coordinates of a unit operator are the Kronecker delta. -/
theorem opCoords_unitOp {U : List (Fin V.pieces)} (z y : Overlap.WordSiteIdx (pieceSites V.spin V.parity) U) :
    opCoords U (V.unitOp z) y () = if y = z then 1 else 0 := by
  simp only [opCoords, unitOp, Matrix.of_apply]
  by_cases h : y = z
  · subst h; simp [sgn_mul_self_C]
  · have h' : ¬ (spinorDensity.rowOf y = spinorDensity.rowOf z ∧ spinorDensity.colOf y = spinorDensity.colOf z) := by
      intro hrc
      apply h
      have := congrArg (V.siteRC U).symm (Prod.ext hrc.1 hrc.2 : (V.siteRC U) y = (V.siteRC U) z)
      simpa using this
    simp [h, h']

/-- Summing the diagonal state against the coordinates of `W` gives the trace of `W`. -/
theorem sum_diagInd {U : List (Fin V.pieces)} (W : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    ∑ y, V.stateDiag U y () * opCoords U W y () = ∑ r, W r r := by
  rw [← (V.siteRC U).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · change V.stateDiag U (V.mkSite r r) () * opCoords U W (V.mkSite r r) () = W r r
    simp [stateDiag, opCoords, rowOf_mkSite, colOf_mkSite, signExp_mkSite_diag, sgn]
  · intro c _ hc
    change V.stateDiag U (V.mkSite r c) () * opCoords U W (V.mkSite r c) () = 0
    simp [stateDiag, rowOf_mkSite, colOf_mkSite, Ne.symm hc]
  · simp

/-- **The reflection of a state**: `p♯ = (p^* ⊗ 1_U) Δ_U η_U`. -/
def reflect {U : List (Fin V.pieces)} (p : V.NMor [] U) : V.NMor [] U :=
  (p.adj.tensor (NMor.id V U)).comp ((NMor.wordMul V U).adj.comp (V.unitState U))

omit V in
/-- The site Kronecker product with the empty word on the left multiplies the entries of the two
factors. -/
theorem siteKron_nil_left_apply {S : Overlap.SiteAlphabet} {U U' V' : List (Fin S.types)}
    (A : SiteMatrix ℂ S U []) (B : SiteMatrix ℂ S U' V') (z : Overlap.WordSiteIdx S V')
    (w : Overlap.WordSiteIdx S (U ++ U')) :
    siteKron A B z w = A () (Overlap.siteAppendEquiv S U U' w).1 * B z (Overlap.siteAppendEquiv S U U' w).2 := rfl

/-- Complex signs are real. -/
theorem sgn_conj (e : ZMod 2) : starRingEnd ℂ (sgn ℂ e) = sgn ℂ e := by
  unfold sgn; split_ifs <;> simp

/-- **The reflection reads as the conjugate transpose**: `ω(p♯) = opCoords Xᴴ` for `ω(p) = opCoords X`. -/
theorem ω_reflect {U : List (Fin V.pieces)} (p : V.NMor [] U) (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ)
    (hX : p.ω = opCoords U X) : (V.reflect p).ω = opCoords U Xᴴ := by
  by_cases hU : V.LiveWord U
  swap
  · have hX0 : X = 0 := V.eq_zero_of_opCoords_eq_zero (hX.symm.trans (p.ω_eq_zero_of_not_liveWord_tgt hU))
    rw [(V.reflect p).ω_eq_zero_of_not_liveWord_tgt hU, hX0, Matrix.conjTranspose_zero]
    ext y u
    simp [opCoords]
  have hω : (V.reflect p).ω = siteKron (siteAdj (starRingEnd ℂ) p.ω)
      (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) U U) *
      (siteAdj (starRingEnd ℂ) (NMor.wordMul V U).ω * V.stateDiag U) := by
    rw [reflect, NMor.ω_comp, NMor.ω_comp, NMor.ω_tensor, NMor.ω_adj, NMor.ω_adj, NMor.ω_id U hU,
      V.ω_unitState U hU]
  rw [hω, hX]
  ext (z : Overlap.WordSiteIdx (pieceSites V.spin V.parity) U) u
  -- the product with the coordinate vector of `z`
  have key1 : ∀ v, ((NMor.wordMul V U).ω * siteKron (opCoords U X) (opCoords U (V.unitOp z))) v () =
      ∑ w, (NMor.wordMul V U).ω v ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U U).symm (w, z)) *
        opCoords U X w () := by
    intro v
    rw [Matrix.mul_apply, ← (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U U).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [siteKron, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_eq_single z]
    · change _ * (opCoords U X w () * opCoords U (V.unitOp z) z ()) = _
      rw [opCoords_unitOp]
      simp
    · intro y hy
      change _ * (opCoords U X w () * opCoords U (V.unitOp z) y ()) = 0
      rw [opCoords_unitOp]
      simp [hy]
  have key2 : ∀ v, ((NMor.wordMul V U).ω * siteKron (opCoords U X) (opCoords U (V.unitOp z))) v () =
      opCoords U (X * V.unitOp z) v () := fun v => by rw [opCoords_mul U hU X (V.unitOp z)]
  have htr : ∑ v, V.stateDiag U v () * opCoords U (X * V.unitOp z) v () =
      sgn ℂ (spinorDensity.signExp z) * X (spinorDensity.colOf z) (spinorDensity.rowOf z) := by
    rw [sum_diagInd]
    simp only [Matrix.mul_apply, unitOp, Matrix.of_apply]
    rw [Fintype.sum_eq_single (spinorDensity.colOf z)]
    · rw [Fintype.sum_eq_single (spinorDensity.rowOf z)]
      · simp [mul_comm]
      · intro c hc; simp [hc]
    · intro r hr
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hr]
  have hD : ∀ v, starRingEnd ℂ (V.stateDiag U v ()) = V.stateDiag U v () := by
    intro v; simp only [stateDiag, Matrix.of_apply]; split_ifs <;> simp
  have hsum : ∑ v, V.stateDiag U v () * ((NMor.wordMul V U).ω *
      siteKron (opCoords U X) (opCoords U (V.unitOp z))) v () =
      sgn ℂ (spinorDensity.signExp z) * X (spinorDensity.colOf z) (spinorDensity.rowOf z) := by
    rw [← htr]
    exact Finset.sum_congr rfl fun v _ => congrArg _ (key2 v)
  calc (siteKron (siteAdj (starRingEnd ℂ) (opCoords U X)) (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) U U) *
        (siteAdj (starRingEnd ℂ) (NMor.wordMul V U).ω * V.stateDiag U)) z u
      = ∑ w, starRingEnd ℂ (opCoords U X w ()) * ∑ v, starRingEnd ℂ ((NMor.wordMul V U).ω v
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U U).symm (w, z))) * V.stateDiag U v () := by
        rw [Matrix.mul_apply, ← (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U U).symm.sum_comp,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Fintype.sum_eq_single z]
        · rw [siteKron_nil_left_apply, Equiv.apply_symm_apply]
          simp [siteAdj, Matrix.mul_apply]
        · intro y hy
          rw [siteKron_nil_left_apply, Equiv.apply_symm_apply]
          simp [Ne.symm hy]
    _ = starRingEnd ℂ (∑ v, V.stateDiag U v () * ((NMor.wordMul V U).ω *
          siteKron (opCoords U X) (opCoords U (V.unitOp z))) v ()) := by
        simp only [key1, map_sum, map_mul, hD, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = opCoords U Xᴴ z u := by
        rw [hsum, map_mul, sgn_conj]
        simp only [opCoords, Matrix.of_apply, Matrix.conjTranspose_apply]
        rfl

end VerificationData

end SymPlGH.Evaluation.Odd.Record
