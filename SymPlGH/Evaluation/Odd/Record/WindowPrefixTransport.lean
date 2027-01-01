module

public import SymPlGH.Evaluation.Odd.Record.WindowFusedReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inverse transport of the prefix structure

Theorem 15.20 and Lemmas 15.23 and 15.24 (the density after the caps of a prefix is the density of the partial overlap
on the remaining positions; the window witness at the atom reached at the gap of the cap), Lemma 15.17 (the transport
through the pieces preserves the structure maps), in the reading of the whole neutral
letters with transport along the selected word.

The inverse transport along a path from an atom `e` to an atom `k` commutes with the products of states, the placement
between units and the middle trace of neutral states at `e` (`transportPathInv_stateMul`,
`transportPathInv_placeMidP`, `transportPathInv_midTraceP`), so a reading at `k` read after the inverse transport keeps
the laws of a reading of the prefix; the reading at `k` of an inverse transport in operator coordinates is
`omega_transportPathInv_of_op`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The middle closure -/

section Middle

variable {p : ℕ}

variable (W) in
/-- **The middle closure of words of pieces**: `π_L ⊗ u_M^† ⊗ π_R'`. -/
def midCloseP (ty : Fin p → W.T) (Lw M Rw : List (Fin p)) :
    R.OMap (W.wword ((Lw ++ M ++ Rw).map ty)) (W.wword ((Lw ++ Rw).map ty)) :=
  ocast R (by simp [wword]) (by simp [wword])
    (otensor laws (otensor laws (W.projWord (Lw.map ty)) (oadj laws (W.unitWord (M.map ty))))
      (W.projWord (Rw.map ty)))

/-- Products of states along equal words of whole types agree. -/
theorem heq_stateMul {U U' : List W.T} (hU : U = U') {x y : R.OMap [] (W.wword U)} {x' y' : R.OMap [] (W.wword U')}
    (hx : HEq x x') (hy : HEq y y') : HEq (W.stateMul U x y) (W.stateMul U' x' y') := by
  subst hU
  cases eq_of_heq hx
  cases eq_of_heq hy
  rfl

/-- The middle closing map is neutral. -/
theorem neutralMap_midCloseP (hW : W.Laws) (ty : Fin p → W.T) (Lw M Rw : List (Fin p)) :
    W.NeutralMap (W.midCloseP ty Lw M Rw) :=
  neutralMap_of_heq (by simp) (by simp)
    ((heq_ocast _ _ _).trans ((heq_otensor (W.wword_append _ _) (W.wword_append _ _) rfl rfl (heq_ocast _ _ _)
      HEq.rfl).trans (heq_ocast _ _ _).symm))
    (neutralMap_otensor hW (neutralMap_otensor hW (neutralMap_projWord hW (Lw.map ty))
      (neutralMap_oadj hW (neutralMap_unitWord hW (M.map ty)))) (neutralMap_projWord hW (Rw.map ty)))

/-- The middle closing map passes every letter. -/
theorem letterPasses_midCloseP (hW : W.Laws) (ty : Fin p → W.T) (c : Fin R.letters) (Lw M Rw : List (Fin p)) :
    W.LetterPasses c (W.midCloseP ty Lw M Rw) :=
  letterPasses_of_heq (by simp) (by simp)
    ((heq_ocast _ _ _).trans ((heq_otensor (W.wword_append _ _) (W.wword_append _ _) rfl rfl (heq_ocast _ _ _)
      HEq.rfl).trans (heq_ocast _ _ _).symm))
    (letterPasses_otensor hW c (obimod_ocast _ _ (obimod_otensor (obimod_projWord hW _)
        (obimod_oadj laws (obimod_unitWord hW _)))) (obimod_projWord hW _)
      (letterPasses_otensor hW c (obimod_projWord hW _) (obimod_oadj laws (obimod_unitWord hW _))
        (letterPasses_projWord hW c _) (letterPasses_oadj_unitWord hW c _))
      (letterPasses_projWord hW c _))

/-- **The middle trace is the middle closure of the product with the placed state**, for a product in the range of
the word. -/
theorem midTraceP_eq_midCloseP (hW : W.Laws) (ty : Fin p → W.T) (Lw M Rw : List (Fin p))
    (y : R.OMap [] (W.wword (M.map ty))) (x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty)))
    (hs : ocomp laws (W.projWord ((Lw ++ M ++ Rw).map ty)) (W.stateMul _ (W.placeMidP ty Lw M Rw y) x) =
      W.stateMul _ (W.placeMidP ty Lw M Rw y) x) :
    W.midTraceP ty Lw M Rw y x =
      ocomp laws (W.midCloseP ty Lw M Rw) (W.stateMul _ (W.placeMidP ty Lw M Rw y) x) := by
  have hπL := obimod_projWord hW (Lw.map ty)
  have hπM := obimod_projWord hW (M.map ty)
  have hπR := obimod_projWord hW (Rw.map ty)
  have hu := obimod_oadj laws (obimod_unitWord hW (M.map ty))
  -- the middle trace as the closure with identities on the outside words
  obtain ⟨T, hT⟩ : ∃ T : R.OMap (W.wword ((Lw ++ M ++ Rw).map ty)) (W.wword ((Lw ++ Rw).map ty)),
      ocast R (by simp [wword]) (by simp [wword]) (otensor laws (otensor laws (oid laws (W.wword (Lw.map ty)))
        (oadj laws (W.unitWord (M.map ty)))) (oid laws (W.wword (Rw.map ty)))) = T := ⟨_, rfl⟩
  have eA : W.midTraceP ty Lw M Rw y x = ocomp laws T (W.stateMul _ (W.placeMidP ty Lw M Rw y) x) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ?_
    unfold midTrace
    refine heq_ocomp rfl (by simp [wword]) (by simp [wword]) ((heq_ocast _ _ _).trans (hT ▸ heq_ocast _ _ _).symm)
      (heq_stateMul (by simp) (heq_ocast _ _ _).symm (heq_ocast _ _ _))
  -- the identities on the outside words meet the range projection of the word
  have hπ : HEq (W.projWord ((Lw ++ M ++ Rw).map ty))
      (otensor laws (otensor laws (W.projWord (Lw.map ty)) (W.projWord (M.map ty))) (W.projWord (Rw.map ty))) :=
    (heq_projWord_of_eq (by simp)).trans ((heq_projWord_append hW _ _).trans
      (heq_otensor (W.wword_append _ _) (W.wword_append _ _) rfl rfl (heq_projWord_append hW _ _) HEq.rfl))
  have hu' : ocomp laws (oadj laws (W.unitWord (M.map ty))) (W.projWord (M.map ty)) =
      oadj laws (W.unitWord (M.map ty)) :=
    ocomp_projWord_of_neutral hW (neutralMap_oadj hW (neutralMap_unitWord hW (M.map ty)))
  have eB : ocomp laws T (W.projWord ((Lw ++ M ++ Rw).map ty)) = W.midCloseP ty Lw M Rw := by
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (hT ▸ heq_ocast _ _ _) hπ).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    apply heq_of_eq
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hπL hπM) (obimod_oid laws _),
      otensor_ocomp_obimod laws _ _ _ _ hπL hu, ocomp_oid_left laws _ hπL.1, ocomp_oid_left laws _ hπR.1, hu']
  rw [eA]
  exact (congrArg (ocomp laws T) hs.symm).trans ((ocomp_assoc laws _ _ _).trans
    (congrArg (fun G => ocomp laws G (W.stateMul _ (W.placeMidP ty Lw M Rw y) x)) eB))

end Middle

/-! ### The inverse transport commutes with the structure of the prefix -/

section Transport

variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd} {h : R.Reg → L.K}

/-- **The inverse transport carries products of states** at the start to products at the end. -/
theorem transportPathInv_stateMul (hL : WindowLawsFused W V Ch h) {Lw' : List (Fin V.pieces)} {e k : W.Atom}
    (hek : W.trm rd e Lw' = some k) (U : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : W.NeutralAt e (U := []) x) (hy : W.NeutralAt e (U := []) y) :
    W.transportPathInv Ch Lw' (U := []) (W.stateMul _ x y) =
      W.stateMul _ (W.transportPathInv Ch Lw' (U := []) x) (W.transportPathInv Ch Lw' (U := []) y) := by
  have hx' := neutralAt_transportPathInv_fused hL hek hx
  have hy' := neutralAt_transportPathInv_fused hL hek hy
  have h1 := LocalCharts.transportPath_stateMul hL.hC hL.hW hL.snake hL.hR hL.hrb hL.hri
    hL.hra Lw' hek hx' hy'
  rw [hL.hT.transport_inv hek hx, hL.hT.transport_inv hek hy] at h1
  have h2 := hL.hT.inv_transport hek (neutralAt_stateMul hL.hW U hx' hy')
  rw [h1] at h2
  exact h2

/-- **The inverse transport carries the placement between units** of a neutral state at the start. -/
theorem transportPathInv_placeMidP (hL : WindowLawsFused W V Ch h) {Lw' : List (Fin V.pieces)} {e k : W.Atom}
    (hek : W.trm rd e Lw' = some k) (Lw M Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (M.map Ch.ty))}
    (hy : W.NeutralAt e (U := []) y) :
    W.transportPathInv Ch Lw' (U := []) (W.placeMidP Ch.ty Lw M Rw y) =
      W.placeMidP Ch.ty Lw M Rw (W.transportPathInv Ch Lw' (U := []) y) := by
  have hy' := neutralAt_transportPathInv_fused hL hek hy
  have hcl0 := neutralMap_closeLmap hL.hW Ch.ty Lw M
  have hcl := neutralMap_oadj hL.hW hcl0
  have hrI := neutralMap_rightInsW hL.hW Ch.ty (Lw ++ M) Rw
  exact (congrArg (W.transportPathInv Ch Lw' (U := []))
      (placeMidP_eq_ins hL.hW Ch.ty Lw M Rw hy.1.1 (projWord_ocomp_of_neutral hL.hW hy.1))).trans
    ((transportPathInv_ocomp_of_passes hL.hW hL.hC hL.hR hL.snake hL.hT hek hrI
        (fun c => letterPasses_rightInsW hL.hW Ch.ty c (Lw ++ M) Rw)
        (neutralAt_ocomp_of_neutralMap hL.hW hy hcl) hL.hrb hL.hri hL.hra).trans
      ((congrArg (ocomp laws (W.rightInsW Ch.ty (Lw ++ M) Rw))
          (transportPathInv_ocomp_of_passes hL.hW hL.hC hL.hR hL.snake hL.hT hek hcl
            (fun c => letterPasses_oadj hL.hW c hcl0.1 (projWord_ocomp_of_neutral hL.hW hcl0)
              (ocomp_projWord_of_neutral hL.hW hcl0) (letterPasses_closeLmap hL.hW Ch.ty c Lw M)) hy hL.hrb hL.hri
            hL.hra)).trans
        (placeMidP_eq_ins hL.hW Ch.ty Lw M Rw hy'.1.1 (projWord_ocomp_of_neutral hL.hW hy'.1)).symm))

/-- **The inverse transport carries the middle trace** of neutral states at the start. -/
theorem transportPathInv_midTraceP (hL : WindowLawsFused W V Ch h) {Lw' : List (Fin V.pieces)} {e k : W.Atom}
    (hek : W.trm rd e Lw' = some k) (Lw M Rw : List (Fin V.pieces))
    {y : R.OMap [] (W.wword (M.map Ch.ty))} {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map Ch.ty))}
    (hy : W.NeutralAt e (U := []) y) (hx : W.NeutralAt e (U := []) x) :
    W.transportPathInv Ch Lw' (U := []) (W.midTraceP Ch.ty Lw M Rw y x) =
      W.midTraceP Ch.ty Lw M Rw (W.transportPathInv Ch Lw' (U := []) y) (W.transportPathInv Ch Lw' (U := []) x) := by
  have hpy := neutralAt_placeMidP hL.hW Ch.ty Lw M Rw hy
  have hS := neutralAt_stateMul hL.hW (Lw ++ M ++ Rw) hpy hx
  have hy' := neutralAt_transportPathInv_fused hL hek hy
  have hx' := neutralAt_transportPathInv_fused hL hek hx
  have hpy' := neutralAt_placeMidP hL.hW Ch.ty Lw M Rw hy'
  have hS' := neutralAt_stateMul hL.hW (Lw ++ M ++ Rw) hpy' hx'
  exact (congrArg (W.transportPathInv Ch Lw' (U := []))
      (midTraceP_eq_midCloseP hL.hW Ch.ty Lw M Rw y x (projWord_ocomp_of_neutral hL.hW hS.1))).trans
    ((transportPathInv_ocomp_of_passes hL.hW hL.hC hL.hR hL.snake hL.hT hek
        (neutralMap_midCloseP hL.hW Ch.ty Lw M Rw) (fun c => letterPasses_midCloseP hL.hW Ch.ty c Lw M Rw) hS
        hL.hrb hL.hri hL.hra).trans
      ((congrArg (ocomp laws (W.midCloseP Ch.ty Lw M Rw))
          ((transportPathInv_stateMul hL hek (Lw ++ M ++ Rw) hpy hx).trans
            (congrArg (fun z => W.stateMul _ z (W.transportPathInv Ch Lw' (U := []) x))
              (transportPathInv_placeMidP hL hek Lw M Rw hy)))).trans
        (midTraceP_eq_midCloseP hL.hW Ch.ty Lw M Rw _ _ (projWord_ocomp_of_neutral hL.hW hS'.1)).symm))

/-- **The reading at the end atom of an inverse transport** in operator coordinates: when the operator of `τ⁻¹ x` at
`k` is `X`, its reading is the coordinates of `X`. -/
theorem omega_transportPathInv_of_op {Lw' : List (Fin V.pieces)} {k : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin V.parity k) {U : List (Fin V.pieces)} {x : R.OMap [] (W.wword (U.map Ch.ty))}
    {X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hX : ρ.op U (W.transportPathInv Ch Lw' (U := []) x) = X) :
    ρ.omega [] U (cplx (W.transportPathInv Ch Lw' (U := []) x)) = VerShared.opCoords U X :=
  (ρ.opCoords_op U _).symm.trans ((congrArg (VerificationData.opCoordsOf V.parity U) hX).trans rfl)

end Transport

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
