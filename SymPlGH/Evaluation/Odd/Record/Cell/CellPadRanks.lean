module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadC
public import SymPlGH.Evaluation.Odd.Chains.WordReadTrace
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairCutClosure

/-!
# The ranks of the pads of the matching cut and the flat traces read through them (Lemmas 15.16 and 15.17)

Lemma 15.17 (at the matching cut `e := z_(i,j)`: `S := eF_A(V)`, `Sᵛ = F_A(V)ᵛ e`),
Theorem 15.11 and Lemma 15.16 (the rank fraction of a position on
the wire), Lemma 15.17.

* `BimCat.trace_left_of_unitary`: a unitary map of bimodules keeps the trace of the left action;
* `BimCat.trace_eq_of_readsL₂_free`: **two maps of words read by free padding presentations of nonzero ranks with
  readings of equal trace have equal flat traces**;
* `Fine.rangeFlatStandard_of_unit_trace`: a range Frobenius algebra of bimodules with a scalar Gram of the unit and
  the flat trace of its projection equal to that of `u^* u` has a standard flat unit;
* `cellPadLetM_right_trace`, `cellPadLetH_left_trace`: **the pads `S = eW` and `Sᵛ = Wᵛ e` of the matching cut are
  free of rank `|S| |T| / q`** on their inner sides (the right trace of `S` and, through the unitary `cellPadV` onto
  the genuine dual `(eW)ᵛ`, the left trace of `Sᵛ`); `cellPadRank_ne`: the rank is nonzero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Detectors MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The left action of the genuine dual has the trace of the right action. -/
theorem trace_dualObj_left (X : BimCat F) (x : K) :
    ((dualObj X).bim.left x).trace = (X.bim.right (op x)).trace :=
  Matrix.trace_transpose _

/-- **A unitary map of bimodules keeps the trace of the left action.** -/
theorem trace_left_of_unitary {X Y : BimCat F} (f : X ⟶ Y) (h1 : f ≫ adj f = 𝟙 X) (h2 : adj f ≫ f = 𝟙 Y)
    (x : K) : (X.bim.left x).trace = (Y.bim.left x).trace := by
  have e1 : (mat f)ᴴ * mat f = 1 := by
    have e := congrArg mat h1
    rw [mat_comp, mat_adj, mat_id] at e
    exact e
  have e2 : mat f * (mat f)ᴴ = 1 := by
    have e := congrArg mat h2
    rw [mat_comp, mat_adj, mat_id] at e
    exact e
  have hc : mat f * X.bim.left x = Y.bim.left x * mat f := f.left_comm x
  calc (X.bim.left x).trace = ((mat f)ᴴ * mat f * X.bim.left x).trace := by rw [e1, Matrix.one_mul]
    _ = ((mat f)ᴴ * (Y.bim.left x * mat f)).trace := by rw [Matrix.mul_assoc, hc]
    _ = (Y.bim.left x * (mat f * (mat f)ᴴ)).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (Y.bim.left x).trace := by rw [e2, Matrix.mul_one]

variable {L : Type} {read : L → BimCat F}

/-- **Two maps of words read by free padding presentations with readings of equal trace have equal flat traces**,
when the ranks of the pads are nonzero. -/
theorem trace_eq_of_readsL₂_free {M H X : ReadWords.Words read}
    (Pr : PaddingPresentations (wordCoordReading read) M H X) {φ ψ : X ⟶ X} {Φ Ψ : Pr.Xo ⟶ Pr.Xo}
    (hφ : Detectors.PaddingPresentations.ReadsL₂ Pr Pr φ Φ) (hψ : Detectors.PaddingPresentations.ReadsL₂ Pr Pr ψ Ψ)
    {a b : ℂ} (hM : ∀ x, ((SymPlGH.Decision.Spaces.Words.real read M).bim.right (op x)).trace = a * F.τ x)
    (hH : ∀ x, ((SymPlGH.Decision.Spaces.Words.real read H).bim.left x).trace = b * F.τ x) (ha : a ≠ 0)
    (hb : b ≠ 0) (hΦ : (Coord.mat Φ).trace = (Coord.mat Ψ).trace) :
    (mat φ.hom).trace = (mat ψ.hom).trace := by
  have e1 := trace_of_readsL₂_free Pr hφ hM hH
  have e2 := trace_of_readsL₂_free Pr hψ hM hH
  rw [hΦ] at e1
  exact mul_left_cancel₀ ha (mul_left_cancel₀ hb (e1.trans e2.symm))

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A range Frobenius algebra of bimodules whose unit has a scalar Gram and whose projection has the flat trace of
`u^* u` has a standard flat unit** (Lemma 15.17: the squared norm of the whole unit is the dimension). -/
theorem rangeFlatStandard_of_unit_trace {M : BimCat F} (B : RangeFrobenius (BimCat.bimMonoidalDagger (F := F)) M)
    {g : ℂ} (hg : B.unit ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint B.unit = g • 𝟙 _)
    (ht : (BimCat.mat B.e).trace =
      (BimCat.mat ((BimCat.bimMonoidalDagger (F := F)).adjoint B.unit ≫ B.unit)).trace) :
    RangeFlatStandard B := by
  refine rangeFlatStandard_of_gram B hg (ht.trans ?_)
  have e := congrArg (fun f => (BimCat.mat f).trace) hg
  change (BimCat.mat B.unit * (BimCat.mat B.unit)ᴴ).trace = _
  change ((BimCat.mat B.unit)ᴴ * BimCat.mat B.unit).trace = (g • (1 : Matrix (Fin F.k) (Fin F.k) ℂ)).trace at e
  rw [Matrix.trace_mul_comm, e, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors MulOpposite

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))

/-- **The pad `S = eW` of the matching cut is free of rank `|S| |T| / q` on the right** (Theorem 15.11). -/
theorem cellPadLetM_right_trace (x : cornerAlg hV) :
    ((SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀
          r₀).toShores.read)
        (.letter (Sum.inr (cellPadLetM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀)))).bim.right (op x)).trace =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ x :=
  (BimCat.trace_cutObj_right (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀))
    (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀)) x).trans
    (M.toPair.trace_wire_cell O hV hp (by exact pL1) (l₀, r₀) x)

/-- **The pad `Sᵛ = Wᵛ e` of the matching cut is free of rank `|S| |T| / q` on the left**: through the unitary onto
the genuine dual `(eW)ᵛ`, whose left action is the transposed right action of `eW`. -/
theorem cellPadLetH_left_trace (x : cornerAlg hV) :
    ((SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀
          r₀).toShores.read)
        (.letter (Sum.inr (cellPadLetH M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀)))).bim.left x).trace =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ x := by
  have hu := BimCat.trace_left_of_unitary
    (cellPadV M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    (cellPadV_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    (cellPadV_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀) x
  have hd := BimCat.trace_dualObj_left (BimCat.cutObj (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀))
      (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))) x
  have hr := (BimCat.trace_cutObj_right (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀))
    (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))
    x).trans (M.toPair.trace_wire_cell O hV hp (by exact pL1) (l₀, r₀) x)
  exact hu.trans (hd.trans hr)

/-- The rank `|S| |T| / q` of the pads is nonzero. -/
theorem cellPadRank_ne : ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) ≠ 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
  obtain ⟨y⟩ := (inferInstance : Nonempty pair.leftSupport)
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos x.1).ne'
  have h1 : (pair.rightSupport.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x.1, x.2⟩)
  have h2 : (pair.leftSupport.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨y.1, y.2⟩)
  exact mul_ne_zero (mul_ne_zero h1 h2) (inv_ne_zero hq)

end SymPlGH.Evaluation.Odd.Record
