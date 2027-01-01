module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreSideRanges

@[expose] public section

attribute [local simp] Function.swap

/-!
# The maps of a shore are supported actual maps (Section 15 and Lemma 15.16)

Section 15 (an opened map is actual when it is a composite of openings of actual maps of the
palette that are natural for the passages of the reference, Lemma 13.19, with their adjoints; a supported actual map is
the restriction of an actual map to the ranges of actual orthogonal projections at its two ends), Lemma 15.16.

From the inputs of a side (`ShoreSideInputs`), the maps of its shore are range-actual for the ranges of its letters:

* the S-host: the passage `F(c^S) = (1 ⊗ F(s))(F(r) ⊗ 1)` through the host (`ShoreSideInputs.hostPassage`), the host
  map `s = (ι ⊗ jd) F(G)^*` (`ShoreSideInputs.hostMap`) and the S-host corner `c_p` of the descended probe
  (`ShoreSideInputs.hostCorner`), a composite of these, the splitting of the corner and their adjoints;
* the algebra `E_p = M Mᵛ`: its evaluation and unit (`ShoreSideInputs.endEv`, `ShoreSideInputs.endUnit`), the cut cap
  and cup
  of the wire scaled by `|S|^(∓1/2)`, its product and its actions;
* the descended probe `P = Mᵛ ⊗_(E_p) (D M)` as the range of the actual balancing projection
  (`ShoreSideInputs.rangeP`) with its splitting (`ShoreSideInputs.probeι`);
* the product and unit of `D = p calA`, the cut seed, the right action of `N` on `M` and its curry, the unit of `N` and
  the splitting `W = Np ⊗_A M` of the wire (`ShoreSideInputs.Dmul`, …, `ShoreSideInputs.wireSplit`);
* the genuine cup and cap of the wire through the unitary comparison of the genuine dual with `F(Wᵛ)`
  (`ShoreSideInputs.wire_cup`, `ShoreSideInputs.wire_cap`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} (σ : M.Side)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W)
  (pWv : CPass O.res V σ.Wv) (pN : CPass O.res V σ.N)

section CutDuals

/-- **The genuine evaluation of the cut wire is the opened cap read through the two cuts** (Lemma 15.16). -/
theorem sideCut_dualEv_comp :
    (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
        (σ.pos_idem O hV i) (σ.pos_star O hV i)).dualEv =
      (sideDualCut σ O hV hp i pW pWv ⊗ₘ BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
        (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i)) ≫
        carrierEv O.res hV hp σ.W σ.Wv σ.cap_hom pW pWv (passesCarrier_unitC O.res hV hp)
          (passesCarrier_tensor O.res hV hp _ _ pWv pW) := by
  rw [← BimCat.dualEv_conj (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i))
      (BimCat.cutι_iso _ _ _ _ _),
    ← dualCarrierHom_ev O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
        (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
        (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
        (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
        (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
        (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
        (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
        (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
        (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
        copy_snake_left copy_snake_right copy_cap_gram copy_cup_gram,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rfl

set_option maxHeartbeats 300000 in
/-- **The genuine coevaluation of the cut wire is the opened cup read through the two cuts** (Lemma 15.16). -/
theorem sideCut_dualCoev_comp :
    (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
        (σ.pos_idem O hV i) (σ.pos_star O hV i)).dualCoev =
      carrierCoev O.res hV hp σ.W σ.Wv σ.cup_hom pW pWv (passesCarrier_unitC O.res hV hp)
          (passesCarrier_tensor O.res hV hp _ _ pW pWv) ≫
        (BimCat.adj (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
          (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i)) ⊗ₘ
          BimCat.adj (sideDualCut σ O hV hp i pW pWv)) := by
  have hD := dualCarrierHom_iso O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv
    (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right
  have hC := dualCarrierHom_coev O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv
    (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right copy_cap_gram copy_cup_gram
  rw [← BimCat.dualCoev_conj (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i))
      (BimCat.cutι_iso _ _ _ _ _), ← hC, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp]
  congr 2
  rw [show sideDualCut σ O hV hp i pW pWv = BimCat.conjHom (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i)) ≫
      sideDualW σ O hV hp pW pWv from rfl, adj_comp_bim, reassoc_of% hD]

/-- The genuine cup of the wire is the adjoint of the opened cap read through the unitary dual (Section 15). -/
theorem sideWire_cup_eq :
    BimCat.bimMonoidalDagger.adjoint (carrierData O.res σ.W hV hp pW).letter.dualEv =
      BimCat.bimMonoidalDagger.adjoint (carrierEv O.res hV hp σ.W σ.Wv σ.cap_hom pW pWv
          (passesCarrier_unitC O.res hV hp)
          (passesCarrier_tensor O.res hV hp _ _ pWv pW)) ≫
        (BimCat.bimMonoidalDagger.adjoint (sideDualW σ O hV hp pW pWv) ▷ (carrierData O.res σ.W hV hp pW).letter) := by
  simp only [← dualCarrierHom_ev O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right copy_cap_gram copy_cup_gram,
    BimCat.bimMonoidalDagger.adjoint_comp, BimCat.bimMonoidalDagger.adjoint_whiskerRight]

/-- The genuine cap of the wire is the adjoint of the opened cup read through the unitary dual (Section 15). -/
theorem sideWire_cap_eq :
    BimCat.bimMonoidalDagger.adjoint (carrierData O.res σ.W hV hp pW).letter.dualCoev =
      ((carrierData O.res σ.W hV hp pW).letter ◁ sideDualW σ O hV hp pW pWv) ≫
        BimCat.bimMonoidalDagger.adjoint (carrierCoev O.res hV hp σ.W σ.Wv σ.cup_hom pW pWv
            (passesCarrier_unitC O.res hV hp)
          (passesCarrier_tensor O.res hV hp _ _ pW pWv)) := by
  have hD := dualCarrierHom_iso O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv
    (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right
  have hC := dualCarrierHom_coev O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv
    (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right copy_cap_gram copy_cup_gram
  have e : (carrierData O.res σ.W hV hp pW).letter.dualCoev =
      carrierCoev O.res hV hp σ.W σ.Wv σ.cup_hom pW pWv (passesCarrier_unitC O.res hV hp)
          (passesCarrier_tensor O.res hV hp _ _ pW pWv) ≫
        ((carrierData O.res σ.W hV hp pW).letter ◁
          BimCat.bimMonoidalDagger.adjoint (sideDualW σ O hV hp pW pWv)) := by
    rw [← hC, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    erw [hD]
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
  simp only [e, BimCat.bimMonoidalDagger.adjoint_comp, BimCat.bimMonoidalDagger.adjoint_whiskerLeft,
    BimCat.bimMonoidalDagger.adjoint_adjoint]

/-- The host map is the composite of the cut splittings, the tensor comparison and the adjoint chart. -/
theorem sideHostMap_eq :
    σ.shoreHostMap O hV hp i pD pA pW pWv =
      (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
          (σ.pos_idem O hV i) (σ.pos_star O hV i) ⊗ₘ sideDualCut σ O hV hp i pW pWv) ≫
        ((carrierTensorIso O.res σ.W σ.Wv hV hp pW pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv)).hom ≫
          BimCat.adj (carrierHom O.res hV hp σ.chart_hom (passesCarrier_tensor O.res hV hp _ _ pD pA)
            (passesCarrier_tensor O.res hV hp _ _ pW pWv))) := by
  show BimCat.hostS _ _ _ _ = _
  unfold BimCat.hostS BimCat.hostTau
  exact Category.assoc _ _ _

end CutDuals

variable {σ O hV hp i pD pA pW pWv pN} {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
  {hi : O.sort i = σ.s} (G : ShoreSideInputs σ O hV hp i pD pA pW pWv pN act₀ hi)

namespace ShoreSideInputs

/-! ### The S-host (Lemma 15.16) -/

/-- The inverse side host isomorphism is range actual. -/
theorem host_inv :
    RangeActual act₀ G.hostRange (rangeTensor act₀ G.rD G.rA) (sideHostIso σ O hV hp pD pA).inv :=
  RangeActual.rangeι _ _ _ _

/-- The side host isomorphism is range actual. -/
theorem host_hom :
    RangeActual act₀ (rangeTensor act₀ G.rD G.rA) G.hostRange (sideHostIso σ O hV hp pD pA).hom :=
  G.host_inv.adjoint.congr (adj_sideHostIso_inv σ O hV hp pD pA)

/-- **The S-host passage `F(c^S)` of `calA` through `Z` is actual** (Lemma 15.16). -/
theorem hostPassage :
    RangeActual act₀ (rangeTensor act₀ G.rD G.hostRange) (rangeTensor act₀ G.hostRange G.rD)
      (shostPassage σ.r_hom σ.s_hom σ.laws (σ.hostPasses O hV hp pD pA)).map := by
  rw [shostPassage_map]
  unfold conjPass hostPass
  exact (G.host_inv.whiskerLeft _).comp (((RangeActual.assoc_inv _ _ _).comp
      ((G.openedR.whiskerRight _).comp ((RangeActual.assoc_hom _ _ _).comp
      ((G.openedS.whiskerLeft _).comp (RangeActual.assoc_inv _ _ _))))).comp
      (G.host_hom.whiskerRight _))

/-- **The host map `s = (ι ⊗ jd) Φ F(G)^*` is actual** (Lemma 15.16). -/
theorem hostMap :
    RangeActual act₀ (rangeTensor act₀ G.rangeM G.rangeMd) G.hostRange (σ.shoreHostMap O hV hp i pD pA pW pWv) :=
  ((G.jM.tensor G.j_md).comp (G.chartAdj.comp G.host_hom)).congr (by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (sideHostMap_eq σ O hV hp i pD pA pW pWv).symm)

/-- **The S-host corner `c_p` of the descended probe is actual** (Lemma 15.16): the field `c` of the shore. -/
theorem hostCorner :
    RangeActual act₀ (rangeTensor act₀ (rangeTensor act₀ G.rangeM G.rangeMd) G.rangeD)
      (rangeTensor act₀ G.rangeD (rangeTensor act₀ G.rangeM G.rangeMd))
      (σ.shoreProbe O hV hp i pD pA pW pWv hi).c.map := by
  have hS : RangeActual act₀ (rangeTensor act₀ (rangeTensor act₀ G.rangeM G.rangeMd) G.rangeD)
      (rangeTensor act₀ G.hostRange G.rangeD)
      ((σ.shoreHost O hV hp i pD pA pW pWv hi).s ▷ (σ.shoreHost O hV hp i pD pA pW pWv hi).E) :=
    (G.hostMap.whiskerRight G.rangeD).congr (by rw [σ.shoreHost_s O hV hp i pD pA pW pWv hi]; rfl)
  have hK : RangeActual act₀ (rangeTensor act₀ G.hostRange G.rangeD) (rangeTensor act₀ G.hostRange G.rD)
      ((σ.shoreHost O hV hp i pD pA pW pWv hi).Z.obj ◁ (σ.shoreHost O hV hp i pD pA pW pWv hi).k) :=
    G.j_d.whiskerLeft G.hostRange
  have hC : RangeActual act₀ (rangeTensor act₀ G.hostRange G.rD) (rangeTensor act₀ G.rD G.hostRange)
      (σ.shoreHost O hV hp i pD pA pW pWv hi).c.map :=
    G.hostPassage.adjoint
  have hSd : RangeActual act₀ (rangeTensor act₀ G.rD G.hostRange)
      (rangeTensor act₀ G.rD (rangeTensor act₀ G.rangeM G.rangeMd))
      ((σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj ◁
        BimCat.bimMonoidalDagger.adjoint (σ.shoreHost O hV hp i pD pA pW pWv hi).s) :=
    (G.hostMap.adjoint.whiskerLeft G.rD).congr (by rw [σ.shoreHost_s O hV hp i pD pA pW pWv hi]; rfl)
  have hKd : RangeActual act₀ (rangeTensor act₀ G.rD (rangeTensor act₀ G.rangeM G.rangeMd))
      (rangeTensor act₀ G.rangeD (rangeTensor act₀ G.rangeM G.rangeMd))
      (BimCat.bimMonoidalDagger.adjoint (σ.shoreHost O hV hp i pD pA pW pWv hi).k ▷
        ((σ.shoreEnd O hV hp i pW).M ⊗ (σ.shoreEnd O hV hp i pW).Md)) :=
    G.j_d.adjoint.whiskerRight (rangeTensor act₀ G.rangeM G.rangeMd)
  exact (hS.comp (hK.comp (hC.comp (hSd.comp hKd)))).congr (ShoreHost.probe_c_map _ _ _ _ _ _ _).symm

/-! ### The algebra `E_p = M Mᵛ` (Lemma 15.16) -/

/-- **The evaluation `d = c⁻¹ ev` of `E_p` is actual** (Lemma 15.16): the cut cap of the wire. -/
theorem endEv :
    RangeActual act₀ (rangeTensor act₀ G.rangeMd G.rangeM) (rangeUnit act₀) (σ.shoreEnd O hV hp i pW).ev := by
  have h := ((G.j_md.tensor G.jM).comp G.ev).smul G.smul_scale_inv
  refine h.congr ?_
  show _ = (chartUnitScale (Fin q) σ.S)⁻¹ • (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i)).dualEv
  exact (congrArg (fun t => (chartUnitScale (Fin q) σ.S)⁻¹ • t) (sideCut_dualEv_comp σ O hV hp i pW pWv)).symm

/-- **The unit `c coev` of `E_p` is actual** (Lemma 15.16): the cut cup of the wire. -/
theorem endUnit :
    RangeActual act₀ (rangeUnit act₀) (rangeTensor act₀ G.rangeM G.rangeMd) (σ.shoreEnd O hV hp i pW).unit := by
  have h := (G.coev.comp (G.jM.adjoint.tensor G.j_md.adjoint)).smul G.smul_scale
  refine h.congr ?_
  show _ = chartUnitScale (Fin q) σ.S • (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i)).dualCoev
  exact (congrArg (fun t => chartUnitScale (Fin q) σ.S • t) (sideCut_dualCoev_comp σ O hV hp i pW pWv)).symm

/-- The product of `E_p = M Mᵛ` is actual (Lemma 15.16). -/
theorem endMul :
    RangeActual act₀ (rangeTensor act₀ (rangeTensor act₀ G.rangeM G.rangeMd) (rangeTensor act₀ G.rangeM G.rangeMd))
      (rangeTensor act₀ G.rangeM G.rangeMd) (σ.shoreEnd O hV hp i pW).mul := by
  unfold EndAlgebra.mul
  exact (RangeActual.assoc_hom G.rangeM G.rangeMd (rangeTensor act₀ G.rangeM G.rangeMd)).comp
    ((RangeActual.whiskerLeft G.rangeM (RangeActual.assoc_inv G.rangeMd G.rangeM G.rangeMd)).comp
      ((RangeActual.whiskerLeft G.rangeM (G.endEv.whiskerRight G.rangeMd)).comp
        (RangeActual.whiskerLeft G.rangeM (RangeActual.leftUnitor_hom G.rangeMd))))

/-- The action of `E_p` on the cut wire `M` is actual (Lemma 15.16). -/
theorem endWireAct :
    RangeActual act₀ (rangeTensor act₀ (rangeTensor act₀ G.rangeM G.rangeMd) G.rangeM) G.rangeM
      (σ.shoreEnd O hV hp i pW).wireAct := by
  unfold EndAlgebra.wireAct
  exact (RangeActual.assoc_hom G.rangeM G.rangeMd G.rangeM).comp
    ((RangeActual.whiskerLeft G.rangeM G.endEv).comp (RangeActual.rightUnitor_hom G.rangeM))

/-- The action of `E_p` on `D M` transported by the S-host is actual (Lemma 15.16). -/
theorem endTransportAct :
    RangeActual act₀ (rangeTensor act₀ (rangeTensor act₀ G.rangeM G.rangeMd) (rangeTensor act₀ G.rangeD G.rangeM))
      (rangeTensor act₀ G.rangeD G.rangeM)
      (DaggerModule.transportAct (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.host
        ((σ.shoreEnd O hV hp i pW).wireModule (σ.shoreEnd_laws O hV hp i pW hi) (σ.shoreEnd_snake O hV hp i pW))) := by
  have hc : RangeActual act₀ (rangeTensor act₀ (rangeTensor act₀ G.rangeM G.rangeMd) G.rangeD)
      (rangeTensor act₀ G.rangeD (rangeTensor act₀ G.rangeM G.rangeMd))
      (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.host.map :=
    G.hostCorner
  unfold DaggerModule.transportAct
  exact (RangeActual.assoc_inv (rangeTensor act₀ G.rangeM G.rangeMd) G.rangeD G.rangeM).comp
    ((hc.whiskerRight G.rangeM).comp
      ((RangeActual.assoc_hom G.rangeD (rangeTensor act₀ G.rangeM G.rangeMd) G.rangeM).comp
        (RangeActual.whiskerLeft G.rangeD G.endWireAct)))

/-- **The balancing projection of `Mᵛ ⊗_(E_p) (D M)` is actual** (Lemma 15.16). -/
theorem balancing :
    RangeActual act₀ (rangeTensor act₀ G.rangeMd (rangeTensor act₀ G.rangeD G.rangeM))
      (rangeTensor act₀ G.rangeMd (rangeTensor act₀ G.rangeD G.rangeM))
      (EndAlgebra.balancing (σ.shoreModule O hV hp i pD pA pW pWv hi)) :=
  (RangeActual.whiskerLeft G.rangeMd (RangeActual.leftUnitor_inv (rangeTensor act₀ G.rangeD G.rangeM))).comp
    ((RangeActual.whiskerLeft G.rangeMd ((G.endUnit.comp G.endMul.adjoint).whiskerRight
      (rangeTensor act₀ G.rangeD G.rangeM))).comp
    ((RangeActual.whiskerLeft G.rangeMd (RangeActual.assoc_hom (rangeTensor act₀ G.rangeM G.rangeMd)
      (rangeTensor act₀ G.rangeM G.rangeMd) (rangeTensor act₀ G.rangeD G.rangeM))).comp
    ((RangeActual.whiskerLeft G.rangeMd (RangeActual.assoc_hom G.rangeM G.rangeMd
      (rangeTensor act₀ (rangeTensor act₀ G.rangeM G.rangeMd) (rangeTensor act₀ G.rangeD G.rangeM)))).comp
    ((RangeActual.assoc_inv G.rangeMd G.rangeM (rangeTensor act₀ G.rangeMd
      (rangeTensor act₀ (rangeTensor act₀ G.rangeM G.rangeMd) (rangeTensor act₀ G.rangeD G.rangeM)))).comp
    ((G.endEv.whiskerRight (rangeTensor act₀ G.rangeMd
      (rangeTensor act₀ (rangeTensor act₀ G.rangeM G.rangeMd) (rangeTensor act₀ G.rangeD G.rangeM)))).comp
    ((RangeActual.leftUnitor_hom (rangeTensor act₀ G.rangeMd
      (rangeTensor act₀ (rangeTensor act₀ G.rangeM G.rangeMd) (rangeTensor act₀ G.rangeD G.rangeM)))).comp
      (RangeActual.whiskerLeft G.rangeMd G.endTransportAct)))))))

/-- **The descended probe `P = Mᵛ ⊗_(E_p) (D M)` as a range letter** (Section 15 and Lemma 15.16): the range of the
actual balancing projection. -/
abbrev rangeP : ReadWords.RangeLetterData act₀ (σ.shoreProbeObj O hV hp i pD pA pW pWv hi) :=
  rangeLetter_ofRangeActual _ (σ.shoreProbeι O hV hp i pD pA pW pWv hi) (BimCat.rangeι_iso _ _ _)
    (G.balancing.congr (BimCat.rangeι_range _ _ _).symm)

/-- **The splitting `ι` of the balancing projection is actual** (Lemma 15.16): the field `ι` of the shore. -/
theorem probeι :
    RangeActual act₀ G.rangeP (rangeTensor act₀ G.rangeMd (rangeTensor act₀ G.rangeD G.rangeM))
      (σ.shoreProbeι O hV hp i pD pA pW pWv hi) :=
  RangeActual.rangeι _ _ _ _

/-! ### The probe algebra, the seed and the actions (Lemma 15.16) -/

/-- **The unit of the descended probe algebra `D = p calA` is actual**: the field `Dunit` of the shore. -/
theorem Dunit :
    RangeActual act₀ (rangeUnit act₀) G.rangeD (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.unit :=
  G.cAunit.comp G.j_d.adjoint

/-- **The product of the descended probe algebra `D = p calA` is actual**: the field `Dmul` of the shore. -/
theorem Dmul :
    RangeActual act₀ (rangeTensor act₀ G.rangeD G.rangeD) G.rangeD
      (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.mul :=
  (G.j_d.whiskerRight _).comp ((G.j_d.whiskerLeft _).comp (G.cAmul.comp G.j_d.adjoint))

/-- **The cut seed `v ι^*` is actual** (Lemma 15.16): the field `v` of the shore. -/
theorem cutSeed :
    RangeActual act₀ (rangeUnit act₀) G.rangeM
      (σ.shoreSeed O hV hp pW ≫ BimCat.adj (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
        (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i))) :=
  G.seed.comp G.jM.adjoint

/-- **The right action of `N` on the cut wire is actual** (Lemma 15.16): the field `r` of the shore. -/
theorem cutAct :
    RangeActual act₀ (rangeTensor act₀ G.rangeM G.rN) G.rangeM (σ.shoreCutAct O hV hp i pW pN) :=
  (G.jM.whiskerRight _).comp (G.rightAct.comp G.jM.adjoint)

/-- **The splitting of the wire is actual** (Lemma 15.16, `W = Np ⊗_A M`): the field `W` of the shore. -/
theorem wireSplit :
    RangeActual act₀ G.rW (rangeTensor act₀ G.rN G.rangeM)
      (σ.shoreCW • BimCat.adj (MoritaWire.act (σ.shoreN O hV hp pN) (σ.shoreLamW O hV hp pW pN)
        (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
          (σ.pos_idem O hV i) (σ.pos_star O hV i)))) :=
  (((G.jM.whiskerLeft G.rN).comp G.leftAct).adjoint.smul G.smul_cw).congr rfl

/-- **The curry `φ = c_R j^*` of the right action is actual** (Lemma 15.16): the field `φ` of the shore. -/
theorem phi :
    RangeActual act₀ (rangeTensor act₀ G.rangeMd G.rangeM) G.rN
      (EndAlgebra.phiOf (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN) σ.shoreCR) := by
  have e : EndAlgebra.phiOf (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN) σ.shoreCR =
      σ.shoreCR • (((σ.shoreEnd O hV hp i pW).Md ◁
        BimCat.bimMonoidalDagger.adjoint (σ.shoreCutAct O hV hp i pW pN)) ≫ (α_ _ _ _).inv ≫
        ((σ.shoreEnd O hV hp i pW).ev ▷ (σ.shoreN O hV hp pN).obj) ≫ (λ_ _).hom) :=
    congrArg (σ.shoreCR • ·) (EndAlgebra.adjoint_jcurry (A := σ.shoreEnd O hV hp i pW)
      (N := σ.shoreN O hV hp pN) (r := σ.shoreCutAct O hV hp i pW pN))
  have h := ((G.cutAct.adjoint.whiskerLeft G.rangeMd).comp ((RangeActual.assoc_inv _ _ _).comp
    ((G.endEv.whiskerRight G.rN).comp (RangeActual.leftUnitor_hom _)))).smul (ScalarClosed.mul G.smul_scale G.smul_cw)
  exact h.congr e.symm

/-! ### The genuine cup and cap of the wire (Section 15 and Lemma 15.16) -/

/-- **The genuine cup of the wire is actual**: the opened cap read through the unitary dual. -/
theorem wire_cup :
    RangeActual act₀ (rangeUnit act₀) (rangeTensor act₀ G.rangeWd G.rW)
      (BimCat.bimMonoidalDagger.adjoint (carrierData O.res σ.W hV hp pW).letter.dualEv) :=
  (G.ev.adjoint.comp (G.j_wd.adjoint.whiskerRight G.rW)).congr
    (sideWire_cup_eq σ O hV hp pW pWv).symm

/-- **The genuine cap of the wire is actual**: the opened cup read through the unitary dual. -/
theorem wire_cap :
    RangeActual act₀ (rangeTensor act₀ G.rW G.rangeWd) (rangeUnit act₀)
      (BimCat.bimMonoidalDagger.adjoint (carrierData O.res σ.W hV hp pW).letter.dualCoev) :=
  ((G.j_wd.whiskerLeft G.rW).comp G.coev.adjoint).congr
    (sideWire_cap_eq σ O hV hp pW pWv).symm

end ShoreSideInputs

end SymPlGH.Evaluation.Odd.Record
