module

public import SymPlGH.Paper.Section15CentreCopyPass
public import SymPlGH.Paper.Section15CentreCutCounts
public import SymPlGH.Paper.Section15CentreSummandFaithful
public import SymPlGH.Paper.Section15SummandModuleRank
public import SymPlGH.Paper.Section15CentreBridgeExports
public import SymPlGH.Paper.Section15CentreReaderReal
public import SymPlGH.Paper.Section15CentreWireFinal
public import SymPlGH.Paper.Section15CentreSummandBalanced
public import SymPlGH.Paper.Section15CentreCornerAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.17(b) at the cell

At a corner `K` of the numbered centre-refined reference of the fine cut `c`, the summand states are the copies of
the centre of the refined cut:

* `FineCut.CentreCorner.summand_hvac`, `summand_hloop`: they lie in the vacuum and are fixed by the loops;
* `FineCut.CentreCorner.summand_hpass`: the host passes each literally;
* `FineCut.CentreCorner.centreF_trace`: the trace of the centre projection at the refined cut is `r' |Z|`;
* `FineCut.CentreCorner.summand_faithful`: `t ↦ l(t) v_j` is injective on the corner;
* `FineCut.CentreCorner.summand_hlines`: each numbered summand is a line over the corner (the trace count);
* `FineCut.CentreCorner.centreCutCopies`: **the facts of the copies at the refined cut**.

At the cell (`RNatCell.centreCut_jCutLawInputs_n_at`, `RNatCell.centreCut_gradesWithLoop_eq_at`), **Lemma 15.17(b)**:
the grades with a loop at a summand form a group, the same for every summand, of order the number `n` of the
comparison code.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

section States

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger Aw) Γ)

/-- The value of a state followed by a map of the host. -/
theorem hostStateVec_comp (s : 𝟙_ (BalObj Aw) ⟶ Hs.H) (f : Hs.H ⟶ Hs.H) :
    hostStateVec Hs (s ≫ f) = BimCat.mat (BalObj.hom f) * hostStateVec Hs s := by
  unfold hostStateVec
  rw [bal_mat_comp, Matrix.mul_assoc]

end States

/-- The trace of a map conjugated by an isomorphism. -/
theorem trace_mat_conj {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {M N : BimCat F}
    (e : M ≅ N) (f : N ⟶ N) : (BimCat.mat (e.hom ≫ f ≫ e.inv)).trace = (BimCat.mat f).trace := by
  rw [BimCat.mat_comp, BimCat.mat_comp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← BimCat.mat_comp, Iso.inv_hom_id,
    BimCat.mat_id, Matrix.one_mul]

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c) (hR : K.ReadersRealizable) (hbal : FineCut.SummandBalanced c)

/-- **The summand states lie in the vacuum of the refined cut.** -/
theorem summand_hvac (i : Fin (FineCut.centreWire c).z) :
    vacF (K.centreRefinedCut (K.realizable hR) hbal).W *
        hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
          ((K.centreRefinedCut (K.realizable hR) hbal).copy i) =
      hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
        ((K.centreRefinedCut (K.realizable hR) hbal).copy i) := by
  have he := (FineCut.carriedVacuum_data (K.realizable hR) K.hmin).e
  have key := K.summandState_fix hbal c.vacuum.V.e
    (nat_vacE K.bridge c.strands (K.realizable hR).projR (K.realizable hR).projL c.vacuum) c.opens_vacE i
    (FineCut.hvac_native c i)
  have h1 : vacF (K.centreRefinedCut (K.realizable hR) hbal).W *
      hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
        ((K.centreRefinedCut (K.realizable hR) hbal).copy i) =
      hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
        ((K.centreRefinedCut (K.realizable hR) hbal).copy i ≫ (K.centreRefinedCut (K.realizable hR) hbal).W.V.e) :=
    (hostStateVec_comp _ _ _).symm
  rw [h1]
  exact (congrArg (fun f => hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
    ((K.centreRefinedCut (K.realizable hR) hbal).copy i ≫ f)) he).trans
    (congrArg (hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host) key)

/-- **The summand states are fixed by the loop projection of the whole host** at the refined cut. -/
theorem summand_hloop (i : Fin (FineCut.centreWire c).z) :
    loopF (K.centreRefinedCut (K.realizable hR) hbal).W *
        hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
          ((K.centreRefinedCut (K.realizable hR) hbal).copy i) =
      hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
        ((K.centreRefinedCut (K.realizable hR) hbal).copy i) := by
  have he := FineCut.carried_loopProjH (K.realizable hR) K.hmin
  have key := K.summandState_fix hbal c.vacuum.whole.loopProjH
    (FineCut.carriedVacuum_data (K.realizable hR) K.hmin).nat_loopProjH c.opens_loop i (FineCut.hloop_native c i)
  have h1 : loopF (K.centreRefinedCut (K.realizable hR) hbal).W *
      hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
        ((K.centreRefinedCut (K.realizable hR) hbal).copy i) =
      hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
        ((K.centreRefinedCut (K.realizable hR) hbal).copy i ≫ (K.centreRefinedCut (K.realizable hR) hbal).W.whole.loopProjH) :=
    (hostStateVec_comp _ _ _).symm
  rw [h1]
  exact (congrArg (fun f => hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
    ((K.centreRefinedCut (K.realizable hR) hbal).copy i ≫ f)) he).trans
    (congrArg (hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host) key)

/-- **The host passes each summand state literally** at the refined cut (15.summandpass for `X = C`). -/
theorem summand_hpass (i : Fin (FineCut.centreWire c).z) :
    (λ_ (K.centreRefinedCut (K.realizable hR) hbal).Ks.hostObj).inv ≫
        ((K.centreRefinedCut (K.realizable hR) hbal).copy i ▷ (K.centreRefinedCut (K.realizable hR) hbal).Ks.hostObj) ≫
          (K.centreRefinedCut (K.realizable hR) hbal).Cr.hostCable =
      (ρ_ (K.centreRefinedCut (K.realizable hR) hbal).Ks.hostObj).inv ≫
        ((K.centreRefinedCut (K.realizable hR) hbal).Ks.hostObj ◁ (K.centreRefinedCut (K.realizable hR) hbal).copy i) := by
  have hC := carried_hostCable K.bridge c.crossings (K.realizable hR).mulR (K.realizable hR).unitR
    (K.realizable hR).projR (K.realizable hR).mulL (K.realizable hR).unitL (K.realizable hR).projL
    (K.realizable hR).tau (K.realizable hR).pass (FineCut.carried_scalar (K.realizable hR) K.hmin)
  obtain ⟨R', hR', hmat⟩ := K.bridge_word_mat c.crossings.toCutCrossingsCore.hostCable
    (nat_hostCable K.bridge c.crossings (K.realizable hR).pass) c.opens_hostCable
  exact K.summand_pass_of hbal i _ R' ((congrArg BalObj.hom hC).trans hR') hmat

include hR in
/-- The structure maps of the vacuum of the fine cut are realizable along the bridge of the corner. -/
theorem vacuum_nat : RangeCentre.BridgeNat K.bridge c.vacuum.V :=
  vacuum_bridgeNat K.bridge (K.realizable hR).mulR (K.realizable hR).unitR (K.realizable hR).projR
    (K.realizable hR).mulL (K.realizable hR).unitL (K.realizable hR).projL (K.realizable hR).tau
    (K.realizable hR).pass c.vacuum

/-- **The trace of the centre projection at the refined cut** is `r' |Z|`. -/
theorem centreF_trace :
    (centreF (K.centreRefinedCut (K.realizable hR) hbal).W).trace = ((K.r' * FineCut.zDim c : ℕ) : ℂ) := by
  have h := K.vacuum_nat hR
  have hnat := K.bridge.nat_comp h.e (bridge_nat_sepMorW K.bridge h.mul h.unit h.self)
  have heq : (FineCut.carriedVacuum (K.realizable hR) K.hmin).V.e ≫
      sepMorW (BalObj.monoidalDagger (openedLetters K.letters)) (FineCut.carriedVacuum (K.realizable hR) K.hmin).V.mul
        (FineCut.carriedVacuum (K.realizable hR) K.hmin).V.unit (FineCut.carriedVacuum (K.realizable hR) K.hmin).V.self =
      K.bridge.map _ hnat := by
    change (RangeCentre.carried h).e ≫ sepMorW (BalObj.monoidalDagger (openedLetters K.letters))
      (RangeCentre.carried h).mul (RangeCentre.carried h).unit (RangeCentre.carried h).self = _
    rw [RangeCentre.carried_sepMorW h, RangeCentre.carried_e]
    exact (K.bridge.map_comp _ _ _).symm
  obtain ⟨Rm, hRm, hmat⟩ := K.bridge_host_mat _ hnat (c.opens_vacE.comp (FineCut.opens_Z c))
  have hii : BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom *
      BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv = 1 := by
    rw [← BimCat.mat_comp, Iso.inv_hom_id, BimCat.mat_id]
  have htr : (BimCat.mat Rm).trace = ((1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ
      PassedCarrier.mat (c.cVacE ≫ FineCut.cZ c)).trace := by
    rw [hmat]
    rfl
  have hZ : PassedCarrier.mat (c.cVacE ≫ FineCut.cZ c) = FineCut.natZ c := FineCut.natZ_natE c
  have hz : (FineCut.natZ c).trace = (FineCut.zDim c : ℂ) := by
    rw [← FineCut.zEmb_proj c, Matrix.trace_mul_comm, FineCut.zEmb_iso c, Matrix.trace_one, Fintype.card_fin]
  change (BimCat.mat (BalObj.hom ((FineCut.carriedVacuum (K.realizable hR) K.hmin).V.e ≫
      sepMorW (BalObj.monoidalDagger (openedLetters K.letters)) (FineCut.carriedVacuum (K.realizable hR) K.hmin).V.mul
        (FineCut.carriedVacuum (K.realizable hR) K.hmin).V.unit
        (FineCut.carriedVacuum (K.realizable hR) K.hmin).V.self))).trace = _
  rw [heq, hRm]
  refine (trace_mat_conj _ Rm).trans ?_
  rw [htr, Matrix.trace_kronecker, hZ, Matrix.trace_one, Fintype.card_fin]
  push_cast
  congr 1

/-- **The left action of the corner on a summand unit is faithful.** -/
theorem summand_faithful (j : Fin (FineCut.centreWire c).z) (t : cornerAlg K.hV)
    (ht : (K.centreRefinedCut (K.realizable hR) hbal).Ks.host.H.bo.bim.left t *
      hostStateVec (K.centreRefinedCut (K.realizable hR) hbal).Ks.host
        ((K.centreRefinedCut (K.realizable hR) hbal).copy j) = 0) : t = 0 := by
  have ht' : (BimCat.tensorObj (K.letters true).letter (K.letters false).letter).bim.left t *
      (BimCat.mat (BalObj.hom (FineCut.summandState K.hV K.hp K.passing.pass hbal j)) *
        refOne (cornerRefFrobenius K.hV)) = 0 := ht
  have hv : BimCat.mat (BalObj.hom (FineCut.summandState K.hV K.hp K.passing.pass hbal j)) *
      refOne (cornerRefFrobenius K.hV) =
      BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv * FineCentreWire.cornerColumn (FineCut.numberedSummand K.hV K.hp K.passing.pass j) :=
    FineCentreWire.columnState_refOne (FineCut.numberedSummand_balanced K.hV K.hp K.passing.pass hbal j)
  have hl : (BimCat.tensorObj (K.letters true).letter (K.letters false).letter).bim.left t * BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv =
      BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv * K.host.letter.bim.left t := ((FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv.left_comm t).symm
  have hii : BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom * BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv = 1 := by
    rw [← BimCat.mat_comp, Iso.inv_hom_id, BimCat.mat_id]
  have h1 : K.host.letter.bim.left t *
      FineCentreWire.cornerColumn (FineCut.numberedSummand K.hV K.hp K.passing.pass j) = 0 := by
    have e : BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom * ((BimCat.tensorObj (K.letters true).letter (K.letters false).letter).bim.left t *
        (BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv * FineCentreWire.cornerColumn (FineCut.numberedSummand K.hV K.hp K.passing.pass j))) = 0 := by
      rw [← hv, ht', Matrix.mul_zero]
    rw [← Matrix.mul_assoc _ (BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv), hl, Matrix.mul_assoc, ← Matrix.mul_assoc (BimCat.mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom),
      hii, Matrix.one_mul] at e
    exact e
  have hpre : K.V'ᴴ * (Supported.pre t : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ) * K.V' =
      (t : Matrix (Fin K.r') (Fin K.r') ℂ) := by
    conv_rhs => rw [← Supported.pre_spec t]
    rfl
  have h3 : ((t : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
      ((K.V' ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ))ᴴ *
        (((FineCut.centreWire c).refNumberingᴴ ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) * (FineCut.centreWire c).summandCol j)) = 0 := by
    rw [← hpre]
    exact h1
  -- the Gram of the embedding of the centre
  let κ : ℂ := (c.vacuum.k : ℂ) * ((Real.sqrt (FineCut.vacBlocks c).dB : ℝ) : ℂ)
  have hκ : κ ≠ 0 := FineCut.embScale_ne_zero c
  have hs : (FineCut.centreWire c).towerData.embᴴ * (FineCut.centreWire c).towerData.emb = (star κ * κ) • (1 : Matrix _ _ ℂ) := by
    change (κ • FineCut.zEmb c)ᴴ * (κ • FineCut.zEmb c) = _
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, FineCut.zEmb_iso c, smul_smul]
    rfl
  have hs0 : star κ * κ ≠ 0 := mul_ne_zero (star_ne_zero.mpr hκ) hκ
  let ω : Matrix Unit (FineCut.centreWire c).host.Y ℂ := ((FineCut.centreWire c).towerData.emb * (FineCut.centreWire c).towerData.E₀.ηN)ᴴ
  have hc : ((1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ) ⊗ₖ ω) * (FineCut.centreWire c).summandCol j =
      (star κ * κ) • Matrix.of fun (p : (FineCut.centreWire c).centreRef.X × Unit) (_ : Unit) => (FineCut.centreWire c).centreRef.η p.1 () := by
    ext ⟨x, u⟩ ⟨⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · have e := CentreTowerData.summand_counit hs (FineCut.centreWire c).z j x
      simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, ω, conjTranspose_apply]
      exact e
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun h _ => ?_
      simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hx']
    · simp
  let M : Matrix (Fin K.r') (FineCut.centreWire c).centreRef.X ℂ := (t : Matrix (Fin K.r') (Fin K.r') ℂ) * K.V'ᴴ * (FineCut.centreWire c).refNumberingᴴ
  have h4 : (M ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (((1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ) ⊗ₖ ω) *
      (FineCut.centreWire c).summandCol j) = 0 := by
    have e := congrArg (((1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ ω) * ·) h3
    simp only [Matrix.mul_zero] at e
    rw [← e, conjTranspose_kronecker, conjTranspose_one]
    simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rfl
  rw [hc, Matrix.mul_smul] at h4
  have h5 : M * (FineCut.centreWire c).centreRef.η = 0 := by
    ext a u
    have e := congrFun (congrFun h4 (a, ())) ()
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, mul_eq_zero, hs0, false_or] at e
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Fintype.univ_punit, Finset.sum_singleton,
      ite_true, mul_one] at e
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact e
  have hinj := (cornerAlg_bijective (laws := (FineCut.centreWire c).centreChain.laws) (hp := K.hp) (hV := K.hV)).1
  apply hinj
  change (t : Matrix (Fin K.r') (Fin K.r') ℂ) *ᵥ (K.V'ᴴ *ᵥ fun i => ((FineCut.centreWire c).refNumberingᴴ * (FineCut.centreWire c).centreRef.η) i ()) =
    ((0 : cornerAlg K.hV) : Matrix (Fin K.r') (Fin K.r') ℂ) *ᵥ _
  rw [ZeroMemClass.coe_zero, Matrix.zero_mulVec]
  have e : (t : Matrix (Fin K.r') (Fin K.r') ℂ) *ᵥ (K.V'ᴴ *ᵥ fun i => ((FineCut.centreWire c).refNumberingᴴ * (FineCut.centreWire c).centreRef.η) i ()) =
      fun a => (M * (FineCut.centreWire c).centreRef.η) a () := by
    rw [← FineCentreWire.mulVec_col, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, FineCentreWire.mulVec_col]
  rw [e, h5]
  rfl

/-- **The trace count at the refined cut**: the trace of the centre projection is the dimension of the module
spanned over the corner by the summand units. -/
theorem summand_traceCount :
    TraceCountC (K.centreRefinedCut (K.realizable hR) hbal).W (K.centreRefinedCut (K.realizable hR) hbal).copy := by
  have h2 := finrank_summandModule (K.centreRefinedCut (K.realizable hR) hbal).hostLaws
    (K.centreRefinedCut (K.realizable hR) hbal).hostStd (fun i p => K.summand_hnat hR hbal i p)
    (K.summand_hvac hR hbal) (K.summand_hloop hR hbal)
    (summand_hvv hbal (FineCut.centreWireRelations c) (FineCut.CentreCorner.hostMulReading K hR))
    (fun j t ht => K.summand_faithful hR hbal j t ht)
  have hk : (cornerRefFrobenius K.hV).k = K.r' :=
    cornerRefFrobenius_k (laws := (FineCut.centreWire c).centreChain.laws) (hp := K.hp)
  unfold TraceCountC
  refine (K.centreF_trace hR hbal).trans ?_
  have h4 : K.r' * FineCut.zDim c = (FineCut.centreWire c).z * (cornerRefFrobenius K.hV).k := by
    rw [hk, mul_comm]
    rfl
  exact congrArg (fun n : ℕ => (n : ℂ)) (h4.trans h2.symm)

/-- **Each numbered summand of the centre is a line over the corner** at the refined cut. -/
theorem summand_hlines :
    CentreLinesC (K.centreRefinedCut (K.realizable hR) hbal).W (K.centreRefinedCut (K.realizable hR) hbal).copy :=
  centreLines_of_traceCount (K.centreRefinedCut (K.realizable hR) hbal).hostLaws
    (K.centreRefinedCut (K.realizable hR) hbal).hostStd (fun i p => K.summand_hnat hR hbal i p)
    (K.summand_hvac hR hbal) (K.summand_hloop hR hbal)
    (summand_hvv hbal (FineCut.centreWireRelations c) (FineCut.CentreCorner.hostMulReading K hR))
    (K.summand_traceCount hR hbal)

/-- **The facts of the copies of the centre at the refined cut** (Lemma 15.17(b), step 15.p.4). -/
theorem centreCutCopies : CentreCutCopies K (K.realizable hR) hbal where
  hnat i p := K.summand_hnat hR hbal i p
  hvac := K.summand_hvac hR hbal
  hloop := K.summand_hloop hR hbal
  hvv := summand_hvv hbal (FineCut.centreWireRelations c) (FineCut.CentreCorner.hostMulReading K hR)
  hv1 := summand_hv1 hbal (FineCut.centreWireRelations c) (FineCut.CentreCorner.hostUnitReading K hR)
  hlines := K.summand_hlines hR hbal
  hpass := K.summand_hpass hR hbal

end FineCut.CentreCorner

/-! ### The corner at a component -/

namespace CentreTowerData

theorem stage_nonempty (D : CentreTowerData) [Nonempty D.X₀] : ∀ n, Nonempty (D.stage n).X
  | 0 => by change Nonempty D.X₀; infer_instance
  | n + 1 => by
    haveI := stage_nonempty D n
    haveI : Nonempty D.N := D.nonempty
    change Nonempty ((D.stage n).X × D.N)
    infer_instance

end CentreTowerData

/-- The reference of a component has a coordinate. -/
theorem FineCut.ref_nonempty (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) : Nonempty (Fin c.k) := by
  by_contra hk
  have hk0 : c.k = 0 := by
    by_contra h
    exact hk ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
  have hr : 0 < c.r := by
    have h := c.hk
    by_contra h0
    have hr0 : c.r = 0 := by omega
    have hsub : Subsingleton (cornerAlg c.hV) := by
      constructor
      intro x y
      apply Subtype.ext
      ext i j
      exact (Fin.cast hr0 i).elim0
    have := Module.finrank_eq_card_basis (cornerRefFrobenius c.hV).basis
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_fin] at this
    omega
  have e := congrFun (congrFun c.hV.iso ⟨0, hr⟩) ⟨0, hr⟩
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
  have : (Finset.univ : Finset (Fin c.k)) = ∅ := by
    ext x
    exact (Fin.cast hk0 x).elim0
  rw [this, Finset.sum_empty] at e
  exact zero_ne_one e

instance FineCut.centreWire_host_nonempty (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    Nonempty (FineCut.centreWire c).host.Y := by
  haveI := d.nonempty true
  haveI := d.nonempty false
  change Nonempty (FineProbeLabel S T true × FineProbeLabel S T false)
  infer_instance

instance FineCut.centreWire_ref_nonempty (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    Nonempty (FineCut.centreWire c).centreRef.X := by
  haveI : Nonempty (FineCut.centreWire c).towerData.X₀ := FineCut.ref_nonempty c
  exact CentreTowerData.stage_nonempty _ _

/-- **The corner of the numbered centre-refined reference at a component.** -/
abbrev FineCut.centreCornerAt (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) : FineCut.CentreCorner c :=
  FineCut.centreCorner (FineCut.centreWireRelations c) (FineCut.centreCornerRelationsAt c)

/-- **The facts of the copies of the centre at the corner of a component.** -/
theorem FineCut.centreCutCopiesAt (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    CentreCutCopies (FineCut.centreCornerAt c) ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))
      (FineCut.summandBalanced c) :=
  (FineCut.centreCornerAt c).centreCutCopies (FineCut.readersRealizable _) (FineCut.summandBalanced c)

/-! ### Lemma 15.17(b) at the cell -/

namespace RNatCell

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

/-- **Lemma 15.17(b)**: at the cut of the cell refined by the numbered centre, the grades with a loop at a summand
form a group `Γ_a`, the same for every summand, and the number of the comparison code is its order,
`n = |Γ_a|`. -/
theorem lemma_15_13_b (a b : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r) :
    gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) a =
      gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) b ∧
    (Yc.jCutLawInputsOf.n : ℂ) = ((Finset.univ.filter fun g =>
      LoopSystem.loopSpace (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut))
        ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
          ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
          (FineCut.summandBalanced Yc.jFineCut)).loopAlg a g ≠ ⊥).card : ℂ) :=
  ⟨centreCut_gradesWithLoop_eq Yc (FineCut.centreCutCopiesAt Yc.jFineCut) a b,
    centreCut_jCutLawInputs_n Yc (FineCut.centreCutCopiesAt Yc.jFineCut) a⟩

end RNatCell

end SymPlGH.Paper.Section15
