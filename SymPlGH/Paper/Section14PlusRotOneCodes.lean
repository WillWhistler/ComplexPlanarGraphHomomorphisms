module

public import SymPlGH.Paper.Section14PlusNaturalNames
public import SymPlGH.Paper.Section14PlusLiftContexts
public import SymPlGH.Paper.Section14PlusRotNoneLeaves
public import SymPlGH.Paper.Section14PlusRotTextTLeaves
public import SymPlGH.Paper.Section14PlusRotNodeSim
public import SymPlGH.Paper.Section14PlusInclusionAdjNatural
public import SymPlGH.Paper.Section14PlusRotFillBlocks
public import SymPlGH.Paper.Section14PlusRotStartHA

/-!
# The labels of the local tensors of the maps of rotated forms in the disc are the list `1` (proof of Lemma 14.36)

A variable of the disc of the root of the family with the seams keyed as a local tensor of a map of a rotated form
(`.rot i j none`) is an inclusion of a bank wire in its own orientation into the colour wires of a side, or the adjoint
of such an inclusion (`discRotNone_root'`, `rotNoneCoupon_kit`); both are natural at every lift
(`plusInclusion_liftNatural`, `plusInclusionAdj_liftNatural`). So on the support of the disc its label is the list `1`
(`plusNames_eq_one_of_liftNat`). No variable of the expansion has such a key (`textTrans_root`), so at a tuple read off
the support of the expansion its block is the slot block `fill z` there, which names the list `1` when the slots put
the list `1` there.

* `coordCoupon_of_leaf`: a variable leaf that is a local tensor sits at a coordinate carrying its coupon;
* `rotNoneCoupon_kit`: the local tensors of `RotNoneCoupon` at the kit are natural at every lift;
* `rotOne_of_fill`: **the labels of the variables `.rot i j none` of the disc are the list `1` on the named tuples where
  the labels of the disc are read**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

section Generic

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)

/-- **A variable leaf that is a local tensor sits at a coordinate carrying its coupon.** -/
theorem coordCoupon_of_leaf : ∀ (c : CExpr S) {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) → ∀ (m : ℕ) (k : Fin S.coupons),
      (plusVarLeaves c)[m]? = some (.occ k) → ∃ hm : m < ps.length, Expr.coordCoupon e ps[m] = some k
  | .occ k', u, v, e, ps, h, m, k, hl => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      rcases m with _ | m
      · simp only [plusVarLeaves, List.getElem?_cons_zero, Option.some.injEq, CExpr.occ.injEq] at hl
        subst hl
        exact ⟨by simp, rfl⟩
      · simp [plusVarLeaves] at hl
  | .read a, _, _, _, _, _, m, k, hl => by
      rcases m with _ | m <;> simp [plusVarLeaves] at hl
  | .table _ _ _, _, _, _, _, _, m, k, hl => by simp [plusVarLeaves] at hl
  | .identity _, _, _, _, _, _, m, k, hl => by simp [plusVarLeaves] at hl
  | .cup _, _, _, _, _, _, m, k, hl => by simp [plusVarLeaves] at hl
  | .cap _, _, _, _, _, _, m, k, hl => by simp [plusVarLeaves] at hl
  | .select ls, _, _, _, _, _, m, k, hl => by
      simp only [plusVarLeaves, List.getElem?_map, Option.map_eq_some_iff] at hl
      obtain ⟨a, -, ha⟩ := hl
      cases ha
  | .comp f g, u, w, e, ps, h, m, k, hl => by
      obtain ⟨v, ef, eg, pf, pg, hf, hg, rfl, rfl⟩ := cexpand_comp_inv h
      have hlf : (plusVarLeaves f).length = pf.length := by
        rw [← plusVarCount_eq_length, plusVarCount_expandVars X ws f hf]
      simp only [plusVarLeaves] at hl
      by_cases hmf : m < pf.length
      · rw [List.getElem?_append_left (by omega)] at hl
        obtain ⟨hm, hc⟩ := coordCoupon_of_leaf f hf m k hl
        have hlt := lt_of_expand hf pf[m] (List.getElem_mem hm)
        have hm' : m < (armCoords (Expr.arity ef) pf pg).length := by simp [armCoords]; omega
        refine ⟨hm', ?_⟩
        rw [getElem_armCoords_left hmf hm', coordCoupon_comp_left ef eg hlt, hc]
      · push Not at hmf
        rw [List.getElem?_append_right (by omega), hlf] at hl
        obtain ⟨hm, hc⟩ := coordCoupon_of_leaf g hg (m - pf.length) k hl
        have hm' : m < (armCoords (Expr.arity ef) pf pg).length := by simp [armCoords]; omega
        refine ⟨hm', ?_⟩
        rw [getElem_armCoords_right hmf hm', coordCoupon_comp_right ef eg, hc]
  | .tensor f g, u, v, e, ps, h, m, k, hl => by
      obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, rfl, hf, hg, he, rfl⟩ := cexpand_tensor_inv h
      cases he
      have hlf : (plusVarLeaves f).length = pf.length := by
        rw [← plusVarCount_eq_length, plusVarCount_expandVars X ws f hf]
      simp only [plusVarLeaves] at hl
      by_cases hmf : m < pf.length
      · rw [List.getElem?_append_left (by omega)] at hl
        obtain ⟨hm, hc⟩ := coordCoupon_of_leaf f hf m k hl
        have hlt := lt_of_expand hf pf[m] (List.getElem_mem hm)
        have hm' : m < (armCoords (Expr.arity ef) pf pg).length := by simp [armCoords]; omega
        refine ⟨hm', ?_⟩
        rw [getElem_armCoords_left hmf hm', coordCoupon_tensor_left ef eg hlt, hc]
      · push Not at hmf
        rw [List.getElem?_append_right (by omega), hlf] at hl
        obtain ⟨hm, hc⟩ := coordCoupon_of_leaf g hg (m - pf.length) k hl
        have hm' : m < (armCoords (Expr.arity ef) pf pg).length := by simp [armCoords]; omega
        refine ⟨hm', ?_⟩
        rw [getElem_armCoords_right hmf hm', coordCoupon_tensor_right ef eg, hc]

end Generic

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐋𝐍𝐤" => RouteLiftNat (plusCore X (routeTyping X) (kitExtra X B V))
  (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X (routeTyping X) (kitExtra X B V))
  (plusTwist X (routeTyping X) (kitExtra X B V))

/-- **The inclusions and their adjoints at wires spelled as dual currents are natural at every lift** at the kit. -/
theorem rotNoneCoupon_kit {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (hk : RotNoneCoupon (plusCatalogue X B V) k) : (𝐋𝐍𝐤) k := by
  obtain ⟨s, c, N, hw, hi | ha⟩ := hk
  · obtain ⟨hc, -⟩ := bankWireOwn_kit X B V hw (Or.inl (by rw [hi]; rfl))
    rw [hc] at hi
    exact plusInclusion_liftNatural X B V s c.1 hi
  · obtain ⟨hc, hb⟩ := bankWireOwn_kit X B V hw (Or.inr (by rw [ha]; rfl))
    rw [hc] at ha
    obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (plusCatalogue_inclusion_isSome X B V s hb)
    exact plusInclusionAdj_liftNatural X B V s c.1 hk₀ ha

end Kit

section Run

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r

/-- The keys of the disc of the node `root` of the family with the seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
  (plusTD_laws X (routeTyping X) (concExtra X))

/-- **No variable of the expansion has the key of a local tensor of a map of a rotated form.** -/
theorem keyVarMap_rot_none (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (v : Fin tD.ps.length) {i j : ℕ} {o : Option (ℕ × ℕ)}
    (hv : 𝐤𝐃[v.val]? = some (.rot i j o)) : keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = none := by
  unfold keyVarMap
  rw [hv]
  simp only
  refine dif_neg (fun hlt => ?_)
  cases hox : (PlusCatalogue.plusFrom (concreteCat X) r.program
      ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r))
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none with
  | none =>
      have hc : runText X Cp r = .identity ((concreteCat X).emptyAddr r.program, false) := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have h0 : t.ps.length = 0 := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc]; rfl
      omega
  | some x =>
      have hF := textTrans_root (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r)
        ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)) hox
      have hc : runText X Cp r = x := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have hlx : t.ps.length = (plusVarLeaves x).length := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc]
        exact plusVarCount_eq_length x
      have hlen := hF.length_eq
      unfold Record.textKeys at hlt
      have hlt' : _ < (plusVarLeaves x).length := hlx ▸ hlt
      have hlk : _ < _ := hlen ▸ hlt'
      have hk := List.getElem_idxOf hlk
      have hT := (List.forall₂_iff_get.mp hF).2 _ hlk hlt'
      simp only [List.get_eq_getElem] at hT
      rw [hk] at hT
      exact hT

set_option maxHeartbeats 2000000 in
/-- **The labels of the variables keyed as local tensors of maps of rotated forms are the list `1`** on the named
tuples where the labels of the disc are read (`PlusRelD`): on the support of the disc since these local tensors are
natural at every lift, and at the tuples read off the support of the expansion when the slots `fill z` at such a
variable form the block of the list `1`. -/
theorem rotOne_of_fill (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (hfill : ∀ (z : plusTextTupleOf t.hE) (v : Fin tD.ps.length) (i j : ℕ),
      𝐤𝐃[v.val]? = some (.rot i j none) →
        (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
            ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1) =
          some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v)) :
    ∀ (v : Fin tD.ps.length) (i j : ℕ), 𝐤𝐃[v.val]? = some (.rot i j none) →
      ∀ (y : plusTextTupleOf tD.hE)
        (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
        PlusRelD t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok y → PlusNames (runWs X Cp r) tD.hE y cz' →
          cz' v = textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1 := by
  intro v i j hv y cz' hy hn
  rcases hy with ⟨z, -, rfl⟩ | hy
  · -- a tuple read off the support of the expansion: the block at `v` is the block of the slots `fill z`
    have hκ := keyVarMap_rot_none cands root t tD v hv
    have hb : SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) ((keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok).tuple z) v =
        SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v := by
      funext a
      have hι : (keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok).ι (finSigmaFinEquiv ⟨v, a⟩) = none := by
        show keyPosMap t.hE tD.hE 𝐤𝐓 𝐤𝐃 _ = none
        unfold keyPosMap
        rw [Equiv.symm_apply_apply]
        simp only
        rw [hκ]
      exact PlusTextBridge.tuple_of_none (B := keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok) z hι
    have h1 : (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
        (cz' v) = some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v) := by
      rw [← hb]; exact hn v
    exact (𝐂𝐋).atomBlock_injective (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) _ _ _ _ h1
      (hfill z v i j hv)
  · -- a tuple of the support of the disc: the local tensor at `v` is natural at every lift
    have hF := discRotNone_root' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) cands root tD.Δ
      hroot
    have hlen : tD.ps.length = (plusVarLeaves (flatten (concreteCat X) r.program
        (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by
      rw [plusVarCount_expandVars _ _ _ tD.hE]
      exact plusVarCount_eq_length _
    have hvl : v.val < (plusVarLeaves (flatten (concreteCat X) r.program
        (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by omega
    have hvk : v.val < 𝐤𝐃.length := by rw [hF.length_eq]; exact hvl
    have hR := (List.forall₂_iff_get.mp hF).2 v.val hvk hvl
    simp only [List.get_eq_getElem] at hR
    have hkey : 𝐤𝐃[v.val] = .rot i j none := by
      rw [List.getElem?_eq_getElem hvk] at hv
      exact Option.some.inj hv
    obtain ⟨k, hk, hkn⟩ := hR i j hkey
    obtain ⟨hm, hc⟩ := coordCoupon_of_leaf _ _ _ tD.hE v.val k (List.getElem?_eq_some_iff.mpr ⟨hvl, hk⟩)
    exact plusNames_eq_one_of_liftNat tD.hE y cz' hy hn v hc
      (rotNoneCoupon_kit X (routeBlocks X) (routeBanks X) hkn)

set_option maxHeartbeats 2000000 in
/-- **The slots of the chosen blocks with the list `1` at the local tensors of the maps of rotated forms** form the
block of the list `1` there: the condition `hfill` of `rotOne_of_fill` for the slots `plusFillTuple` whose prescribed
codes are the code of `1` at the variables keyed `.rot i j none`. -/
theorem rotFill_plusFillTuple (cands : Bool → List Letter) {r : Record} (root : ℕ) (tD : PlusDiscText X Cp r)
    (hroot : tD.IsRoot' cands root) {Z : Type}
    (c₀ : Z → Fin tD.ps.length → Option (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))))
    (z₀ : Z → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)
    (hc₀ : ∀ z (v : Fin tD.ps.length) (i j : ℕ), 𝐤𝐃[v.val]? = some (.rot i j none) →
      c₀ z v = some (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1)) :
    ∀ (z : Z) (v : Fin tD.ps.length) (i j : ℕ), 𝐤𝐃[v.val]? = some (.rot i j none) →
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1) =
        some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (plusFillTuple tD.hE (c₀ z) (z₀ z)) v) := by
  intro z v i j hv
  have hF := discRotNone_root' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) cands root tD.Δ
    hroot
  have hlen : tD.ps.length = (plusVarLeaves (flatten (concreteCat X) r.program
      (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by
    rw [plusVarCount_expandVars _ _ _ tD.hE]
    exact plusVarCount_eq_length _
  have hvl : v.val < (plusVarLeaves (flatten (concreteCat X) r.program
      (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by omega
  have hvk : v.val < 𝐤𝐃.length := by rw [hF.length_eq]; exact hvl
  have hR := (List.forall₂_iff_get.mp hF).2 v.val hvk hvl
  simp only [List.get_eq_getElem] at hR
  have hkey : 𝐤𝐃[v.val] = .rot i j none := by
    rw [List.getElem?_eq_getElem hvk] at hv
    exact Option.some.inj hv
  obtain ⟨k, hk, -⟩ := hR i j hkey
  obtain ⟨hm, hc⟩ := coordCoupon_of_leaf _ _ _ tD.hE v.val k (List.getElem?_eq_some_iff.mpr ⟨hvl, hk⟩)
  have hmem := mem_couponLifts_of_coordCoupon (𝐓𝐋𝐔).σ 1 tD.E _ k hc
  have hk0 := (Expr.couponLifts_spec (𝐓𝐋𝐔).σ 1 tD.E _ hmem).2
  have hperm := liftKinds_perm_of_kindIdx (𝐓𝐋𝐔) 1 tD.E _ hk0
  have hshape : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 tD.E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex = .perm := by
    rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt]
    unfold LiftedLetters.liftKindAt
    rw [List.get_eq_getElem]
    have := List.getElem?_eq_some_iff.mp hperm
    convert this.2 using 2
    rfl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (kindBlocks_perm_one (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
      (plusTD_laws X (routeTyping X) (concExtra X)) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) hshape)
  rw [hb]
  unfold plusFillTuple
  exact congrArg some ((blocksOf_chosenTuple
    (w := fun v => (𝐂𝐋).kindWidth ((𝐓𝐋𝐔).liftKindAt 1 tD.E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex)
    (fun v => (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
      ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex)
    (c₀ z) (z₀ z) v).trans (chosenBlock_of_some _ _ _ (hc₀ z v i j hv) hb)).symm

set_option maxHeartbeats 2000000 in
/-- **At the tuple of `D` read off any tuple of `T`**, the labels of the variables keyed as local tensors of maps of
rotated forms are the list `1` when the slots `fill z` there form the block of the list `1`: no variable of `T` has
such a key, so the block there is that of `fill z`. -/
theorem rotOne_tuple (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop)
    (hfill : ∀ (z : plusTextTupleOf t.hE) (v : Fin tD.ps.length) (i j : ℕ),
      𝐤𝐃[v.val]? = some (.rot i j none) →
        (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
            ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1) =
          some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v))
    (z : plusTextTupleOf t.hE) (v : Fin tD.ps.length) (i j : ℕ) (hv : 𝐤𝐃[v.val]? = some (.rot i j none))
    (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
    (hn : PlusNames (runWs X Cp r) tD.hE ((keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok).tuple z) cz') :
    cz' v = textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1 := by
  have hκ := keyVarMap_rot_none cands root t tD v hv
  have hb : SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) ((keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok).tuple z) v =
      SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v := by
    funext a
    have hι : (keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok).ι (finSigmaFinEquiv ⟨v, a⟩) = none := by
      show keyPosMap t.hE tD.hE 𝐤𝐓 𝐤𝐃 _ = none
      unfold keyPosMap
      rw [Equiv.symm_apply_apply]
      simp only
      rw [hκ]
    exact PlusTextBridge.tuple_of_none (B := keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok) z hι
  have h1 : (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
      ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
      (cz' v) = some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v) := by
    rw [← hb]; exact hn v
  exact (𝐂𝐋).atomBlock_injective (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) _ _ _ _ h1
    (hfill z v i j hv)

end Run

end SymPlGH.Paper.Section14Record
