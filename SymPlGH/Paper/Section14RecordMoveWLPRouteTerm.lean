module

public import SymPlGH.Paper.Section14RecordMoveWLPRouteEmission
public import SymPlGH.Paper.Section14RecordMoveWLPPetalTerm
public import SymPlGH.Paper.Section14RecordMoveWLPConcreteOps
public import SymPlGH.Paper.Section14RecordMoveWLPLeafStage
public import SymPlGH.Paper.Section14RecordMoveWLPBigonReadDenotes
public import SymPlGH.Paper.Section14RecordMoveWLPBudget
public import SymPlGH.Paper.Section14RecordMoveWLPRouteValue
public import SymPlGH.Paper.Section14RecordMoveShadedApplies

/-!
# The move for the term of the aligned bigon at the matrix of the datum (Lemma 14.11, Lemma 14.23)

When the record describes the stripped state with the data of the move for the bare plan, the term of the aligned
form of the bigon (`routeLeafTerm`) has its vacua in the banks, its map generated on the string of the petal, and its
state is read by the petal at its valid index lists (`wlp_route_aligned`). So the move on records for this term
applies, and the record after it describes the state after the move for the term; this state has the invariant of the
open induction and the value of the state, the record keeps the invariants between the stages, its forms are sound
and it stays within the printed increments of the term (`wlp_route_term`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14OpenUnmarked

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) c)
  {pl : LeafPlan Dt} (dat : LeafData (kit (routeBlocks X)) (routeBlocks X).decs c pl)

include inv dat in
/-- **The term of the aligned bigon** has its vacua in the banks and its map generated on the string of the petal,
and the petal reads its state at its valid index lists, read from the cut just before the stack of `P_i`. -/
theorem wlp_route_aligned (PL : PassLaws (kit (routeBlocks X)) (routeBlocks X).letters) (hsup : Supply c.ltr)
    {ds : List Dt} (hp : c.pieces = [.face ds]) {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hD : DenotesE (kit (routeBlocks X)) (recordKit X rk) r nm e c.strip)
    (hI : StageInv (recordKit X rk) (routeBlocks X).letters r) (hFS : r.FormsSound (recordKit X rk) (kit (routeBlocks X)))
    (hT : LeafTrees r (e pl.d).val) {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val)) = some (U, cz, th))
    (hFU : LeafFaces r (e pl.d).val U) (hdout : (e pl.d).val ∉ r.outerDarts) :
    (∀ M ∈ (routeLeafTerm X rk r (e pl.d).val).B, (routeBanks X).bank true M) ∧
      (∀ M ∈ (routeLeafTerm X rk r (e pl.d).val).A, (routeBanks X).bank false M) ∧
      genMap (routeBlocks X) (routeLeafTerm X rk r (e pl.d).val).word
        (WordNode.dualWord (Decision.Even.Open.stackWord pl.ps) ++ intervalWord (kit (routeBlocks X)) (c.lpInterval pl))
        (routeLeafTerm X rk r (e pl.d).val).J ∧
      ∀ w ∈ c.whites, w.ds = [c.lpR₂ pl, pl.d] → ∀ l,
        Valid (recordKit X rk).A.dim ((itemLegs (c.strip.deco.reading [c.lpR₂ pl, pl.d])).map c.ltr) l →
          c.lpTermMap (kit (routeBlocks X)) (routeBanks X).vac pl (routeLeafTerm X rk r (e pl.d).val) l = w.R l := by
  set i := (e pl.d).val with hidef
  obtain ⟨hU, -, -⟩ := wlp_bigon_state_legs inv dat e hD hI hT hs hFU hdout
  obtain ⟨A, hFR, hAP⟩ := wlp_bigon_reading inv dat e hD hI hT hs hFU hdout
  obtain ⟨hl₁, -⟩ := wlp_bigon_nodes inv dat e hD hI hT hs hFU hdout
  have hW := wlp_word_align inv dat e hD hI hT hs hFU hdout hsup hp
  have hFU' : LeafFaces r i (r.leafU i) := by rw [hU]; exact hFU
  have hP := leafForms_of ((formsSound_iff _ _ r).mp hFS).2 hFU'
  have hfm : r.bigonForm i ∈ r.forms := hP.bigonMem
  have hf : r.FormSoundAt (recordKit X rk) (kit (routeBlocks X)) (r.bigonForm i) :=
    ((formsSound_iff _ _ r).mp hFS).1 _ hfm
  have hbank : ∀ s b, (recordKit X rk).bank s ((recordKit X rk).wire b) ↔ routeBank X s b := fun s b =>
    ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  have hR : OptBank (routeBank X) true (r.bigonForm i).right := fun b hb =>
    (hbank true b).mp ((hI.formsInBanks _ hfm).1 b hb)
  have hL : OptBank (routeBank X) false (r.bigonForm i).left := fun b hb =>
    (hbank false b).mp ((hI.formsInBanks _ hfm).2 b hb)
  have hgen : routeGen X (nodeValue (recordKit X rk) r (r.bigonForm i).map) := hI.formsGen _ hfm
  have hg : WlpGood r := ⟨hI.backward, hI.exprsBelow⟩
  have hQ := onWord_itemsString_lt hI.programOn _ hl₁
  set F := r.faceWith i with hFdef
  have hv : (nodeValue (recordKit X rk) r (r.bigonForm i).node).tgt =
      itemsString r.program ((r.bigonPre i).map r.wlpItemPair) ++ A.flatMap r.itemWord := by
    rw [bigonForm_node, hI.contentWord F hFU.bigon.1, hFR, List.flatMap_append, itemsString_wlpItemPair]
  have hJ : (nodeValue (recordKit X rk) r (r.bigonForm i).map).tgt =
      itemsString r.program ((r.bigonPre i).map r.wlpItemPair) ++ A.flatMap r.itemWord := by
    rw [← hv]
    obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems _ hfm
    obtain ⟨s₁, t₁, e₁, -, w₁, -⟩ := hI.typed _ hf.1
    obtain ⟨s₂, t₂, e₂, -, w₂, -⟩ := hI.typed _ hf.2.1
    rw [h₁] at e₁; rw [h₂] at e₂
    simp only [Option.some.injEq, Prod.mk.injEq] at e₁ e₂
    rw [← w₁, ← w₂, ← e₁.2, ← e₂.2]
  set Pu := itemsString r.program ((leafNear (r.leafU i)).map r.wlpItemPair) with hPudef
  set Y := itemsString r.program (((r.leafInterval i).flatMap (fun t => t.2.ritems)).map r.wlpItemPair) with hYdef
  have hRY : A.flatMap r.itemWord ++ itemsString r.program ((r.bigonPre i).map r.wlpItemPair) = Pu ++ Y := by
    rw [itemsString_wlpItemPair, ← List.flatMap_append, hAP, List.flatMap_append, hPudef, hYdef,
      itemsString_wlpItemPair, itemsString_wlpItemPair]
  have hMC : MapClosure (recordKit X rk).A.dim (routeBlocks X).letters (routeGen X) := by
    rw [recordKit_dim X rk]; exact routeGen_mapClosure X (routeBlocks X).letters
  obtain ⟨aS, aR, aL, aG, aJt, aNt, -, -⟩ := leafAligned_spec (recordKit_detachedLocal X rk) (recordKit_dim X rk) PL
    (routeFormOps X rk) hMC (fun s b h => routeBank_letters h) hg hf hR hL hgen hl₁ hv hJ hQ hRY
  obtain ⟨-, -, -, -, aAg, -⟩ := wlpRotStep_sound (recordKit_detachedLocal X rk) (recordKit_dim X rk) PL
    (routeFormOps X rk) hMC (fun s b h => routeBank_letters h) hg hf hR hL _ hl₁ hv hJ hQ hgen
  set f₁ := (r.leafAligned (routeFormOps X rk) i).2 with hf₁
  set s₁ := (r.leafAligned (routeFormOps X rk) i).1 with hs₁
  set τ := routeLeafTerm X rk r i with hτ
  set Jv := nodeValue (recordKit X rk) s₁ f₁.map with hJdef
  have hτB : τ.B = f₁.right.map (recordKit X rk).wire := rfl
  have hτA : τ.A = f₁.left.map (recordKit X rk).wire := rfl
  have hτJ : τ.J = Jv.f := rfl
  have hword : τ.word = Jv.src := by
    rw [hJdef, aS.2.2.1, (vacBaseOf_shape (routeFormOps X rk) aR aL).2]
    simp only [NFTerm.word, hτB, hτA, option_toList_map, RecordKit.baseWordOf]
  refine ⟨fun M hM => ?_, fun M hM => ?_, ?_, ?_⟩
  · rw [hτB] at hM
    obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hM
    exact ⟨rfl, aR b hb⟩
  · rw [hτA] at hM
    obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hM
    exact ⟨rfl, aL b hb⟩
  · rw [hword, hτJ, ← hW, ← aJt]; exact aG
  · have hag : (nodeValue (recordKit X rk) s₁ f₁.node).Agree (NVal.rotateOut
        (itemsString r.program ((r.bigonPre i).map r.wlpItemPair)).length
        (nodeValue (recordKit X rk) r (r.faceWith i).2.2)) := by
      rw [← bigonForm_node]; exact aAg
    exact wlp_petal_term inv dat e hD hI hT hs hFU hdout (recordKit_dim X rk) aS
      (fun N _ => recordKit_baseIsVac N) (fun N _ => recordKit_baseIsVac N) hag (aNt.trans hW)

variable {c₀ : OState Dt}
  (hc₀ : OpenInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) c₀)
  {pl₀ : LeafPlan Dt} (dat₀ : LeafData (kit (routeBlocks X)) (routeBlocks X).decs c₀ pl₀)
  (movec : LeafAt c₀.S c₀.OuterP c₀.markedP pl₀.d)

include hc₀ dat₀ in
/-- **The move for the term of the aligned bigon on records** (Lemma 14.11, Lemma 14.23): for a state with the data
of the move for the bare plan, described with its marks made trivial by a record with the cleared shape at the leaf,
the move on records applies; for some new names `n` of the decoder, the state after the move for the term with the
data `routeLeafData` has the invariant of the open induction and the value of the state, the record after the move
describes it with its marks made trivial, keeps the invariants between the stages, its forms are sound, and it stays
within the printed increments of the term. -/
theorem wlp_route_term (W : RouteWireSystem X) {ds : List Dt} (hp : c₀.pieces = [.face ds]) {r : Record}
    {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hD : DenotesE (kit (routeBlocks X)) (recordKit X rk) r nm e c₀.strip)
    (hI : StageInv (recordKit X rk) (routeBlocks X).letters r)
    (hFS : r.FormsSound (recordKit X rk) (kit (routeBlocks X))) (hS : LeafShape r (e pl₀.d).val)
    (hsp : ∃ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl₀.d).val)) = some (U, cz, th))
    (htail : ∀ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl₀.d).val)) = some (U, cz, th) →
      th.NoEquality ∧ (0 < th.leaves ∨ th = .nil))
    {lam : ℕ} (hX : r.treeCrossings ≤ 4 * lam) (hro : r.treeReadouts ≤ lam) :
    ∃ r', wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) r
        (e pl₀.d).val = some r' ∧
      ∃ n : List ℕ,
        OpenInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X))
          (c₀.lpTermNextWith (kit (routeBlocks X)) (routeBanks X).vac pl₀ (routeLeafTerm X rk r (e pl₀.d).val)
            (routeLeafData X rk r (e pl₀.d).val n) movec) ∧
        (∀ m₁ m₂, c₀.value (kit (routeBlocks X)) m₁ m₂ =
          (c₀.lpTermNextWith (kit (routeBlocks X)) (routeBanks X).vac pl₀ (routeLeafTerm X rk r (e pl₀.d).val)
            (routeLeafData X rk r (e pl₀.d).val n) movec).value (kit (routeBlocks X)) m₁ m₂) ∧
        (∃ (nm' : Naming) (e' : (movec.cut c₀.C).Dart ≃ Fin r'.graph.count),
          DenotesE (kit (routeBlocks X)) (recordKit X rk) r' nm' e'
            (c₀.lpTermNextWith (kit (routeBlocks X)) (routeBanks X).vac pl₀ (routeLeafTerm X rk r (e pl₀.d).val)
              (routeLeafData X rk r (e pl₀.d).val n) movec).strip) ∧
        StageInv (recordKit X rk) (routeBlocks X).letters r' ∧ r'.FormsSound (recordKit X rk) (kit (routeBlocks X)) ∧
        r'.programNodes + 3 * r'.treeCrossings ≤
          r.programNodes + 3 * r.treeCrossings + termProgramBound lam + 5 * r.graph.count ∧
        r'.exprNodes ≤ r.exprNodes + termExprBound lam + 6 * r.graph.count := by
  set i := (e pl₀.d).val with hidef
  obtain ⟨U, cz, th, hs⟩ := hsp
  have hU : r.leafU i = U := leafU_eq hs
  have hFU : LeafFaces r i U := hU ▸ hS.faces
  have hdout : i ∉ r.outerDarts := fun h => movec.2.2.2 ((outerP_iff hD pl₀.d).mpr h)
  have PL : PassLaws (kit (routeBlocks X)) (routeBlocks X).letters :=
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩
  obtain ⟨n, hx, hlkB, hlkE, hEn, hro', hEl, hEf, hEw⟩ :=
    wlp_route_emission X rk hc₀.inv dat₀ PL hc₀.supply hp e hD hI hFS hS.trees hs hFU hdout
  rw [routeLeafEmission_eq X rk] at hlkB hlkE hEn hro' hEl hEf hEw
  obtain ⟨hB, hA, hgen, hpet⟩ :=
    wlp_route_aligned X rk hc₀.inv dat₀ PL hc₀.supply hp e hD hI hFS hS.trees hs hFU hdout
  obtain ⟨r', hstep⟩ : ∃ r', wlpStep (concreteFormOps X rk)
      (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) r i = some r' := by
    unfold wlpStep; rw [hs]; exact ⟨_, rfl⟩
  have hFc : ∀ U' cz' th', hubSplit (r.vertexTreeAt (r.graph.leafR₂ i)) = some (U', cz', th') →
      LeafFaces r i U' ∧ th'.NoEquality := by
    intro U' cz' th' hs'
    have e₀ := hs.symm.trans hs'
    simp only [Option.some.injEq, Prod.mk.injEq] at e₀
    obtain ⟨rfl, rfl, rfl⟩ := e₀
    exact ⟨hFU, (htail U cz th hs).1⟩
  obtain ⟨h₁, -, h₃, e', hD'⟩ := wlp_term_step (kitLaws W (routeBlocks X)) (whiteLaws (routeBanks X)) hc₀ dat₀ movec
    hB hA hgen _ hx (concreteFormOps X rk) e hD hpet (recordKit_detachedLocal X rk) hI hS.trees hFc hS.keep hdout
    hstep hlkB hlkE hEn hro' hEl hEf hEw
  have hR' : ∀ w ∈ c₀.whites, w.ds = [c₀.lpR₂ pl₀, pl₀.d] → ∀ l,
      Valid (kit (routeBlocks X)).dim ((itemLegs (c₀.deco.reading [c₀.lpR₂ pl₀, pl₀.d])).map c₀.ltr) l →
        c₀.lpTermMap (kit (routeBlocks X)) (routeBanks X).vac pl₀ (routeLeafTerm X rk r i) l = w.R l := by
    intro w hw hwd l hl
    refine hpet w hw hwd l ?_
    rw [recordKit_dim X rk, show c₀.strip.deco = c₀.deco.stripSeg from rfl, Deco.stripSeg_reading,
      itemLegs_filter_notMark]
    exact hl
  have hSt := wlpStep_stageInv_leafEmission (concreteFormOps X rk) (concreteFormOps_rotInv X rk)
    (recordKit_detachedLocal X rk) (recordKit_dim X rk) PL (recordKit_mapClosure X rk) (recordKit_bank_letters X rk)
    vacScalar routeDecoder hI hFS hS (fun U' cz' th' h => (htail U' cz' th' h).2)
    (bigonRead_of_denotes hc₀.inv dat₀ e hD hI hS.trees hs hFU hdout) hstep
  have hb := wlpStep_termBounds (concreteFormOps X rk) vacScalar routeDecoder hI hS hstep hX hro
  refine ⟨r', hstep, n, h₁, fun m₁ m₂ => ?_, ⟨_, e', hD'⟩, hSt.1, hSt.2, hb.1, hb.2⟩
  rw [← h₃ m₁ m₂, value_withDisk_of_valid hc₀.inv hR' m₁ m₂]

end Route

end SymPlGH.Paper.Section14Record
