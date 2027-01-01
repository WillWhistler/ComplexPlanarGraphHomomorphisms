module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionKit
public import SymPlGH.Paper.Section14RecordMoveWLPWordAlign
public import SymPlGH.Paper.Section14RecordMoveWLPTermStep
public import SymPlGH.Paper.Section14RecordMoveWLPInvStart
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvProgram

/-!
# The emission of the unshaded doubled leaf at the matrix of the datum, read on the state (Lemma 14.11)

When the record describes the stripped state with the data of the move, the strings of the near side of `U` and of
the interval are the dual of the string of the stack and the word of the interval of the state; so on new names `n`
of the state the data of the term of the aligned bigon satisfy the clause of the move (`LeafTermOK`), and the emitted
vector of the record reads the map of these data, with the readout of the decoder of the data, in the form the move
on records needs (`wlp_route_emission`).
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

/-- The string of items through their pairs is on the letters of the program when the nodes are. -/
theorem onWord_itemsString_lt {letters : List ℕ} {ws : WordProgram}
    (hon : ∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p)) :
    ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 < ws.length) → MagicBlocks.OnWord letters (itemsString ws l)
  | [], _ => fun a ha => by simp [itemsString] at ha
  | y :: l, hl => by
    intro a ha
    simp only [itemsString, List.flatMap_cons, List.mem_append] at ha
    rcases ha with ha | ha
    · unfold crossWord at ha
      split at ha
      · exact onWord_dualWord (hon y.1 (hl y List.mem_cons_self)) a ha
      · exact hon y.1 (hl y List.mem_cons_self) a ha
    · exact onWord_itemsString_lt hon l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) a ha

section State

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) c)
  {pl : LeafPlan Dt} (dat : LeafData (kit (routeBlocks X)) (routeBlocks X).decs c pl)

include inv dat in
/-- **The emission of the unshaded doubled leaf at the matrix of the datum, read on the state.** -/
theorem wlp_route_emission (PL : PassLaws (kit (routeBlocks X)) (routeBlocks X).letters) (hsup : Supply c.ltr)
    {ds : List Dt} (hp : c.pieces = [.face ds]) {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hD : DenotesE (kit (routeBlocks X)) (recordKit X rk) r nm e c.strip)
    (hI : StageInv (recordKit X rk) (routeBlocks X).letters r) (hFS : r.FormsSound (recordKit X rk) (kit (routeBlocks X)))
    (hT : LeafTrees r (e pl.d).val) {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val)) = some (U, cz, th))
    (hFU : LeafFaces r (e pl.d).val U) (hdout : (e pl.d).val ∉ r.outerDarts) :
    ∃ n : List ℕ,
      LeafTermOK (kit (routeBlocks X)) (routeBlocks X).decs (plane (routeBlocks X)) (routeBanks X).vac (c.lpS pl)
        c.ltr c.legs pl.y' (WordNode.dualWord (Decision.Even.Open.stackWord pl.ps) ++
          intervalWord (kit (routeBlocks X)) (c.lpInterval pl))
        (routeLeafTerm X rk r (e pl.d).val) (routeLeafData X rk r (e pl.d).val n) ∧
      Backward (r.program ++ (routeLeafEmission X rk).prog r (e pl.d).val) ∧
      (∀ y ∈ (routeLeafEmission X rk).exprs r (e pl.d).val,
        y.NodesBelow (r.program ++ (routeLeafEmission X rk).prog r (e pl.d).val).length) ∧
      (wlpEForm (routeLeafEmission X rk) r (e pl.d).val).node <
        (r.exprs ++ (routeLeafEmission X rk).exprs r (e pl.d).val).length ∧
      (((routeLeafEmission X rk).readout r (e pl.d).val = none ∧
          (routeLeafData X rk r (e pl.d).val n).2.2.2.2.2.1 = []) ∨ ∃ k p,
        (routeLeafEmission X rk).readout r (e pl.d).val = some (k, p) ∧
        (routeLeafData X rk r (e pl.d).val n).2.2.2.2.2.1 =
          [.decoder k (routeLeafData X rk r (e pl.d).val n).2.2.2.2.2.2] ∧
        p < (r.program ++ (routeLeafEmission X rk).prog r (e pl.d).val).length ∧
        (r.program ++ (routeLeafEmission X rk).prog r (e pl.d).val).word p =
          (routeLeafData X rk r (e pl.d).val n).2.2.2.2.2.2.map c.ltr) ∧
      (wlpEVal (recordKit X rk) (routeLeafEmission X rk) r (e pl.d).val).tgt.length =
        pl.y'.length + (routeLeafData X rk r (e pl.d).val n).2.2.2.2.2.2.length + (stackSecond pl.ps).length ∧
      (∀ a b u, a.length = pl.y'.length → b.length = (routeLeafData X rk r (e pl.d).val n).2.2.2.2.2.2.length →
        u.length = (stackSecond pl.ps).length →
        Valid (kit (routeBlocks X)).dim (pl.y'.map c.ltr) a →
        Valid (kit (routeBlocks X)).dim ((routeLeafData X rk r (e pl.d).val n).2.2.2.2.2.2.map c.ltr) b →
        Valid (kit (routeBlocks X)).dim ((wlpEVal (recordKit X rk) (routeLeafEmission X rk) r (e pl.d).val).tgt.drop
          (pl.y'.length + (routeLeafData X rk r (e pl.d).val n).2.2.2.2.2.2.length)) u →
        (wlpEVal (recordKit X rk) (routeLeafEmission X rk) r (e pl.d).val).f (a ++ b ++ u) [] =
          (routeLeafData X rk r (e pl.d).val n).2.2.2.1 * (routeLeafData X rk r (e pl.d).val n).1 (u ++ a) b) ∧
      ((wlpEVal (recordKit X rk) (routeLeafEmission X rk) r (e pl.d).val).tgt.drop
          (pl.y'.length + (routeLeafData X rk r (e pl.d).val n).2.2.2.2.2.2.length)).map Prod.fst =
        (((stackSecond pl.ps).map c.ltr).map Prod.fst).reverse := by
  set i := (e pl.d).val with hidef
  obtain ⟨hU, hnear, hIntLegs⟩ := wlp_bigon_state_legs inv dat e hD hI hT hs hFU hdout
  obtain ⟨A, hFR, hAP⟩ := wlp_bigon_reading inv dat e hD hI hT hs hFU hdout
  obtain ⟨hl₁, hlU⟩ := wlp_bigon_nodes inv dat e hD hI hT hs hFU hdout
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
  have hQu := onWord_itemsString_lt hI.programOn _ hlU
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
  -- the two strings on the state
  obtain ⟨-, hrdS⟩ := inv.stack_first dat.mem_h
  have hPul : Pu.length = (WordNode.dualWord (Decision.Even.Open.stackWord pl.ps)).length := by
    rw [hPudef, itemsString_length_legs r.program nm, hU, hnear, ← (stack_sides_read hrdS).1, List.length_map]
  obtain ⟨hPu, hY⟩ := List.append_inj hW hPul
  -- the new names of the decoder
  set W' := ((routeLeafWire X rk r i).map (recordKit X rk).wire).toList.map fun N => (N.1, !N.2) with hW'
  have hy'nd : pl.y'.Nodup := (List.nodup_append.mp dat.nodup).1
  obtain ⟨n, hn, hfrn, hnl⟩ := hsup.allocate c.legs W' pl.y' hy'nd
  refine ⟨n, ?_⟩
  -- the shore of the hub
  obtain ⟨-, ⟨hLe, hRe, hSh, -⟩, -⟩ := hD
  have r₂e : r.graph.leafR₂ i = (e (c.lpR₂ pl)).val := by
    unfold DartCode.leafR₂ OState.lpR₂
    rw [show r.graph.L (e pl.d) = (e (c.S.left pl.d)).val from (hLe _).symm,
      show r.graph.R (e (c.S.left pl.d)) = _ from (hRe _).symm]
    rfl
  have hside : r.hubSide i = c.lpS pl := by
    unfold Record.hubSide OState.lpS
    rw [r₂e]
    exact (hSh _).symm
  have hx := routeLeafData_ok (rk := rk) PL hg hf hR hL hgen hl₁ hv hJ hQ hRY c.ltr c.legs pl.y' n hy'nd hn hfrn hnl
  rw [hside, hW] at hx
  obtain ⟨lB, lE, lN, -, -, -, -, lro, ltgt, lval⟩ :=
    routeLeafEmission_law (rk := rk) PL hg hf hR hL hgen hl₁ hv hJ hQ hRY hlU rfl hQu n
  -- the names of the decoder read the dual of the current
  have hxn : (routeLeafData X rk r i n).2.2.2.2.2.2.map c.ltr = W' := by
    cases hw : routeLeafWire X rk r i with
    | none => simp [routeLeafData, hw, hW']
    | some m =>
      have e₀ : (routeLeafData X rk r i n).2.2.2.2.2.2 = n := by simp [routeLeafData, hw]
      rw [e₀, hnl]
  have hxnl : (routeLeafData X rk r i n).2.2.2.2.2.2.length = W'.length := by
    rw [← hxn, List.length_map]
  have hEV : wlpEVal (recordKit X rk) (routeLeafEmission X rk) r i =
      nodeValue (recordKit X rk) (r.withEmission (routeLeafEmission X rk) i)
        (((routeLeafEmission X rk).forms r i).getLastD
          ⟨(r.exprs ++ (routeLeafEmission X rk).exprs r i).length - 1, none, none, 0⟩).node := rfl
  have hYl : Y.length = pl.y'.length := by
    rw [hY, ← dat.letters_y]; simp [OState.legWord]
  have hPul' : Pu.length = (stackSecond pl.ps).length := by
    rw [hPul, Decision.Even.Open.length_dualWord, ← (stack_sides_read hrdS).2, List.length_map]
  have hdrop : (wlpEVal (recordKit X rk) (routeLeafEmission X rk) r i).tgt.drop
      (pl.y'.length + (routeLeafData X rk r i n).2.2.2.2.2.2.length) = Pu := by
    rw [hEV, ltgt, hxnl, ← hYl, ← List.length_append, List.drop_left]
  refine ⟨hx, lB, lE, lN, ?_, ?_, fun a b u _ _ _ va vb vu => ?_, ?_⟩
  · rcases lro with ⟨h₁, h₂⟩ | ⟨k, p, h₁, h₂, h₃, h₄⟩
    · exact .inl ⟨h₁, h₂⟩
    · cases hw : routeLeafWire X rk r i with
      | none =>
        exfalso
        simp [routeLeafData, hw] at h₂
      | some m =>
        have e₀ : (routeLeafData X rk r i n).2.2.2.2.2.2 = n := by simp [routeLeafData, hw]
        refine .inr ⟨k, p, h₁, by rw [e₀]; exact h₂, h₃, ?_⟩
        rw [h₄, hxn]
  · rw [hEV, ltgt]
    simp only [List.length_append]
    rw [hYl, ← hxnl, hPul']
  · rw [hEV]
    refine lval a b u ?_ ?_ ?_
    · rw [hY, ← dat.letters_y]; exact va
    · rw [hW'] at hxn; rw [← hxn]; exact vb
    · rw [← hdrop, hEV]; exact vu
  · rw [hdrop, hPu, ← (stack_sides_read hrdS).2]
    simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

end State

end Route

end SymPlGH.Paper.Section14Record
