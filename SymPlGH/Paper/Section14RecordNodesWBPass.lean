module

public import SymPlGH.Paper.Section14RecordNodesWBMerge
public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveWBClearRelistFix
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapPass

/-!
# The nodes written by the passes of the clearing of the unshaded bigon (Lemma 14.39 (b))

A pass of a deleted corner past the stretch of its edge writes the string of the pieces of the stretch
(`writePieces`), each node reading an interval of the pieces, and joins it with the crossing at the corner: by one
concatenation for the inverse passage, by a dual and a concatenation otherwise (`Record.passRec_nodes`). The crossing on
the stem read by the passage writes the dual of its node (`Record.flipStem_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The pass at `k`**: every node written reads an interval of the pieces of the moved stretch, or, joined with the
crossing at the corner, the node of that crossing and the string of the pieces (turned for the passage). -/
theorem Record.passRec_nodes (r : Record) (k : ℕ) {N : ℕ} (hN : N ≤ r.program.length)
    (hps : r.stretchOf (r.graph.L k) ≠ [] → intervalPieces (r.stretchOf (r.graph.L k)) ≠ []) :
    r.program <+: (r.passRec k).program ∧
      NodesFrom (r.passRec k).program N r.program.length (r.passRec k).program.length
        (fun L => L <:+: intervalPieces (r.stretchOf (r.graph.L k)) ∨
          ∃ x, (r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id = some x ∧
            ((x.2.2 = true ∧ L = [(x.2.1, false)] ++ intervalPieces (r.stretchOf (r.graph.L k))) ∨
              (x.2.2 = false ∧ (L = wlpDualPairs (intervalPieces (r.stretchOf (r.graph.L k))) ∨
                L = wlpDualPairs (intervalPieces (r.stretchOf (r.graph.L k))) ++ [(x.2.1, false)])))) := by
  unfold Record.passRec
  simp only
  split
  · exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
  · next hF =>
    set ps := intervalPieces (r.stretchOf (r.graph.L k)) with hpsd
    set found := (r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id
      with hfound
    have hne : ps ≠ [] := hps hF
    obtain ⟨hY, nW⟩ := writePieces_nodes r.program hN hne
    obtain ⟨more, hmore⟩ := writePieces_grow r.program ps
    set W := (writePieces r.program ps).1
    set Y := (writePieces r.program ps).2
    have pW : r.program <+: W := ⟨more, hmore.symm⟩
    have hNW : N ≤ W.length := le_trans hN pW.length_le
    have nW' := nW.mono (P' := fun L => L <:+: ps ∨ ∃ x, found = some x ∧ ((x.2.2 = true ∧ L = [(x.2.1, false)] ++ ps) ∨
      (x.2.2 = false ∧ (L = wlpDualPairs ps ∨ L = wlpDualPairs ps ++ [(x.2.1, false)])))) fun L h => .inl h
    rcases hfd : found with _ | ⟨κ, p, _ | _⟩ <;> rw [hfd] at nW'
    · simp only [passCrossing]
      exact ⟨pW, nW'⟩
    · simp only [passCrossing]
      have p₂ : W <+: W ++ [.dual Y, .cat W.length p] := List.prefix_append _ _
      have g₀ : (W ++ [WordNode.dual Y, .cat W.length p]).getD W.length .empty = .dual Y := by
        simp [List.getD_eq_getElem?_getD]
      have g₁ : (W ++ [WordNode.dual Y, .cat W.length p]).getD (W.length + 1) .empty = .cat W.length p := by
        simp [List.getD_eq_getElem?_getD]
      have hd := WReads.dual hNW g₀ (hY.of_prefix p₂)
      refine ⟨pW.trans p₂, NodesFrom.append (nW'.of_prefix p₂ le_rfl) fun q hq hq' _ => ?_⟩
      have : q = W.length ∨ q = W.length + 1 := by simp at hq'; omega
      rcases this with rfl | rfl
      · exact ⟨_, .inr ⟨Y, ps, g₀, hY.of_prefix p₂, rfl⟩, .inr ⟨(κ, p, false), rfl, .inr ⟨rfl, .inl rfl⟩⟩⟩
      · exact ⟨_, .inl ⟨W.length, p, _, _, g₁, hd, .atom p, rfl⟩, .inr ⟨(κ, p, false), rfl, .inr ⟨rfl, .inr rfl⟩⟩⟩
    · simp only [passCrossing]
      have p₂ : W <+: W ++ [.cat p Y] := List.prefix_append _ _
      have g₀ : (W ++ [WordNode.cat p Y]).getD W.length .empty = .cat p Y := by
        simp [List.getD_eq_getElem?_getD]
      refine ⟨pW.trans p₂, NodesFrom.append (nW'.of_prefix p₂ le_rfl) fun q hq hq' _ => ?_⟩
      have : q = W.length := by simp at hq'; omega
      subst this
      exact ⟨_, .inl ⟨p, Y, _, _, g₀, .atom p, hY.of_prefix p₂, rfl⟩, .inr ⟨(κ, p, true), rfl, .inl ⟨rfl, rfl⟩⟩⟩

/-- **The crossing on the stem read by the passage** writes the dual of its node. -/
theorem Record.flipStem_nodes (r : Record) (j : ℕ) {N : ℕ} :
    r.program <+: (r.flipStem j).program ∧
      NodesFrom (r.flipStem j).program N r.program.length (r.flipStem j).program.length
        (fun L => ∃ x, r.stemInv j = some x ∧ L = [(x.2, true)]) := by
  unfold Record.flipStem
  split
  · next x hx =>
    simp only [Record.flipCrossing, Record.renameKey]
    refine ⟨List.prefix_append _ _, fun q hq hq' _ => ?_⟩
    have : q = r.program.length := by simp at hq'; omega
    subst this
    exact ⟨[(x.2, true)], .inr ⟨x.2, [(x.2, false)], by simp [List.getD_eq_getElem?_getD], .atom _,
      by rw [wlpDualPairs_single]; rfl⟩, x, hx, rfl⟩
  · exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩

/-- **The pass at `k` writes every node for consecutive items** (Lemma 14.39 (b)): the string of the moved stretch for
its items, an interval of a round; joined with the crossing at the corner, for its near side and the moved items, which
follow it in a round. -/
theorem Record.passRec_nodesConsecutive {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (r : Record) (k : ℕ)
    (hps : r.stretchOf (r.graph.L k) ≠ [] → intervalPieces (r.stretchOf (r.graph.L k)) ≠ [])
    (hb : r.stretchOf (r.graph.L k) ≠ [] → ∃ f ∈ r.faces,
      intervalPieces (r.stretchOf (r.graph.L k)) <:+: (Record.faceReading f).map r.wlpItemPair)
    (hc : r.stretchOf (r.graph.L k) ≠ [] → ∀ x,
      (r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id = some x →
      ∃ f ∈ r.faces, [(x.2.1, !x.2.2)] ++ intervalPieces (r.stretchOf (r.graph.L k)) <:+:
        (Record.faceReading f).map r.wlpItemPair) :
    Record.NodesConsecutive Cat K r (r.passRec k) := by
  by_cases hF : r.stretchOf (r.graph.L k) = []
  · refine Record.NodesConsecutive.of_program_eq ?_
    unfold Record.passRec; simp [hF]
  obtain ⟨hp, hn⟩ := r.passRec_nodes k (N := r.program.length) le_rfl hps
  refine ⟨hp, [], by simp, fun q hq hq' hcd => ?_⟩
  obtain ⟨L, hL, hP⟩ := hn q hq hq' hcd
  refine .inl ⟨L, hL, .inl ⟨r, List.mem_cons_self, .inl ?_⟩⟩
  rcases hP with h | ⟨x, hx, ⟨hinv, rfl⟩ | ⟨hinv, rfl | rfl⟩⟩
  · obtain ⟨f, hf, hi⟩ := hb hF
    exact ⟨f, hf, .inl (h.trans hi)⟩
  · obtain ⟨f, hf, hi⟩ := hc hF x hx
    rw [hinv] at hi
    exact ⟨f, hf, .inl hi⟩
  · obtain ⟨f, hf, hi⟩ := hb hF
    exact ⟨f, hf, .inr (by rw [wlpDualPairs_invol]; exact hi)⟩
  · obtain ⟨f, hf, hi⟩ := hc hF x hx
    rw [hinv] at hi
    refine ⟨f, hf, .inr ?_⟩
    rw [wlpDualPairs_append_rev, wlpDualPairs_invol, wlpDualPairs_single]
    simpa using hi

/-- **Listing a face from another dart writes every node for consecutive items** (Lemma 14.39 (b)): the string of the
items read first, which are an interval of the reading of the face before. -/
theorem Record.relistAuto_nodesConsecutive {Pd : PlusData} (Cat : PlusCatalogue Pd) {K : RecordKit} {Kt : OpenKit}
    {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (fi j : ℕ) (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length) :
    Record.NodesConsecutive Cat K r (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · exact Record.NodesConsecutive.of_program_eq rfl
  · next hA =>
    have hne : relistXs r fi j ≠ [] := by simpa [relistXs, wlpDualPairs] using hA
    obtain ⟨hR, nW⟩ := writePieces_nodes r.program (N := r.program.length) le_rfl hne
    obtain ⟨more, hmore⟩ := writePieces_grow r.program (relistXs r fi j)
    have hprog : (r.relistFix ops fi j).program = (writePieces r.program (relistXs r fi j)).1 := by
      simp only [Record.relistFix, Record.wrapFix, Record.pushWords, Record.relistPlain]
      rw [hmore]; simp
    rw [← hprog] at nW
    refine ⟨by rw [hprog, hmore]; exact List.prefix_append _ _, [], by simp, fun q hq hq' hcd => ?_⟩
    obtain ⟨L, hL, hP⟩ := nW q hq hq' hcd
    refine .inl ⟨L, hL, .inl ⟨r, List.mem_cons_self, .inl ⟨r.faceGet fi, faceGet_mem hfi, .inr ?_⟩⟩⟩
    have h₁ := infix_wlpDualPairs hP
    rw [relist_reading hj, List.map_append]
    exact h₁.trans (List.prefix_append _ _).isInfix

/-- **The pass at `k`, its nodes read for items consecutive in a round of the record before it.** -/
theorem Record.passRec_items (r : Record) (k : ℕ)
    (hps : r.stretchOf (r.graph.L k) ≠ [] → intervalPieces (r.stretchOf (r.graph.L k)) ≠ [])
    (hb : r.stretchOf (r.graph.L k) ≠ [] → ∃ f ∈ r.faces,
      intervalPieces (r.stretchOf (r.graph.L k)) <:+: (Record.faceReading f).map r.wlpItemPair)
    (hc : r.stretchOf (r.graph.L k) ≠ [] → ∀ x,
      (r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id = some x →
      ∃ f ∈ r.faces, [(x.2.1, !x.2.2)] ++ intervalPieces (r.stretchOf (r.graph.L k)) <:+:
        (Record.faceReading f).map r.wlpItemPair) :
    r.program <+: (r.passRec k).program ∧
      NodesFrom (r.passRec k).program r.program.length r.program.length (r.passRec k).program.length
        r.ItemsConsecutive := by
  by_cases hF : r.stretchOf (r.graph.L k) = []
  · have e : (r.passRec k).program = r.program := by unfold Record.passRec; simp [hF]
    rw [e]; exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
  obtain ⟨hp, hn⟩ := r.passRec_nodes k (N := r.program.length) le_rfl hps
  refine ⟨hp, hn.mono fun L hP => ?_⟩
  rcases hP with h | ⟨x, hx, ⟨hinv, rfl⟩ | ⟨hinv, rfl | rfl⟩⟩
  · obtain ⟨f, hf, hi⟩ := hb hF
    exact ⟨f, hf, .inl (h.trans hi)⟩
  · obtain ⟨f, hf, hi⟩ := hc hF x hx
    rw [hinv] at hi
    exact ⟨f, hf, .inl hi⟩
  · obtain ⟨f, hf, hi⟩ := hb hF
    exact ⟨f, hf, .inr (by rw [wlpDualPairs_invol]; exact hi)⟩
  · obtain ⟨f, hf, hi⟩ := hc hF x hx
    rw [hinv] at hi
    refine ⟨f, hf, .inr ?_⟩
    rw [wlpDualPairs_append_rev, wlpDualPairs_invol, wlpDualPairs_single]
    simpa using hi

theorem writePieces_prefix_cv (ws : WordProgram) (ps : List (ℕ × Bool)) : ws <+: (writePieces ws ps).1 := by
  obtain ⟨more, h⟩ := writePieces_grow ws ps; exact ⟨more, h.symm⟩

theorem writePieces_grow_le (ws : WordProgram) (ps : List (ℕ × Bool)) : ws.length ≤ (writePieces ws ps).1.length :=
  (writePieces_prefix_cv ws ps).length_le

/-- **The node of the string of pieces followed by the dual of `w`** (`frontDual`): every node written reads an
interval of the pieces, the dual of what `w` reads, or the pieces followed by it. -/
theorem frontDual_nodes (ws : WordProgram) (w : ℕ) (xs : List (ℕ × Bool)) {N : ℕ} (hN : N ≤ ws.length)
    {Lw : List (ℕ × Bool)} (hw : WReads ws N w Lw) :
    ws <+: (frontDual ws w xs).1 ∧
      NodesFrom (frontDual ws w xs).1 N ws.length (frontDual ws w xs).1.length
        (fun L => L <:+: xs ∨ L = wlpDualPairs Lw ∨ L = xs ++ wlpDualPairs Lw) := by
  cases xs with
  | nil =>
    simp only [frontDual]
    refine ⟨List.prefix_append _ _, fun q hq hq' _ => ?_⟩
    have : q = ws.length := by simp at hq'; omega
    subst this
    exact ⟨_, .inr ⟨w, Lw, by simp [List.getD_eq_getElem?_getD], hw.of_prefix (List.prefix_append _ _), rfl⟩,
      .inr (.inl rfl)⟩
  | cons x xs =>
    obtain ⟨hR, nW⟩ := writePieces_nodes ws hN (ps := x :: xs) (by simp)
    obtain ⟨more, hmore⟩ := writePieces_grow ws (x :: xs)
    set A := (writePieces ws (x :: xs)).1
    set P := (writePieces ws (x :: xs)).2
    simp only [frontDual]
    have pA : ws <+: A := ⟨more, hmore.symm⟩
    have p₂ : A <+: A ++ [.dual w, .cat P A.length] := List.prefix_append _ _
    have hNA : N ≤ A.length := le_trans hN pA.length_le
    have g₀ : (A ++ [WordNode.dual w, .cat P A.length]).getD A.length .empty = .dual w := by
      simp [List.getD_eq_getElem?_getD]
    have g₁ : (A ++ [WordNode.dual w, .cat P A.length]).getD (A.length + 1) .empty = .cat P A.length := by
      simp [List.getD_eq_getElem?_getD]
    have hw' := hw.of_prefix (pA.trans p₂)
    have hd := WReads.dual hNA g₀ hw'
    refine ⟨pA.trans p₂, NodesFrom.append ((nW.mono fun L h => .inl h).of_prefix p₂ le_rfl) fun q hq hq' _ => ?_⟩
    have hq2 : q < A.length + 2 := by simpa [A] using hq'
    have hq1 : A.length ≤ q := hq
    have : q = A.length ∨ q = A.length + 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨_, .inr ⟨w, Lw, g₀, hw', rfl⟩, .inr (.inl rfl)⟩
    · exact ⟨_, .inl ⟨P, A.length, _, _, g₁, hR.of_prefix p₂, hd, rfl⟩, .inr (.inr rfl)⟩

/-- **The wrapped pass writes every node for consecutive items** (Lemma 14.39 (b)), in the record with the face listed
from its last dart: the pass, and the node for the dual of the string of the items read first. -/
theorem Record.wrapPassRec_nodesConsecutive {Pd : PlusData} (Cat : PlusCatalogue Pd) {K : RecordKit} {Kt : OpenKit}
    {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (k fi : ℕ)
    (hR : PlusRunInvW Cat K (r.relistPlain fi (r.wrapJ fi)) ∧ Record.RunRow Cat K r (r.relistPlain fi (r.wrapJ fi)))
    (hM : PlusRunInvW Cat K (r.wrapMid k fi) ∧ Record.RunRow Cat K r (r.wrapMid k fi))
    (hps : r.stretchOf (r.graph.L k) ≠ [] → intervalPieces (r.stretchOf (r.graph.L k)) ≠ [])
    (hb : r.stretchOf (r.graph.L k) ≠ [] → ∃ f ∈ (r.relistPlain fi (r.wrapJ fi)).faces,
      intervalPieces (r.stretchOf (r.graph.L k)) <:+: (Record.faceReading f).map r.wlpItemPair)
    (hc : r.stretchOf (r.graph.L k) ≠ [] → ∀ x,
      (r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id = some x →
      ∃ f ∈ (r.relistPlain fi (r.wrapJ fi)).faces, [(x.2.1, !x.2.2)] ++ intervalPieces (r.stretchOf (r.graph.L k)) <:+:
        (Record.faceReading f).map r.wlpItemPair)
    (hFz : r.passFz k ≠ [])
    (hfront : ∃ f ∈ (r.relistPlain fi (r.wrapJ fi)).faces,
      intervalPieces (r.passFz k) ++ ((r.relistFront fi (r.wrapJ fi)).drop (r.passMoved k).length).map r.wlpItemPair
        <:+: (Record.faceReading f).map r.wlpItemPair) :
    Record.NodesConsecutive Cat K r (r.wrapPassRec k fi ops) := by
  set c' := r.relistPlain fi (r.wrapJ fi) with hc'
  set m := r.wrapMid k fi with hm
  -- the pass in the relisted record
  obtain ⟨p₁, n₁⟩ := c'.passRec_items k hps hb hc
  have hmp : m = c'.passRec k := rfl
  set ps := intervalPieces (r.passFz k)
  have hpsne : ps ≠ [] := hps hFz
  obtain ⟨hYr, -⟩ := writePieces_nodes r.program (N := r.program.length) le_rfl hpsne
  -- the string of the moved stretch is written by the pass
  have hwy : (writePieces r.program ps).1 <+: m.program := by
    have hF' : c'.stretchOf (c'.graph.L k) ≠ [] := hFz
    have hps' : intervalPieces (c'.stretchOf (c'.graph.L k)) = ps := rfl
    have hcp : c'.program = r.program := rfl
    rw [hmp]
    unfold Record.passRec
    simp only [hF', ↓reduceIte, hps', hcp]
    generalize (c'.vertexTrees.map fun v => v.2.cornerCrossing (c'.graph.cornerNames.getD k 0)).findSome? id = fd
    rcases fd with _ | ⟨κ, p, _ | _⟩ <;> simp [passCrossing]
  have hY : WReads m.program r.program.length (r.passWy k).2 ps := hYr.of_prefix hwy
  have hNm : r.program.length ≤ m.program.length := le_trans (writePieces_grow_le r.program ps) hwy.length_le
  obtain ⟨pF, nF⟩ := frontDual_nodes m.program (r.passWy k).2 (r.wrapXs k fi) hNm hY
  have hprog : (r.wrapPassRec k fi ops).program = (r.wrapFd k fi).1 := by
    simp only [Record.wrapPassRec, Record.wrapFix, Record.pushWords, Record.wrapFd]
    exact List.prefix_iff_eq_append.mp pF
  have pM : m.program <+: (r.wrapPassRec k fi ops).program := by rw [hprog]; exact pF
  have pR : r.program <+: m.program := le_trans (writePieces_grow_le r.program ps) hwy.length_le |> fun _ =>
    (writePieces_prefix_cv r.program ps).trans hwy
  obtain ⟨f, hf, hfr⟩ := hfront
  refine ⟨pR.trans pM, [c', m], fun s hs => ?_, fun q hq hq' hcd => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨hR.1, hR.2, pR.trans pM⟩
    · exact ⟨hM.1, hM.2, pM⟩
  · by_cases hqm : q < m.program.length
    · obtain ⟨L, hL, hI⟩ := n₁ q hq hqm (hcd.of_prefix pM hqm)
      exact .inl ⟨L, hL.of_prefix pM, .inl ⟨c', by simp, .inl hI⟩⟩
    · rw [hprog] at hq' hcd ⊢
      obtain ⟨L, hL, hP⟩ := nF q (by omega) hq' hcd
      refine .inl ⟨L, hL, .inl ⟨c', by simp, .inl ⟨f, hf, .inr ?_⟩⟩⟩
      rcases hP with h | rfl | rfl
      · have h₁ := infix_wlpDualPairs h
        exact h₁.trans ((List.suffix_append _ _).isInfix.trans hfr)
      · rw [wlpDualPairs_invol]; exact (List.prefix_append _ _).isInfix.trans hfr
      · simp only [Record.wrapXs]
        rw [wlpDualPairs_append_rev, wlpDualPairs_invol, wlpDualPairs_invol]
        exact hfr

section Passes

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **What a pass at `k` needs of the record `c` it is made on**: the moved stretch is an interval of a round, and the
near side of the crossing at the corner is followed by it. -/
def WBPassFacts (c : Record) (k : ℕ) : Prop :=
  (c.stretchOf (c.graph.L k) ≠ [] → intervalPieces (c.stretchOf (c.graph.L k)) ≠ []) ∧
  (c.stretchOf (c.graph.L k) ≠ [] → ∃ f ∈ c.faces,
      intervalPieces (c.stretchOf (c.graph.L k)) <:+: (Record.faceReading f).map c.wlpItemPair) ∧
  (c.stretchOf (c.graph.L k) ≠ [] → ∀ x,
      (c.vertexTrees.map fun v => v.2.cornerCrossing (c.graph.cornerNames.getD k 0)).findSome? id = some x →
      ∃ f ∈ c.faces, [(x.2.1, !x.2.2)] ++ intervalPieces (c.stretchOf (c.graph.L k)) <:+:
        (Record.faceReading f).map c.wlpItemPair)

/-- **What a wrapped pass at `k` at the face `fi` needs**: the record with the face listed from its last dart and the
record after the pass in it are records of the diagram reached by rows of steps; the pass facts hold in the relisted
record; the moved stretch followed by the other items read first is an interval of a round of the relisted record. -/
def WBWrapFacts (r : Record) (k fi : ℕ) : Prop :=
  (PlusRunInvW Cat K (r.relistPlain fi (r.wrapJ fi)) ∧ Record.RunRow Cat K r (r.relistPlain fi (r.wrapJ fi))) ∧
  (PlusRunInvW Cat K (r.wrapMid k fi) ∧ Record.RunRow Cat K r (r.wrapMid k fi)) ∧
  WBPassFacts (r.relistPlain fi (r.wrapJ fi)) k ∧
  ∃ f ∈ (r.relistPlain fi (r.wrapJ fi)).faces,
    intervalPieces (r.passFz k) ++ ((r.relistFront fi (r.wrapJ fi)).drop (r.passMoved k).length).map r.wlpItemPair
      <:+: (Record.faceReading f).map r.wlpItemPair

theorem Record.passAuto_nodesConsecutive (r : Record) (k i : ℕ) (hFz : r.passFz k ≠ [])
    (hP : (r.faceGet (r.diskIdx i)).1.head? = some (r.passA k) → WBPassFacts r k)
    (hW : (r.faceGet (r.diskIdx i)).1.head? ≠ some (r.passA k) → WBWrapFacts Cat (K := K) r k (r.diskIdx i)) :
    Record.NodesConsecutive Cat K r (r.passAuto ops k i) := by
  unfold Record.passAuto
  split
  · next h =>
    have hP' := hP h
    exact r.passRec_nodesConsecutive Cat K k hP'.1 hP'.2.1 hP'.2.2
  · next h =>
    obtain ⟨h₁, h₂, ⟨a, b, c⟩, h₄⟩ := hW h
    exact r.wrapPassRec_nodesConsecutive Cat ops k (r.diskIdx i) h₁ h₂ a b c hFz h₄

/-- **The first pass writes every node for consecutive items.** -/
theorem Record.wbPassFirst_nodesConsecutive (r : Record) (k i : ℕ)
    (hP : r.passFz k ≠ [] → (r.faceGet (r.diskIdx i)).1.head? = some (r.passA k) → WBPassFacts r k)
    (hW : r.passFz k ≠ [] → (r.faceGet (r.diskIdx i)).1.head? ≠ some (r.passA k) →
      WBWrapFacts Cat (K := K) r k (r.diskIdx i)) :
    Record.NodesConsecutive Cat K r (r.wbPassFirst ops k i) := by
  unfold Record.wbPassFirst
  split
  · exact Record.NodesConsecutive.of_program_eq rfl
  · next h => exact r.passAuto_nodesConsecutive Cat ops k i h (hP h) (hW h)

/-- **The last pass writes every node for consecutive items.** -/
theorem Record.wbPassLast_nodesConsecutive (r : Record) (k i : ℕ)
    (hP : r.passFz k ≠ [] → (r.faceGet (r.diskIdx i)).1.head? = some (r.passA k) → WBPassFacts r k)
    (hW : r.passFz k ≠ [] → (r.faceGet (r.diskIdx i)).1.head? ≠ some (r.passA k) →
      WBWrapFacts Cat (K := K) r k (r.diskIdx i))
    (hfi : r.diskIdx i < r.faces.length)
    (hlen : (r.faceGet (r.diskIdx i)).2.1.length = (r.faceGet (r.diskIdx i)).1.length) :
    Record.NodesConsecutive Cat K r (r.wbPassLast ops k i) := by
  unfold Record.wbPassLast
  split
  · split
    · exact Record.NodesConsecutive.of_program_eq rfl
    · refine r.relistAuto_nodesConsecutive Cat ops (r.diskIdx i) (r.wrapJ (r.diskIdx i)) hfi ?_
      unfold Record.wrapJ
      omega
  · next h => exact r.passAuto_nodesConsecutive Cat ops k i h (hP h) (hW h)

end Passes

end SymPlGH.Paper.Section14Record
