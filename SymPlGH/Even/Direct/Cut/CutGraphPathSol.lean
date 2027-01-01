module

public import SymPlGH.Even.Direct.Cut.CutGraphInnerSol

/-!
# The equations of the cut graph have a solution

Lemma 14.23: the value at a starting end is its constant, and every step of
a strand multiplies the value by the group weight of the step, inverted on the reverse traversal.

At every leaf assignment the values read off the starting nodes, at the frames the elimination pulls back to the
starting nodes from the unit frames of the final node, solve the equations of the cut graph (`pathSol_final`): inside
the owners and at the starting ends by `innerSol_wOf`; across every unread ribbon letter by the cap of the ribbon in
the elimination, which multiplies the two ends of the letter by the prefixes of its two ports (`RibbonEq`), the
prefixes the join weights read (`capPrefix_eq`), and whose two port segments read dual letters (`PortLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Letters at the two ends of a ribbon letter -/

/-- The dual segments read at a mirrored index are the dual of the entry. -/
theorem getD_dualSegs (l : List (ℕ × Bool × Bool × ℕ)) {j : ℕ} (hj : j < l.length) :
    (dualSegs l).getD (l.length - 1 - j) (0, false, false, 0) = dualSeg (l.getD j (0, false, false, 0)) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, dualSegs,
    List.getElem?_reverse (by simp only [List.length_map]; omega)]
  simp only [List.length_map, List.getElem?_map]
  rw [show l.length - 1 - (l.length - 1 - j) = j by omega, List.getElem?_eq_getElem hj]
  rfl

/-- The decorated word in the other orientation is the reversed dual word. -/
theorem decoWordAt_not (P : DecoProgram) (a : ℕ) (b : Bool) :
    decoWordAt P a (!b) = (decoWordAt P a b).reverse.map DecoLetter.dual := by
  cases b
  · simp [decoWordAt, List.map_reverse, List.map_map, Function.comp_def, decoLetter_dual_dual]
  · simp [decoWordAt]

/-- **The letters at the two ends of a ribbon letter**: when the two port segments read a letter and its dual, the
letter at the far end is the letter at the near end, dualized when the end bits agree, with one start. -/
theorem letter_cross {R' : Type} {L L' : DecoLetter} {w w' : Letter × (ℕ × ℕ) × R'} {eb eb' : Bool}
    (h : [L] = [(if eb then w.1 else dualLetter w.1, w.2.1, [])])
    (h' : [L'] = [(if eb' then w'.1 else dualLetter w'.1, w'.2.1, [])])
    (hd : [L'] = [L].reverse.map DecoLetter.dual) :
    w'.1 = (if eb == eb' then dualLetter w.1 else w.1) ∧ w'.2.1 = w.2.1 := by
  simp only [List.cons.injEq, and_true, List.reverse_singleton, List.map_cons, List.map_nil] at h h' hd
  subst h
  rw [hd] at h'
  simp only [DecoLetter.dual, Prod.mk.injEq] at h'
  obtain ⟨h1, h2, -⟩ := h'
  refine ⟨?_, h2.symm⟩
  generalize w.1 = A at h1 ⊢
  generalize w'.1 = B at h1 ⊢
  obtain ⟨a, c⟩ := A
  obtain ⟨a', c'⟩ := B
  cases eb <;> cases eb' <;> cases c <;> cases c' <;> simp_all [dualLetter]

/-! ## The solution at the final node -/

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G)

/-- **The join weight at an exposed end** is the quotient of the prefixes of the two ports of its ribbon. -/
theorem joinWeight_exposed (hF : PortFacts listOne tsrc p) {v k i : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k)) :
    joinWeight X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
        (exposedEnd p v k i) =
      .mul (.inv (capPrefix X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p
          ((portOf p v k).1, !(portOf p v k).2)))
        (capPrefix X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (portOf p v k)) := by
  cases hvt : (vertexAt p v).1 with
  | inl l =>
      rw [exposedEnd_inl hvt]
      rfl
  | inr r =>
      obtain ⟨hlt, he⟩ := exposedEnd_owner hF hv hvt hk hi
      have hnd := addresses_nodup_of_owner hF hv hvt
      have hmem : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] ∈ Expr.tgtEnds p.1.1 r := List.getElem_mem hlt
      have hrp := recPort_tgt hF hv hvt hk hi hlt
      rw [he]
      generalize (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] = e at hmem hrp
      have hown : ownerOf p e.1.1 = some (v, r) :=
        ownerOf_vertex hF.addrs hv hvt (Expr.addr_of_mem_positions p.1.1 (Expr.mem_positions_of_tgtEnds p.1.1 hmem))
      have hj : Expr.joinPartner p.1.1 listOne tsrc r (e.1, e.2) = none :=
        Expr.joinPartner_boundary p.1.1 listOne tsrc r hnd e (Or.inr hmem)
      simp only [joinWeight, hown, hj, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hrp]

/-- **The equation across an unread ribbon letter holds at the final node** (Lemma 14.34): the cap of the ribbon
multiplies the two ends of the letter by the prefixes of its two ports, and the two port segments read dual letters. -/
theorem cross_final
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hT : TerminalState T p) (w : CEnd → CutValG G) (hPL : PortLetters (termDeco NT listOne tsrc rail p) p w)
    (hrib : ∀ t ∈ (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1,
      ∀ q0 P0 q1 P1, t.2 = .ribCap q0 P0 q1 P1 → RibbonEq NT (termDeco NT listOne tsrc rail p) p leaf w q0 P0 q1 P1)
    {v k i : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    {e' : CEnd} (hc : crossPartner NT (termDeco NT listOne tsrc rail p) p v k i = some e') :
    w e' = (if endBit (exposedEnd p v k i) == endBit e' then dualLetter (w (exposedEnd p v k i)).1
        else (w (exposedEnd p v k i)).1, (w (exposedEnd p v k i)).2.1,
      (joinWeight X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
        (exposedEnd p v k i)).eval leaf (fun _ => 1) * (w (exposedEnd p v k i)).2.2) := by
  have hF := hB.segs
  have hPF := portFacts_terminal hF hB.opp hB.ports hB.once
  have hOK := portsOK_terminal X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB
  -- the partner across the ribbon
  unfold crossPartner at hc
  split_ifs at hc with hrd
  obtain ⟨⟨u, k'⟩, hq', he'⟩ := Option.map_eq_some_iff.mp hc
  subst he'
  set q := portOf p v k with hqdef
  have hqv : portVertex p q = some (v, k) := portVertex_eq hB.ports hv hk
  have hpos' : ribbonPos p (q.1, !q.2) (ribbonPos p q i) = portLen p q - 1 - i := ribbonPos_dual q i
  simp only [hpos']
  have hrd' : readAt NT (termDeco NT listOne tsrc rail p) p q i = false := by simpa using hrd
  have he : portEnd p q i = exposedEnd p v k i := by simp [portEnd, hqv]
  have he' : portEnd p (q.1, !q.2) (portLen p q - 1 - i) = exposedEnd p u k' (portLen p q - 1 - i) := by
    simp [portEnd, hq']
  -- the letters
  obtain ⟨hlen, hlet⟩ := hPL q (v, k) hqv
  obtain ⟨-, hlet'⟩ := hPL (q.1, !q.2) (u, k') hq'
  have hn : portLen p (q.1, !q.2) = portLen p q := portLen_dual p q
  have hi' : portLen p q - 1 - i < portLen p (q.1, !q.2) := by rw [hn]; omega
  have h1 := hlet i hi
  have h2 := hlet' (portLen p q - 1 - i) hi'
  have hg : ((termDeco NT listOne tsrc rail p).portSegs p (q.1, !q.2)).getD (portLen p q - 1 - i)
      (0, false, false, 0) =
        dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)) := by
    rw [portSegs_flip, ← hlen]
    exact getD_dualSegs _ (by rw [hlen]; exact hi)
  rw [hg, he'] at h2
  rw [he] at h1
  obtain ⟨l, hl⟩ : ∃ l, ((termDeco NT listOne tsrc rail p).prog p).node
      (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)).1 = .letter l := by
    have hjs : i < ((termDeco NT listOne tsrc rail p).portSegs p q).length := by rw [hlen]; exact hi
    obtain ⟨x, hx, hsx⟩ := mem_portSegs_terminal (List.getElem_mem hjs)
    obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter _ _ x hx
    refine ⟨l, ?_⟩
    rw [List.getD_eq_getElem _ _ hjs, hsx]
    exact hl
  rw [decoWordAt_of_letter hl] at h1
  have h2' : decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
      (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).1
      (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).2.1 =
      [orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
        (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))].reverse.map
        DecoLetter.dual := by
    have e1 : (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).1 =
        (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)).1 := rfl
    have e2 : (dualSeg (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0))).2.1 =
        !(((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)).2.1 := rfl
    rw [e1, e2, decoWordAt_not, decoWordAt_of_letter hl]
  rw [h2'] at h2
  have h2s : [DecoLetter.dual (orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
      (((termDeco NT listOne tsrc rail p).portSegs p q).getD i (0, false, false, 0)))] =
      [(if endBit (exposedEnd p u k' (portLen p q - 1 - i)) then (w (exposedEnd p u k' (portLen p q - 1 - i))).1
        else dualLetter (w (exposedEnd p u k' (portLen p q - 1 - i))).1,
        (w (exposedEnd p u k' (portLen p q - 1 - i))).2.1, [])] := by
    simpa using h2
  obtain ⟨hL1, hL2⟩ := letter_cross h1 h2s (by simp)
  -- the member: the cap of the ribbon
  have hq1mem : q.1 ∈ p.1.ribbonNames := port_mem_ribbons hF hv hk
  obtain ⟨t, ht, q0, P0, q1, P1, ht2, hq1, hq0, hc0, hc1⟩ :=
    capPrefix_eq X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p hT hq1mem
  have hE := hrib t ht q0 P0 q1 P1 ht2
  rw [joinWeight_exposed X NT T hpos transportLabel coreOf listOne tsrc rail p hPF hv hk hi]
  refine Prod.ext hL1 (Prod.ext hL2 ?_)
  show (w (exposedEnd p u k' (portLen p q - 1 - i))).2.2 =
    (AccTerm.mul (.inv (capPrefix X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p
      (q.1, !q.2))) (capPrefix X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p q)).eval
        leaf (fun _ => 1) * (w (exposedEnd p v k i)).2.2
  rw [hc0, hc1]
  simp only [AccTerm.eval]
  by_cases h0 : q0 = q
  · have hq1' : q1 = (q.1, !q.2) := by
      obtain ⟨a, b⟩ := q1
      obtain ⟨c, d⟩ := q
      simp only at hq1
      subst hq1
      rw [hq0] at h0
      simp only [Prod.mk.injEq, true_and] at h0
      subst h0
      simp
    simp only [h0, ↓reduceIte]
    have h3 := hE i (by rw [h0]; exact hi) (by rw [h0]; exact hrd')
    rw [h0, he, hq1', he'] at h3
    rw [mul_assoc]
    exact eq_inv_mul_of_mul_eq h3.symm
  · have hq1' : q1 = q := by
      obtain ⟨a, b⟩ := q1
      obtain ⟨c, d⟩ := q
      simp only at hq1
      subst hq1
      rw [hq0] at h0
      simp only [Prod.mk.injEq, true_and] at h0
      simp only [Prod.mk.injEq, true_and]
      cases b <;> cases d <;> simp_all
    have hq0' : q0 = (q.1, !q.2) := by rw [hq0, hq1']
    simp only [h0, ↓reduceIte]
    have hrd2 : readAt NT (termDeco NT listOne tsrc rail p) p (q.1, !q.2) (portLen p q - 1 - i) = false :=
      (hOK.sym q (v, k) hqv i hi).trans hrd'
    have h3 := hE (portLen p q - 1 - i) (by rw [hq0', hn]; omega) (by rw [hq0']; exact hrd2)
    rw [hq0', he', hq1', hn, show portLen p q - 1 - (portLen p q - 1 - i) = i by omega, he] at h3
    rw [mul_assoc]
    exact eq_inv_mul_of_mul_eq h3

/-- **The equations of the cut graph have a solution at every leaf assignment** (Lemma 14.34): the values read
off the starting nodes at the frames the elimination pulls back from the unit frames of the final node; the final
nodes of the three runs read the same values. -/
theorem pathSol_final
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hT : TerminalState T p) (hpass : (termDeco NT listOne tsrc rail p).SegsPassage_frames p) :
    ∃ w, PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf w ∧
      SimAt X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p leaf w
        ((runC X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).flatMap Prod.fst)
        (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)
        (inputsW X NT T (termDeco NT listOne tsrc rail p) transportLabel p)
        (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p) 0 (fun _ => 1) ∧
      KeysOK (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p) := by
  have hF := hB.segs
  have hPF := portFacts_terminal hF hB.opp hB.ports hB.once
  obtain ⟨w, ⟨hPL, hIn⟩, hsim, hK⟩ := simAt_final X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
    rail p leaf (fun w => PortLetters (termDeco NT listOne tsrc rail p) p w ∧
      InnerSol X NT T hpos transportLabel coreOf listOne tsrc rail p leaf w) (fun _ h => by exact h.1)
    (portsOK_terminal X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB)
    (nodesOK_initC X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p hB.ports)
    (agreeAllR_terminal X NT T hpos transportLabel coreOf listOne tsrc rail p hpass)
    (simNodes_initC X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p leaf _ hB
      fun Zf => ⟨portLetters_wOf X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
        leaf Zf hB, innerSol_wOf X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
        leaf Zf hB⟩)
  have hrib := ribs_final hsim
  refine ⟨w, ⟨hIn.letter, ?_, hIn.start⟩, hsim, hK⟩
  intro e he e' hb
  cases e with
  | own x b =>
      rcases hown : ownerOf p x.1 with _ | ⟨i, r⟩
      · simp [bPartner, hown] at hb
      · rcases hj : Expr.joinPartner p.1.1 listOne tsrc r (x, b) with _ | e''
        · simp only [bPartner, hown, hj] at hb
          rcases hrp : recPort p x b with _ | ⟨v, k, i'⟩
          · simp [hrp] at hb
          · simp only [hrp, Option.bind_some] at hb
            obtain ⟨r', hown', hk, hi', hget⟩ := recPort_spec hrp
            rw [hown] at hown'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hown')
            obtain ⟨hi, hr, -⟩ := ownerOf_spec hown
            obtain ⟨hlt, hex⟩ := exposedEnd_owner hPF hi hr hk hi'
            have hxb : (Expr.tgtEnds p.1.1 r)[portOffset p i k + i'] = (x, b) := by
              rw [List.getElem?_eq_getElem hlt] at hget
              exact Option.some.inj hget
            have hc := cross_final X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
              leaf hB hT w hPL hrib hi hk hi' hb
            rw [hex, hxb] at hc
            exact hc
        · simp only [bPartner, hown, hj] at hb
          obtain rfl := Option.some.inj hb
          exact hIn.join x b i r hown e'' hj
  | term v k i =>
      obtain ⟨hv, ⟨l, hl⟩, hk, hi, -⟩ := mem_endsOf_term.mp he
      have hc := cross_final X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
        leaf hB hT w hPL hrib hv hk hi hb
      rw [exposedEnd_inl hl] at hc
      exact hc

end Final

end CutGraph

end SymPlGH.Record.Direct
