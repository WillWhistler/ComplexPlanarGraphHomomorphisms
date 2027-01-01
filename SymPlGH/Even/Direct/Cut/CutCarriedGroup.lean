module

public import SymPlGH.Even.Direct.Cut.CutFinal

/-!
# The members of the carried positions with sharing in every group

Lemmas 14.23 and 14.37 (every group word is evaluated once; the members are group
words, so their values are those of the terms in every group of values of the leaves).

A member read at coordinates of the values of the cut graph has the value of the member read off a solution, at a leaf
assignment in any group (`eval_memberAtOf_group`). The shared group words of the carried positions of the build have
the values of the members read at coordinates (`build_carried_values_group`). So when the cut graph is correct, the
members of the carried positions of the positions with sharing have the values of the terms of the carried positions
off the rails of the instrumented elimination, at every leaf assignment in every group
(`positionsSharedAt_carried_group`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Members

variable {L : ExactFieldPresentation} {R : RecordDatum L} {rail : Letter → Bool} {p : MacroState}

/-- **A member read at coordinates is the member read off a solution**, in any group, when the values at the
coordinates of the ends it reads are those of the solution. -/
theorem eval_memberAtOf_group {G : Type} [Group G] {leaf : ℕ → G} {v : CEnd → CutValG G} {vals : List (CutValG G)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e)) :
    ∀ m : MemberRead, (∀ e ∈ m.ends, e ∈ endsOf rail p) → (memberAtOf rail p m).eval vals leaf = memberEval leaf v m
  | .at e g, h => by
      simp only [memberAtOf, MemberAt.eval, memberEval, hvals e (h e (by simp [MemberRead.ends])), Option.map_some,
        Option.getD_some]
  | .ratio t a b, h => by
      simp only [memberAtOf, MemberAt.eval, memberEval]
      rw [eval_memberAtOf_group hvals t fun e he => h e (by simp [MemberRead.ends, he]),
        eval_memberAtOf_group hvals a fun e he => h e (by simp [MemberRead.ends, he]),
        eval_memberAtOf_group hvals b fun e he => h e (by simp [MemberRead.ends, he])]

end Members

namespace CutReads

variable {L : ExactFieldPresentation} {R : RecordDatum L} (c : CutReads R)

/-- **The shared group words of the carried positions of the build have the values of the members read at
coordinates**, at every leaf assignment in every group, when the root is a node of the word program and every member
reads coordinates below the length of the values. -/
theorem build_carried_values_group (hroot : c.root < c.wp.length)
    (hcin : ∀ m ∈ c.carried, m.1.Below (WProg.wlen c.wp c.root)) {G : Type} [Group G] (leaf : ℕ → G) :
    c.build.carried.map (fun e => groupWordValue c.build.words leaf e.1) =
      c.carried.map (fun m => m.1.eval (c.vals leaf) leaf) := by
  have hlen : c.members.2.length = c.carried.length := by rw [c.members_spec.2.1, List.length_map]
  obtain ⟨hz1, -⟩ := map_zipWith_pair c.members.2 c.carried hlen
  show (List.zipWith (fun a m => (a, m.2)) c.members.2 c.carried).map
      (fun e => groupWordValue c.members.1 leaf e.1) = _
  have hf : (fun e : ℕ × (ℕ × ℕ × Bool) × ℕ => groupWordValue c.members.1 leaf e.1) =
      groupWordValue c.members.1 leaf ∘ Prod.fst := rfl
  rw [hf, ← List.map_map, hz1, c.members_spec.2.2 leaf, List.map_map]
  obtain ⟨Q2, hQ2⟩ := c.members_spec.1
  have hd : ∀ k < c.nf.1.length, groupWordValue c.terms.1 leaf k = groupWordValue c.members.1 leaf k := by
    intro k hk
    rw [hQ2, groupWordValue_append leaf _ _ (by have := c.nf_le_terms; omega)]
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_apply]
  rw [MemberAt.evalDecos_congr (decosAt_below c.trans_decos c.rootNode) hd leaf m.1,
    MemberAt.evalDecos_eq_eval (c.word_rootNode hroot leaf) leaf m.1 ?_]
  have hl : (c.vals leaf).length = WProg.wlen c.wp c.root := WProg.length_word _ _ _ _
  rw [hl]
  exact hcin m hm

end CutReads

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState} {TP : TablePieces listOne tsrc}

/-- **The members of the carried positions with sharing have the values of the terms in every group**
(Lemmas 14.34 and 14.37): from a starts list and read lists, when the cut graph of the state is
correct, its ports are off the
rails, the carried positions of the instrumented elimination are those of the tracking elimination and their members
off the rails read ends off the rails, the shared group word of every carried position of the output has, at every leaf
assignment in every group, the value of the term of the carried position off the rails of the instrumented
elimination. -/
theorem positionsSharedAt_carried_group
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT Dd rail listOne tsrc p ss) (hrd : ReadsList NT Dd p rd)
    (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT Dd rail listOne tsrc p) (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hcar : (decoFinalW X NT T Dd hpos transportLabel coreOf rail p).2.2.2.map Prod.snd =
      (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1.map Prod.snd)
    (hF4 : ∀ c ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1, carriedOffAt rail (Dd.prog p) c.2 →
      ∀ e ∈ c.1.ends, e ∈ endsOf rail p)
    {G : Type} [Group G] (leaf : ℕ → G) :
    (cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build.carried.map
        (fun e => groupWordValue
          (cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build.words leaf e.1) =
      (carriedOff rail (Dd.prog p) (decoFinalW X NT T Dd hpos transportLabel coreOf rail p).2.2.2).map
        (fun e => e.1.eval leaf (fun _ => 1)) := by
  set S := cutSystemOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hS
  set c := cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hc
  have hR := realizes_cutSystemOf (TP := TP) hseg hss hrd hC hE hF hRl hpr
  have hsol : ∀ {G' : Type} [Group G'] (leaf' : ℕ → G'), ∃ v, PathSol X NT T Dd hpos transportLabel coreOf rail
      listOne tsrc p leaf' v ∧ (∀ e ∈ endsOf rail p, (c.vals leaf')[cutCoord rail p e false]? = some (v e)) ∧
      (c.vals leaf').length = S.size := fun leaf' =>
    vals_cutReadsOf_of_sol (TP := TP) hseg hss hrd hC hE hF hRl hpr leaf' (hC.sol leaf')
  have hwlen : WProg.wlen c.wp c.root = S.size := by
    obtain ⟨v, -, -, hl⟩ := hsol (fun _ => (1 : R.Perms))
    rw [← hl]
    exact (WProg.length_word _ _ _ _).symm
  have hcin : ∀ m ∈ c.carried, m.1.Below (WProg.wlen c.wp c.root) := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    rw [hwlen]
    exact below_memberAtOf (fun e he => hR.lt e he false) x.1 (hF4 x hx1 hx2)
  rw [c.build_carried_values_group (valueWordF_root S) hcin leaf]
  obtain ⟨v, hv, hvals, -⟩ := hsol leaf
  show ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1.filter fun c =>
    carriedOffAt rail (Dd.prog p) c.2).map fun c => (memberAtOf rail p c.1, c.2)).map
      fun m => m.1.eval (c.vals leaf) leaf) = _
  rw [List.map_map, carriedOff_eq]
  have hmem : ∀ x ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1.filter (fun c =>
      carriedOffAt rail (Dd.prog p) c.2), ((fun m : MemberAt × (ℕ × ℕ × Bool) × ℕ => m.1.eval (c.vals leaf) leaf) ∘
        fun c => (memberAtOf rail p c.1, c.2)) x = memberEval leaf v x.1 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    exact eval_memberAtOf_group hvals x.1 (hF4 x hx1 hx2)
  rw [List.map_congr_left hmem]
  exact (map_filter_snd (carriedOffAt rail (Dd.prog p)) hcar.symm (hC.carried leaf v hv).symm)

end State

end CutGraph

end SymPlGH.Record.Direct
