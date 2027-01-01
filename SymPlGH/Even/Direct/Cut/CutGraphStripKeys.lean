module

public import SymPlGH.Even.Direct.Cut.CutGraphBaseFinal

/-!
# The strip nodes of the compiled expression sit at keys of word nodes

Lemmas 14.23 and 14.37.

Every table of strip kind of the compiled expression of a state sits at a key of the tracking elimination whose origin
is a word node of a vertex with that table at that place of the expression of the vertex (`stripAt_finalKt`): the steps
of the elimination add only cups, caps and identities, and move the keys with the word nodes (`StripKeys`), and at the
start the strip nodes of every vertex are keys of its oracle values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Steps

variable {L : ExactFieldPresentation} {R : RecordDatum L} (isStrip : ℕ → Bool) (ex : ℕ → CExpr R.signature) (N : ℕ)

/-- **The strip nodes of a tracked node sit at keys of word nodes**: every table of strip kind of its expression is at
a key whose origin is a word node of a vertex `v < N`, with the same table at that place of the expression `ex v` of
the vertex. -/
def StripKeys (x : NodeKt R) : Prop :=
  ∀ off l s t, StripAt isStrip x.1 off l s t →
    ∃ v k, v < N ∧ (off, KeyOrigin.word v k) ∈ x.2.2.1 ∧ StripAt isStrip (ex v) k l s t

variable (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (e0 : ℕ) (addr : ℕ → ℕ)

/-- Rotating a node keeps its strip nodes at keys of word nodes. -/
theorem stripKeys_rotNodeKt (q : ℕ × Bool) (row : List (ℕ × Bool)) {x : NodeKt R}
    (h : StripKeys isStrip ex N x) : StripKeys isStrip ex N (rotNodeKt e0 addr q row x) := by
  intro off l s t hs
  obtain ⟨h2, hc⟩ := stripAt_rotNode e0 addr hs
  obtain ⟨v, k, hvN, hm, hk⟩ := h _ l s t hc
  refine ⟨v, k, hvN, ?_, hk⟩
  simp only [rotNodeKt]
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, ?_⟩))
  simp only [Prod.mk.injEq, and_true]
  omega

/-- Capping a node keeps its strip nodes at keys of word nodes. -/
theorem stripKeys_capNodeKt (p' : ℕ × Bool) (row : List (ℕ × Bool)) {x : NodeKt R}
    (h : StripKeys isStrip ex N x) : StripKeys isStrip ex N (capNodeKt NT Dd p e0 addr p' row x) := by
  intro off l s t hs
  obtain ⟨v, k, hvN, hm, hk⟩ := h off l s t (stripAt_capNode e0 addr hs)
  exact ⟨v, k, hvN, List.mem_append_left _ hm, hk⟩

/-- The tensor of two nodes keeps their strip nodes at keys of word nodes. -/
theorem stripKeys_tensorKt {x y : NodeKt R} (hx : StripKeys isStrip ex N x) (hy : StripKeys isStrip ex N y) :
    StripKeys isStrip ex N (tensorKt x y) := by
  intro off l s t hs
  rcases hs with hs | ⟨hle, hs⟩
  · obtain ⟨v, k, hvN, hm, hk⟩ := hx off l s t hs
    exact ⟨v, k, hvN, List.mem_append_left _ hm, hk⟩
  · obtain ⟨v, k, hvN, hm, hk⟩ := hy _ l s t hs
    refine ⟨v, k, hvN, List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, ?_⟩), hk⟩
    simp only [KeyOrigin.shift, Prod.mk.injEq, and_true]
    omega

/-- Iterated rotation keeps the strip nodes at keys of word nodes. -/
theorem stripKeys_rotKKt : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeKt R),
    StripKeys isStrip ex N s.2 → StripKeys isStrip ex N (rotKKt e0 addr k s).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (q :: row, _), h => stripKeys_rotKKt k _ (stripKeys_rotNodeKt isStrip ex N e0 addr q row h)

/-- Fusing two nodes keeps their strip nodes at keys of word nodes. -/
theorem stripKeys_fuseNodesKt (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeKt R}
    (hx : StripKeys isStrip ex N x.2) (hy : StripKeys isStrip ex N y.2) :
    StripKeys isStrip ex N (fuseNodesKt NT Dd p e0 addr e b x y).2 :=
  stripKeys_capNodeKt isStrip ex N NT Dd p e0 addr _ _ (stripKeys_rotKKt isStrip ex N e0 addr _ _
    (stripKeys_tensorKt isStrip ex N (stripKeys_rotKKt isStrip ex N e0 addr _ _ hx)
      (stripKeys_rotKKt isStrip ex N e0 addr _ _ hy)))

/-- Capping a loop keeps the strip nodes at keys of word nodes. -/
theorem stripKeys_capLoopKt (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeKt R}
    (hx : StripKeys isStrip ex N x.2) : StripKeys isStrip ex N (capLoopKt NT Dd p e0 addr e b x).2 :=
  stripKeys_capNodeKt isStrip ex N NT Dd p e0 addr _ _ (stripKeys_rotKKt isStrip ex N e0 addr _ _ hx)

/-- A tracking elimination step keeps the strip nodes at keys of word nodes. -/
theorem stripKeys_elimStepKt (nodes : List (List (ℕ × Bool) × NodeKt R))
    (h : ∀ n ∈ nodes, StripKeys isStrip ex N n.2) :
    ∀ n ∈ elimStepKt NT Dd p e0 addr nodes, StripKeys isStrip ex N n.2 := by
  unfold elimStepKt
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
    · exact h
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact stripKeys_capLoopKt isStrip ex N NT Dd p e0 addr _ _ (h x (perm.symm.subset List.mem_cons_self))
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact stripKeys_fuseNodesKt isStrip ex N NT Dd p e0 addr _ _ (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- The tracking elimination keeps the strip nodes at keys of word nodes. -/
theorem stripKeys_eliminateKt : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeKt R)),
    (∀ n ∈ nodes, StripKeys isStrip ex N n.2) → ∀ n ∈ eliminateKt NT Dd p e0 addr k nodes, StripKeys isStrip ex N n.2
  | 0, _, h => h
  | k + 1, nodes, h => stripKeys_eliminateKt k _ (stripKeys_elimStepKt isStrip ex N NT Dd p e0 addr nodes h)

/-- Closing the nodes keeps the strip nodes at keys of word nodes. -/
theorem stripKeys_closeNodesKt : ∀ nodes : List (List (ℕ × Bool) × NodeKt R),
    (∀ n ∈ nodes, StripKeys isStrip ex N n.2) → StripKeys isStrip ex N (closeNodesKt e0 nodes)
  | [], _ => fun _ _ _ _ h => h.elim
  | x :: rest, h => stripKeys_tensorKt isStrip ex N (h x List.mem_cons_self)
      (stripKeys_closeNodesKt rest fun n hn => h n (List.mem_cons_of_mem _ hn))

end Steps

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) (isStrip : ℕ → Bool)

/-- **Every table of strip kind of the compiled expression sits at a key of a word node with that table**
(Lemmas 14.23 and 14.37), when at the start the tables of strip kind of the expression of every vertex are keys of its
oracle values. -/
theorem stripAt_finalKt
    (hbase : ∀ v < p.1.2.2.length, ∀ off l s t,
      StripAt isStrip (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v)) off
        l s t → ∃ σ, (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).lookup off = some σ) :
    ∀ off l s t, StripAt isStrip (finalKt X NT T Dd hpos transportLabel coreOf rail p).1 off l s t →
      ∃ v k, v < p.1.2.2.length ∧
        (off, KeyOrigin.word v k) ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1 ∧
        StripAt isStrip (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v)) k
          l s t := by
  show StripKeys isStrip
    (fun v => nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v)) p.1.2.2.length
    (closeNodesKt (Dd.progOf p).length (eliminateKt NT Dd p (Dd.progOf p).length (Dd.addrOf p)
      p.1.ribbonNames.length (trackNodes X NT T Dd hpos transportLabel coreOf rail p)))
  refine stripKeys_closeNodesKt isStrip _ _ (Dd.progOf p).length _
    (stripKeys_eliminateKt isStrip _ _ NT Dd p (Dd.progOf p).length (Dd.addrOf p) _ _ ?_)
  intro n hn
  simp only [trackNodes, List.mem_map, List.mem_range] at hn
  obtain ⟨v, hv', rfl⟩ := hn
  intro off l s t hs
  obtain ⟨σ, hσ⟩ := hbase v hv' off l s t hs
  exact ⟨v, off, hv', List.mem_map.mpr ⟨(off, σ), mem_of_lookup_eq hσ, rfl⟩, hs⟩

end Final

end CutGraph

end SymPlGH.Record.Direct
