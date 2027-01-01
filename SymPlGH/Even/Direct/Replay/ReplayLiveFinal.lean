module

public import SymPlGH.Even.Direct.Replay.ReplayLiveLift
public import SymPlGH.Even.Direct.Replay.ReplayOracleAssemble

/-!
# The carried positions of a compatible turn tuple

See Section 12. From the live nodes of a terminal state,
ranked (an entering run is its own frame or, at a read run, free of frames), the compiled state is live with the empty
row (`liveIn_final`); it has no entering letter, so at every compatible turn tuple of the compiled expression reading
its starts every carried position holds (`liveCarried_full`): the circles return to their cuts and every reader slot of
a layer is the travelling position of its strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Live

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ) (rdOf : MacroState → ℕ × Bool → List Bool)

variable (nodeMarks : MacroState → MacroVertex → StartMarks)

/-- The instrumented nodes with their starts, from base `base`. -/
def nodesFromM (p : MacroState) (base : ℕ) (vs : List MacroVertex) :
    List (List (ℕ × Bool) × (NodeW R × StartMarks)) :=
  List.zipWith (fun n v => (n.1, (n.2, nodeMarks p v)))
    (nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs) vs

/-- There is one starting node per vertex. -/
theorem length_nodesFrom (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex),
    (nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs).length = vs.length
  | _, [] => rfl
  | base, v :: vs => by simp [nodesFrom, length_nodesFrom p _ vs]

/-- The starting nodes with marks project to the starting nodes. -/
theorem nodesFromM_map (p : MacroState) (base : ℕ) (vs : List MacroVertex) :
    (nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p base vs).map
      (mapSnd Prod.fst) =
      nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs := by
  unfold nodesFromM
  rw [List.map_zipWith]
  have := length_nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs
  refine List.ext_getElem (by simp [this]) fun i h₁ h₂ => ?_
  simp

/-- Every starting node with marks is the node of some vertex. -/
theorem mem_nodesFromM (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex) n,
    n ∈ nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p base vs →
      ∃ v ∈ vs, ∃ b, n = (v.2, (substW (AccTerm.shiftFrame b)
        (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v), nodeMarks p v))
  | _, [], _, h => by simp [nodesFromM] at h
  | base, v :: vs, n, h => by
      simp only [nodesFromM, nodesFrom, List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨v, List.mem_cons_self, base, rfl⟩
      · obtain ⟨v', hv', b, e⟩ := mem_nodesFromM p _ vs n h
        exact ⟨v', List.mem_cons_of_mem _ hv', b, e⟩

/-- **The instrumented nodes of a state with their starts.** -/
def stateNodesM (p : MacroState) : List (List (ℕ × Bool) × (NodeW R × StartMarks)) :=
  nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p 0 p.1.2.2

/-- **The frames placed before the vertex `i`** of a list of vertices, from the base `base`: the members of the runs of
the ports of the vertices before it. -/
def nodeFrameBase (p : MacroState) (base : ℕ) (vs : List MacroVertex) (i : ℕ) : ℕ :=
  base + ((vs.take i).map fun v => ((nodePorts p v).map List.length).sum).sum

/-- **A vertex of a state with the base of its frames**: the vertex `i` of the state after the frames of the vertices
before it. -/
def NodeBase (p : MacroState) (v : MacroVertex) (b : ℕ) : Prop :=
  ∃ i, ∃ hi : i < p.1.2.2.length, p.1.2.2[i] = v ∧ b = nodeFrameBase nodePorts p 0 p.1.2.2 i

/-- The frame base at an index is the base of the node there. -/
theorem nodeBase_idx (p : MacroState) (i : ℕ) (hi : i < p.1.2.2.length) :
    NodeBase nodePorts p p.1.2.2[i] (nodeFrameBase nodePorts p 0 p.1.2.2 i) :=
  ⟨i, hi, rfl, rfl⟩

/-- **A node of a list of vertices sits after the frames of the vertices before it.** -/
theorem mem_nodesFrom_idx (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex) n,
    n ∈ nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs →
      ∃ i, ∃ h : i < vs.length, n = (vs[i].2, substW (AccTerm.shiftFrame (nodeFrameBase nodePorts p base vs i))
        (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p vs[i]))
  | _, [], _, h => absurd h List.not_mem_nil
  | base, v :: vs, n, h => by
      simp only [nodesFrom, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · obtain ⟨i, hi, e⟩ := mem_nodesFrom_idx p _ vs n h
        have hb : nodeFrameBase nodePorts p (base + ((nodePorts p v).map List.length).sum) vs i =
            nodeFrameBase nodePorts p base (v :: vs) (i + 1) := by
          simp [nodeFrameBase, List.take_succ_cons, Nat.add_assoc]
        refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
        rw [e, hb]
        rfl

/-- **The instrumented node of a vertex sits after the frames of the vertices before it.** -/
theorem mem_nodesFromM_idx (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex) n,
    n ∈ nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p base vs →
      ∃ i, ∃ h : i < vs.length, n = (vs[i].2, (substW (AccTerm.shiftFrame (nodeFrameBase nodePorts p base vs i))
        (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p vs[i]), nodeMarks p vs[i]))
  | _, [], _, h => by simp [nodesFromM] at h
  | base, v :: vs, n, h => by
      simp only [nodesFromM, nodesFrom, List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · obtain ⟨i, hi, e⟩ := mem_nodesFromM_idx p _ vs n h
        have hb : nodeFrameBase nodePorts p (base + ((nodePorts p v).map List.length).sum) vs i =
            nodeFrameBase nodePorts p base (v :: vs) (i + 1) := by
          simp [nodeFrameBase, List.take_succ_cons, Nat.add_assoc]
        refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
        rw [e, hb]
        rfl

/-- **The compiled state with its starts.** -/
def finalM (p : MacroState) : NodeW R × StartMarks :=
  closeNodesM (progOf p).length
    (eliminateM (segsOf p) (entOf p) (progOf p).length (addrOf p) p.1.ribbonNames.length
      (stateNodesM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p))

/-- The final node with marks projects to the final node with words. -/
theorem finalM_fst (p : MacroState) :
    (finalM X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).1 =
      finalW X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p := by
  rw [finalM, closeNodesM_fst, eliminateM_map, stateNodesM, nodesFromM_map]
  rfl

end Live

end SymPlGH.Record.Direct
