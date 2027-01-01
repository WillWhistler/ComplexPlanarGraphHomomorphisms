module

public import SymPlGH.Even.Direct.Replay.ReplayLiveLayout

/-!
# The carried positions and the starts of the compiled state

See Section 12. A state covers its carried positions by a
list of labels (`CoverIn`) when each reads a decorated letter of the program, at a reader variable of its expression,
with its label in the list. The rotations, tensor products and caps of the elimination keep it (`coverIn_rotKW`,
`coverIn_tensorW`, `coverIn_capNodeW`): a read entry of a cap carries the variable of the entering letter of a read
run, one letter, at the leaving letter, the same letter read from the other end of its ribbon, with the same label.
So the compiled state covers its carried positions when its nodes do (`coverIn_finalW`). The starts of the states are
reader variables along the elimination in the same way (`marksIn_finalM`), and the labels of the starts of the
compiled state are those of its nodes (`mem_marksLabels_finalM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Covered carried positions -/

section Cover

variable (P : DecoProgram) (labs : List (ℕ × ℕ))

variable {P labs}

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

variable (rd : ℕ × Bool → List Bool)
  (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)

end Cover

/-! ## Starts at reader variables -/

section Marks

/-- **The starts of a state are reader variables** of its expression. -/
def MarksIn (n : List (ℕ × Bool) × (NodeW R × StartMarks)) : Prop :=
  ∀ s ∈ n.2.2.1, ∃ a, (CExpr.varKinds n.2.1.1)[s.2]? = some (some a)

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- Rotation keeps the start marks in range. -/
theorem marksIn_rotKM : ∀ (k : ℕ) (s : List (ℕ × Bool) × (NodeW R × StartMarks)), MarksIn s →
    MarksIn (rotKM segs e0 addr k s)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      refine marksIn_rotKM k _ fun s hs => ?_
      obtain ⟨a, ha⟩ := h s hs
      refine ⟨a, ?_⟩
      show (CExpr.varKinds (rotNode e0 addr p row c.1.1))[s.2]? = some (some a)
      rw [varKinds_rotNode]
      exact ha

/-- The tensor of two nodes keeps the start marks in range. -/
theorem marksIn_tensor {x y : List (ℕ × Bool) × (NodeW R × StartMarks)} (hx : MarksIn x) (hy : MarksIn y) :
    MarksIn (x.1 ++ y.1, (tensorW x.2.1 y.2.1, tensorMarks x.2.1.1 x.2.2 y.2.2)) := by
  intro s hs
  simp only [tensorMarks, List.mem_append, List.mem_map] at hs
  rcases hs with hs | ⟨s', hs', rfl⟩
  · obtain ⟨a, ha⟩ := hx s hs
    have hlt : s.2 < (CExpr.varKinds x.2.1.1).length := (List.getElem?_eq_some_iff.mp ha).1
    refine ⟨a, ?_⟩
    simp only [tensorW, CExpr.varKinds]
    rw [List.getElem?_append_left hlt]
    exact ha
  · obtain ⟨a, ha⟩ := hy s' hs'
    refine ⟨a, ?_⟩
    simp only [tensorW, CExpr.varKinds]
    rw [List.getElem?_append_right (by unfold nVars; omega)]
    simpa [nVars] using ha

/-- Capping a node keeps the start marks in range. -/
theorem marksIn_cap (p' : ℕ × Bool) {t : List (ℕ × Bool) × (NodeW R × StartMarks)} (ht : MarksIn t) :
    MarksIn (t.1.drop 2, (capNodeW segs e0 addr ent p' (t.1.drop 2) t.2.1, t.2.2)) := by
  intro s hs
  obtain ⟨a, ha⟩ := ht s hs
  refine ⟨a, ?_⟩
  show (CExpr.varKinds (capNode e0 addr p' (t.1.drop 2) t.2.1.1))[s.2]? = some (some a)
  rw [varKinds_capNode]
  exact ha

/-- An elimination step keeps the start marks in range. -/
theorem marksIn_elimStepM (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))) (h : ∀ n ∈ nodes, MarksIn n) :
    ∀ n ∈ elimStepM segs ent e0 addr nodes, MarksIn n := by
  unfold elimStepM
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact marksIn_cap segs e0 addr ent _ (marksIn_rotKM segs e0 addr _ _ (h x (perm.symm.subset
          List.mem_cons_self)))
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact marksIn_cap segs e0 addr ent _ (marksIn_rotKM segs e0 addr _ _ (marksIn_tensor
        (marksIn_rotKM segs e0 addr _ _ (h x (perm.symm.subset List.mem_cons_self)))
        (marksIn_rotKM segs e0 addr _ _ (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- Elimination keeps the start marks in range. -/
theorem marksIn_eliminateM : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))),
    (∀ n ∈ nodes, MarksIn n) → ∀ n ∈ eliminateM segs ent e0 addr k nodes, MarksIn n
  | 0, _, h => h
  | k + 1, nodes, h => marksIn_eliminateM k _ (marksIn_elimStepM segs e0 addr ent nodes h)

/-- Every start of the closed nodes comes from a start mark in range. -/
theorem marksIn_closeNodesM : ∀ nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks)), (∀ n ∈ nodes, MarksIn n) →
    ∀ s ∈ (closeNodesM e0 nodes).2.1, ∃ a, (CExpr.varKinds (closeNodesM e0 nodes).1.1)[s.2]? = some (some a)
  | [], _ => by
      intro s hs
      simp [closeNodesM] at hs
  | x :: rest, h =>
      marksIn_tensor (x := x) (y := ([], closeNodesM e0 rest)) (h x List.mem_cons_self)
        (marksIn_closeNodesM rest fun n hn => h n (List.mem_cons_of_mem _ hn))

end Marks

/-! ## The compiled state -/

section Final

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ) (rdOf : MacroState → ℕ × Bool → List Bool)

/-- **The starts of the compiled state are reader variables** of the compiled expression, when the starts of its nodes
are reader variables of theirs. -/
theorem marksIn_finalM (p : MacroState)
    (hmk : ∀ v ∈ p.1.2.2, ∀ s ∈ (nodeMarks p v).1,
      ∃ a, (CExpr.varKinds (nodeExprReadsC X NT T progOf addrOf raOf capOf p v))[s.2]? = some (some a)) :
    ∀ s ∈ (finalM X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).2.1,
      ∃ a, (CExpr.varKinds (compressReplayC X NT T progOf addrOf raOf capOf p))[s.2]? = some (some a) := by
  have e1 : (finalM X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).1.1 =
      compressReplayC X NT T progOf addrOf raOf capOf p := by
    rw [finalM_fst, finalW_fst]
  rw [← e1]
  refine marksIn_closeNodesM (progOf p).length _ (marksIn_eliminateM (segsOf p) (progOf p).length (addrOf p)
    (entOf p) _ _ fun n hn => ?_)
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks
    p 0 _ n hn
  exact hmk v hv

/-- **The labels of the starts of the nodes are labels of the starts of the compiled state.** -/
theorem mem_marksLabels_finalM (p : MacroState) {l : ℕ × ℕ}
    (hl : l ∈ allLabels (stateNodesM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p)) :
    l ∈ marksLabels
      (finalM X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).2 :=
  ((labels_closeNodesM _ _).trans (labels_eliminateM (segsOf p) (entOf p) (progOf p).length (addrOf p) _ _)).mem_iff.mpr
    hl

/-- Every vertex has its starts among the instrumented nodes. -/
theorem marks_mem_nodesFromM (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex), ∀ v ∈ vs,
    ∃ n ∈ nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p base vs,
      n.2.2 = nodeMarks p v
  | _, [], _, h => absurd h List.not_mem_nil
  | base, w :: vs, v, h => by
      rcases List.mem_cons.mp h with rfl | h
      · simp only [nodesFromM, nodesFrom, List.zipWith_cons_cons]
        exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨n, hn, e⟩ := marks_mem_nodesFromM p (base + ((nodePorts p w).map List.length).sum) vs v h
        refine ⟨n, ?_, e⟩
        simp only [nodesFromM, nodesFrom, List.zipWith_cons_cons] at hn ⊢
        exact List.mem_cons_of_mem _ hn

end Final

end SymPlGH.Record.Direct
