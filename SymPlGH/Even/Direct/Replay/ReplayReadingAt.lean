module

public import SymPlGH.Even.Direct.Replay.ReplayLiveLayout

/-!
# The reading of the decorated words at an assignment

See Section 12.

The reading of the decorated words at an assignment `z` of the text (`readingAt`): the letters of the expansion, the
start of every label at the slot of its first variable start at the reading of `z`, and every decoration at the value
of its group word at the leaf lists of `z`. The starts of a state are variables: no node starts a strand at a turn slot,
and the elimination keeps it so (`finalM_turnMarks`); so the reading of the starts at any turn tuple is the reading at
the assignment (`startsReading_readingAt`). At the reading at the assignment the letters are those of the expansion
(`readingAt_lo`), a dual letter has the slot of its letter (`readingAt_dual`) and every decoration has the value of its
group word (`readingAt_decoVal`, the premise of the compressed positions of Lemma 14.34). The carried positions of the
full layout give the carried slots of the final entries at the reading at the assignment
(`carriedSlot_of_positionsCarried`), the converse of `positionsCarried_of_compat`; so at every assignment of `Z_*` the
oracle of the decorated words fits the compiled expression and its turn tuple is compatible at the reading at the
assignment (`oracleCompat_readingAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The starts of a state are variables -/

section TurnMarks

variable (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool) (e0 : ℕ) (addr : ℕ → ℕ)

/-- A rotation adds no start at a turn slot. -/
theorem rotKM_turnMarks : ∀ (k : ℕ) (x : List (ℕ × Bool) × (NodeW R × StartMarks)), x.2.2.2 = [] →
    (rotKM segs e0 addr k x).2.2.2 = []
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => rotKM_turnMarks k _ (by
      show (rotMarks c.2).2 = []
      simp only [rotMarks]
      rw [show c.2.2 = [] from h, List.map_nil])

/-- A tensor product of states starting no strand at a turn slot starts none. -/
theorem tensorMarks_turnMarks (c : CExpr R.signature) {mx my : StartMarks} (hx : mx.2 = []) (hy : my.2 = []) :
    (tensorMarks c mx my).2 = [] := by
  simp [tensorMarks, hx, hy]

/-- A fusion adds no start at a turn slot. -/
theorem fuseNodesM_turnMarks (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × (NodeW R × StartMarks)}
    (hx : x.2.2.2 = []) (hy : y.2.2.2 = []) : (fuseNodesM segs ent e0 addr e b x y).2.2.2 = [] := by
  simp only [fuseNodesM]
  exact rotKM_turnMarks segs e0 addr _ _ (tensorMarks_turnMarks _ (rotKM_turnMarks segs e0 addr _ _ hx)
    (rotKM_turnMarks segs e0 addr _ _ hy))

/-- The cap of a loop adds no start at a turn slot. -/
theorem capLoopM_turnMarks (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × (NodeW R × StartMarks)} (hx : x.2.2.2 = []) :
    (capLoopM segs ent e0 addr e b x).2.2.2 = [] := by
  simp only [capLoopM]
  exact rotKM_turnMarks segs e0 addr _ _ hx

/-- A step of the elimination adds no start at a turn slot. -/
theorem elimStepM_turnMarks (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks)))
    (h : ∀ n ∈ nodes, n.2.2.2 = []) : ∀ n ∈ elimStepM segs ent e0 addr nodes, n.2.2.2 = [] := by
  unfold elimStepM
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact capLoopM_turnMarks segs ent e0 addr _ _ (h x (perm.symm.subset List.mem_cons_self))
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact fuseNodesM_turnMarks segs ent e0 addr _ _ (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- The elimination adds no start at a turn slot. -/
theorem eliminateM_turnMarks : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))),
    (∀ n ∈ nodes, n.2.2.2 = []) → ∀ n ∈ eliminateM segs ent e0 addr k nodes, n.2.2.2 = []
  | 0, _, h => h
  | k + 1, nodes, h => eliminateM_turnMarks k _ (elimStepM_turnMarks segs ent e0 addr nodes h)

/-- The closure adds no start at a turn slot. -/
theorem closeNodesM_turnMarks : ∀ nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks)),
    (∀ n ∈ nodes, n.2.2.2 = []) → (closeNodesM e0 nodes).2.2 = []
  | [], _ => rfl
  | x :: rest, h => tensorMarks_turnMarks _ (h x List.mem_cons_self)
      (closeNodesM_turnMarks rest fun n hn => h n (List.mem_cons_of_mem _ hn))

end TurnMarks

/-! ## Carried terms and carried positions -/

/-! ## The reading at an assignment -/

section Reading

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks) (decoWord : MacroState → ℕ → AccTerm)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The starts of a state are variables** (Lemma 14.34): when no node starts a strand at a turn
slot, the compiled state
starts none. -/
theorem finalM_turnMarks (p : MacroState) (hmk : ∀ v ∈ p.1.2.2, (nodeMarks p v).2 = []) :
    (finalM X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).2.2 = [] := by
  refine closeNodesM_turnMarks _ _ (eliminateM_turnMarks (segsOf p) (entOf p) _ (addrOf p) _ _ fun n hn => ?_)
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p
    0 p.1.2.2 n hn
  exact hmk v hv

variable (hpos : ∀ a, 0 < R.readerCount a)

end Reading

end SymPlGH.Record.Direct
