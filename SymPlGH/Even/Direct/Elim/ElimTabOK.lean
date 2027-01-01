module

public import SymPlGH.Even.Direct.Elim.ElimTypedSteps
public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip
/-!
# The values at the tables along the elimination

Lemmas 14.23 and 14.37: the instrumented elimination moves the keys of
the values and maps their members, and its new values sit at cups and caps.

So when the values at the tables of every node have references of at most one letter (`TabOK`), so do those of every
state of the elimination (`tabOK_eliminateW`), of the closure (`tabOK_closeNodesW`) and of the compiled expression of a
state (`tabOK_finalW`), the keys staying distinct word nodes (`KeysOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Elim

variable {L : ExactFieldPresentation} {R : RecordDatum L} {P : DecoProgram}
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- **A map of the members keeps the values at the tables.** -/
theorem tabOK_substW (f : AccTerm → AccTerm) {x : NodeW R} (h : TabOK P x) : TabOK P (substW f x) := by
  intro t ht htab
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  rw [oneLetterRefs_map]
  exact h t₀ ht₀ htab

/-- Iterated rotation keeps the table values admissible. -/
theorem tabOK_rotKW : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R), KeysOK s.2 → TabOK P s.2 →
    TabOK P (rotKW segs e0 addr k s).2
  | 0, _, _, h => h
  | _ + 1, ([], _), _, h => h
  | k + 1, (p :: row, c), hk, h =>
      tabOK_rotKW k _ (keysOK_rotNodeW segs e0 addr p row c hk) (tabOK_rotNodeW segs e0 addr hk h)

/-- Fusing two nodes keeps the table values admissible. -/
theorem tabOK_fuseNodesW (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R} (kx : KeysOK x.2) (ky : KeysOK y.2)
    (hx : TabOK P x.2) (hy : TabOK P y.2) : TabOK P (fuseNodesW segs e0 addr ent e b x y).2 :=
  tabOK_capNodeW segs e0 addr ent
    (keysOK_rotKW segs e0 addr _ _ (keysOK_tensorW _ _ (keysOK_rotKW segs e0 addr _ _ kx)
      (keysOK_rotKW segs e0 addr _ _ ky)))
    (tabOK_rotKW segs e0 addr _ _ (keysOK_tensorW _ _ (keysOK_rotKW segs e0 addr _ _ kx)
        (keysOK_rotKW segs e0 addr _ _ ky))
      (tabOK_tensorW (keysOK_rotKW segs e0 addr _ _ kx) (tabOK_rotKW segs e0 addr _ _ kx hx)
        (tabOK_rotKW segs e0 addr _ _ ky hy)))

/-- Capping a loop keeps the table values admissible. -/
theorem tabOK_capLoopW (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R} (kx : KeysOK x.2) (hx : TabOK P x.2) :
    TabOK P (capLoopW segs e0 addr ent e b x).2 :=
  tabOK_capNodeW segs e0 addr ent (keysOK_rotKW segs e0 addr _ _ kx) (tabOK_rotKW segs e0 addr _ _ kx hx)

/-- An elimination step keeps the keys and table values admissible. -/
theorem tabOK_elimStepW (nodes : List (List (ℕ × Bool) × NodeW R))
    (h : ∀ n ∈ nodes, KeysOK n.2 ∧ TabOK P n.2) :
    ∀ n ∈ elimStepW segs e0 addr ent nodes, KeysOK n.2 ∧ TabOK P n.2 := by
  unfold elimStepW
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · have hx := h x (perm.symm.subset List.mem_cons_self)
        exact ⟨keysOK_capLoopW segs e0 addr ent _ _ _ hx.1, tabOK_capLoopW segs e0 addr ent _ _ hx.1 hx.2⟩
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · have hx := h x (perm.symm.subset List.mem_cons_self)
      have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ⟨keysOK_fuseNodesW segs e0 addr ent _ _ _ _ hx.1 hy.1,
        tabOK_fuseNodesW segs e0 addr ent _ _ hx.1 hy.1 hx.2 hy.2⟩
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- **The elimination keeps the values at the tables** with references of at most one letter, its keys distinct word
nodes. -/
theorem tabOK_eliminateW : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R)),
    (∀ n ∈ nodes, KeysOK n.2 ∧ TabOK P n.2) →
    ∀ n ∈ eliminateW segs e0 addr ent k nodes, KeysOK n.2 ∧ TabOK P n.2
  | 0, _, h => h
  | k + 1, nodes, h => tabOK_eliminateW k _ (tabOK_elimStepW segs e0 addr ent nodes h)

/-- **The closure keeps the values at the tables** with references of at most one letter. -/
theorem tabOK_closeNodesW : ∀ nodes : List (List (ℕ × Bool) × NodeW R),
    (∀ n ∈ nodes, KeysOK n.2 ∧ TabOK P n.2) → KeysOK (closeNodesW e0 nodes) ∧ TabOK P (closeNodesW e0 nodes)
  | [], _ => ⟨⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, fun _ h => absurd h List.not_mem_nil⟩
  | x :: rest, h => by
      obtain ⟨k1, t1⟩ := tabOK_closeNodesW rest fun n hn => h n (List.mem_cons_of_mem _ hn)
      have hx := h x List.mem_cons_self
      exact ⟨keysOK_tensorW _ _ hx.1 k1, tabOK_tensorW hx.1 hx.2 t1⟩

end Elim

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {P : DecoProgram} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

/-- **The values at the tables of the compiled expression of a state have references of at most one letter**
(Lemmas 14.34 and 14.37) when those of every node have, the keys of every node being distinct word nodes. -/
theorem tabOK_finalW (p : MacroState)
    (hbase : ∀ v ∈ p.1.2.2, KeysOK (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v) ∧
      TabOK P (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v)) :
    TabOK P (finalW X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p) := by
  have hn : ∀ n ∈ stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p,
      KeysOK n.2 ∧ TabOK P n.2 := by
    intro n hn
    obtain ⟨v, hv, b, rfl⟩ := mem_nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p 0 _ n hn
    exact ⟨keysOK_substW _ (hbase v hv).1, tabOK_substW _ (hbase v hv).2⟩
  exact (tabOK_closeNodesW (progOf p).length _
    (tabOK_eliminateW (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
      (stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p) hn)).2

end Final

end SymPlGH.Record.Direct
