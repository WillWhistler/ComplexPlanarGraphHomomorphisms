module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCovered
public import SymPlGH.Paper.Section14RecordMoveClearVertexGaps
public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreVerts
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvFace

/-!
# The clearing of a vertex keeps the record covered (Theorem 14.10, Lemma 14.11)

The clearing of the tree of a vertex (`Record.clearVertex`) appends nodes to the program (the strings of the stacks
of the cleared tree) and, in each content, the cups of the gaps between consecutive chains of the cleared tree. A cup
placed by the clearing is on the node of the string of the stack of a gap (`clearFaces_new_cups`), which is a node of
the new program (`clearData_gaps_lt`), and the old nodes stay covered over the extended program. So the clearing keeps
the record covered (`clearVertex_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The cups come from the gaps -/

mutual
/-- The contour of a tree has no gap. -/
theorem RTree.toks_not_gap : ∀ (t : RTree) (g : Option ℕ), CTok.gap g ∉ t.toks
  | .equality cs, g => RForest.toks_not_gap cs g
  | .crossing key p _ c, g => by
    simp [RTree.toks, RTree.toks_not_gap c g]
  | .readout key _ p _, g => by simp [RTree.toks]
  | .corner c, g => by simp [RTree.toks]

/-- The contour of a forest has no gap. -/
theorem RForest.toks_not_gap : ∀ (cs : RForest) (g : Option ℕ), CTok.gap g ∉ cs.toks
  | .nil, g => by simp [RForest.toks]
  | .cons t rest, g => by
    simp only [RForest.toks, List.mem_append, not_or]
    exact ⟨RTree.toks_not_gap t g, RForest.toks_not_gap rest g⟩
end

/-- **A gap of the contour of chains is one of the gaps listed.** -/
theorem chainToks_gap : ∀ (ch : List RTree) (gp : List (Option ℕ)) (g : Option ℕ),
    CTok.gap g ∈ chainToks ch gp → g ∈ gp
  | [], _, g, h => by simp [chainToks] at h
  | [c], _, g, h => absurd h (RTree.toks_not_gap c g)
  | c :: c' :: cs, g₀ :: gs, g, h => by
    simp only [chainToks, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact absurd h (RTree.toks_not_gap c g)
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (chainToks_gap (c' :: cs) gs g h)
  | c :: c' :: cs, [], g, h => by
    simp only [chainToks, List.mem_append] at h
    rcases h with h | h
    · exact absurd h (RTree.toks_not_gap c g)
    · exact chainToks_gap (c' :: cs) [] g h

/-- **A cup of a sector is on the node of one of its gaps.** -/
theorem secCups_gap (ws : WordProgram) : ∀ (s : List CTok) (n : ℕ), ∀ c ∈ secCups ws s n, CTok.gap (some c.2) ∈ s
  | [], n, c, hc => by simp [secCups] at hc
  | .item it :: rest, n, c, hc => List.mem_cons_of_mem _ (secCups_gap ws rest _ c hc)
  | .gap (some p) :: rest, n, c, hc => by
    simp only [secCups, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (secCups_gap ws rest n c hc)
  | .gap none :: rest, n, c, hc => List.mem_cons_of_mem _ (secCups_gap ws rest n c hc)
  | .corner _ :: rest, n, c, hc => List.mem_cons_of_mem _ (secCups_gap ws rest n c hc)

/-- What the cups of the clearing are on: the node of a gap of a sector. -/
def SecGapNode (secs : List (List CTok)) (p : ℕ) : Prop := ∃ s ∈ secs, CTok.gap (some p) ∈ s

theorem clearEntryCups_gap (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) (a a' : ℕ)
    (en : List RItem) : ∀ c ∈ clearEntryCups r ws x secs a a' en, SecGapNode secs c.2 := by
  intro c hc
  unfold clearEntryCups at hc
  split at hc
  · rename_i j _
    have hg := secCups_gap ws _ _ c hc
    by_cases hj : j < secs.length
    · exact ⟨secs[j], List.getElem_mem hj, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hg⟩
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj)] at hg
  · simp at hc

theorem runCups_gap (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (qs : List ((ℕ × ℕ) × List RItem)), ∀ c ∈ runCups r ws x secs qs, SecGapNode secs c.2
  | [], c, hc => by simp [runCups] at hc
  | q :: qs, c, hc => by
    simp only [runCups, List.mem_append, List.mem_map] at hc
    rcases hc with hc | ⟨c', hc', rfl⟩
    · exact clearEntryCups_gap r ws x secs _ _ _ c hc
    · exact runCups_gap r ws x secs qs c' hc'

theorem clearFaceCups_gap (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok))
    (f : List ℕ × List (List RItem) × ℕ) : ∀ c ∈ clearFaceCups r ws x secs f, SecGapNode secs c.2 :=
  runCups_gap r ws x secs _

/-- **Placing cups appends cups on their nodes.** -/
theorem placeCups_new : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    ∃ more, (placeCups s cups).1 = s.1 ++ more ∧ ∀ e ∈ more, ∃ c ∈ cups, ∃ a i, e = .placeCup c.2 a i
  | [], s => ⟨[], by simp [placeCups], by simp⟩
  | c :: cups, s => by
    have h₁ : ∃ m, (placeOneCup s c).1 = s.1 ++ m ∧ ∀ e ∈ m, ∃ a i, e = .placeCup c.2 a i := by
      unfold placeOneCup
      split
      · refine ⟨_, rfl, ?_⟩
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
      · refine ⟨_, rfl, ?_⟩
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact ⟨_, _, rfl⟩
    obtain ⟨m, hm, hmd⟩ := h₁
    obtain ⟨m', hm', hmd'⟩ := placeCups_new cups (placeOneCup s c)
    refine ⟨m ++ m', ?_, ?_⟩
    · show (placeCups (placeOneCup s c) cups).1 = _
      rw [hm', hm, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨a, i, h⟩ := hmd e he
        exact ⟨c, List.mem_cons_self, a, i, h⟩
      · obtain ⟨c', hc', a, i, h⟩ := hmd' e he
        exact ⟨c', List.mem_cons_of_mem _ hc', a, i, h⟩

/-- **The clearing of the faces appends cups on the nodes of the gaps.** -/
theorem clearFaces_new_cups (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      ∃ more, (clearFaces r ws x secs fs s).2.1 = s.1 ++ more ∧
        ∀ e ∈ more, ∃ p a i, SecGapNode secs p ∧ e = .placeCup p a i
  | [], s => ⟨[], by simp [clearFaces], by simp⟩
  | f :: fs, s => by
    obtain ⟨m, hm, hmd⟩ := placeCups_new (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
    obtain ⟨m', hm', hmd'⟩ := clearFaces_new_cups r ws x secs fs
      ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
        (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1)
    refine ⟨m ++ m', ?_, ?_⟩
    · show (clearFaces r ws x secs fs _).2.1 = _
      rw [hm']
      simp only at hm
      rw [hm, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨c, hc, a, i, h⟩ := hmd e he
        exact ⟨c.2, a, i, clearFaceCups_gap r ws x secs f c hc, h⟩
      · exact hmd' e he

/-! ## The gaps are nodes of the new program -/

/-- **The nodes of the gaps of the clearing are nodes of its program.** -/
theorem clearData_gaps_lt {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (h : r.clearData x = some (ρ, ch, gp, ws)) (hB : Backward r.program)
    (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length) (hfit : ∀ t ∈ r.trees, t.ReadoutsFit r.program) :
    ∀ o ∈ gp, ∀ P, o = some P → P < ws.length := by
  unfold Record.clearData at h
  split_ifs at h with hi
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl, rfl⟩ := h
  set v := r.vertexTrees[r.hubIndex x]
  have hmem : v.2 ∈ r.trees := by
    simp only [Record.trees, List.mem_append, List.mem_map]
    exact .inl ⟨v, List.getElem_mem hi, rfl⟩
  have hn : (rerootAt r.graph r.freshKey x v.1 v.2).NodesBelow r.program.length := by
    unfold rerootAt
    split_ifs with hc
    · exact (RTree.rerootIn_facts r.program r.freshKey (r.graph.cname x) v.2 (.corner (r.graph.cname v.1))
        (fun κ hκ => keys_lt_freshKey hmem hκ)
        (hbelow _ hmem) (hfit _ hmem) (by simp [RTree.keys]) trivial trivial).2.1
    · exact hbelow _ hmem
  exact (RTree.bareGaps_words _ none (r.program, r.freshKey + r.freshKey) hB hn (by simp) (fun _ _ _ => 0)).2

/-! ## The clearing keeps the record covered -/

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The clearing of a vertex keeps the record covered**: the old nodes over the extended program, the cups on the
nodes of the gaps. -/
theorem clearVertex_covered (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {letters : List ℕ} {r : Record}
    (hI : StageInv K letters r) (hcov : Record.Covered Cat K r) (x : ℕ) :
    Record.Covered Cat K (r.clearVertex x) := by
  unfold Record.clearVertex
  split
  · exact hcov
  · rename_i ρ ch gp ws hcd
    obtain ⟨hB', more, hws⟩ := clearData_program hcd hI.backward hI.treesBelow hI.fit
    have hP : Cat.ProgExt r.program ws := by
      rw [hws]; exact ⟨hCat r.program more hI.backward, ⟨more, rfl⟩, hI.backward⟩
    have hgap := clearData_gaps_lt hcd hI.backward hI.treesBelow hI.fit
    obtain ⟨m, hm, hmd⟩ := clearFaces_new_cups r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
    intro e he
    simp only at he ⊢
    rw [hm, List.mem_append] at he
    rcases he with he | he
    · exact PlusCatalogue.nodeCovered_ext Cat hP K hK e (hI.exprsBelow e he) (hcov e he)
    · obtain ⟨p, a, i, ⟨s, hs, hps⟩, rfl⟩ := hmd e he
      have hg := chainToks_gap ch gp _ (splitCorners_sub _ s hs _ hps)
      exact hgap _ hg p rfl

end SymPlGH.Paper.Section14Record
