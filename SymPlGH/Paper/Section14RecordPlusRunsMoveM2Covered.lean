module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCovered
public import SymPlGH.Paper.Section14RecordMoveM2Op
public import SymPlGH.Paper.Section14RecordMoveM2InvRunTyped
public import SymPlGH.Paper.Section14RecordMoveShadedString
public import SymPlGH.Paper.Section14RecordPushExprs

/-!
# The stages of the contraction keep the record covered (Lemma 14.8)

The closing stage of the contraction (`m2CloseStage`) appends the dual of the string of the pieces to the program and
two closings on it to the expressions; the old nodes stay covered (`PlusCatalogue.nodeCovered_ext`) and the closings
are on a node of the new program (`m2CloseStage_covered`). The contraction with its cups (`m2Core`) appends the
nodes of the string of the pieces and of the normal form to the program and cups on the piece nodes to the
expressions (`m2Core_covered`). The rotation of a content (`Record.rotFace`) appends to the expressions the
transports of its bank wires across the string of a node, identities and nodes reading no word; it keeps the record
covered when the catalogue covers the transports of the rotations (`PlusCatalogue.RotCovered`, `rotFace_covered`,
`m2RotStage_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The closing stage of the contraction keeps the record covered.** -/
theorem m2CloseStage_covered (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) (hcov : Record.Covered Cat K r)
    (dead : Bool) (top pos y : ℕ) : Record.Covered Cat K (m2CloseStage dead top pos y r) := by
  unfold m2CloseStage
  split
  · have hP : Cat.ProgExt r.program (r.program ++ [.dual y]) := ⟨hCat r.program _ hB, ⟨_, rfl⟩, hB⟩
    intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · exact PlusCatalogue.nodeCovered_ext Cat hP K hK e (hbelow e he) (hcov e he)
    · show r.program.length < (r.program ++ [WordNode.dual y]).length; simp
    · show r.program.length < (r.program ++ [WordNode.dual y]).length; simp
  · exact hcov

/-- Every node of a chain of cups is a cup on one of its piece nodes. -/
theorem mem_cupChain_pieces (ws : WordProgram) : ∀ (ps : List ℕ) (a i n : ℕ) (e : ENode), e ∈ cupChain ws ps a i n →
    ∃ p ∈ ps, ∃ a' i', e = .placeCup p a' i'
  | [], _, _, _, e, he => by simp [cupChain] at he
  | p :: ps, a, i, n, e, he => by
    simp only [cupChain, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨p, List.mem_cons_self, a, i, rfl⟩
    · obtain ⟨q, hq, a', i', rfl⟩ := mem_cupChain_pieces ws ps n (i + (ws.word p).length) (n + 1) e he
      exact ⟨q, List.mem_cons_of_mem _ hq, a', i', rfl⟩

/-- **The piece nodes are nodes of the program with the string of the pieces.** -/
theorem pieceNodes_lt {ws : WordProgram} (hB : Backward ws) (ps : List (ℕ × Bool))
    (hps : ∀ x ∈ ps, x.1 < ws.length) : ∀ p ∈ pieceNodes ws ps, p < (m2Write ws ps).1.length := by
  intro p hp
  have hne : ps ≠ [] := by rintro rfl; simp [pieceNodes] at hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hl := length_pieceNodes ws ps
  have hz : ((pieceNodes ws ps)[i], ps[i]'(by omega)) ∈ (pieceNodes ws ps).zip ps := by
    have hi' : i < ((pieceNodes ws ps).zip ps).length := by simp [List.length_zip]; omega
    have := List.getElem_mem hi'
    rwa [List.getElem_zip] at this
  have := (pieceNodes_word hB ps hps _ hz).1
  unfold m2Write
  simp only [hne, ↓reduceIte]
  exact this

/-- **The contraction with its cups keeps the record covered**: the old nodes over the extended program, the cups on
the piece nodes. -/
theorem m2Core_covered (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : RunInvCore K r)
    (hcov : Record.Covered Cat K r) {d : ℕ} {r' : Record} (h : m2Core r d = some r') : Record.Covered Cat K r' := by
  obtain ⟨more, hm⟩ := m2Core_program h
  have hP : Cat.ProgExt r.program r'.program := by
    rw [hm]; exact ⟨hCat r.program more hI.backward, ⟨more, rfl⟩, hI.backward⟩
  have hlen : (m2Write r.program (intervalPieces (r.m2Fz d))).1.length ≤ r'.program.length := by
    unfold m2Core at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨m₂, h₂⟩ := RTree.norm_grow (m2Merge (intervalPieces (r.m2Interval (r.m2z d))) (2 * r.keyBound)
      (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).2
      (r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d)))
      (r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d)))))
      ((m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1, 2 * r.keyBound + 1)
    show _ ≤ (RTree.norm _ _).2.1.1.length
    simp only at h₂
    rw [h₂, List.length_append]
    exact Nat.le_add_right _ _
  have hpn : ∀ p ∈ r.m2Pn d, p < r'.program.length := fun p hp =>
    lt_of_lt_of_le (pieceNodes_lt hI.backward _ (m2Pieces_below hI) p hp) hlen
  have hex : r'.exprs = r.exprs ++ cupChain r'.program (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d) r.exprs.length ++
      cupChain r'.program (r.m2Pn d) (r.m2Form d).map (r.m2Pos d) (r.exprs.length + (r.m2Pn d).length) := by
    unfold m2Core at h
    simp only [Option.some.injEq] at h
    subst h
    rfl
  intro e he
  rw [hex, List.mem_append, List.mem_append] at he
  rcases he with (he | he) | he
  · exact PlusCatalogue.nodeCovered_ext Cat hP K hK e (hI.exprsBelow e he) (hcov e he)
  · obtain ⟨p, hp, a', i', rfl⟩ := mem_cupChain_pieces _ _ _ _ _ e he
    exact hpn p hp
  · obtain ⟨p, hp, a', i', rfl⟩ := mem_cupChain_pieces _ _ _ _ _ e he
    exact hpn p hp

/-! ## The rotation stage -/

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The catalogue covers the transports of the rotations**: the transports keep the bank currents, the letters of
the wire types are old, and the transport of a bank wire across the string of a node on the listed letters is
covered. -/
def PlusCatalogue.RotCovered (Cat : PlusCatalogue P) (K : RecordKit) (ops : KitFormOps K Kt letters bank Gen) :
    Prop :=
  (Cat.BankClosed ∧ Cat.WiresOld) ∧
  ∀ (ws : WordProgram) (p : ℕ) (s : Bool) (b : ℕ), p < ws.length → bank s b →
    MagicBlocks.OnWord letters (ws.word p) → Cat.NodeCovered ws K (.transport p (ops.rotWire s (ws.word p) b) ops.rotInv)

theorem rotSideNode_covered (ops : KitFormOps K Kt letters bank Gen) (hrc : Cat.RotCovered K ops)
    {ws : WordProgram} {p : ℕ} (hp : p < ws.length) (hon : MagicBlocks.OnWord letters (ws.word p)) (s : Bool)
    (o : Option ℕ) (ho : OptBank bank s o) : Cat.NodeCovered ws K (rotSideNode ops s (ws.word p) p o) := by
  cases o with
  | none => exact hp
  | some b => exact hrc.2 ws p s b hp (ho b rfl) hon

/-- **The rotation of a content keeps the record covered.** -/
theorem rotFace_covered (ops : KitFormOps K Kt letters bank Gen) (hrc : Cat.RotCovered K ops)
    (hcov : Record.Covered Cat K r) (fi p k : ℕ) (hp : p < r.program.length)
    (hon : MagicBlocks.OnWord letters (r.program.word p))
    (hbank : ∀ fm, r.formOfNode (r.contentOf fi) = some fm → OptBank bank true fm.right ∧ OptBank bank false fm.left) :
    Record.Covered Cat K (r.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact hcov
  · rename_i fm hfm
    obtain ⟨hR, hL⟩ := hbank fm hfm
    intro e he
    change e ∈ (r.pushExprs (rotateNodes ops r fm p k)).exprs at he
    change Cat.NodeCovered (r.pushExprs (rotateNodes ops r fm p k)).program K e
    rw [Record.pushExprs_program]
    rw [Record.pushExprs_exprs, List.mem_append] at he
    rcases he with he | he
    · exact hcov e he
    · simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact rotSideNode_covered ops hrc hp hon true _ hR
      · exact rotSideNode_covered ops hrc hp hon false _ hL
      · exact hrc.1
      · trivial
      · trivial

/-- The node for the dual of the items read first is a node of the program with it, which extends the old one. -/
theorem m2RotDual_grow (hB : Backward r.program) {d : ℕ} (hw : r.m2Wrap d = true)
    (hl : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length) :
    (∃ more, (r.m2RotDual d).2 = r.program ++ more) ∧ (r.m2RotDual d).1 < (r.m2RotDual d).2.length := by
  set l := (r.m2RotItems d).reverse.map fun x => (x.1, !x.2) with hl'
  have hlb : ∀ x ∈ l, x.1 < r.program.length := fun x hx => by
    simp only [hl', List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hl y hy
  obtain ⟨⟨m, hm⟩, -, hP, -, -⟩ := pushAll_spec hB l hlb
  have hne : r.m2RotItems d ≠ [] := by
    simp only [Record.m2Wrap, decide_eq_true_eq] at hw; exact hw.2.2.2
  have hne' : l ≠ [] := by simp [hl', hne]
  obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne'
  obtain ⟨p, hp⟩ : ∃ p, (pushAll r.program l).1 = some p := by rw [hy]; exact ⟨_, rfl⟩
  have e1 : (r.m2RotDual d).1 = p := by
    show (pushAll r.program l).1.getD 0 = p
    rw [hp]; rfl
  have e2 : (r.m2RotDual d).2 = (pushAll r.program l).2 := rfl
  rw [e1, e2]
  exact ⟨⟨m, hm⟩, hP p hp⟩

/-- **The rotation stage of the contraction keeps the record covered**: the old nodes over the program with the node
for the dual of the items read first, then the rotation across that node. -/
theorem m2RotStage_covered (ops : KitFormOps K Kt letters bank Gen) (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hrc : Cat.RotCovered K ops) (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hcov : Record.Covered Cat K r) {d : ℕ} (hl : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length)
    (hon : r.m2Wrap d = true → MagicBlocks.OnWord letters ((r.m2RotDual d).2.word (r.m2RotDual d).1))
    (hbank : ∀ fm ∈ r.forms, OptBank bank true fm.right ∧ OptBank bank false fm.left) :
    Record.Covered Cat K (m2RotStage ops r d) := by
  unfold m2RotStage
  split
  · rename_i hw
    obtain ⟨⟨more, hm⟩, hp⟩ := m2RotDual_grow hB hw hl
    have hP : Cat.ProgExt r.program (r.m2RotDual d).2 := by
      rw [hm]; exact ⟨hCat r.program more hB, ⟨more, rfl⟩, hB⟩
    have hcov₀ : Record.Covered Cat K ({ r with program := (r.m2RotDual d).2 } : Record) := fun e he =>
      PlusCatalogue.nodeCovered_ext Cat hP K hK e (hbelow e he) (hcov e he)
    refine rotFace_covered ops hrc hcov₀ _ _ _ hp (hon hw) ?_
    intro fm hfm
    exact hbank fm (List.mem_of_find?_eq_some hfm)
  · exact hcov

end Rot

end SymPlGH.Paper.Section14Record
