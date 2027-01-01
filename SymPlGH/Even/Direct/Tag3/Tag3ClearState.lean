module

public import SymPlGH.Even.Direct.Tag3.Tag3ClearChord
public import SymPlGH.Even.Direct.MoveCreated
public import SymPlGH.Even.Direct.WordProgramNodes

/-!
# The clearing of a white bigon on the replay state

Theorem 14.10 and Lemma 14.23. The clearing of a white bigon acts on the
data of a written state (`clearData₀`: the drawing with the empty word of the move appended to its word program, the
host ribbons, COPY legs, roots, stems, fringe leaves, old nodes and face assignment of the state). Its new ribbons are
named in the slots above the fresh base of the state, and the state after it has the drawing of the data after the
eight steps and the events of the steps appended to its record (`tag3ClearState`). The data of a written state satisfy
the facts carried along the clearing at its start (`clearData₀_start`). The COPY legs at a vertex, in the rotation order
of the clause `copy_rot`, read from any of its darts give the order in which the clearing through COPY visits the other
legs (`LiveMap.CopyRot.order`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The darts at a vertex in the rotation order, read from one of them** (Section 14, the clause `copy_rot`): the COPY
legs at the vertex of a black dart `i` are the roots of a list that rotates to `i :: ds`, in which every dart is
followed by its image under two rotations and the last dart by `i`. -/
theorem LiveMap.CopyRot.order {M : LiveMap} {legs : ℕ → List ℕ} {root : ℕ → ℕ} (h : M.CopyRot legs root)
    (col : M.Coloured) {i : ℕ} (hi : i ∈ M.blackDarts) :
    ∃ bs ds : List ℕ, legs (M.vertex i) = bs.map root ∧ bs.IsRotated (i :: ds) ∧
      (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i) ∧
      (∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), i :: ds = pre ++ a :: c :: post → M.rot (M.rot a) = c) ∧
      ∀ z, ds.getLast? = some z → M.rot (M.rot z) = i := by
  have vi : M.vertex i ∈ M.vertexReps := col.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1
  obtain ⟨bs, p, hl, f⟩ := h _ vi
  have nd : bs.Nodup := p.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have ib : i ∈ bs := p.symm.subset (List.mem_filter.mpr ⟨hi, by simp⟩)
  obtain ⟨ds, hds⟩ := rotateAt_head ib
  have pr : (i :: ds).Perm bs := by rw [← hds]; exact rotateAt_perm i bs
  have ndr : (i :: ds).Nodup := pr.nodup_iff.mpr nd
  have fol : ∀ a ∈ i :: ds, (i :: ds).formPerm a = M.rot (M.rot a) := by
    intro a ha
    rw [← hds]
    unfold rotateAt
    rw [List.formPerm_rotate _ nd]
    exact f a (pr.subset ha)
  have rot : bs.IsRotated (i :: ds) := by rw [← hds]; exact (rotateAt_isRotated i bs).symm
  refine ⟨bs, ds, hl, rot, pr.trans p, fun pre a c post e => ?_, fun z hz => ?_⟩
  · have ha : a ∈ i :: ds := by rw [e]; simp
    rw [← fol a ha, e]
    have nd' : (pre ++ a :: c :: post).Nodup := by rw [← e]; exact ndr
    have := List.formPerm_apply_lt_getElem (pre ++ a :: c :: post) nd' pre.length (by simp)
    simpa [List.getElem_append_right] using this
  · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hz
    have hz' : z ∈ i :: (ys ++ [z]) := by simp
    rw [← fol z hz']
    simp

/-- **The data of a written state before the clearing**: its drawing with the empty word of the move appended to the
word program, and its host ribbons, COPY legs, roots, stems, fringe leaves, old nodes and face assignment. -/
def clearData₀ (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (rf : ℕ → ℕ) : ClearData :=
  ⟨s.1.extendWords [WordNode.empty], hostIn, legs, root, stem, fringe, old, rf⟩

/-- The words of the drawing of the data before the clearing are those of the state. -/
theorem clearData₀_word {s : MacroState} (h : NamesOK s.1) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (rf : ℕ → ℕ)
    {e : ℕ} (he : e ∈ s.1.2.1.map Prod.fst) :
    macroWord (clearData₀ s hostIn legs old root stem fringe rf).m e = macroWord s.1 e :=
  macroWord_extendWords' s.1 h [WordNode.empty] e he

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after the clearing of a white bigon** (Section 14): the drawing of the data after the eight
steps, with the slots above the fresh base of the state and the empty word of the move at the end of its word program,
and the events of the steps appended to the record. -/
def tag3ClearState (M : LiveMap) (D₀ : ClearData) (d : ℕ) (dsx dsy : List ℕ) (s : MacroState) : MacroState :=
  s.afterMove (T.tag3ClearD M D₀ d s.freshBase s.1.1.length dsx dsy).m
    (T.tag3ClearEvents M D₀ d s.freshBase s.1.1.length dsx dsy)

/-- **The data of a written state start the clearing** (Section 14): they write the live map with its face
assignment, their ribbons are below the fresh base, the appended word is empty, and the word program extends that of
the state. -/
theorem clearData₀_start {M : LiveMap} {s : MacroState} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    {rf : ℕ → ℕ} (W : WrittenData T M s.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1 old stem fringe rf) :
    let D₀ := clearData₀ s hostIn legs old root stem fringe rf
    D₀.Written T M ∧ D₀.Faces T M ∧ SlotsBelow s.freshBase 0 D₀.m ∧ D₀.m.1.word s.1.1.length = [] ∧
      s.1.1.length < D₀.m.1.length ∧ ∃ more, D₀.m.1 = s.1.1 ++ more := by
  intro D₀
  refine ⟨WrittenData.extendWords T (WrittenData.to_stem_physical T W) [WordNode.empty],
    StemFaces.extendWords T F (NamesOK.of_wellFormed W.wf) [WordNode.empty],
    fun e he => Or.inl (s.drawingName_lt_freshBase he), WordProgram.word_snoc_empty s.1.1, ?_, ⟨_, rfl⟩⟩
  show s.1.1.length < (s.1.1 ++ [WordNode.empty]).length
  simp

end ReplayTable

end SymPlGH.Record.Direct
