module

public import SymPlGH.Paper.Section14RecordSubdivideDenotes

/-!
# The denotation after the subdivision of an edge: the faces and the assembly (proof of Lemma 14.11)

* `facesMatch_subdivide_iff`: the outer face and the inner white faces.
* `denotesE_subdivide_iff`: **an unmarked open state is the diagram of a record, with the enumeration `e`, exactly when
  the state with the edge of the white dart `a` subdivided is the diagram of the record with the edge of `e a`
  subdivided, with the enumeration `e.subdivide`.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {a : Dt}
variable {cn : ℕ}

/-- A white face of the state after the subdivision. -/
def subWhite (a : Dt) (w : WRec Dt) : WRec (Dt ⊕ Fin 4) := ⟨subDarts a w.ds, w.R⟩

theorem subdivide_whites : (st.subdivide a cn).whites = st.whites.map (subWhite a) := by
  show st.whites.map _ = _
  apply List.map_congr_left
  intro w _
  simp only [subWhite, insAfter_map_inl]

theorem subdivide_pieces_map : (st.subdivide a cn).pieces = st.pieces.map (OState.subPiece a) := rfl

theorem subdivide_frame_outerReading (ds₀ : List Dt) (hp : st.pieces = [.face ds₀])
    (hds : ∀ d ∈ ds₀, d ≠ st.S.right a) :
    (st.subdivide a cn).frame.outerReading = st.frame.outerReading := by
  have hp' : (st.subdivide a cn).pieces = [.face (subDarts a ds₀)] := by
    rw [subdivide_pieces_map, hp]; simp [OState.subPiece, insAfter_map_inl]
  have e1 : (st.subdivide a cn).frame.outerReading =
      afterMark ((st.subdivide a cn).frame.dc.reading (subDarts a ds₀)) markOne := by
    unfold Frame.outerReading
    rw [show (st.subdivide a cn).frame.pieces = (st.subdivide a cn).pieces from rfl, hp']
    rfl
  have e2 : st.frame.outerReading = afterMark (st.frame.dc.reading ds₀) markOne := by
    unfold Frame.outerReading
    rw [show st.frame.pieces = st.pieces from rfl, hp]
    rfl
  rw [e1, e2, reading_subdivide st a ds₀ hds]

/-- The conjunct of the faces. -/
def FacesConj (K : RecordKit) (r : Record) (nm : Naming) {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
    (e : D ≃ Fin m) (st : OState D) : Prop :=
  ∃ outer inner, r.faces = outer :: inner ∧
      (∃ ds₀, st.pieces = [.face ds₀] ∧
        FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap st.frame.outerReading) ∧
      ∃ ws : List (WRec D), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec D) =>
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws

theorem facesMatch_subdivide_iff (c : ℕ) (ha : st.C.faceColour a = false)
    (hw : ∀ w ∈ st.whites, ∀ d ∈ w.ds, st.C.faceColour d = false)
    (ho : ∀ L ∈ facePieces st.pieces, ∀ d ∈ L, st.C.faceColour d = false) :
    FacesConj K r nm e st ↔ FacesConj K (r.subdivide (e a).val c) nm e.subdivide (st.subdivide a cn) := by
  have hb : st.C.faceColour (st.S.right a) = true := by
    rw [st.C.colourAcrossEdge a, ha]; rfl
  have hnb : ∀ ds : List Dt, (∀ d ∈ ds, st.C.faceColour d = false) → ∀ d ∈ ds, d ≠ st.S.right a :=
    fun ds h d hd hh => by
      have := h d hd
      rw [hh, hb] at this
      exact absurd this (by simp)
  have hfaces : (r.subdivide (e a).val c).faces = r.faces.map (Record.subFace r.graph.count (e a).val) := rfl
  constructor
  · rintro ⟨outer, inner, hf, ⟨ds₀, hp, hm⟩, ws, hwp, hwf⟩
    have hds₀ : ∀ d ∈ ds₀, st.C.faceColour d = false := ho ds₀ (by rw [hp]; simp [facePieces])
    refine ⟨Record.subFace r.graph.count (e a).val outer, inner.map (Record.subFace r.graph.count (e a).val),
      by rw [hfaces, hf]; rfl, ⟨subDarts a ds₀, ?_, ?_⟩, ws.map (subWhite a), ?_, ?_⟩
    · rw [subdivide_pieces_map, hp]; simp [OState.subPiece, insAfter_map_inl]
    · rw [subdivide_frame_outerReading ds₀ hp (hnb _ hds₀)]
      exact (faceMatch_subdivide_iff c outer ds₀ st.outerMap _ ha hds₀).1 hm
    · rw [subdivide_whites]; exact hwp.map _
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine forall₂_imp_mem_lr hwf fun f _ w hwm h => ?_
      have hwd : ∀ d ∈ w.ds, st.C.faceColour d = false := hw w (hwp.subset hwm)
      show FaceMatch _ _ _ _ _ _ _ (subDarts a w.ds) w.R ((st.subdivide a cn).frame.dc.reading (subDarts a w.ds))
      rw [reading_subdivide st a w.ds (hnb _ hwd)]
      exact (faceMatch_subdivide_iff c f w.ds w.R _ ha hwd).1 h
  · rintro ⟨outer', inner', hf', ⟨ds₀', hp', hm'⟩, ws', hwp', hwf'⟩
    rw [hfaces] at hf'
    obtain ⟨outer, inner, hf, rfl, rfl⟩ : ∃ outer inner, r.faces = outer :: inner ∧
        outer' = Record.subFace r.graph.count (e a).val outer ∧
        inner' = inner.map (Record.subFace r.graph.count (e a).val) := by
      cases h : r.faces with
      | nil => rw [h] at hf'; simp at hf'
      | cons x xs =>
        rw [h, List.map_cons, List.cons.injEq] at hf'
        exact ⟨x, xs, rfl, hf'.1.symm, hf'.2.symm⟩
    rw [subdivide_pieces_map] at hp'
    obtain ⟨ds₀, hp, rfl⟩ : ∃ ds₀, st.pieces = [.face ds₀] ∧ ds₀' = subDarts a ds₀ := by
      cases h : st.pieces with
      | nil => rw [h] at hp'; simp at hp'
      | cons P rest =>
        rw [h, List.map_cons, List.cons.injEq] at hp'
        obtain ⟨h1, h2⟩ := hp'
        have hrest : rest = [] := by simpa using h2
        subst hrest
        cases P with
        | face ds => exact ⟨ds, rfl, by simp [OState.subPiece, insAfter_map_inl] at h1; exact h1.symm⟩
        | tree m t => simp [OState.subPiece] at h1
    have hds₀ : ∀ d ∈ ds₀, st.C.faceColour d = false := ho ds₀ (by rw [hp]; simp [facePieces])
    rw [← subdivide_pieces_map (cn := cn)] at hp'
    rw [subdivide_frame_outerReading ds₀ hp (hnb _ hds₀)] at hm'
    rw [subdivide_whites] at hwp'
    obtain ⟨ws, hwp, rfl⟩ := perm_map_exists (subWhite a) ws' st.whites hwp'
    refine ⟨outer, inner, hf, ⟨ds₀, hp, (faceMatch_subdivide_iff c outer ds₀ st.outerMap _ ha hds₀).2 hm'⟩,
      ws, hwp, ?_⟩
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hwf'
    refine forall₂_imp_mem_lr hwf' fun f _ w hwm h => ?_
    have hwd : ∀ d ∈ w.ds, st.C.faceColour d = false := hw w (hwp.subset hwm)
    have h' : FaceMatch _ _ _ _ _ _ _ (subDarts a w.ds) w.R
        ((st.subdivide a cn).frame.dc.reading (subDarts a w.ds)) := h
    rw [reading_subdivide st a w.ds (hnb _ hwd)] at h'
    exact (faceMatch_subdivide_iff c f w.ds w.R _ ha hwd).2 h'

/-! ## The trees, the legs and the corners -/

theorem toCTree_equality_nil (ws : WordProgram) : (RTree.equality .nil).toCTree ws nm = .copy .nil := by
  simp [RTree.toCTree, RForest.toCForest]

theorem strandTrees_subdivide (j c : ℕ) (hroots : ∀ w ∈ r.vertexTrees, w.1 < r.graph.count) :
    (r.subdivide j c).strandTrees nm = r.vertexTrees.map (fun v =>
        (r.graph.shore.getD v.1 false, v.2.toCTree r.program nm)) ++
      [((r.subdivide j c).graph.shore.getD (r.graph.count + 1) false, .copy .nil),
        ((r.subdivide j c).graph.shore.getD (r.graph.count + 3) false, .copy .nil)] ++
      r.stretches.flatMap fun s => s.2.map fun t => (t.1, t.2.toCTree r.program nm) := by
  unfold Record.strandTrees
  have h1 : r.vertexTrees.map (fun v => ((r.subdivide j c).graph.shore.getD v.1 false,
      v.2.toCTree (r.subdivide j c).program nm)) = r.vertexTrees.map (fun v =>
        (r.graph.shore.getD v.1 false, v.2.toCTree r.program nm)) := by
    apply List.map_congr_left
    intro v hv
    rw [sub_shore_getD, if_pos (hroots v hv)]; rfl
  simp only [Record.subdivide, List.map_append, List.flatMap_map] at h1 ⊢
  rw [h1]
  simp [toCTree_equality_nil]

theorem rtrees_subdivide (j c : ℕ) :
    (r.subdivide j c).rtrees = r.vertexTrees.map Prod.snd ++ [.equality .nil, .equality .nil] ++
      r.stretches.flatMap fun s => s.2.map Prod.snd := by
  simp [Record.rtrees, Record.subdivide, List.flatMap_map]

theorem ctrees_flatMap_subdivide (j c : ℕ) (g : CTree → List ℕ) (hg : g (.copy .nil) = []) :
    ((r.subdivide j c).ctrees nm).flatMap g = (r.ctrees nm).flatMap g := by
  simp [Record.ctrees, Record.subdivide, List.flatMap_map, List.flatMap_append, toCTree_equality_nil, hg]

theorem subdivide_corner_roots :
    (st.subdivide a cn).verts.map (fun v => (st.subdivide a cn).cname v.root) =
      st.verts.map (fun v => st.cname v.root) ++ [cn, cn + 1] := by
  simp [subdivide_verts, subVert, OState.subCname, Function.comp_def]

/-! ## The assembly -/

theorem denotesE_iff_parts (Kt : OpenKit) (K : RecordKit) (r : Record) (nm : Naming) {D : Type} [Fintype D]
    [DecidableEq D] (e : D ≃ Fin r.graph.count) (st : OState D) :
    DenotesE Kt K r nm e st ↔ K.A.dim = Kt.dim ∧ GraphMatch r e st ∧ VertsMatch Kt r nm e st ∧
      FringesMatch Kt r nm e st ∧ FacesConj K r nm e st ∧
      (∀ t ∈ r.strandTrees nm, ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), st.ltr a.1 = a.2) ∧
      (∀ t ∈ r.rtrees, ∀ o ∈ t.readoutLeaves,
        (names nm o.1 readSide 0 (r.program.word o.2.2.1).length).map st.ltr = r.program.word o.2.2.1) ∧
      st.legs.Perm ((r.ctrees nm).flatMap CTree.legs) ∧
      st.corners.Perm ((r.ctrees nm).flatMap CTree.leaves ++ st.verts.map fun v => st.cname v.root) := by
  unfold DenotesE GraphMatch VertsMatch FringesMatch FacesConj
  simp only [and_assoc]

/-- **The denotation after the subdivision of an edge** (proof of Lemma 14.11): an open state is the diagram of a
record with the enumeration `e` exactly when the state with the edge of the white dart `a` subdivided is the diagram
of the record with the edge of `e a` subdivided (the new corner names those of the state), with the enumeration
`e.subdivide`; the faces of the state are white. -/
theorem denotesE_subdivide_iff (ha : st.C.faceColour a = false)
    (hw : ∀ w ∈ st.whites, ∀ d ∈ w.ds, st.C.faceColour d = false)
    (ho : ∀ L ∈ facePieces st.pieces, ∀ d ∈ L, st.C.faceColour d = false) :
    DenotesE Kt K r nm e st ↔
      DenotesE Kt K (r.subdivide (e a).val cn) nm e.subdivide (st.subdivide a cn) := by
  rw [denotesE_iff_parts Kt K r nm e st,
    denotesE_iff_parts Kt K (r.subdivide (e a).val cn) nm e.subdivide (st.subdivide a cn)]
  have hstrand : ∀ (hroots : ∀ w ∈ r.vertexTrees, w.1 < r.graph.count),
      (∀ t ∈ r.strandTrees nm, ∀ x ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), st.ltr x.1 = x.2) ↔
      (∀ t ∈ (r.subdivide (e a).val cn).strandTrees nm,
        ∀ x ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), (st.subdivide a cn).ltr x.1 = x.2) := by
    intro hroots
    rw [strandTrees_subdivide _ _ hroots]
    unfold Record.strandTrees
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil]
    constructor
    · intro h t ht x hx
      rcases ht with (ht | ht) | ht
      · exact h t (.inl ht) x hx
      · rcases ht with rfl | rfl | ht
        · simp [CTree.legs, CForest.legs] at hx
        · simp [CTree.legs, CForest.legs] at hx
        · exact ht.elim
      · exact h t (.inr ht) x hx
    · intro h t ht x hx
      rcases ht with ht | ht
      · exact h t (.inl (.inl ht)) x hx
      · exact h t (.inr ht) x hx
  have hread : (∀ t ∈ r.rtrees, ∀ o ∈ t.readoutLeaves,
        (names nm o.1 readSide 0 (r.program.word o.2.2.1).length).map st.ltr = r.program.word o.2.2.1) ↔
      (∀ t ∈ (r.subdivide (e a).val cn).rtrees, ∀ o ∈ t.readoutLeaves,
        (names nm o.1 readSide 0 ((r.subdivide (e a).val cn).program.word o.2.2.1).length).map
          (st.subdivide a cn).ltr = (r.subdivide (e a).val cn).program.word o.2.2.1) := by
    rw [rtrees_subdivide]
    unfold Record.rtrees
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, Record.subdivide_program]
    constructor
    · intro h t ht o ho
      rcases ht with (ht | ht) | ht
      · exact h t (.inl ht) o ho
      · rcases ht with rfl | rfl | ht
        · simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
        · simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
        · exact ht.elim
      · exact h t (.inr ht) o ho
    · intro h t ht o ho
      rcases ht with ht | ht
      · exact h t (.inl (.inl ht)) o ho
      · exact h t (.inr ht) o ho
  have hlegs := ctrees_flatMap_subdivide (r := r) (nm := nm) (e a).val cn CTree.legs rfl
  have hleaves := ctrees_flatMap_subdivide (r := r) (nm := nm) (e a).val cn CTree.leaves rfl
  have hcorners : st.corners.Perm ((r.ctrees nm).flatMap CTree.leaves ++ st.verts.map fun v => st.cname v.root) ↔
      (st.subdivide a cn).corners.Perm (((r.subdivide (e a).val cn).ctrees nm).flatMap CTree.leaves ++
        (st.subdivide a cn).verts.map fun v => (st.subdivide a cn).cname v.root) := by
    rw [hleaves, subdivide_corner_roots, ← List.append_assoc]
    show _ ↔ (st.corners ++ [cn, cn + 1]).Perm _
    rw [List.perm_append_right_iff]
  constructor
  · rintro ⟨hd, hg, hv, hfr, hfa, hs, hr, hl, hc⟩
    have hb : r.subB (e a).val = (e (st.S.right a)).val := by rw [Record.subB, hg.2.1]
    exact ⟨hd, subdivide_graph_iff.1 hg, (vertsMatch_subdivide_iff _).1 hv,
      (fringesMatch_subdivide_iff _ hb).1 hfr, (facesMatch_subdivide_iff _ ha hw ho).1 hfa,
      (hstrand (vertsMatch_roots hv)).1 hs, hread.1 hr, by rw [hlegs]; exact hl, hcorners.1 hc⟩
  · rintro ⟨hd, hg, hv, hfr, hfa, hs, hr, hl, hc⟩
    have hg' := subdivide_graph_iff.2 hg
    have hv' := (vertsMatch_subdivide_iff _).2 hv
    have hb : r.subB (e a).val = (e (st.S.right a)).val := by rw [Record.subB, hg'.2.1]
    exact ⟨hd, hg', hv', (fringesMatch_subdivide_iff _ hb).2 hfr, (facesMatch_subdivide_iff _ ha hw ho).2 hfa,
      (hstrand (vertsMatch_roots hv')).2 hs, hread.2 hr, by rw [← hlegs]; exact hl, hcorners.2 hc⟩

end SymPlGH.Paper.Section14Record
