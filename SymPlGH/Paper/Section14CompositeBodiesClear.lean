module

public import SymPlGH.Paper.Section14CompositeBodiesStages
public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreVerts
public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit

/-!
# The constructions (C1) at the clearing of a vertex (Section 14.10, Lemma 14.43, 'A port is bounded')

The clearing of a vertex places cups in the contents of the faces and in the maps of their forms (`placeOneCup`): it
writes placed cups only, and the map of every new form is a placed cup. So it grows the record (`bGrow_clearVertex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
  {Dc Bc Lc c : ℕ}

/-- **The forms of a state of the clearing**: read on the record `r` with the expressions of the state and the program
`ws`, the map of every form has the shape. -/
def CupGood (Cat : PlusCatalogue P) (c : ℕ) (r : Record) (ws : WordProgram) (s : CupState) : Prop :=
  ∀ g ∈ s.2.1, Record.MapShape Cat c ({ r with exprs := s.1, program := ws } : Record) g.map

theorem placeOneCup_bgrow (r : Record) (ws : WordProgram) (s : CupState) (cc : ℕ × ℕ) :
    (∃ l, (placeOneCup s cc).1 = s.1 ++ l ∧ ∀ e ∈ l, ¬ ENode.BCritical e) ∧
      (CupGood Cat c r ws s → CupGood Cat c r ws (placeOneCup s cc)) := by
  unfold placeOneCup
  split
  · next fm _ =>
    have hx : ({ r with exprs := s.1, program := ws } : Record).Extends
        ({ r with exprs := s.1 ++ [.placeCup cc.2 fm.map cc.1, .placeCup cc.2 s.2.2 cc.1], program := ws } : Record) :=
      ⟨⟨[], by simp⟩, ⟨_, rfl⟩⟩
    refine ⟨⟨_, rfl, fun e he => ?_⟩, fun hG g hg => ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> simp [ENode.BCritical]
    · simp only [List.mem_map] at hg
      obtain ⟨h, hh, rfl⟩ := hg
      split_ifs
      · refine .one (e := .placeCup cc.2 fm.map cc.1) ?_ trivial
        show (s.1 ++ [.placeCup cc.2 fm.map cc.1, .placeCup cc.2 s.2.2 cc.1])[s.1.length]? = _
        simp
      · exact (hG h hh).extend hx
  · have hx : ({ r with exprs := s.1, program := ws } : Record).Extends
        ({ r with exprs := s.1 ++ [.placeCup cc.2 s.2.2 cc.1], program := ws } : Record) :=
      ⟨⟨[], by simp⟩, ⟨_, rfl⟩⟩
    refine ⟨⟨_, rfl, fun e he => ?_⟩, fun hG g hg => (hG g hg).extend hx⟩
    simp only [List.mem_singleton] at he
    subst he; simp [ENode.BCritical]

theorem placeCups_bgrow (r : Record) (ws : WordProgram) : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    (∃ l, (placeCups s cups).1 = s.1 ++ l ∧ ∀ e ∈ l, ¬ ENode.BCritical e) ∧
      (CupGood Cat c r ws s → CupGood Cat c r ws (placeCups s cups))
  | [], s => ⟨⟨[], by simp [placeCups], by simp⟩, fun h => by simpa [placeCups] using h⟩
  | cc :: cs, s => by
      obtain ⟨⟨l₁, e₁, s₁⟩, g₁⟩ := placeOneCup_bgrow (Cat := Cat) (c := c) r ws s cc
      obtain ⟨⟨l₂, e₂, s₂⟩, g₂⟩ := placeCups_bgrow r ws cs (placeOneCup s cc)
      refine ⟨⟨l₁ ++ l₂, ?_, fun e he => (List.mem_append.mp he).elim (s₁ e) (s₂ e)⟩, fun h => ?_⟩
      · show (placeCups (placeOneCup s cc) cs).1 = _
        rw [e₂, e₁, List.append_assoc]
      · exact g₂ (g₁ h)

theorem clearFaces_bgrow (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      (∃ l, (clearFaces r ws x secs fs s).2.1 = s.1 ++ l ∧ ∀ e ∈ l, ¬ ENode.BCritical e) ∧
        ((∀ g ∈ s.2, Record.MapShape Cat c ({ r with exprs := s.1, program := ws } : Record) g.map) →
          ∀ g ∈ (clearFaces r ws x secs fs s).2.2,
            Record.MapShape Cat c ({ r with exprs := (clearFaces r ws x secs fs s).2.1, program := ws } : Record) g.map)
  | [], s => ⟨⟨[], by simp [clearFaces], by simp⟩, fun h => by simpa [clearFaces] using h⟩
  | f :: fs, s => by
      obtain ⟨⟨l₁, e₁, s₁⟩, g₁⟩ := placeCups_bgrow (Cat := Cat) (c := c) r ws (clearFaceCups r ws x secs f)
        (s.1, s.2, f.2.2)
      obtain ⟨⟨l₂, e₂, s₂⟩, g₂⟩ := clearFaces_bgrow r ws x secs fs
        ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
          (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1)
      refine ⟨⟨l₁ ++ l₂, ?_, fun e he => (List.mem_append.mp he).elim (s₁ e) (s₂ e)⟩, fun h => ?_⟩
      · show (clearFaces r ws x secs fs _).2.1 = _
        rw [e₂, e₁]
        simp
      · exact g₂ (g₁ h)

/-- **The clearing of a vertex grows the record.** -/
theorem bGrow_clearVertex {r : Record} (hB : Backward r.program)
    (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length) (hfit : ∀ t ∈ r.trees, t.ReadoutsFit r.program)
    (x : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r (r.clearVertex x) := by
  unfold Record.clearVertex
  split
  · exact Record.BGrow.refl r
  next ρ ch gp ws hcd =>
  obtain ⟨-, more, hm⟩ := clearData_program hcd hB hbelow hfit
  obtain ⟨⟨l, el, sl⟩, g⟩ := clearFaces_bgrow (Cat := Cat) (c := c) r ws x (splitCorners (chainToks ch gp)) r.faces
    (r.exprs, r.forms)
  have hx : r.Extends { r with
      vertexTrees := r.vertexTrees.set (r.hubIndex x)
        (x, RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty))
      stretches := appendStretch r.stretches (r.graph.R x)
        ((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g))
      faces := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).1
      program := ws
      exprs := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.1
      forms := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.2 } :=
    ⟨⟨more, hm⟩, ⟨l, el⟩⟩
  refine ⟨hx, fun hF gm hgm => ?_, fun Rf hR _ => bCritOK_of_none el hR sl⟩
  have h0 : ∀ g ∈ (r.exprs, r.forms).2,
      Record.MapShape Cat c ({ r with exprs := (r.exprs, r.forms).1, program := ws } : Record) g.map :=
    fun g hg => (hF g hg).extend ⟨⟨more, hm⟩, ⟨[], by simp⟩⟩
  have := g h0 gm hgm
  exact this.extend ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

/-- **The normal form of the trees grows the record.** -/
theorem bGrow_normRec (r : Record) : Record.BGrow Cat leg K Dc Bc Lc c r (normRec r) := by
  obtain ⟨more, hm⟩ := normList_grow_rs r.trees (r.program, r.normKey)
  exact bGrow_of_same ⟨more, hm⟩ rfl rfl

end SymPlGH.Paper.Section14Composite
