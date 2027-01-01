module

public import SymPlGH.Paper.Section14RecordPlusRunsFormJuxtRecord
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTransferContent

/-!
# The markers of the merged content are letters (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

A marker of the expansion of a node is a leg of a local tensor (`markers_code_lt`): its port is that of a letter of
the alphabet, whose string has one letter (`marker_port_length`). The markers of the merged content are those of the
two contents moved to their places (`markers_mgZ6`), with the same ports; so each of them is a letter of the merged
content (`mgZ6_marker_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A marker with a port of nonempty string is a letter.** -/
theorem marker_letterAt {ws : WordProgram} {c : CExpr P.R.signature} {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers c)
    (hl : 0 < (portWordAt ws e.2.2).length) : LetterAt ws c 0 (e.1, 0) := by
  obtain ⟨f, hf, h1, h2, -⟩ := marker_leaf he
  refine ⟨f, hf, h1, .inl ?_⟩
  rw [h2, ← h1]
  simp only [runSrc, lettersAt, List.map_map]
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr hl, rfl⟩

/-- **The port of a marker of the expansion of a node has a string of one letter**: it is the port of a letter of a
leg of a local tensor. -/
theorem marker_port_length (htr : Cat.TransColour) {r : Record} (hcov : r.Covered Cat K) (c : ℕ)
    {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (Record.nodeTagged Cat K r c)) :
    (portWordAt (Cat.plusProgram r.program) e.2.2).length = 1 := by
  have hblk : Blk Cat r.program (recQ Cat K r) (Record.nodeTagged Cat K r c) := by
    unfold Record.nodeTagged
    cases hx : (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD
        c none with
    | none => exact .plain trivial
    | some x =>
        have hall := blk_plusFrom htr r hcov (r.exprLegs K) 0 [] r.exprs rfl rfl
          (fun c hc => absurd hc List.not_mem_nil)
        rcases Nat.lt_or_ge c (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 []
          r.exprs).length with hl | hl
        · rw [List.getD_eq_getElem _ _ hl] at hx
          exact hall _ (List.getElem_mem hl) x hx
        · rw [List.getD_eq_default _ _ hl] at hx; cases hx
  obtain ⟨f, hf, -, h2, hm⟩ := marker_leaf he
  rcases blk_leaf hblk 0 f hf with h | ⟨k, h⟩ | ⟨i, j, off, a, u, v, -, hlet, ha, h⟩
  · rw [h2] at h
    simp only [PlusCatalogue.FlowLeaf, PlusCatalogue.GoodTable] at h
    rw [h.1] at hm; cases hm
  · rw [h2] at h; cases h
  · rw [h2] at h
    simp only [legTag_eq, CExpr.table.injEq] at h
    rw [h.2.1]
    simp [portWordAt, Cat.word_leafAddr r.program a (hlet a (List.mem_of_getElem? ha)), length_dualWord']

/-! ## The markers of the merged content -/

section Merged

variable {ws : WordProgram}

theorem markers_rotO (o : Option (List (ℕ × Bool) × List (ℕ × Bool))) (x : CExpr P.R.signature) :
    ∃ a, markers (Cat.rotO ws o x) = (markers x).map fun e => (e.1 + a, e.2) := by
  cases o with
  | none => exact ⟨0, by simp [PlusCatalogue.rotO]⟩
  | some YC => exact ⟨_, markers_rotE (Cat := Cat) (ws := ws) (x := x) (Y := YC.1) (C := YC.2)⟩

theorem markers_closeO (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (x : CExpr P.R.signature) :
    markers (Cat.closeO ws o x) = markers x := by
  cases o with
  | none => rfl
  | some t => exact PlusCatalogue.markers_capStep (Cat := Cat) (ws := ws) x t.1 t.2.1 t.2.2

/-- **The markers of the merged content** are those of the two contents, moved to their places. -/
theorem markers_mgZ6 (xB xD : CExpr P.R.signature) (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
    (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) :
    ∃ a b, markers (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆) =
      (markers xB).map (fun e => (e.1 + a, e.2)) ++ (markers xD).map (fun e => (e.1 + b, e.2)) := by
  obtain ⟨a₁, h₁⟩ := markers_rotO (Cat := Cat) (ws := ws) o₁ xB
  obtain ⟨a₂, h₂⟩ := markers_rotO (Cat := Cat) (ws := ws) o₂ xD
  obtain ⟨a₅, h₅⟩ := markers_rotO (Cat := Cat) (ws := ws) o₅ (mgZ3 Cat ws xB xD o₁ o₂ o₃)
  refine ⟨a₁ + a₅, a₂ + leafCount (Cat.rotO ws o₁ xB) + a₅, ?_⟩
  unfold mgZ6 mgZ5
  rw [markers_closeO, h₅]
  unfold mgZ3
  rw [markers_closeO, mgT, markers_tensor, h₁, h₂]
  simp only [List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]

/-- **Every marker of the merged content is a letter of it.** -/
theorem mgZ6_marker_letter {xB xD : CExpr P.R.signature} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}
    (hB : ∀ e ∈ markers xB, 0 < (portWordAt (Cat.plusProgram ws) e.2.2).length)
    (hD : ∀ e ∈ markers xD, 0 < (portWordAt (Cat.plusProgram ws) e.2.2).length) :
    ∀ e ∈ markers (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆),
      LetterAt (Cat.plusProgram ws) (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆) 0 (e.1, 0) := by
  intro e he
  refine marker_letterAt he ?_
  obtain ⟨a, b, hm⟩ := markers_mgZ6 (Cat := Cat) (ws := ws) xB xD o₁ o₂ o₅ o₃ o₆
  rw [hm] at he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact hB y hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact hD y hy

end Merged

end SymPlGH.Paper.Section14Record
