module

public import SymPlGH.Paper.Section14RecordMoveM2RotAgree
public import SymPlGH.Paper.Section14RecordMoveM2FacesMoved

/-!
# The faces of a record agreeing up to its contents (Lemma 14.8)

Two records that agree up to the contents of their faces and an extension of the program (`M2RotAgree`) have the same
keys of the moved interval, the same old legs of it (`M2RotAgree.m2OldLegs_eq`), and the same entries at every dart of
corresponding faces (`M2RotAgree.face_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

namespace M2RotAgree

variable {K : RecordKit} {r r₁ : Record} (hA : M2RotAgree r r₁) (d : ℕ)
include hA

theorem m2IK_eq : r₁.m2IK d = r.m2IK d := by
  unfold Record.m2IK; rw [hA.m2Interval, hA.m2z]

/-- The old legs of the moved interval are read alike on the extended program. -/
theorem m2OldLegs_eq (hI : RunInvCore K r) (nm : Naming) : r₁.m2OldLegs nm d = r.m2OldLegs nm d := by
  obtain ⟨more, hm⟩ := hA.program
  unfold Record.m2OldLegs
  rw [hA.m2Interval, hA.m2z, hm]
  unfold readingLegs
  refine List.flatMap_congr fun it hit => ?_
  obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
  have hgt : g.2 ∈ r.trees := by
    unfold Record.m2Interval at hg
    simp only [List.mem_append] at hg
    have hs : ∀ i, ∀ g ∈ r.stretchOf i, g.2 ∈ r.trees := by
      intro i g hg
      unfold Record.stretchOf at hg
      cases hl : r.stretches.lookup i with
      | none => rw [hl] at hg; simp at hg
      | some l =>
        rw [hl, Option.getD_some] at hg
        simp only [Record.trees, List.mem_append, List.mem_flatMap, List.mem_map]
        have hmem : (i, l) ∈ r.stretches := by
          have key : ∀ L : List (ℕ × List (Bool × RTree)), L.lookup i = some l → (i, l) ∈ L := by
            intro L
            induction L with
            | nil => simp [List.lookup]
            | cons a L ih =>
              obtain ⟨j, c⟩ := a
              intro h
              simp only [List.lookup] at h
              split at h <;> simp_all
          exact key _ hl
        exact Or.inr ⟨(i, l), hmem, g, hg, rfl⟩
    rcases hg with (hg | hg) | hg
    · exact hs _ g hg
    · split_ifs at hg
      · simp at hg
      · simp only [List.mem_singleton] at hg
        subst hg
        unfold Record.treeAt
        cases hf : r.vertexTrees.find? (fun v => r.atVertex v.1 (r.m2z d)) with
        | none =>
          exfalso
          unfold Record.treeAt at hit
          rw [hf, Option.getD_none] at hit
          simp [RTree.ritems, RForest.ritems] at hit
        | some v =>
          simp only [Option.getD_some]
          simp only [Record.trees, List.mem_append, List.mem_map]
          exact Or.inl ⟨v, List.mem_of_find?_eq_some hf, rfl⟩
    · exact hs _ g hg
  have hb := (RTree.mem_ritems g.2 (hI.treesBelow _ hgt) it hit).2
  simp only [RItem.legs, WordProgram.word_append _ _ hb]

/-- A face of the agreeing record has a face of the record with the same darts and entries. -/
theorem face_mem {f₁ : List ℕ × List (List RItem) × ℕ} (hf₁ : f₁ ∈ r₁.faces) :
    ∃ f ∈ r.faces, f.1 = f₁.1 ∧ f.2.1 = f₁.2.1 := by
  have : (f₁.1, f₁.2.1) ∈ r.faces.map (fun f => (f.1, f.2.1)) := by
    rw [← hA.faces]; exact List.mem_map_of_mem hf₁
  obtain ⟨f, hf, he⟩ := List.mem_map.mp this
  exact ⟨f, hf, (Prod.ext_iff.mp he).1, (Prod.ext_iff.mp he).2⟩

end M2RotAgree

/-- The entries of a face depend only on its darts and entries. -/
theorem faceItems_congr {f g : List ℕ × List (List RItem) × ℕ} (h₁ : f.1 = g.1) (h₂ : f.2.1 = g.2.1) :
    faceItems f = faceItems g := by
  funext i; unfold faceItems; rw [h₁, h₂]

end SymPlGH.Paper.Section14Record
