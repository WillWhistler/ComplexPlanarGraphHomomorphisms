module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormFields
public import SymPlGH.Paper.Section14RecordMoveM2RotAgreeStage

/-!
# The view of the rotated record against the record (Lemma 14.8)

The view of the rotated record is the rotated record, or the rotated record with the list of darts of the white face
around `z` rotated, the darts moved to the front being removed by the contraction (`m2RotView_cases`). So it has the
dart code, the trees, the key bound and the data of the closing of the rotated record (`m2RotView_data`), and the
items of every dart of its faces are those of a face of the record (`m2RotView_faceItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section View

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {st : OState Dt} {r : Record} {nm : Naming} {d : ℕ}

/-- **The view of the rotated record** is the rotated record, or the rotated record with the darts of one face rotated,
the darts moved to the front being removed by the contraction. -/
theorem m2RotView_cases (facts : M2Facts Kt K letters decs PM r nm d st) :
    r.m2RotView ops d = m2RotStage ops r d ∨ ∃ fi k, r.m2RotView ops d = (m2RotStage ops r d).rotDarts fi k ∧
      ∃ hfi : fi < (m2RotStage ops r d).faces.length, ((m2RotStage ops r d).faces[fi]).1.Nodup ∧
        ((m2RotStage ops r d).faces[fi]).2.1.length = ((m2RotStage ops r d).faces[fi]).1.length ∧
        k ≤ ((m2RotStage ops r d).faces[fi]).1.length ∧
        ∀ i ∈ ((m2RotStage ops r d).faces[fi]).1.drop k,
          (m2RotStage ops r d).graph.m2Keep ((m2RotStage ops r d).m2z d) i = false := by
  obtain ⟨-, hu, -, hI, -, -, ⟨R⟩⟩ := facts
  unfold Record.m2RotView
  split_ifs with hw
  · right
    set r₁ := m2RotStage ops r d with hr₁
    have he : r₁ = ({ r with program := (r.m2RotDual d).2 } : Record).rotFace ops (r.m2WhiteIdx d)
        (r.m2RotDual d).1 ((r.m2RotDual d).2.word (r.m2RotDual d).1).length := by
      rw [hr₁]; unfold m2RotStage; simp only [hw, ↓reduceIte]
    obtain ⟨hg, hf⟩ := rotFace_darts ops ({ r with program := (r.m2RotDual d).2 } : Record) (r.m2WhiteIdx d)
      (r.m2RotDual d).1 ((r.m2RotDual d).2.word (r.m2RotDual d).1).length
    rw [← he] at hg hf
    change r₁.faces.map (fun f => (f.1, f.2.1)) = r.faces.map (fun f => (f.1, f.2.1)) at hf
    change r₁.graph = r.graph at hg
    obtain ⟨hfi, hget⟩ := m2White_get hw
    have hW : r.faces[r.m2WhiteIdx d] = r.m2White d := by
      rw [List.getElem?_eq_getElem hfi] at hget; exact Option.some.inj hget
    have hlen₁ : r₁.faces.length = r.faces.length := by
      rw [← List.length_map (f := fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1)), hf, List.length_map]
    have hfi₁ : r.m2WhiteIdx d < r₁.faces.length := by rw [hlen₁]; exact hfi
    have hpair : ((r₁.faces[r.m2WhiteIdx d]).1, (r₁.faces[r.m2WhiteIdx d]).2.1) =
        ((r.m2White d).1, (r.m2White d).2.1) := by
      have h1 := List.getElem_of_eq hf (by rw [List.length_map]; exact hfi₁)
      rw [List.getElem_map, List.getElem_map] at h1
      rw [h1, hW]
    simp only [Prod.mk.injEq] at hpair
    have hWm : r.m2White d ∈ r.faces := m2White_mem hw
    have hz : r₁.m2z d = r.m2z d := by unfold Record.m2z; rw [hg]
    refine ⟨_, _, rfl, hfi₁, ?_, ?_, ?_, ?_⟩
    · rw [hpair.1]; exact (List.nodup_flatMap.mp hI.facesNodup.1).1 _ hWm
    · rw [hpair.1, hpair.2]; exact hI.facesNodup.2.2 _ hWm
    · rw [hpair.1]; exact List.idxOf_le_length
    · rw [hpair.1, hg, hz]
      intro i hi
      rcases R.white_drop hu hI hw i hi with rfl | rfl <;> simp [DartCode.m2Keep]
  · left
    unfold m2RotStage; simp only [hw, Bool.false_eq_true, ↓reduceIte]

/-- **The view agrees with the record** as the rotated record does (`M2RotAgree`), but for the order of the darts
of one face; with the data of the closing of the rotated record. -/
theorem m2RotView_data (facts : M2Facts Kt K letters decs PM r nm d st) :
    (r.m2RotView ops d).graph = r.graph ∧ (r.m2RotView ops d).vertexTrees = r.vertexTrees ∧
      (r.m2RotView ops d).stretches = r.stretches ∧ (r.m2RotView ops d).keyBound = r.keyBound ∧
      (∃ more, (r.m2RotView ops d).program = r.program ++ more) ∧
      (r.m2RotView ops d).program = (m2RotStage ops r d).program ∧
      (r.m2RotView ops d).exprs = (m2RotStage ops r d).exprs ∧
      (r.m2RotView ops d).keyBound = (m2RotStage ops r d).keyBound ∧
      (r.m2RotView ops d).m2Wy d = (m2RotStage ops r d).m2Wy d ∧
      (r.m2RotView ops d).m2Dead d = (m2RotStage ops r d).m2Dead d ∧
      (r.m2RotView ops d).m2CupTop d = (m2RotStage ops r d).m2CupTop d ∧
      (r.m2RotView ops d).m2CloseAt d = (m2RotStage ops r d).m2CloseAt d := by
  have hA := m2RotStage_agree ops r d
  rcases m2RotView_cases ops facts with h | ⟨fi, k, h, hfi, hnd, hlen, hk, hdrop⟩
  · rw [h]
    exact ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.keyBound, hA.program, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨hkb, hwy, hdd, hct, hca⟩ := rotDarts_m2Data _ d fi k hfi hnd hlen hk hdrop
    rw [h]
    exact ⟨hA.graph, hA.vertexTrees, hA.stretches, hkb.trans hA.keyBound, hA.program, rfl, rfl, hkb, hwy, hdd,
      hct, hca⟩

end View

end SymPlGH.Paper.Section14Record
