module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitPreFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitCodes
public import SymPlGH.Paper.Section14RecordPlusRunsFormCodesReach
public import SymPlGH.Paper.Section14RecordPlusValueScalars

/-!
# The codes of the faces before the emission (Lemma 14.40)

The code of a marker of the expansion of a node names a node at or before it (`code_le_node`), and the code of a
marker of a rotated node names the rotated node or a node at or before the node it rotates (`code_of_rotate`). So the
faces of the record before the emission, away from the bigon, carry no code of the gathering map or of the base
vector of the emitted vector (`Record.wlpTrackPre_codes_low`), and the codes of the aligned map differ from theirs
(`Record.wlpTrackPre_codes_aligned`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The code of a marker names a node at or before the node expanded.** -/
theorem code_le_node (htr : Cat.TransColour) {R : Record} (hcov : R.Covered Cat K) (hB : R.ExprsBackward) {c : ℕ}
    (hc : c < R.exprs.length) : ∀ e ∈ markers (Record.nodeTagged Cat K R c), (legOfCode e.2.1).1 ≤ c :=
  fun e he => below_le hB (c + 1) c hc _ (markers_code_reach htr hcov c e he)

/-- **The code of a marker of a rotated node** names the rotated node, or a node at or before the node it rotates. -/
theorem code_of_rotate (htr : Cat.TransColour) {R : Record} (hcov : R.Covered Cat K) (hB : R.ExprsBackward)
    {c ρ k : ℕ} (he : R.exprs[c]? = some (.rotate ρ k)) :
    ∀ e ∈ markers (Record.nodeTagged Cat K R c), (legOfCode e.2.1).1 = c ∨ (legOfCode e.2.1).1 ≤ ρ := by
  intro e hm
  have hc : c < R.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hget : R.exprs[c]'hc = .rotate ρ k := (List.getElem?_eq_some_iff.mp he).2
  have hρ : ρ < c := hB c hc ρ (by rw [hget]; simp [ENode.refs])
  have hr := markers_code_reach htr hcov c e hm
  have hb : R.below (c + 1) c = c :: (R.refsAt c).flatMap (R.below c) := rfl
  rw [hb, List.mem_cons] at hr
  rcases hr with h | h
  · exact .inl h
  · right
    rw [refsAt_eq hc, hget] at h
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    exact below_le hB c ρ (by omega) _ h

section Pre

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **Away from the bigon, the faces before the emission carry no code of the nodes `n` and `n + 7`**, when the
contents of the move lie before `n` and the rotated content of the face beyond after `n + 7`. -/
theorem Record.wlpTrackPre_codes_low (htr : Cat.TransColour) {r F : Record} {d n : ℕ} {letters' : List ℕ}
    (hS : StageInv K letters' r) (hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d)
    (hbl : r.wlpBeyondIdx d < r.faces.length)
    (hcov : (r.wlpTrackPre ops cT dT d F).Covered Cat K) (hB : (r.wlpTrackPre ops cT dT d F).ExprsBackward)
    (hn : r.exprs.length ≤ n) (hrex : r.exprs.length ≤ (r.wlpTrackPre ops cT dT d F).exprs.length)
    (hpre : r.wlpPre d ≠ [] → ∃ k, (r.wlpTrackPre ops cT dT d F).exprs[r.wlpPreNode ops cT dT d]? =
      some (.rotate (Record.faceContent r (r.wlpBeyondIdx d)) k) ∧ n + 7 < r.wlpPreNode ops cT dT d) :
    ∀ f < (r.wlpTrackPre ops cT dT d F).faces.length, f ≠ r.wlpBigonIdx d →
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F)
        (Record.faceContent (r.wlpTrackPre ops cT dT d F) f)),
      (legOfCode e'.2.1).1 ≠ n ∧ (legOfCode e'.2.1).1 ≠ n + 7 := by
  obtain ⟨-, -, -, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  have hold : ∀ f < r.faces.length, ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F)
      (Record.faceContent r f)), (legOfCode e'.2.1).1 ≠ n ∧ (legOfCode e'.2.1).1 ≠ n + 7 := by
    intro f hf e' he'
    have hc : Record.faceContent r f < r.exprs.length := by
      rcases stageInv_faceContent_lt hS f with h | h
      · exact h
      · rw [h] at hf; simp at hf
    have := code_le_node htr hcov hB (by omega) e' he'
    constructor <;> omega
  intro f hf hfi e' he'
  rw [hlen] at hf
  by_cases hb : f = r.wlpBeyondIdx d
  · subst hb
    rw [Record.wlpTrackPre_content_beyond ops cT dT r F d hbb hbl] at he'
    split at he'
    · exact hold _ hbl e' he'
    · rename_i hne
      obtain ⟨k, hk, hgt⟩ := hpre hne
      have hρ : Record.faceContent r (r.wlpBeyondIdx d) < r.exprs.length := by
        rcases stageInv_faceContent_lt hS (r.wlpBeyondIdx d) with h | h
        · exact h
        · rw [h] at hbl; simp at hbl
      rcases code_of_rotate htr hcov hB hk e' he' with h | h <;> constructor <;> omega
  · have := Record.wlpTrackPre_face_other ops cT dT r F d hfi hb
    have hc : Record.faceContent (r.wlpTrackPre ops cT dT d F) f = Record.faceContent r f := by
      unfold Record.faceContent; rw [this]
    rw [hc] at he'
    exact hold f hf e' he'

/-- **The codes of the aligned map differ from those of the faces before the emission, away from the bigon.** -/
theorem Record.wlpTrackPre_codes_aligned {r F : Record} {d : ℕ} {J : CExpr P.R.signature}
    (hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d) (hbl : r.wlpBeyondIdx d < r.faces.length)
    (hJ2 : ∀ e ∈ markers J, ∀ f < r.faces.length, Record.faceContent r f ≠ (r.bigonForm d).node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (Record.faceContent r f)), e.2.1 ≠ e'.2.1)
    (hJ3 : ∀ e ∈ markers J,
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpPreNode ops cT dT d)), e.2.1 ≠ e'.2.1)
    (hfree : ∀ f < r.faces.length, f ≠ r.wlpBigonIdx d → Record.faceContent r f ≠ (r.bigonForm d).node) :
    ∀ e ∈ markers J, ∀ f < (r.wlpTrackPre ops cT dT d F).faces.length, f ≠ r.wlpBigonIdx d →
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F)
        (Record.faceContent (r.wlpTrackPre ops cT dT d F) f)), e.2.1 ≠ e'.2.1 := by
  obtain ⟨-, -, -, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  intro e he f hf hfi e' he'
  rw [hlen] at hf
  by_cases hb : f = r.wlpBeyondIdx d
  · subst hb
    rw [Record.wlpTrackPre_content_beyond ops cT dT r F d hbb hbl] at he'
    split at he'
    · exact hJ2 e he _ hbl (hfree _ hbl hfi) e' he'
    · exact hJ3 e he e' he'
  · have := Record.wlpTrackPre_face_other ops cT dT r F d hfi hb
    have hc : Record.faceContent (r.wlpTrackPre ops cT dT d F) f = Record.faceContent r f := by
      unfold Record.faceContent; rw [this]
    rw [hc] at he'
    exact hJ2 e he f hf (hfree f hf hfi) e' he'

end Pre

end SymPlGH.Paper.Section14Record
