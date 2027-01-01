module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveTransfer
public import SymPlGH.Paper.Section14RecordPlusRunsFlowStarts

/-!
# A content rotated in its face: letters, markers and starts (Lemma 14.39(d))

For a content rotated in its face (`Record.RotContent`): the letters of the rotated diagram go back to letters
(`Record.RotContent.letter`); every marker of the rotated diagram is a marker of the old one, moved to its place in the
rotation, with the same code (`Record.RotContent.marker_back`), so that no leg carries two markers
(`Record.RotContent.codes`); and the auxiliary ends and the starts correspond (`Record.RotContent.aux_iff`,
`Record.RotContent.start_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- Two markers of an expression at one leaf are one. -/
theorem markers_same_leaf {c : CExpr P.R.signature} {e e' : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers c)
    (he' : e' ∈ markers c) (h1 : e.1 = e'.1) : e = e' := by
  rw [markers_eq_markF] at he he'
  obtain ⟨d, hd, hde⟩ := List.mem_filterMap.mp he
  obtain ⟨d', hd', hde'⟩ := List.mem_filterMap.mp he'
  have hfst : ∀ {d : ℕ × CExpr P.R.signature} {e : ℕ × ℕ × (ℕ × Bool)}, markF d = some e → e.1 = d.1 := by
    intro d e hde
    rcases d with ⟨o, d⟩
    cases d with
    | table l s t =>
      simp only [markF] at hde
      split at hde
      · cases hde; rfl
      · cases hde
    | _ => simp [markF] at hde
  have hnd := leavesFrom_nodup c 0
  have : d = d' := List.inj_on_of_nodup_map hnd hd hd' (by rw [← hfst hde, ← hfst hde', h1])
  subst this
  rw [hde] at hde'
  exact Option.some.inj hde'

section Rot

variable {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)} (h : Record.RotContent Cat K s V fi Y C)
include h

/-- **The letters of the rotated diagram go back to letters.** -/
theorem Record.RotContent.letter (x : WPos) (hx : Record.WLetter Cat K V x) :
    Record.WLetter Cat K s (Record.rotBackW Cat K s fi Y C x) := by
  cases x with
  | content f u =>
    obtain ⟨hf, hu⟩ := hx
    rw [h.face_lt] at hf
    by_cases hfi : f = fi
    · subst hfi
      simp only [Record.rotBackW_self]
      refine ⟨hf, ?_⟩
      have hu' : LetterAt (Cat.plusProgram s.program) (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s f)) Y C) 0 u := by
        have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagW
        rw [← e, ← h.prog]; exact hu
      exact rotBack_letter Cat s.program h.tgtLen hu'
    · simp only [Record.rotBackW, if_neg hfi]
      have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagO f hfi
      refine ⟨hf, ?_⟩
      rw [h.prog, e] at hu; exact hu
  | side κ c k =>
    simp only [Record.rotBackW, Record.WLetter, h.crossings, h.readouts, h.itemLen] at hx ⊢
    exact hx

/-- **Every marker of the rotated diagram is one of the old diagram**, moved to its place in the rotation. -/
theorem Record.RotContent.marker_back {f : ℕ} {e : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers (Record.nodeTagged Cat K V (Record.faceContent V f))) :
    ∃ e₀ ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)), e.2 = e₀.2 ∧
      Record.rotBackW Cat K s fi Y C (.content f (e.1, 0)) = .content f (e₀.1, 0) ∧
      (f = fi → e.1 = e₀.1 + Cat.rotD s.program Y) ∧ (f ≠ fi → e = e₀) := by
  by_cases hfi : f = fi
  · subst hfi
    have he' : e ∈ markers (Record.nodeTagged Cat K V (Record.faceContent V f)) := he
    rw [h.markersW] at he'
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
    refine ⟨e₀, he₀, rfl, ?_, fun _ => rfl, fun hf => absurd rfl hf⟩
    simp only [Record.rotBackW_self, h.back_marker he₀]
  · have e1 : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagO f hfi
    rw [e1] at he
    refine ⟨e, he, rfl, ?_, fun hf => absurd hf hfi, fun _ => rfl⟩
    simp only [Record.rotBackW, if_neg hfi]

/-- **No leg of the rotated diagram carries two markers.** -/
theorem Record.RotContent.codes (hr : PlusRunInvW Cat K s) : ∀ f f' e e',
    e ∈ markers (Record.nodeTagged Cat K V (Record.faceContent V f)) →
    e' ∈ markers (Record.nodeTagged Cat K V (Record.faceContent V f')) → f < V.faces.length →
    f' < V.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  intro f f' e e' he he' hf hf' hc
  obtain ⟨e₀, he₀, h2, -, h3, h4⟩ := h.marker_back he
  obtain ⟨e₀', he₀', h2', -, h3', h4'⟩ := h.marker_back he'
  rw [h.face_lt] at hf hf'
  obtain ⟨rfl, rfl⟩ := hr.codes f f' e₀ e₀' he₀ he₀' hf hf' (by rw [← h2, ← h2']; exact hc)
  refine ⟨rfl, ?_⟩
  by_cases hfi : f = fi
  · exact Prod.ext (by rw [h3 hfi, h3' hfi]) (by rw [h2, h2'])
  · rw [h4 hfi, h4' hfi]

theorem Record.RotContent.wSideAux_iff (κ k : ℕ) : Record.WSideAux Cat V κ k ↔ Record.WSideAux Cat s κ k := by
  unfold Record.WSideAux; rw [h.readouts, h.itemLen, h.readoutPairs, h.prog]

theorem Record.RotContent.wSideStart_iff (κ k : ℕ) : Record.WSideStart Cat V κ k ↔ Record.WSideStart Cat s κ k := by
  unfold Record.WSideStart; rw [h.readouts, h.itemLen, h.readoutPairs, h.prog]

theorem Record.RotContent.end_marker {f : ℕ} {y : ℕ × ℕ} (ha : Record.WEnd Cat K V (.content f y)) :
    ∃ e₀ ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)),
      Record.rotBackW Cat K s fi Y C (.content f y) = .content f (e₀.1, 0) := by
  obtain ⟨-, e, he, rfl⟩ := ha
  obtain ⟨e₀, he₀, -, hb, -⟩ := h.marker_back he
  exact ⟨e₀, he₀, hb⟩

/-- **A property of the marker at an end**, depending only on its code, before and after. -/
theorem Record.RotContent.marker_prop_iff {f : ℕ} {y : ℕ × ℕ} (ha : Record.WEnd Cat K V (.content f y))
    {e₀ : ℕ × ℕ × (ℕ × Bool)} (he₀ : e₀ ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)))
    (hb : Record.rotBackW Cat K s fi Y C (.content f y) = .content f (e₀.1, 0))
    (P₀ : (ℕ × ℕ × (ℕ × Bool)) → Prop) (hP : ∀ e e', e.2 = e'.2 → (P₀ e ↔ P₀ e')) :
    (∃ e ∈ markers (Record.nodeTagged Cat K V (Record.faceContent V f)), y = (e.1, 0) ∧ P₀ e) ↔
      (∃ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)), (e₀.1, 0) = (e.1, 0) ∧ P₀ e) := by
  constructor
  · rintro ⟨e, he, rfl, hp⟩
    obtain ⟨e₁, he₁, h2, hb₁, -⟩ := h.marker_back he
    rw [hb] at hb₁
    simp only [WPos.content.injEq, true_and] at hb₁
    exact ⟨e₁, he₁, hb₁, (hP e e₁ h2).mp hp⟩
  · rintro ⟨e, he, he1, hp⟩
    obtain ⟨-, e', he', rfl⟩ := ha
    obtain ⟨e₁, he₁, h2, hb₁, -⟩ := h.marker_back he'
    rw [hb] at hb₁
    simp only [WPos.content.injEq, Prod.mk.injEq, true_and, and_true] at hb₁ he1
    have q1 : e₁ = e₀ := markers_same_leaf he₁ he₀ hb₁.symm
    have q2 : e = e₀ := markers_same_leaf he he₀ he1.symm
    rw [q1] at h2
    rw [q2] at hp
    exact ⟨e', he', rfl, (hP e' e₀ h2).mpr hp⟩

omit h in
theorem rotAuxAt_content_iff {r : Record} {f : ℕ} {y : ℕ × ℕ} :
    Record.AuxAt Cat K r (.content f y) ↔ f < r.faces.length ∧ Record.WAuxEnd Cat K r f y := by
  unfold Record.AuxAt
  constructor
  · rintro (⟨f', y', he, hf, hy⟩ | ⟨κ, k, he, -⟩)
    · simp only [WPos.content.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨hf, hy⟩
    · cases he
  · rintro ⟨hf, hy⟩; exact .inl ⟨f, y, rfl, hf, hy⟩

omit h in
theorem rotStartAt_content_iff {r : Record} {f : ℕ} {y : ℕ × ℕ} :
    Record.StartAt Cat K r (.content f y) ↔ f < r.faces.length ∧ Record.WStart Cat K r f y := by
  unfold Record.StartAt
  constructor
  · rintro (⟨f', y', he, hf, hy⟩ | ⟨κ, k, he, -⟩)
    · simp only [WPos.content.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨hf, hy⟩
    · cases he
  · rintro ⟨hf, hy⟩; exact .inl ⟨f, y, rfl, hf, hy⟩

omit h in
theorem rotAuxAt_side_iff {r : Record} {κ c k : ℕ} :
    Record.AuxAt Cat K r (.side κ c k) ↔ c = 2 ∧ Record.WSideAux Cat r κ k := by
  unfold Record.AuxAt
  constructor
  · rintro (⟨f', y', he, -⟩ | ⟨κ', k', he, hk⟩)
    · cases he
    · simp only [WPos.side.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he; exact ⟨rfl, hk⟩
  · rintro ⟨rfl, hk⟩; exact .inr ⟨κ, k, rfl, hk⟩

omit h in
theorem rotStartAt_side_iff {r : Record} {κ c k : ℕ} :
    Record.StartAt Cat K r (.side κ c k) ↔ c = 2 ∧ Record.WSideStart Cat r κ k := by
  unfold Record.StartAt
  constructor
  · rintro (⟨f', y', he, -⟩ | ⟨κ', k', he, hk⟩)
    · cases he
    · simp only [WPos.side.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he; exact ⟨rfl, hk⟩
  · rintro ⟨rfl, hk⟩; exact .inr ⟨κ, k, rfl, hk⟩

/-- **The auxiliary ends correspond.** -/
theorem Record.RotContent.aux_iff (a : WPos) (ha : Record.WEnd Cat K V a) :
    Record.AuxAt Cat K V a ↔ Record.AuxAt Cat K s (Record.rotBackW Cat K s fi Y C a) := by
  cases a with
  | content f y =>
    obtain ⟨e₀, he₀, hb⟩ := h.end_marker ha
    rw [hb, rotAuxAt_content_iff, rotAuxAt_content_iff, h.face_lt]
    unfold Record.WAuxEnd
    rw [h.aux]
    exact and_congr_right fun _ => h.marker_prop_iff ha he₀ hb (fun e => Record.markerAux Cat K s e = true)
      (fun e e' he => by unfold Record.markerAux; rw [he])
  | side κ c k =>
    simp only [Record.rotBackW, rotAuxAt_side_iff, h.wSideAux_iff]

/-- **The starts correspond.** -/
theorem Record.RotContent.start_iff (a : WPos) (ha : Record.WEnd Cat K V a) :
    Record.StartAt Cat K V a ↔ Record.StartAt Cat K s (Record.rotBackW Cat K s fi Y C a) := by
  cases a with
  | content f y =>
    obtain ⟨e₀, he₀, hb⟩ := h.end_marker ha
    rw [hb, rotStartAt_content_iff, rotStartAt_content_iff, h.face_lt]
    unfold Record.WStart
    rw [h.starts]
    exact and_congr_right fun _ => h.marker_prop_iff ha he₀ hb
      (fun e => Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true)
      (fun e e' he => by rw [he])
  | side κ c k =>
    simp only [Record.rotBackW, rotStartAt_side_iff, h.wSideStart_iff]

end Rot

end SymPlGH.Paper.Section14Record
