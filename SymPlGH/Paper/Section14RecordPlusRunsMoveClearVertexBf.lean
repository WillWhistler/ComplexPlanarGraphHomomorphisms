module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexMaps

/-!
# Every letter of the cleared diagram lies on the run of the image of its old letter (Theorem 14.10, Lemma 14.23)

Every place of the cleared diagram lies on one run with the image forward of its image back (`cvBf`): a letter of the
items of the chains by the run through the cleared tree (`cvSeg`); a letter of a content by its trace through the
placed cups, and at a letter of a cup through the place where it is read; every other letter is its own image.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram)

theorem backL_some_lt : ∀ (A : List PAtom) {k : ℕ} {a : RItem × Bool × ℕ}, backL Cat W A k = some a →
    k < patomsFlen Cat W A
  | [], k, a, h => by simp [backL] at h
  | c :: A, k, a, h => by
    rw [patomsFlen_cons]
    unfold backL at h
    split_ifs at h with hk
    · omega
    · have := backL_some_lt A h; omega

theorem find?_mem_hub {r : Record} {x κ : ℕ} {s : Option Bool} {Ch : List PAtom} (h : r.cvChunk x κ s = some Ch) :
    ∃ it, (CTok.item it, Ch) ∈ r.hubTok x ∧ it.key = κ ∧ it.side = s := by
  unfold Record.cvChunk at h
  obtain ⟨tk, htk, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some htk
  have hp := List.find?_some htk
  simp only [decide_eq_true_eq] at hp
  obtain ⟨t, A⟩ := tk
  cases t with
  | item it =>
    simp only [tokKs, Option.some.injEq, RItem.ks, Prod.mk.injEq] at hp
    exact ⟨it, hm, hp.1, hp.2⟩
  | _ => simp [tokKs] at hp

theorem sideCode_codeSide (κ n : ℕ) {c : ℕ} (hc : c ≤ 2) : (⟨κ, codeSide c, n⟩ : RItem).sideCode = c := by
  rcases c with _ | _ | _ | c
  · rfl
  · rfl
  · rfl
  · omega

theorem oldPos_code (b : ℕ) (a : RItem × Bool × ℕ) : ¬ 3 ≤ ((a.1.unren b).sideCode) := by
  have : ∀ it : RItem, it.sideCode ≤ 2 := fun it => by
    unfold RItem.sideCode; split <;> simp [nearSide, farSide, readSide]
  have := this (a.1.unren b); omega

section Hub

variable (K : RecordKit) {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **Every regular side of the cleared diagram lies on the run of the image of its old letter.** -/
theorem cvBf_side (hCR : ClearCupRead Cat K r x ws) {κ c k : ℕ}
    (hreg : Record.WRegular Cat K (r.clearVertex x) (.side κ c k)) :
    Record.WLinked Cat K (r.clearVertex x) (.side κ c k) (r.cvFwd Cat x ws (r.cvBack Cat K x ws (.side κ c k))) := by
  have hc := hreg.code
  unfold Record.cvBack
  rw [if_pos hreg]
  simp only [Record.cvBackSide']
  cases hch : r.cvChunk x κ (codeSide c) with
  | some Ch =>
    simp only
    cases hb : backL Cat ws Ch k with
    | some a =>
      simp only
      obtain ⟨it, hit, hk, hsd⟩ := find?_mem_hub hch
      obtain ⟨pre, post, e⟩ := List.append_of_mem hit
      have hkp := backL_some_lt Cat ws Ch hb
      have := cvSeg Cat K hs hS hd hCR pre.length pre it Ch post e rfl k hkp a hb
      obtain ⟨κ', s', n'⟩ := it
      simp only at hk hsd
      subst hk hsd
      rw [sideCode_codeSide κ' n' hc] at this
      simp only [oldPos, Record.cvFwd]
      rw [if_neg (oldPos_code r.freshKey a)]
      exact this
    | none => exact Relation.EqvGen.symm _ _ (by rw [cvFwd_cvGarb]; exact Relation.EqvGen.refl _)
  | none =>
    simp only
    split_ifs with hat
    · rw [cvFwd_cvGarb]; exact Relation.EqvGen.refl _
    · simp only [Record.cvFwd]
      rw [if_neg (by omega)]
      unfold Record.cvFwdSide
      rw [dif_neg hat]
      exact Relation.EqvGen.refl _

omit hs hS in
/-- The content of a face after the clearing is the old content with the placed cups of its statement. -/
theorem cvSS_spec (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {f : ℕ} (hf : f < r.faces.length) :
    Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f) =
      Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f) := by
  unfold Record.cvSS
  rw [dif_pos (hAlign f hf)]
  exact (hAlign f hf).choose_spec.choose_spec.1

omit hs hS in
/-- A letter of a content after the clearing lies on one run with the letter it traces to. -/
theorem cv_trace_linked (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {f : ℕ}
    (hf : f < r.faces.length) (y : ℕ × ℕ) :
    Record.WLinked Cat K (r.clearVertex x) (.content f y)
      (.content f (Sum.elim id id (Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f)
        (r.cvSS Cat K x ws f).reverse y))) := by
  have hf' : f < (r.clearVertex x).faces.length := by rw [clearVertex_faces_length]; exact hf
  refine wLinked_content Cat K hf' ?_
  rw [cvSS_spec Cat K hd hAlign hf, Record.clearVertex_program hd, PlusCatalogue.chainE_eq_cupChainR]
  exact PlusCatalogue.traceR_linked (Cat := Cat) (ws := ws) (Cat.plusProgram ws) _ _ y

/-- **Every regular place of a content of the cleared diagram lies on the run of the image of its old letter.** -/
theorem cvBf_content (hCR : ClearCupRead Cat K r x ws) (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f)
    {f : ℕ} {y : ℕ × ℕ} (hreg : Record.WRegular Cat K (r.clearVertex x) (.content f y)) :
    Record.WLinked Cat K (r.clearVertex x) (.content f y)
      (r.cvFwd Cat x ws (r.cvBack Cat K x ws (.content f y))) := by
  have hf : f < r.faces.length := by have := hreg.face; rwa [clearVertex_faces_length] at this
  have hl := cv_trace_linked Cat K hd hAlign hf y
  unfold Record.cvBack
  rw [if_pos hreg]
  simp only [Record.cvBackContent]
  revert hl
  cases ht : Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse y with
  | inl y₀ =>
    intro hl
    simp only [Record.cvFwd, if_neg (Nat.not_le.mpr hf)]
    simpa using hl
  | inr u =>
    intro hl
    simp only
    split_ifs with hex
    · obtain ⟨j, vb, hsj, htj, hrj⟩ := hex.choose_spec
      set t := hex.choose
      have hf' : f < (r.clearVertex x).faces.length := by rw [clearVertex_faces_length]; exact hf
      have hj : Record.WJoin Cat K (r.clearVertex x) (.content f vb.1) (.side t.1 t.2.1 t.2.2) :=
        ⟨hf', j, vb.2, by rw [Record.clearVertex_program hd]; simpa using htj, by simpa using hsj⟩
      have hl₂ := cv_trace_linked Cat K hd hAlign hf vb.1
      rw [hrj] at hl₂
      simp only [Sum.elim_inr, id] at hl hl₂
      have hreg' : Record.WRegular Cat K (r.clearVertex x) (.side t.1 t.2.1 t.2.2) := .inr (.inr (.inr ⟨_, hj⟩))
      have hbf := cvBf_side Cat K hs hS hd hCR hreg'
      unfold Record.cvBack at hbf
      rw [if_pos hreg'] at hbf
      exact Relation.EqvGen.trans _ _ _ hl (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl₂)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hj) hbf))
    · simp only [Record.cvFwd, if_neg (Nat.not_le.mpr hf)]
      simpa using hl

/-- **Every place of the cleared diagram lies on the run of the image of its image back.** -/
theorem cvBf (hCR : ClearCupRead Cat K r x ws) (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f)
    (w : WPos) : Record.WLinked Cat K (r.clearVertex x) w (r.cvFwd Cat x ws (r.cvBack Cat K x ws w)) := by
  by_cases hreg : Record.WRegular Cat K (r.clearVertex x) w
  · cases w with
    | side κ c k => exact cvBf_side Cat K hs hS hd hCR hreg
    | content f y => exact cvBf_content Cat K hs hS hd hCR hAlign hreg
  · rw [cvFwd_cvBack_garb Cat K r x ws hreg]
    exact Relation.EqvGen.refl _

end Hub

end SymPlGH.Paper.Section14Record
