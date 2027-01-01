module

public import SymPlGH.Paper.Section14RecordMoveM2FacesMidRun
public import SymPlGH.Paper.Section14RecordMoveM2FacesNextLen
public import SymPlGH.Paper.Section14RecordMoveM2DenotesWord

/-!
# The string of the moved interval and the new legs (Lemma 14.8)

The node `Y` written for the pieces of the moved interval reads the string of the pieces (`m2Nf_word_Y`), which has
as many letters as the old legs of the interval, the renamed legs `yf` and the strip legs `ys` (`M2Run.Y_length`).
The old legs renamed are `yf` (`M2Run.moved_renamed`); without a piece there are no old legs and no strip legs
(`M2Run.no_pieces`). All of this holds for any record agreeing with the record before the move up to its contents and
an extension of its program (`M2RotAgree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {K : RecordKit}

/-- The program of the normal form extends the program of the record. -/
theorem m2Nf_grow (r : Record) (d : ℕ) : ∃ more, (r.m2Nf d).2.1.1 = r.program ++ more := by
  unfold Record.m2Nf
  obtain ⟨m₂, h₂⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d))
    ((r.m2Wy d).1, 2 * r.keyBound + 1)
  have h₁ : ∃ m₁, (r.m2Wy d).1 = r.program ++ m₁ := by
    unfold Record.m2Wy m2Write
    split_ifs
    · exact ⟨[], by simp⟩
    · exact writePieces_grow _ _
  obtain ⟨m₁, h₁⟩ := h₁
  exact ⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩

/-- **The node `Y` reads the string of the pieces of the moved interval**, on the program of the normal form. -/
theorem m2Nf_word_Y {r : Record} {d : ℕ} (hI : RunInvCore K r) (hps : intervalPieces (r.m2Fz d) ≠ []) :
    (r.m2Nf d).2.1.1.word (r.m2Wy d).2 = piecesWord r.program (intervalPieces (r.m2Fz d)) := by
  have hwy : r.m2Wy d = writePieces r.program (intervalPieces (r.m2Fz d)) := by
    unfold Record.m2Wy m2Write; rw [if_neg hps]
  obtain ⟨-, -, hlt, hw, -⟩ := writePieces_spec hI.backward _ hps (m2Pieces_below hI)
  obtain ⟨m₂, h₂⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d))
    ((r.m2Wy d).1, 2 * r.keyBound + 1)
  unfold Record.m2Nf
  rw [h₂, WordProgram.word_append _ _ (by rw [hwy]; exact hlt), hwy, hw]

theorem piecesWord_append_Y (ws more : WordProgram) (ps : List (ℕ × Bool)) (hb : ∀ x ∈ ps, x.1 < ws.length) :
    piecesWord (ws ++ more) ps = piecesWord ws ps := by
  unfold piecesWord
  refine List.flatMap_congr fun x hx => ?_
  simp only [pieceWord, crossWord, WordProgram.word_append _ _ (hb x hx)]

/-- The trees of the moved interval are trees of the record. -/
theorem m2Fz_mem_rtrees {X : Record} {d : ℕ} {f : Bool × RTree} (hf : f ∈ X.m2Fz d) : f.2 ∈ X.rtrees := by
  unfold Record.m2Fz Record.m2Interval at hf
  simp only [List.mem_append] at hf
  rcases hf with (hf | hf) | hf
  · exact List.mem_append_right _ (stretch_mem_rtrees_m2d hf)
  · split_ifs at hf with hE
    · simp at hf
    · simp only [List.mem_singleton] at hf
      subst hf
      cases hfd : X.vertexTrees.find? (fun v => X.atVertex v.1 (X.m2z d)) with
      | none =>
        exfalso; apply hE; unfold Record.treeAt; rw [hfd]; rfl
      | some v =>
        unfold Record.treeAt; rw [hfd]
        exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hfd))
  · exact List.mem_append_right _ (stretch_mem_rtrees_m2d hf)

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The string of the pieces has as many letters as the old legs of the moved interval.** -/
theorem M2Run.piecesWord_length (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) (hps : intervalPieces (r.m2Fz d) ≠ []) :
    (piecesWord r.program (intervalPieces (r.m2Fz d))).length = (r.m2OldLegs nm d).length := by
  have hW := R.intervalWord_eq hD hu hI hps
  have hwy : r.m2Wy d = writePieces r.program (intervalPieces (r.m2Fz d)) := by
    unfold Record.m2Wy m2Write; rw [if_neg hps]
  obtain ⟨-, -, -, hw, -⟩ := writePieces_spec hI.backward _ hps (m2Pieces_below hI.toCore)
  have hf := congrArg List.length R.fresh.letters_f
  rw [List.length_map] at hf
  obtain ⟨-, hyf, -, -⟩ := R.next_lens hu hI.toCore
  rw [← hyf, hf, hW]
  rw [show m2Write r.program (intervalPieces (r.m2Interval (r.m2z d))) = r.m2Wy d from rfl, hwy, hw]

section Agree

variable {X : Record} (hA : M2RotAgree r X)
include hA

/-- **The string of `Y` on an agreeing record has as many letters as the old legs.** -/
theorem M2Run.Y_length (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hIX : RunInvCore K X) (R : M2Run Kt K letters decs PM r nm d st) (hps : intervalPieces (X.m2Fz d) ≠ []) :
    ((X.m2Nf d).2.1.1.word (X.m2Wy d).2).length = (X.m2OldLegs nm d).length ∧
      ((X.m2Nf d).2.1.1.word (X.m2Wy d).2).length = R.ys.length := by
  have hps' : intervalPieces (r.m2Fz d) ≠ [] := by rw [← hA.m2Fz]; exact hps
  obtain ⟨more, hm⟩ := hA.program
  have e1 : (X.m2Nf d).2.1.1.word (X.m2Wy d).2 = piecesWord r.program (intervalPieces (r.m2Fz d)) := by
    rw [m2Nf_word_Y hIX hps, hA.m2Fz, hm, piecesWord_append_Y _ _ _ (m2Pieces_below hI.toCore)]
  have e2 := R.piecesWord_length hD hu hI hps'
  obtain ⟨-, -, hys, -⟩ := R.next_lens hu hI.toCore
  rw [e1, e2, hA.m2OldLegs_eq d hI.toCore]
  exact ⟨rfl, hys.symm⟩

/-- **The old legs of the moved interval, renamed, are `yf`.** -/
theorem M2Run.moved_renamed (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hIX : RunInvCore K X)
    (R : M2Run Kt K letters decs PM r nm d st) :
    readingLegs (X.m2Nf d).2.1.1 (m2BaseNaming nm X.keyBound (X.m2IK d) (X.m2OldLegs nm d) R.yf R.ys)
      (intervalItems (X.m2Fz d)) = R.yf := by
  obtain ⟨more, hm⟩ := m2Nf_grow X d
  obtain ⟨-, hyf, -, hnd⟩ := R.next_lens hu hI
  have hOL : X.m2OldLegs nm d = r.m2OldLegs nm d := hA.m2OldLegs_eq d hI nm
  rw [hm]
  have hb : ∀ f ∈ X.m2Fz d, f.2.NodesBelow X.program.length := fun f hf =>
    hIX.treesBelow f.2 (m2Fz_mem_rtrees hf)
  have hK : ∀ κ ∈ intervalKeys (X.m2Fz d), κ < X.keyBound := by
    intro κ hκ
    obtain ⟨f, hf, hκf⟩ := List.mem_flatMap.mp hκ
    exact keys_lt_keyBound (m2Fz_mem_rtrees hf) hκf
  have := readingLegs_moved X.program more nm X.keyBound (X.m2Fz d) R.yf R.ys hb hK
    (by show (X.m2OldLegs nm d).Nodup; rw [hOL]; exact hnd)
    (by show (X.m2OldLegs nm d).length = R.yf.length; rw [hOL, hyf])
  exact this

/-- **Without a piece there are no strip legs and no old legs.** -/
theorem M2Run.no_pieces (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) (hps : intervalPieces (X.m2Fz d) = []) :
    R.ys = [] ∧ X.m2OldLegs nm d = [] := by
  rw [hA.m2Fz] at hps
  obtain ⟨h₁, h₂, -⟩ := R.next_lens_nil hu hI hps
  exact ⟨h₁, by rw [hA.m2OldLegs_eq d hI, h₂]⟩

end Agree

end SymPlGH.Paper.Section14Record
