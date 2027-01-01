module

public import SymPlGH.Even.Direct.Elim.ElimTypedState
public import SymPlGH.Even.Direct.Replay.ReplayOracleRankLift

/-!
# A typed state with its frames placed after other runs

Lemma 14.37 (the frames of the runs of a node are numbered after those of the nodes before it), at the
typed datum (Lemma 14.37).

The nodes of a state number the frames of their runs after the runs of the nodes before them: a node is read with its
frames shifted by the number of runs before it (`shiftFramesNode`). The shift keeps the runs that end in a frame and
reads every member at the shifted values of the frames, so a typed state stays typed (`typedSt_shiftFramesNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A node with the frames of its runs, values and carried positions shifted by `k`.** -/
def shiftFramesNode {L : ExactFieldPresentation} {R₀ : RecordDatum L} (k : ℕ) (x : NodeW R₀) : NodeW R₀ :=
  (x.1, x.2.1.map (List.map (AccTerm.shiftFrame k)), x.2.2.1.map (fun t => (t.1, t.2.map (AccTerm.shiftFrame k))),
    x.2.2.2.map fun e => (AccTerm.shiftFrame k e.1, e.2))

section State

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- Shifting the frames of a node shifts the frames of every member. -/
theorem getD_shiftFramesNode_runs (k : ℕ) (x : NodeW R₀) (j i : ℕ) :
    (((shiftFramesNode k x).2.1.getD j []).getD i .one) = AccTerm.shiftFrame k ((x.2.1.getD j []).getD i .one) := by
  simp only [shiftFramesNode, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x.2.1[j]? with
  | none => rfl
  | some l =>
      simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      cases l[i]? <;> rfl

/-- Shifting the frames of a node keeps the length of every member list. -/
theorem length_getD_shiftFramesNode_runs (k : ℕ) (x : NodeW R₀) (j : ℕ) :
    ((shiftFramesNode k x).2.1.getD j []).length = (x.2.1.getD j []).length := by
  simp only [shiftFramesNode, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x.2.1[j]? <;> simp

/-- **A typed state stays typed with its frames shifted**: at the values `fr` of the frames, the shifted node reads
every member at the values of the frames after `k`. -/
theorem typedSt_shiftFramesNode (row : List (ℕ × Bool)) (x : NodeW R₀) (mk : StartMarks) (k : ℕ)
    (h : TypedSt T X ws wp st tw P segs addr ent rr row x mk) :
    TypedSt T X ws wp st tw P segs addr ent rr row (shiftFramesNode k x) mk := by
  intro ρ leaf fr hleaf hrd
  obtain ⟨h1, h2, h3⟩ := h ρ leaf (fun j => fr (j + k)) hleaf hrd
  have hidx : ∀ j i, RunIdx row (shiftFramesNode k x) j i ↔ RunIdx row x j i := by
    intro j i
    unfold RunIdx
    rw [length_getD_shiftFramesNode_runs]
  have hfr : ∀ j i, RunFrame (shiftFramesNode k x) j i ↔ RunFrame x j i := by
    intro j i
    unfold RunFrame
    rw [getD_shiftFramesNode_runs, frameOf_shiftFrame, Option.isSome_map]
  have hrun : ∀ j i, StRun T X ws st tw P segs addr row (shiftFramesNode k x) ρ leaf fr j i ↔
      StRun T X ws st tw P segs addr row x ρ leaf (fun j => fr (j + k)) j i := by
    intro j i
    unfold StRun
    rw [getD_shiftFramesNode_runs, AccTerm.eval_shiftFrame]
  refine ⟨fun j i hji he hnf => ?_, fun r hr j i hji hne hle => ?_, fun hent t ht => ?_⟩
  · exact (hrun j i).mpr (h1 j i ((hidx j i).mp hji) he (fun hf => hnf ((hfr j i).mpr hf)))
  · refine (hrun j i).mpr (h2 r (fun j' i' hji' he' hf' hlt => ?_) j i ((hidx j i).mp hji) hne hle)
    exact (hrun j' i').mp (hr j' i' ((hidx j' i').mpr hji') he' ((hfr j' i').mpr hf') hlt)
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    have e := h3 (fun j i hji he hf => (hrun j i).mp (hent j i ((hidx j i).mpr hji) he ((hfr j i).mpr hf))) t₀ ht₀
    have hmap : (t₀.2.map (AccTerm.shiftFrame k)).map (AccTerm.eval leaf fr) =
        t₀.2.map (AccTerm.eval leaf fun j => fr (j + k)) := by
      rw [DecoSel.map_map']
      congr 1
      funext a
      exact AccTerm.eval_shiftFrame leaf fr k a
    show TypedSelLH T X.letterOf st tw P ((t₀.2.map (AccTerm.shiftFrame k)).map (AccTerm.eval leaf fr))
      (slotLift T X ws wp (shiftFramesNode k x) ρ t₀.1)
    rw [hmap]
    exact e

end State

end SymPlGH.Record.Direct
