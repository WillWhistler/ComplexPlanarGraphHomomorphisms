module

public import SymPlGH.Even.Direct.Elim.ElimStarts
public import SymPlGH.Even.Direct.Replay.ReplayLiveStarts

/-!
# The readers of the strand starts at their lifts

Lemmas 14.34 and 14.37 with Lemma 13.25 (a reader reads its letter at the
left lift of its letter).

The reads of a node (`withReads`) compose its expression with one read layer per strand start read at a port of its
row. A read layer reads its piece at the left lift of the ports after its port (`varLifts_readLayer`), and the reader
of a piece reads its letter at the lift after its last piece (`varLifts_readPiece`). So the variable of the start read
at a port of the row, the variable of its mark (`readsMarks`), reads the letter of the start at the left lift of the
rest of the row from that letter (`readsMarks_varLifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Reads

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (e0 : ℕ)
  (addr : ℕ → ℕ)

/-- **The reader of a read piece reads its letter at the lift after the last piece.** -/
theorem varLifts_readPiece (a : Fin R₀.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) (ρ : H) :
    varLifts T X ws (readPiece a u) ρ = [(some a, leftLift T.σ (a :: (portWordAt ws u.2.2).map X.letterOf) ρ)] := by
  simp [readPiece, varLifts, CExpr.liftOffsets, outLettersC, leftLift, mul_assoc]

omit [Group H] in
/-- The output of a read layer off its port is the word of its row. -/
theorem outLettersC_readLayer_off (empty : ws.word e0 = []) (q0 : ℕ × Bool) (piece : CExpr R₀.signature) :
    ∀ row : List (ℕ × Bool), q0 ∉ row →
      outLettersC X ws (readLayer e0 addr q0 piece row) = rowWordLetters X ws addr row
  | [], _ => by simp [readLayer, outLettersC, portWordAt, empty, rowWordLetters]
  | q :: row, h => by
      have hq : q ≠ q0 := fun e => h (e ▸ List.mem_cons_self)
      rw [readLayer, outLettersC, ite_eq_right hq, outLettersC_readLayer_off empty q0 piece row
        (fun hm => h (List.mem_cons_of_mem _ hm)), rowWordLetters_cons]
      rfl

/-- A read layer off its port has no variables. -/
theorem varLifts_readLayer_off (q0 : ℕ × Bool) (piece : CExpr R₀.signature) (ρ : H) :
    ∀ row : List (ℕ × Bool), q0 ∉ row → varLifts T X ws (readLayer e0 addr q0 piece row) ρ = []
  | [], _ => by simp [readLayer, varLifts, CExpr.liftOffsets]
  | q :: row, h => by
      have hq : q ≠ q0 := fun e => h (e ▸ List.mem_cons_self)
      rw [readLayer, ite_eq_right hq, varLifts_tensor, varLifts_readLayer_off q0 piece ρ row
        (fun hm => h (List.mem_cons_of_mem _ hm))]
      simp [varLifts, CExpr.liftOffsets]

/-- **A read layer reads its piece at the left lift of the ports after its port**, the port met once in its row. -/
theorem varLifts_readLayer (empty : ws.word e0 = []) (q0 : ℕ × Bool) (piece : CExpr R₀.signature) (ρ : H)
    (r₂ : List (ℕ × Bool)) (h₂ : q0 ∉ r₂) :
    ∀ r₁ : List (ℕ × Bool), q0 ∉ r₁ →
      varLifts T X ws (readLayer e0 addr q0 piece (r₁ ++ q0 :: r₂)) ρ =
        varLifts T X ws piece (leftLift T.σ (rowWordLetters X ws addr r₂) ρ)
  | [], _ => by
      rw [List.nil_append, readLayer, ite_eq_left rfl, varLifts_tensor,
        varLifts_readLayer_off T X ws e0 addr q0 piece ρ r₂ h₂, List.append_nil,
        outLettersC_readLayer_off X ws e0 addr empty q0 piece r₂ h₂]
  | q :: r₁, h => by
      have hq : q ≠ q0 := fun e => h (e ▸ List.mem_cons_self)
      rw [List.cons_append, readLayer, ite_eq_right hq, varLifts_tensor,
        varLifts_readLayer empty q0 piece ρ r₂ h₂ r₁ (fun hm => h (List.mem_cons_of_mem _ hm))]
      simp [varLifts, CExpr.liftOffsets]

variable (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (row : List (ℕ × Bool))

/-- **The variables of the reads of a node**: those of its expression, then one read layer for every start read at a
port of its row, in order. -/
theorem varLifts_withReads (ρ : H) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature),
    varLifts T X ws (withReads letter endOf e0 addr row pieces c) ρ =
      varLifts T X ws c ρ ++ (pieces.filter fun st => decide (readPort endOf st ∈ row)).flatMap fun st =>
        varLifts T X ws (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ρ
  | [], c => by simp [withReads]
  | st :: rest, c => by
      have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := rfl
      rw [e, varLifts_withReads ρ rest]
      by_cases hin : readPort endOf st ∈ row
      · simp only [hin, ↓reduceIte, varLifts_comp, List.filter_cons, decide_true, List.flatMap_cons,
          List.append_assoc]
      · simp [hin]

variable (P : DecoProgram)

/-- **The marks of the reads of a node read the letters of their starts at the left lifts of the rest of the row**:
every start read at a port of a row without repeated ports has its mark among the marks of the reads, at a variable
reading the letter of the start at the lift after the last piece of the start and the ports after its port. -/
theorem readsMarks_varLifts (empty : ws.word e0 = []) (hnd : row.Nodup) (ρ : H) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature),
      ∀ st ∈ pieces, readPort endOf st ∈ row → ∃ v,
        (((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, v) ∈
          readsMarks P endOf row (varLifts T X ws c ρ).length pieces ∧
        ∀ r₁ r₂, row = r₁ ++ readPort endOf st :: r₂ →
          (varLifts T X ws (withReads letter endOf e0 addr row pieces c) ρ)[v]? =
            some (some (letter (st.2.2.1, endOf st.2.2.1)),
              leftLift T.σ (letter (st.2.2.1, endOf st.2.2.1) ::
                ((portWordAt ws (readPorts st.2 (endOf st.2.2.1)).2.2).map X.letterOf ++
                  rowWordLetters X ws addr r₂)) ρ)
  | [], _, _, h, _ => by simp at h
  | st' :: rest, c, st, hst, hin => by
      have e : withReads letter endOf e0 addr row (st' :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st' ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st') (readPieceOf letter endOf st') row) else c) := rfl
      -- the layer of a start read at a port of the row adds one variable
      have hlayer : ∀ s, readPort endOf s ∈ row → ∀ r₁ r₂, row = r₁ ++ readPort endOf s :: r₂ →
          varLifts T X ws (readLayer e0 addr (readPort endOf s) (readPieceOf letter endOf s) row) ρ =
            [(some (letter (s.2.2.1, endOf s.2.2.1)),
              leftLift T.σ (letter (s.2.2.1, endOf s.2.2.1) ::
                ((portWordAt ws (readPorts s.2 (endOf s.2.2.1)).2.2).map X.letterOf ++
                  rowWordLetters X ws addr r₂)) ρ)] := by
        intro s _ r₁ r₂ hrow
        have hnd' := hnd
        rw [hrow] at hnd'
        have h₁ : readPort endOf s ∉ r₁ := fun hm => by
          rw [List.nodup_append] at hnd'
          exact hnd'.2.2 _ hm _ List.mem_cons_self rfl
        have h₂ : readPort endOf s ∉ r₂ := fun hm => by
          rw [List.nodup_append] at hnd'
          exact (List.nodup_cons.mp hnd'.2.1).1 hm
        rw [hrow, varLifts_readLayer T X ws e0 addr empty _ _ ρ r₂ h₂ r₁ h₁, readPieceOf, varLifts_readPiece,
          ← List.cons_append, leftLift_append]
      rcases List.mem_cons.mp hst with rfl | hst'
      · -- the start at the head
        refine ⟨(varLifts T X ws c ρ).length, ?_, fun r₁ r₂ hrow => ?_⟩
        · simp only [readsMarks, hin, ↓reduceIte]
          exact List.mem_cons_self
        · rw [e, ite_eq_left hin, varLifts_withReads T X ws e0 addr letter endOf row ρ rest, varLifts_comp,
            hlayer st hin r₁ r₂ hrow, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
      · by_cases hin' : readPort endOf st' ∈ row
        · obtain ⟨r₁', r₂', hrow'⟩ := List.append_of_mem hin'
          have hl : (varLifts T X ws (.comp c (readLayer e0 addr (readPort endOf st') (readPieceOf letter endOf st')
              row)) ρ).length = (varLifts T X ws c ρ).length + 1 := by
            rw [varLifts_comp, List.length_append, hlayer st' hin' r₁' r₂' hrow']
            rfl
          obtain ⟨v, hv, hlook⟩ := readsMarks_varLifts empty hnd ρ rest
            (.comp c (readLayer e0 addr (readPort endOf st') (readPieceOf letter endOf st') row)) st hst' hin
          refine ⟨v, ?_, fun r₁ r₂ hrow => ?_⟩
          · simp only [readsMarks, hin', ↓reduceIte]
            rw [hl] at hv
            exact List.mem_cons_of_mem _ hv
          · rw [e, ite_eq_left hin']
            exact hlook r₁ r₂ hrow
        · obtain ⟨v, hv, hlook⟩ := readsMarks_varLifts empty hnd ρ rest c st hst' hin
          refine ⟨v, ?_, fun r₁ r₂ hrow => ?_⟩
          · simp only [readsMarks, hin', ↓reduceIte]
            exact hv
          · rw [e, ite_eq_right hin']
            exact hlook r₁ r₂ hrow

end Reads

end SymPlGH.Record.Direct
