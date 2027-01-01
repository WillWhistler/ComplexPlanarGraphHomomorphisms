module

public import SymPlGH.Evaluation.Odd.Record.PhaseAction
public import SymPlGH.Evaluation.Odd.Record.JoinCandProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# The member codes along a word at a family of the phase calculation

Lemma 15.17 (`e Y_U = Y_U k`: the member reached at the right end of a word),
Lemma 15.24.

At a family of members of the phase calculation over an abstract action:

* `PhaseFamily.nextMember`: the member reached after a word, the member itself when the transport ends; along a
  concatenation whose transport is defined it is reached in two steps (`PhaseFamily.nextMember_append`).
* With the members numbered by `ι ≃ Fin M`: the code of the member reached by one piece from a member code, `M` when
  the step is not defined (`PhaseFamily.stepCode`); the member code reached along a word of piece codes
  (`PhaseFamily.memFold`), which is the code of the member reached when the transport is defined and `M` otherwise
  (`PhaseFamily.memFold_trm`); and its computation by a fold over the table of the steps, capped by the size of `M`
  (`PhaseFamily.memFoldProgram`, `PhaseFamily.memFoldProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open JoinProg (getAt)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseFamily

variable {S : VerShared R laws} {A : PhaseAction S} (F : PhaseFamily A)

/-! ## The member reached after a word -/

/-- **The member reached after a word**, the member itself when the transport ends. -/
def nextMember (i : F.ι) (W : List (Fin S.pieces)) : F.ι := (F.trm i W).getD i

variable {F}

/-- The member after the empty word is the member itself. -/
theorem nextMember_nil (hF : F.Laws) (i : F.ι) : F.nextMember i [] = i := by
  rw [nextMember, hF.trm_nil]
  rfl

/-- A defined transport reaches the member after the word. -/
theorem trm_eq_some_nextMember {i : F.ι} {W : List (Fin S.pieces)} (h : (F.trm i W).isSome) :
    F.trm i W = some (F.nextMember i W) := by
  unfold nextMember
  cases hW : F.trm i W with
  | none => rw [hW] at h; simp at h
  | some j => rfl

/-- **The transport along a word whose extension is transported is defined.** -/
theorem trm_left_of_isSome (hF : F.Laws) (i : F.ι) (W₁ W₂ : List (Fin S.pieces))
    (h : (F.trm i (W₁ ++ W₂)).isSome) : F.trm i W₁ = some (F.nextMember i W₁) := by
  rw [hF.trm_append] at h
  apply trm_eq_some_nextMember
  cases hW : F.trm i W₁ with
  | none => rw [hW] at h; simp at h
  | some j => rfl

/-- **The rest of a transported word is transported from the member reached after its beginning.** -/
theorem trm_right_of_isSome (hF : F.Laws) (i : F.ι) (W₁ W₂ : List (Fin S.pieces))
    (h : (F.trm i (W₁ ++ W₂)).isSome) : (F.trm (F.nextMember i W₁) W₂).isSome := by
  have h₁ := trm_left_of_isSome hF i W₁ W₂ h
  rw [hF.trm_append, h₁] at h
  simpa using h

/-- **The member reached after a concatenation is reached in two steps** when the transport along it is defined. -/
theorem nextMember_append (hF : F.Laws) (i : F.ι) (W₁ W₂ : List (Fin S.pieces))
    (h : (F.trm i (W₁ ++ W₂)).isSome) : F.nextMember (F.nextMember i W₁) W₂ = F.nextMember i (W₁ ++ W₂) := by
  have h₁ := trm_left_of_isSome hF i W₁ W₂ h
  have h₂ := trm_right_of_isSome hF i W₁ W₂ h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h₂
  have h₁₂ : F.trm i (W₁ ++ W₂) = some k := by rw [hF.trm_append, h₁]; exact hk
  show (F.trm (F.nextMember i W₁) W₂).getD (F.nextMember i W₁) = (F.trm i (W₁ ++ W₂)).getD i
  rw [hk, h₁₂]
  rfl

/-! ## The member codes -/

section Codes

variable (F) {M : ℕ} (eι : F.ι ≃ Fin M)

/-- **The code of the member reached by one piece** from the member of code `m`; `M` when the step is not defined or
the codes are out of range. -/
def stepCode (m a : ℕ) : ℕ :=
  if h : m < M ∧ a < S.pieces then ((F.trm (eι.symm ⟨m, h.1⟩) [⟨a, h.2⟩]).map fun j => (eι j).val).getD M else M

/-- The code after one step is at most `M`. -/
theorem stepCode_le (m a : ℕ) : F.stepCode eι m a ≤ M := by
  unfold stepCode
  split
  · rename_i h
    cases F.trm (eι.symm ⟨m, h.1⟩) [⟨a, h.2⟩] with
    | none => exact le_rfl
    | some j => exact (eι j).isLt.le
  · exact le_rfl

/-- The code after one step at the code of a member is the code of the member after the piece, or `M` when there is
none. -/
theorem stepCode_code (i : F.ι) (a : Fin S.pieces) :
    F.stepCode eι (eι i).val a.val = ((F.trm i [a]).map fun j => (eι j).val).getD M := by
  unfold stepCode
  rw [dite_eq_left ⟨(eι i).isLt, a.isLt⟩]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- The code `M` stays put. -/
theorem stepCode_out (a : ℕ) : F.stepCode eι M a = M := by
  unfold stepCode
  exact dite_eq_right fun h => absurd h.1 (lt_irrefl M)

/-- **The member code reached along a word of piece codes.** -/
def memFold (m : ℕ) (w : List ℕ) : ℕ := w.foldl (fun m a => F.stepCode eι m a) m

/-- Folding over the empty word keeps the code. -/
theorem memFold_nil (m : ℕ) : F.memFold eι m [] = m := rfl

/-- Folding over `a :: w` is folding over `w` after one step at `a`. -/
theorem memFold_cons (m a : ℕ) (w : List ℕ) :
    F.memFold eι m (a :: w) = F.memFold eι (F.stepCode eι m a) w :=
  rfl

/-- Folding over a concatenation is folding over the second word after the first. -/
theorem memFold_append (m : ℕ) (w₁ w₂ : List ℕ) :
    F.memFold eι m (w₁ ++ w₂) = F.memFold eι (F.memFold eι m w₁) w₂ := by
  simp only [memFold, List.foldl_append]

/-- Codes at most `M` stay at most `M` along the fold. -/
theorem memFold_le : ∀ (m : ℕ) (w : List ℕ), m ≤ M → F.memFold eι m w ≤ M
  | _, [], hm => hm
  | m, a :: w, _ => memFold_le (F.stepCode eι m a) w (F.stepCode_le eι m a)

/-- The code `M`, standing for no member, stays `M` along the fold. -/
theorem memFold_out : ∀ w : List ℕ, F.memFold eι M w = M
  | [] => rfl
  | a :: w => by rw [memFold_cons, stepCode_out]; exact memFold_out w

variable {F}

/-- **The member code reached along a word is the code of the member reached**, and the code `M` where the transport is
not defined. -/
theorem memFold_trm (hF : F.Laws) : ∀ (i : F.ι) (W : List (Fin S.pieces)),
    F.memFold eι (eι i).val (W.map Fin.val) = ((F.trm i W).map fun j => (eι j).val).getD M
  | i, [] => by
    rw [hF.trm_nil]
    rfl
  | i, a :: W => by
    rw [List.map_cons, memFold_cons, stepCode_code, show a :: W = [a] ++ W from rfl, hF.trm_append i [a] W]
    cases F.trm i [a] with
    | none => exact F.memFold_out eι _
    | some k => exact memFold_trm hF k W

/-- **The member codes along a transported word are the codes of the members reached.** -/
theorem memFold_code (hF : F.Laws) (i : F.ι) (W : List (Fin S.pieces)) (h : (F.trm i W).isSome) :
    F.memFold eι (eι i).val (W.map Fin.val) = (eι (F.nextMember i W)).val := by
  rw [memFold_trm eι hF i W, trm_eq_some_nextMember h]
  rfl

/-- **The member code is `M` along a word whose transport is not defined.** -/
theorem memFold_none (hF : F.Laws) (i : F.ι) (W : List (Fin S.pieces)) (h : F.trm i W = none) :
    F.memFold eι (eι i).val (W.map Fin.val) = M := by
  rw [memFold_trm eι hF i W, h]
  rfl

variable (F)

/-- The table of the step codes: the row of a piece code, the entry of a member code. -/
def memStepTable : List (List ℕ) :=
  (List.range S.pieces).map fun a => (List.range M).map fun m => F.stepCode eι m a

/-- **The step of the member codes as a program**, read from the table of the step codes. -/
def memStepProgram : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB :=
  (getAt NB M).comp ((projectFirst NB NB).fanout ((getAt NL []).comp ((projectSecond NB NB).fanout
    (constant _ (listBitEncoding NL) (F.memStepTable eι)))))

/-- The step program of the member codes returns the code after one step. -/
theorem memStepProgram_run (m a : ℕ) : (F.memStepProgram eι).run (m, a) = F.stepCode eι m a := by
  simp only [memStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    selectFramedListGetD_run, memStepTable, List.getElem?_map]
  by_cases ha : a < S.pieces
  · rw [List.getElem?_range ha]
    by_cases hm : m < M
    · simp [List.getElem?_range hm]
    · have hs : F.stepCode eι m a = M := by
        unfold stepCode
        exact dite_eq_right fun h => hm h.1
      simp [hm, hs]
  · have hs : F.stepCode eι m a = M := by
      unfold stepCode
      exact dite_eq_right fun h => ha h.2
    simp [ha, hs]

/-- **The member code reached along a word of piece codes as a program**, a fold capped by the size of `M`. -/
def memFoldProgram (m₀ : ℕ) : Program (List ℕ) ℕ NL NB :=
  (projectSecond unaryNatBitEncoding NB).comp ((cappedThreadFold NB NB (F.memStepProgram eι) 0).comp
    ((constant NL (cappedThreadStateEncoding NB) (natBitEncoding.size M, m₀)).fanout (Program.identity NL)))

/-- The state after the step program over a word is the fold of the member codes. -/
theorem stateAfter_memStepProgram (m₀ : ℕ) (w : List ℕ) :
    stateAfter (F.memStepProgram eι).run m₀ w = F.memFold eι m₀ w := by
  have hst : (F.memStepProgram eι).run = fun x => F.stepCode eι x.1 x.2 :=
    funext fun x => F.memStepProgram_run eι x.1 x.2
  simp only [stateAfter, hst]
  rfl

/-- The fold program of the member codes from a code at most `M` returns the fold. -/
theorem memFoldProgram_run {m₀ : ℕ} (hm₀ : m₀ ≤ M) (w : List ℕ) :
    (F.memFoldProgram eι m₀).run w = F.memFold eι m₀ w := by
  have hrun := cappedThreadFold_run_of_prefixBound NB NB (F.memStepProgram eι) 0 m₀ (natBitEncoding.size M) w
    fun consumed _ _ => by
      rw [F.stateAfter_memStepProgram eι, natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize]
      exact Nat.size_le_size (F.memFold_le eι m₀ consumed hm₀)
  change ((cappedThreadFold NB NB (F.memStepProgram eι) 0).run ((natBitEncoding.size M, m₀), w)).2 = _
  rw [hrun]
  exact (foldWords_eq_stateAfter _ _ _).trans (F.stateAfter_memStepProgram eι m₀ w)

end Codes

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
