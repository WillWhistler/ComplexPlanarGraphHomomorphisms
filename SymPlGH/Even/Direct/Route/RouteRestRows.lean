module

public import SymPlGH.Even.Direct.WordTabDefsP
public import SymPlGH.Even.Direct.Typed.TypedDecoProgram
public import SymPlGH.Evaluation.Odd.Record.Row.RowRestDefs
public import SymPlGH.Even.Direct.Route.RouteFoldInputsOf

/-!
# A row of keys in the fold of the support witness

Lemmas 14.36 and 14.37 (the support fold as a program).

The word tables have, at every node of the typed program, one definition for every key of a node (`tabDefsProgram`,
`length_tabDefsP_run`). A node has at least one key for every column and class (`blocks_classes_le_tabWidth`), and
the typed program has its empty node `0` (`length_typedDecoProgram`). So the further definitions whose first part is
the word tables have a row of keys, one for every column and class (`blocks_classes_le_restListP`).

The reached test of the term tables is decided by `reachedB` (`reachedB_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (rangeOfProgram rangeOfProgram_run)
open PlanarCounting.Statement (ExactFieldPresentation)

section Rest

variable {I : Type} {eI : BitEncoding I} {r : ℕ}

/-- **The further definitions contain their first part.** -/
theorem length_le_restListP_cons (p : Program I (FoldDefs r) eI (foldDefsBits r))
    (ps : List (Program I (FoldDefs r) eI (foldDefsBits r))) (i : I) :
    (p.run i).length ≤ ((restListProgram (p :: ps)).run i).length := by
  rw [restListProgram_run, List.map_cons, List.flatten_cons, List.length_append]
  exact Nat.le_add_right _ _

end Rest

section Rows

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} [Mul G] {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) {C : Type} {bits : BitEncoding C}
  (PTP : Program C DecoProgram bits decoProgramBits)
  (LLP : Program (((ℕ × Bool) × Fin nH) × C) (Fin nH)
    (prodBitEncoding (prodBitEncoding (prodBitEncoding NB BB) (finBitEncoding nH)) bits) (finBitEncoding nH))
  (OKP : Program ((ℕ × Fin (tabWidth VC nH nG)) × C) Bool
    (prodBitEncoding (prodBitEncoding NB (finBitEncoding (tabWidth VC nH nG))) bits) BB)
  (left : G → R.Perms) {r : ℕ} (slots : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)
  (L0P : Program C ℕ bits NB)

/-- **The program of the word tables has one definition for every node and every key of a node.** -/
theorem length_tabDefsP_run (x : C) :
    ((tabDefsProgram VC eH eG PTP LLP OKP left slots gs slotVal pairVal L0P).run x).length =
      (PTP.run x).length * tabWidth VC nH nG := by
  rw [tabDefsProgram, flatMapWithProgram_run, Program.comp_run, rangeOfProgram_run, List.length_flatMap]
  simp only [mapWithProgram_run, constant_run, List.length_map, List.length_finRange, List.map_const',
    List.length_range, List.sum_replicate, smul_eq_mul]

/-- **A node has a key for every column and class** when there are lifts and members. -/
theorem blocks_classes_le_tabWidth (hH : 0 < nH) (hG : 0 < nG) : M.blocks * VC.classes ≤ tabWidth VC nH nG := by
  unfold tabWidth
  have h : 1 ≤ 2 * nH * nG := Nat.mul_pos (Nat.mul_pos (by norm_num) hH) hG
  calc M.blocks * VC.classes = 1 * (M.blocks * VC.classes) := (Nat.one_mul _).symm
    _ ≤ 2 * nH * nG * (M.blocks * VC.classes) := Nat.mul_le_mul_right _ h
    _ = 2 * nH * nG * M.blocks * VC.classes := by rw [Nat.mul_assoc (2 * nH * nG)]

/-- **The word tables of a nonempty program have a row of keys.** -/
theorem blocks_classes_le_tabDefsP (x : C) (hP : 0 < (PTP.run x).length) (hH : 0 < nH) (hG : 0 < nG) :
    M.blocks * VC.classes ≤ ((tabDefsProgram VC eH eG PTP LLP OKP left slots gs slotVal pairVal L0P).run x).length := by
  rw [length_tabDefsP_run]
  exact le_trans (blocks_classes_le_tabWidth VC hH hG) (Nat.le_mul_of_pos_left _ hP)

/-- **The fold whose further definitions start with the word tables of a nonempty program has a row of keys**, on an
environment paired with the context. -/
theorem blocks_classes_le_fold {E : Type} {eE : BitEncoding E} (envProgram : Program C E bits eE)
    (ps : List (Program (C × E) (FoldDefs r) (prodBitEncoding bits eE) (foldDefsBits r))) (pre : FoldDefs r) (x : C)
    (hP : 0 < (PTP.run x).length) (hH : 0 < nH) (hG : 0 < nG) :
    M.blocks * VC.classes ≤ (pre ++ (restListProgram (((tabDefsProgram VC eH eG PTP LLP OKP left slots gs slotVal pairVal
      L0P).comp (projectFirst bits eE)) :: ps)).run ((pairEnvProgram bits eE envProgram).run x)).length := by
  have h1 := length_le_restListP_cons ((tabDefsProgram VC eH eG PTP LLP OKP left slots gs slotVal pairVal L0P).comp
    (projectFirst bits eE)) ps ((pairEnvProgram bits eE envProgram).run x)
  rw [Program.comp_run, pairEnvProgram_run, projectFirst_run] at h1
  rw [List.length_append, pairEnvProgram_run]
  exact le_trans (blocks_classes_le_tabDefsP VC eH eG PTP LLP OKP left slots gs slotVal pairVal L0P x hP hH hG)
    (le_trans h1 (Nat.le_add_left _ _))

end Rows


section Typed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)

/-- **The typed program is nonempty**: it has its empty node `0`. -/
theorem typedDecoProgram_pos (P : DecoProgram) : 0 < (typedDecoProgram T lo tl P).length := by
  rw [length_typedDecoProgram]
  exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right _ _))

end Typed

section Reached

variable {α β : Type} (P : α → β → Prop)

/-- **The reached test**: the decision of a relation. -/
def reachedB (l : α) (c : β) : Bool := @decide (P l c) (Classical.propDecidable _)

/-- The boolean reach test holds exactly when `P` does. -/
theorem reachedB_iff (l : α) (c : β) : reachedB P l c = true ↔ P l c :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

end Reached

end SymPlGH.Record.Direct
