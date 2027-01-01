module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRefP
public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchLabels

/-!
# The values of the chains from the starts, from the tuples (Section 14.10, Lemma 14.47; Lemma 14.37)

The value of a chain from the start of a run (`Record.startVal`) is one pass over the tuples of its steps (`startValK`,
`startValK_eq`): a step of one letter by its value (`stepPairC`), a ribbon edge by the value of the ribbon read off the
table at full fuel, a reader by `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CoreProg (wordLens)

section StartC

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The value of the step of a chain from a start, from its tuple**: a band, a crossing, a ribbon edge (the value of
the ribbon read off the table `rib`), a reader. -/
def stepValSC (cx : SVC G VG) (cc : CCtx) (rib : List VG) (s : SSC) : VG :=
  let v : VG :=
    if s.1 = 0 then bandValL TL hτ cx.1 s.2.1 s.2.2.1
    else if s.1 = 1 then
      (match leafOfNum hτ cx.1.1.1 s.2.1 with
        | some (ts, ρ) => crossValC hτ P.X cx.2.1.1 ts ρ (s.2.2.1 - 1) s.2.2.1
        | none => 1)
    else if s.1 = 3 then ribAtC TL hτ cx cc rib s.2.1
    else 1
  if s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 3 then (if s.2.2.2 then v else v⁻¹) else 1

/-- **The value of a chain from a start, from the tuples of its steps.** -/
def startValK (cx : SVC G VG) (cc : CCtx) (rib : List VG) (ss : List SSC) : VG :=
  ss.foldl (fun acc s => stepValSC TL hτ cx cc rib s * acc) 1

theorem foldl_stepValSC (cx : SVC G VG) (cc : CCtx) (rib : List VG) (r : Record) (y : List (Fin d))
    (hstep : ∀ st : StartStep, stepValSC TL hτ cx cc rib st.code =
      (match st with
        | .step s dir => Record.stepPairOne Cat K TL hτ code r y (s, dir)
        | .ribbon X _ dir => if dir then Record.ribbonValD Cat K TL hτ code r y X
            else (Record.ribbonValD Cat K TL hτ code r y X)⁻¹
        | .read _ => 1)) :
    ∀ (ss : List StartStep) (acc : VG),
      (ss.map StartStep.code).foldl (fun acc s => stepValSC TL hτ cx cc rib s * acc) acc =
        Record.startVal Cat K TL hτ code r y ss * acc
  | [], acc => by simp [Record.startVal]
  | st :: ss, acc => by
      rw [List.map_cons, List.foldl_cons, foldl_stepValSC cx cc rib r y hstep ss, hstep]
      cases st <;> simp [Record.startVal, mul_assoc]

/-- **The value of a step from a start, from its tuple, at a record.** -/
theorem stepValSC_eq (r : Record) (y : List (Fin d)) (st : StartStep) :
    stepValSC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program)) st.code =
      (match st with
        | .step s dir => Record.stepPairOne Cat K TL hτ code r y (s, dir)
        | .ribbon X _ dir => if dir then Record.ribbonValD Cat K TL hτ code r y X
            else (Record.ribbonValD Cat K TL hτ code r y X)⁻¹
        | .read _ => 1) := by
  cases st with
  | step s dir =>
      dsimp only
      rw [← stepPairC_eq Cat K TL hτ code r y (s, dir)]
      cases s with
      | band i k =>
          simp only [stepValSC, StartStep.code, ite_true, true_or, stepPairC, Record.valCtx, bandValL_eq]
      | cross o j =>
          simp only [stepValSC, StartStep.code, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true, or_true,
            true_or, stepPairC, Record.valCtx]
          cases leafOfNum hτ (Record.plusLeaves Cat K TL hτ code r y) o <;> cases dir <;> simp
      | read o => simp [stepValSC, StartStep.code, stepPairC]
  | ribbon X p dir =>
      dsimp only
      simp only [stepValSC, StartStep.code, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false,
        ite_true, or_true]
      rw [ribAtC_eq, ribAt_ribTable]
      rfl
  | read o => simp [stepValSC, StartStep.code]

theorem startValK_eq (r : Record) (y : List (Fin d)) (ss : List StartStep) :
    startValK TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program)) (ss.map StartStep.code) =
      Record.startVal Cat K TL hτ code r y ss := by
  unfold startValK
  rw [foldl_stepValSC Cat K TL hτ code _ _ _ r y (stepValSC_eq Cat K TL hτ code r y), mul_one]

end StartC

end SymPlGH.Paper.Section14Record
