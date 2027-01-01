module

public import SymPlGH.Paper.Section14RecordPlusRunsSimAssoc
public import SymPlGH.Paper.Section14RecordPlusRunsSimOccParts
public import SymPlGH.Paper.Section14RecordPlusRunsFormGather
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFresh
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain

/-!
# The runs of a stored form on expressions with the same runs (Lemma 14.39, the stored forms)

Two expressions with the same leaves, joins, sources, targets and composites (`SameRuns`) have the same letters,
runs, markers, occurrences and chains. So the runs of a map against a node pass to expressions with the same runs
(`FormRunsX.congr_same`); composing on the left keeps the same runs (`SameRuns.comp_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section CompRight

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- The joins of an expression read from the leaf `o`, at letters past `o`. -/
theorem runJoins_from_iff (A : CExpr S) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool) :
    RunJoins W A o x y φ ↔ o ≤ x.1 ∧ o ≤ y.1 ∧ RunJoins W A 0 (x.1 - o, x.2) (y.1 - o, y.2) φ := by
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := runJoins_ge (ws := W) A o x y φ hx
    refine ⟨h1, h2, ?_⟩
    rw [← runJoins_offset (ws := W) A o, shiftL_sub h1, shiftL_sub h2]
    exact hx
  · rintro ⟨h1, h2, hx⟩
    rw [← runJoins_offset (ws := W) A o, shiftL_sub h1, shiftL_sub h2] at hx
    exact hx

/-- **Composing on the left keeps the same runs.** -/
theorem SameRuns.comp_right (G : CExpr S) {X X' : CExpr S} (h : SameRuns W X X') :
    SameRuns W (.comp G X) (.comp G X') := by
  refine ⟨?_, fun x y φ => ?_, rfl, ?_, fun TS => ?_⟩
  · simp only [leavesFrom, Nat.zero_add]
    rw [leavesFrom_offset X', leavesFrom_offset X, h.leaves]
  · have hj : RunJoins W X' (leafCount G) x y φ ↔ RunJoins W X (leafCount G) x y φ := by
      rw [runJoins_from_iff X' (leafCount G), runJoins_from_iff X (leafCount G), h.joins]
    have hs : runSrc W X' (leafCount G) = runSrc W X (leafCount G) := by
      rw [runSrc_offset (ws := W) X', runSrc_offset (ws := W) X, h.src]
    simp only [RunJoins, Nat.zero_add]
    rw [hj, hs]
  · simp only [runTgt, Nat.zero_add]
    rw [runTgt_offset (ws := W) X', runTgt_offset (ws := W) X, h.tgt]
  · have hp : TS ∈ compPairs W X' (leafCount G) ↔ TS ∈ compPairs W X (leafCount G) := by
      rw [compPairs_offset W X', compPairs_offset W X]
      simp only [List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, (h.pairs a).mp ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, (h.pairs a).mpr ha, rfl⟩
    simp only [compPairs, Nat.zero_add, List.mem_cons, List.mem_append]
    rw [hp, runSrc_offset (ws := W) X', runSrc_offset (ws := W) X, h.src]

end CompRight

section Congr

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The runs of a map against a node pass to expressions with the same runs.** -/
theorem FormRunsX.congr_same {r : Record} {A A' B B' : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r A B back fwd bBack bFwd NewM NewC)
    (hA : SameRuns (Cat.plusProgram r.program) A A') (hB : SameRuns (Cat.plusProgram r.program) B B') :
    FormRunsX Cat K r A' B' back fwd bBack bFwd NewM NewC := by
  have mA : markers A' = markers A := by unfold markers; rw [hA.leaves]
  have mB : markers B' = markers B := by unfold markers; rw [hB.leaves]
  have lA : ∀ x y, RunLinked (Cat.plusProgram r.program) A' x y ↔ RunLinked (Cat.plusProgram r.program) A x y := fun x y => by
    show LinkedAt (Cat.plusProgram r.program) A' 0 x y ↔ LinkedAt (Cat.plusProgram r.program) A 0 x y
    rw [hA.linkedAt]
  have lB : ∀ x y, RunLinked (Cat.plusProgram r.program) B' x y ↔ RunLinked (Cat.plusProgram r.program) B x y := fun x y => by
    show LinkedAt (Cat.plusProgram r.program) B' 0 x y ↔ LinkedAt (Cat.plusProgram r.program) B 0 x y
    rw [hB.linkedAt]
  have tA : ∀ x, RunLetter (Cat.plusProgram r.program) A' x ↔ RunLetter (Cat.plusProgram r.program) A x := fun x => by
    show LetterAt (Cat.plusProgram r.program) A' 0 x ↔ LetterAt (Cat.plusProgram r.program) A 0 x
    rw [hA.letterAt]
  have tB : ∀ x, RunLetter (Cat.plusProgram r.program) B' x ↔ RunLetter (Cat.plusProgram r.program) B x := fun x => by
    show LetterAt (Cat.plusProgram r.program) B' 0 x ↔ LetterAt (Cat.plusProgram r.program) B 0 x
    rw [hB.letterAt]
  have jA : ∀ x y φ, RunJoins (Cat.plusProgram r.program) A' 0 x y φ ↔ RunJoins (Cat.plusProgram r.program) A 0 x y φ := hA.joins
  have jB : ∀ x y φ, RunJoins (Cat.plusProgram r.program) B' 0 x y φ ↔ RunJoins (Cat.plusProgram r.program) B 0 x y φ := hB.joins
  have vA : ∀ p : RunEndPt, p.Valid (Cat.plusProgram r.program) A' ↔ p.Valid (Cat.plusProgram r.program) A := fun p => by
    cases p <;> simp only [RunEndPt.Valid, mA, hA.src]
  have eA : ∀ p : RunEndPt, p.letter (Cat.plusProgram r.program) A' = p.letter (Cat.plusProgram r.program) A := fun p => by
    cases p <;> simp only [RunEndPt.letter, hA.src]
  have sA : ∀ (st : ℕ → Bool) a, SrcStart (Cat.plusProgram r.program) A' st a ↔ SrcStart (Cat.plusProgram r.program) A st a := fun st a => by
    unfold SrcStart
    rw [hA.src, mA]
    simp only [lA]
  have xA : ∀ x, ExprSrc (Cat.plusProgram r.program) A' x ↔ ExprSrc (Cat.plusProgram r.program) A x := fun x => by
    unfold ExprSrc; rw [hA.src]
  have oA : ∀ Q p x, OccLetter (Cat.plusProgram r.program) A' Q p x ↔ OccLetter (Cat.plusProgram r.program) A Q p x := fun Q p x => by rw [hA.occLetter]
  have oB : ∀ Q p x, OccLetter (Cat.plusProgram r.program) B' Q p x ↔ OccLetter (Cat.plusProgram r.program) B Q p x := fun Q p x => by rw [hB.occLetter]
  have aA : ∀ Q β, OccAt (Cat.plusProgram r.program) A' Q β ↔ OccAt (Cat.plusProgram r.program) A Q β := fun Q β => by rw [hA.occAt]
  have aB : ∀ Q β, OccAt (Cat.plusProgram r.program) B' Q β ↔ OccAt (Cat.plusProgram r.program) B Q β := fun Q β => by rw [hB.occAt]
  have cB : ∀ Q β β', ChainStep (Cat.plusProgram r.program) B' Q β β' ↔ ChainStep (Cat.plusProgram r.program) B Q β β' := fun Q β β' => by rw [hB.chainStep]
  have kA : ∀ Q β β', ChainLinked (Cat.plusProgram r.program) A' Q β β' ↔ ChainLinked (Cat.plusProgram r.program) A Q β β' := fun Q β β' => by rw [hA.chainLinked]
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21⟩ := X
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ExprLinked, lA, lB, tA, tB, jA, jB, vA, eA, sA, xA, oA, oB, aA, aB, cB, kA, mA, mB, hA.src, hA.tgt,
      hB.src, hB.tgt] <;>
    assumption

end Congr

end SymPlGH.Paper.Section14Record
