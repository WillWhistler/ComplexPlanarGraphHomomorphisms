module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsStepP

/-!
# The values along the pieces of a ribbon from the tuples (Section 14.10, Lemma 14.47; Lemma 14.37)

The value of a step between two occurrence tuples (`stepC`), read off the context of the values of `D⁺`
(`Record.valCtx`: the leaves with their regions, the number of composites, the context of the word program and of the
step test), is the value of the step (`stepC_eq`). Along the pieces of a ribbon, the values at the ends of the pieces
(`piecesVals`) are one scan over the pairs of the joint value and the value of every piece (`pvScan`,
`piecesVals_eq_pvScan`): the joint values are the values of the steps between consecutive ends, which are tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Record.Direct.CoreProg (wordLens)

/-! ## The scan along the pieces -/

section Scan

variable {M : Type} [Group M]

/-- **The values at the ends of the pieces**, from the joint value before every piece (none before the first) and the
value of every piece. -/
def pvScan : List (Option M × M) → M → List (M × M)
  | [], _ => []
  | (j, v) :: rest, acc =>
      let a := (j.map (· * acc)).getD acc
      (a, v * a) :: pvScan rest (v * a)

/-- The joint values before the pieces, from the values of the steps on the tuples of the ends. -/
def jointsK (stepK : OB → OB → M) (prev : Option OB) (ends : List (OB × OB)) : List (Option M) :=
  ((prev :: ends.map fun e => some e.2).zip ends).map fun z => z.1.map fun Bc => stepK Bc z.2.1

theorem piecesVals_eq_pvScan (step : ℕ → OccBlock → OccBlock → M) (X : ℕ) (pv : Piece → M)
    (ends : Piece → OccBlock × OccBlock) (stepK : OB → OB → M) (hK : ∀ B B', stepK B.code B'.code = step X B B') :
    ∀ (ps : List Piece) (acc : M) (prev : Option OccBlock),
      piecesVals step X pv ends acc prev ps =
        pvScan ((jointsK stepK (prev.map OccBlock.code) (ps.map fun p => ((ends p).1.code, (ends p).2.code))).zip
          (ps.map pv)) acc
  | [], _, _ => by simp [piecesVals, jointsK, pvScan]
  | p :: ps, acc, none => by
      have ih := piecesVals_eq_pvScan step X pv ends stepK hK ps (pv p * acc) (some (ends p).2)
      simp only [piecesVals, jointsK, List.map_cons, List.zip_cons_cons, pvScan, Option.map_none,
        Option.getD_none] at ih ⊢
      rw [ih]; rfl
  | p :: ps, acc, some B => by
      have ih := piecesVals_eq_pvScan step X pv ends stepK hK ps (pv p * (step X B (ends p).1 * acc))
        (some (ends p).2)
      simp only [piecesVals, jointsK, List.map_cons, List.zip_cons_cons, pvScan, Option.map_some,
        Option.getD_some, hK] at ih ⊢
      rw [ih]

end Scan

/-! ## The values of the steps from the context -/

section StepC

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The context of the values of `D⁺`** at the text tuple `y`. -/
def Record.valCtx (r : Record) (y : List (Fin d)) : SVC G VG :=
  (((Record.plusLeaves Cat K TL hτ code r y, Record.plusLeaves Cat K TL hτ code r (y.drop (nVars (Record.plusD Cat K r)))),
    (nComps (Record.plusD Cat K r), wordLens (Record.tws Cat K r))),
    ((Record.tws Cat K r, (wordLens (Record.tws Cat K r), wordPermTable TL P.X (Record.tws Cat K r))), Record.tSctx Cat K r))

/-- **The value of the step between two occurrence tuples of `X`**, from the context. -/
def stepC (cx : SVC G VG) (X : ℕ) (Bc B'c : OB) : VG :=
  stepValK TL hτ cx.2.1.1 cx.1 ((stepDataP (Program.identity SQB)).run ((X, (Bc, B'c)), cx.2.2)) X Bc B'c

/-- **The value of a step from the context is the value of the step** (`Record.stepVal`). -/
theorem stepC_eq (r : Record) (y : List (Fin d)) (X : ℕ) (B B' : OccBlock) :
    stepC TL hτ (Record.valCtx Cat K TL hτ code r y) X B.code B'.code = Record.stepVal Cat K TL hτ code r y X B B' := by
  unfold stepC Record.valCtx
  simp only []
  rw [occStepDataP_record, stepValK_eq, stepValC_eq]

end StepC

end SymPlGH.Paper.Section14Record
