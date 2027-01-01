module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsBase
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsKappaP

/-!
# The twists of the decorations of the base on the inputs of an entry (Section 14.10, proof of Lemma 14.23)

The leaves of `D⁺` with their regions are a part of the context of the values (`plusLeavesJP_run`), so the twists of
the decorations read off the typing table (`plusKappaP`) are a program on the inputs of an entry (`plusKappaCP`), and
they type every node that a twist of the decorations types, for the start data `varStart` (`plusKappaCP_types`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits outPC)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB)

section KappaCtx

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) {RT : RecordDatum P.L} {G : Type}
  [Group G] [Fintype G] [DecidableEq G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)
  (tagCP withCP : Program Record (CExpr P.R.signature) recordData compressBits)
  (flLetterP : Program Letter Word PB (listBitEncoding PB)) (a₀ : Fin P.R.letters)
  {Ctx : Type} (cb : BitEncoding Ctx) (rP : Program Ctx Record cb recordData)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The leaves of `D⁺` with their regions**, on the inputs of an entry: a part of the context of the values. -/
def plusLeavesJP : Program (Ctx × List (Fin d)) (List (LeafE G VG))
    (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (leB G VG)) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp
    ((svcJP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).comp (recTupleP cb rP))))

variable (x : Ctx) (y : List (Fin d)) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
  (hflat : Cat.flat (rP.run x).program = flatD wl (rP.run x).program)
  (htag : tagCP.run (rP.run x) = (Record.plusTagged Cat K (rP.run x)).2)
  (hwith : withCP.run (rP.run x) = (Record.plusWith Cat (Record.runStarts Cat K (rP.run x)) K (rP.run x)).2)
include hfl hflat htag hwith

theorem plusLeavesJP_run : (plusLeavesJP Cat TL hτ code letterP letter_run tagCP withCP flLetterP cb rP).run (x, y) =
    Record.plusLeaves Cat K TL hτ code (rP.run x) y := by
  simp only [plusLeavesJP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [svcJP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP (rP.run x) y hfl hflat htag hwith]
  rfl

omit hfl hflat htag hwith in
/-- **The twists of the decorations of the base, on the inputs of an entry**, from a program of its decorated
program: the first twist marked in every row of the typing table at the twists of the decorations. -/
def plusKappaCP (P0P : Program (Ctx × List (Fin d)) DecoProgram (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    decoProgramBits) :
    Program (Ctx × List (Fin d)) (List G) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (liftBits G)) :=
  plusKappaP TL hτ letterP letter_run a₀ P0P (plusTwCP Cat TL hτ code letterP letter_run tagCP withCP flLetterP cb rP)
    (plusLeavesJP Cat TL hτ code letterP letter_run tagCP withCP flLetterP cb rP)

/-- **The twists read off the program type every node that a twist of the decorations types**, for the start data
`varStart` of the labels of `D⁺` (the hypothesis `hκ` of the oracle of `D⁺`). -/
theorem plusKappaCP_types (P0P : Program (Ctx × List (Fin d)) DecoProgram
    (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) decoProgramBits) (i : ℕ) (u : G)
    (h : TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X (Record.tws Cat K (rP.run x))) a₀ (Record.plusD Cat K (rP.run x)))
      (fun h => ((Record.decoVals Cat wl K (rP.run x) TL hτ code y
        (Record.startValOf Cat K TL hτ code (rP.run x) y)).map (·.right)).getD h 1) (P0P.run (x, y)) i u) :
    TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X (Record.tws Cat K (rP.run x))) a₀ (Record.plusD Cat K (rP.run x)))
      (fun h => ((Record.decoVals Cat wl K (rP.run x) TL hτ code y
        (Record.startValOf Cat K TL hτ code (rP.run x) y)).map (·.right)).getD h 1) (P0P.run (x, y)) i
      (((plusKappaCP Cat TL hτ code letterP letter_run tagCP withCP flLetterP a₀ cb rP P0P).run (x, y)).getD i 1) := by
  have htw := plusTwCP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP cb rP x y hfl hflat htag hwith
  have hk := plusKappaP_types Cat K TL hτ code letterP letter_run a₀ P0P
    (plusTwCP Cat TL hτ code letterP letter_run tagCP withCP flLetterP cb rP)
    (plusLeavesJP Cat TL hτ code letterP letter_run tagCP withCP flLetterP cb rP) (x, y) (rP.run x) y
    (plusLeavesJP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP cb rP x y hfl hflat htag hwith) i u
  rw [htw] at hk
  exact hk h

end KappaCtx

end SymPlGH.Paper.Section14Record
