module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryShort

/-!
# The base of the walk on the expansion `D⁺` (Section 14.10, proof of Lemma 14.23)

The walk of an entry reads off its base the typed decorated program with the lengths of its nodes and the values of its
decorations, and the slot data of its nodes (`PlusBaseCtx`). A base with these data is the base of the environment of
every expression and tuple (`envBase_of_plusBaseCtx`, the environment `tdEnv` holding the tokens, records and tuple of
the expression), so the environment of the walk has the facts of the entry at a tuple (`plusEnvFacts`: the table of the
permutations reads the references, the context, its fit to the reading, the values of the decorations and the slot
data).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB PB lensOf)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : EvenProg.LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H]
  (d : ℕ) (T : LiftedLetters RT R₀.letters H) (un : Fin RT.letters → Fin R₀.letters)
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀) (act : H → RT.Perms → RT.Perms) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)

/-- **The data of the base of the walk** at a decorated program `P₀`: the typed decorated program with the lengths of
its nodes and the typed values `typedDecoVals vz P₀ act κ` of its decorations, the slot data of every node at the typed
reading, and `1 ≤ Ks`. -/
def PlusBaseCtx (P₀ : DecoProgram) (Ks : ℕ) (b : EvenProg.TDBase Tb Gl) : Prop :=
  b.1.1.1 = (typedDecoProgram T X.letterOf tl P₀, lensOf (typedDecoProgram T X.letterOf tl P₀),
      typedDecoVals vz P₀ act κ) ∧
    (∀ j, b.1.1.2.1.getD j EvenProg.emptySlots =
      EvenProg.wordSlots Ks (tdReading D₀ loT un hcount vz P₀ act κ) ((typedDecoProgram T X.letterOf tl P₀).word j)) ∧
    1 ≤ Ks

omit [DecidableEq H] in
/-- **A base with the data of the walk is the base of the environment of every expression and tuple.** -/
theorem envBase_of_plusBaseCtx (P₀ : DecoProgram) (Ks : ℕ) (b : EvenProg.TDBase Tb Gl)
    (hb : PlusBaseCtx Tb Gl R₀ H T un X act tl loT D₀ hcount vz κ P₀ Ks b) (y' : List (Fin d))
    (c' : CExpr RT.signature) :
    EvenProg.EnvBase Tb Gl code y' c' (typedDecoProgram T X.letterOf tl P₀)
      (tdReading D₀ loT un hcount vz P₀ act κ) (lensOf (typedDecoProgram T X.letterOf tl P₀))
      (typedDecoVals vz P₀ act κ) Ks (EvenProg.tdEnv Tb Gl code (typedDecoProgram T X.letterOf tl P₀) c' y' b) where
  toks := rfl
  recs := rfl
  vars := rfl
  ctx := hb.1
  fits := ⟨rfl, fun h => (typedDecoVals_getD vz P₀ act κ h).symm⟩
  slots := hb.2.1
  ks := hb.2.2

include letter_run in
/-- **The facts of the environment of the walk at a tuple** from the data of the base: the table of the permutations
of the words reads every reference of the typed program, the context is the typed program with its lengths and values,
fits the reading, whose decorations are those values, and the slots of the words are their slots at the reading. -/
theorem plusEnvFacts (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (hunlo : ∀ l a, un (T.lo l a) = a)
    (P₀ : DecoProgram) (c : CExpr R₀.signature) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    {e : EvenProg.WEnvL Tb Gl R₀ H d}
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) (Ks : ℕ)
    (hb : PlusBaseCtx Tb Gl R₀ H T un X act tl loT D₀ hcount vz κ P₀ Ks b) :
    TabReads T un (typedDecoProgram T X.letterOf tl P₀) (tdReading D₀ loT un hcount vz P₀ act κ) e.2.1.2 ∧
      e.2.2.1.1.1 = (typedDecoProgram T X.letterOf tl P₀, lensOf (typedDecoProgram T X.letterOf tl P₀),
        typedDecoVals vz P₀ act κ) ∧
      EvenProg.DCtx.Fits (typedDecoProgram T X.letterOf tl P₀, lensOf (typedDecoProgram T X.letterOf tl P₀),
        typedDecoVals vz P₀ act κ) (tdReading D₀ loT un hcount vz P₀ act κ) ∧
      (∀ k, (tdReading D₀ loT un hcount vz P₀ act κ).decoVal k = (typedDecoVals vz P₀ act κ).getD k 1) ∧
      (∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots =
        EvenProg.wordSlots Ks (tdReading D₀ loT un hcount vz P₀ act κ) ((typedDecoProgram T X.letterOf tl P₀).word j)) ∧
      1 ≤ Ks :=
  tdEnvFacts_of_envBase Tb LB Gl R₀ H d T un X letterP letter_run code code₀ act tl loT D₀ hcount vz κ hmate hdual hlo
    hunlo P₀ c y b he (Ks := Ks) (y' := []) (c' := .identity (0, false))
    (EB := envBase_of_plusBaseCtx (code := code) (hb := hb) (y' := []) (c' := .identity (0, false)))

end SymPlGH.Paper.Section14Record
