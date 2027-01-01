module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsKappaP

/-!
# The twists of the decorations of the evaluation expression (Section 14.10, Lemma 14.47; Lemma 14.37)

The program of the twists of the decorations of a decorated program (`plusKappaP`) reads the leaves of an expression
with their regions; at the leaves of the evaluation expression (`emitT` at it, printed by `treeLeavesP` from its
tokens) the twists it prints type every node that a twist types for the start data of the labels of the evaluation
expression (`privKappaP_types`), as at `D⁺` (`plusKappaP_types`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB)

variable {P : PlusData} {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G] [DecidableEq G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)
  (a₀ : Fin P.R.letters)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The twists read off the program type every node that a twist types**, for the start data `varStart` of the
labels of any expression `c` over a word program `ws`, when the leaves read are the leaves of `c` with their regions
(the hypothesis `hκ` of the oracle of the evaluation expression). -/
theorem privKappaP_types {I : Type} {eI : BitEncoding I} (P0P : Program I DecoProgram eI decoProgramBits)
    (twP : Program I (List G) eI (listBitEncoding (liftBits G)))
    (lvP : Program I (List (LeafE G VG)) eI (listBitEncoding (leB G VG))) (z : I) (ws : WordProgram)
    (c : CExpr P.R.signature) (y : List (Fin d))
    (hlv : lvP.run z = emitT hτ code (inPC TL P.X ws) (outPC TL P.X ws) y 1 0 0 none 1 0 c) (i : ℕ) (u : G)
    (h : TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X ws) a₀ c) (fun h => (twP.run z).getD h 1) (P0P.run z) i u) :
    TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X ws) a₀ c) (fun h => (twP.run z).getD h 1) (P0P.run z) i
      (((plusKappaP TL hτ letterP letter_run a₀ P0P twP lvP).run z).getD i 1) := by
  have hs : (labelStartsP a₀ (labelsP P0P) (varKindsLP (R₀ := P.R) lvP) (varLiftsLP TL lvP)).run z =
      (decoLabelsOf (P0P.run z)).map (varStart TL (outPC TL P.X ws) a₀ c) := by
    rw [labelStartsP_run, labelsP_run, varKindsLP_run, varLiftsLP_run, hlv]
    rw [varStartL_eq hτ P.X ws code y a₀ c]
  simp only [plusKappaP, Program.comp_run, Program.fanout_run, labelsP_run, hs,
    kappaTabProgram_run TL P.X letterP letter_run]
  exact kappa_types_varStart TL P.X _ (twP.run z) (P0P.run z) i u h

end SymPlGH.Paper.Section14Record
