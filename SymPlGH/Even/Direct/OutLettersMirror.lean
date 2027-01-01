module

public import SymPlGH.Even.Direct.LabelledTextLifts
public import SymPlGH.Even.Direct.CExprMapSig
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs

/-!
# The output words of the expansions of a node and of its image in the datum with mirrors

Lemma 14.34 (the expansion of a compressed expression), Lemma 14.37, over the datum with mirrors (Lemma 17.24).

The output letters of a compressed expression are read off its coupons and its words (`outLettersC`); the embedding of
the coupons into the datum with mirrors keeps the output words of the coupons (`RecordDatum.output_embedIdx`), so an
expression and its image have the same output letters at expansions with the same letters (`outLettersC_toMirrors`).
Hence the expansion of the image of a node at an expansion over the datum with mirrors and the expansion of the node
have the same output word (`expandVars_out_toMirrors`), whatever their tables. The same holds at the inputs
(`inLettersC_toMirrors`), so the permutations of the input and output words of an expression and of its image agree
(`inPC_toMirrors`, `outPC_toMirrors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (X' : CompressedExpansion R.withMirrors.signature) (hlet : X'.letterOf = X.letterOf) (ws : WordProgram)

include hlet in
/-- **An expression and its image in the datum with mirrors have the same output letters** at expansions with the same
letters. -/
theorem outLettersC_toMirrors : ∀ c : CExpr R.signature,
    outLettersC X' ws (CExpr.mapSig R.embedIdx c) = outLettersC X ws c
  | .occ k => R.output_embedIdx k
  | .read _ => rfl
  | .table _ _ _ => by simp only [CExpr.mapSig, outLettersC, hlet]; rfl
  | .identity _ => by simp only [CExpr.mapSig, outLettersC, hlet]; rfl
  | .cup _ => by simp only [CExpr.mapSig, outLettersC, hlet]; rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp _ g => outLettersC_toMirrors g
  | .tensor f g => by
      simp only [CExpr.mapSig, outLettersC]
      rw [outLettersC_toMirrors f, outLettersC_toMirrors g]
      rfl

include hlet in
/-- **An expression and its image in the datum with mirrors have the same input letters** at expansions with the same
letters. -/
theorem inLettersC_toMirrors : ∀ c : CExpr R.signature,
    inLettersC X' ws (CExpr.mapSig R.embedIdx c) = inLettersC X ws c
  | .occ k => R.input_embedIdx k
  | .read _ => rfl
  | .table _ _ _ => by simp only [CExpr.mapSig, inLettersC, hlet]; rfl
  | .identity _ => by simp only [CExpr.mapSig, inLettersC, hlet]; rfl
  | .cup _ => rfl
  | .cap _ => by simp only [CExpr.mapSig, inLettersC, hlet]; rfl
  | .select _ => rfl
  | .comp f _ => inLettersC_toMirrors f
  | .tensor f g => by
      simp only [CExpr.mapSig, inLettersC]
      rw [inLettersC_toMirrors f, inLettersC_toMirrors g]
      rfl

variable {R' : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R' R.letters H)

include hlet in
/-- **The permutation of the input word of the image of an expression is that of the expression.** -/
theorem inPC_toMirrors (c : CExpr R.signature) :
    EvenProg.inPC (R₀ := R.withMirrors) T X' ws (CExpr.mapSig R.embedIdx c) = EvenProg.inPC T X ws c :=
  congrArg (wordPerm T.σ) (inLettersC_toMirrors X X' hlet ws c)

include hlet in
/-- **The permutation of the output word of the image of an expression is that of the expression.** -/
theorem outPC_toMirrors (c : CExpr R.signature) :
    EvenProg.outPC (R₀ := R.withMirrors) T X' ws (CExpr.mapSig R.embedIdx c) = EvenProg.outPC T X ws c :=
  congrArg (wordPerm T.σ) (outLettersC_toMirrors X X' hlet ws c)

end SymPlGH.Record.Direct
