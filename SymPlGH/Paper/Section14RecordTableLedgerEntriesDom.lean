module

public import SymPlGH.Even.Direct.Route.RouteDomAgrees
public import SymPlGH.Even.Direct.Route.RouteDomainProgram
public import SymPlGH.Even.Direct.TermTablesP
public import SymPlGH.Even.Direct.Compile.CompileProgramDeco
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvProgram

/-!
# The domain of an entry of the table (Lemma 14.37)

The entry of the table of `D⁺` is computed only on the domain of the entry (`RouteDom`): one label per variable of the
expression, every label decoding at the kind of its variable, and the label of every occurrence natural at its right
lift the code of the identity. The expression and its decorated program are read off the input
(`exprDecoP`); the domain is tested at the tokens of the expression, the word program of the decorated program and
the tuple (`plusDomP`, `plusDomP_run`). Off the domain the record with lifts sums to zero over the labellings
agreeing with the tuple (`plusDomP_off`, from `LiftedLetters.sum_agrees_twRecord_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (tokensP tokensP_run)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB eraseProgram eraseProgram_run)
open scoped BigOperators

variable {Ctx : Type} {cb : BitEncoding Ctx} {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {H : Type}
  [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d : ℕ}
  (readers : Fin R₀.letters → ℕ) (code : RT.Perms ↪ Fin d) (natural : Fin R₀.signature.coupons → H → Prop)
  (exprDecoP : Program Ctx (CExpr R₀.signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits))

/-- **The program of the domain of an entry** at an input and a tuple: the test of the domain at the tokens of the
expression of the input, the word program of its decorated program and the tuple of labels as numbers. -/
def plusDomP : Program (Ctx × List (Fin d)) Bool (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) BB :=
  (domainProgram T X letterP letter_run readers code natural).comp
    ((tokensP.comp ((projectFirst _ _).comp (exprDecoP.comp (projectFirst _ _)))).fanout
      ((eraseProgram.comp ((projectSecond _ _).comp (exprDecoP.comp (projectFirst _ _)))).fanout
        ((mapFramedList (finValP d)).comp (projectSecond _ _))))

/-- **The program tests the domain of the entry** at the expression of the input over the word program of its
decorated program. -/
theorem plusDomP_run (x : Ctx) (y : List (Fin d)) :
    (plusDomP T X letterP letter_run readers code natural exprDecoP).run (x, y) = true ↔
      RouteDom readers code natural
        (fun g => wordPerm T.σ (outLettersC X (eraseDecorated (exprDecoP.run x).2) g)) (exprDecoP.run x).1 y := by
  have hy : (mapFramedList (finValP d)).run y = y.map Fin.val := by
    rw [mapFramedList_run]
    rfl
  have key : (plusDomP T X letterP letter_run readers code natural exprDecoP).run (x, y) =
      (domainProgram T X letterP letter_run readers code natural).run
        ((exprDecoP.run x).1.tokens, eraseDecorated (exprDecoP.run x).2, y.map Fin.val) := by
    simp only [plusDomP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hy,
      tokensP_run, eraseProgram_run]
  rw [key]
  exact domainProgram_run T X letterP letter_run readers code natural _ _ y

open Classical in
/-- **Off the domain of an entry the record with lifts sums to zero over the labellings agreeing with the tuple**, at
the naturality of the coupons at the lifts: the program tests the domain (`plusDomP_run`), off which a labelling with
a nonzero record does not agree with the tuple (`LiftedLetters.sum_agrees_twRecord_eq_zero`). -/
theorem plusDomP_off (laws : RT.Laws)
    {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
    {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws)
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (hrL : ∀ a, readers a ≤ d)
    (x : Ctx) {E : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E⟩, ps))
    (z : Fin ps.length → Fin d)
    (hd : (plusDomP T X letterP letter_run readers code
      (fun k ρ => RT.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) exprDecoP).run (x, List.ofFn z) = false) :
    ∑ ℓ, (if Agrees code hrL E ℓ ps (List.ofFn z) then
      twRecord RT laws T mat A readers (T.liftedReader readers hreaders) E ℓ else 0) = 0 := by
  have hy : ¬ RouteDom readers code (fun k ρ => RT.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k)
      (fun g => wordPerm T.σ (outLettersC X (eraseDecorated (exprDecoP.run x).2) g)) (exprDecoP.run x).1
      (List.ofFn z) := fun h => by
    have h2 := (plusDomP_run T X letterP letter_run readers code _ exprDecoP x (List.ofFn z)).mpr h
    exact Bool.false_ne_true (hd.symm.trans h2)
  exact T.sum_agrees_twRecord_eq_zero (hreaders := hreaders) hA hT code hrL X
    (eraseDecorated (exprDecoP.run x).2) _ (fun g {_E _qs} hg => by rw [← outLettersC_spec _ _ g hg]) hE hy

end SymPlGH.Paper.Section14Record
