module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDomainFrame
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram

/-!
# The kinds of the variables of the walk from the environment

Lemmas 14.35 and 14.37, read in the labelled frame of Lemma 14.36.

An environment program reading off the walks gives the tokens of the expression and the word program of the walk
(`envTokensWordsProgram_run`), so the program of the kinds of the lifts of the variables after it lists the kinds of the
variables of the text of the walk at its closed expansion (`envKindsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

section Kinds

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws} {q : ℕ}
  {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (C₀.datum f conj).letters → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a}
  {hq : (C.datum f conj).slotWidth ≤ q} {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d}
  {hrd : ∀ a, (C.datum f conj).readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {M : MoritaLines (C.datum f conj) laws}
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  {X : CompressedExpansion (C₀.datum f conj).signature} {Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj)}
  {Φ : Finset (C.datum f conj).sorts} {words : List GroupWordNode} {op : Fin q → Fin q → Fin q → Fin q}
  {hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op}
  {couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers}
  {carries : Fin (C₀.datum f conj).signature.coupons → Bool} {island : CExpr (C₀.datum f conj).signature → Bool}
  {Context : Type} {arity : Context → ℕ}
  {RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island}
  {harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j}

/-- **The kinds of the variables of the walk from the environment**: the program of the kinds of the lifts of the
variables after the tokens and the words read from the environment lists the kinds of the variables of the text of the
walk at every context, when the environment reads off the walks. -/
theorem envKindsP_run {lawsE : (C.datum f conj).Laws} {ME : MoritaLines (C.datum f conj) lawsE}
    {hsizeE : ∀ b, 0 < ME.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables ME hsizeE Λ val}
    {LB : SymPlGH.Evaluation.Odd.Record.EvenProg.LedgerOps Λ} {Gl : List ℕ} {dE : ℕ} {eI : BitEncoding Context}
    {envInP : Program (Context × List (Fin dE))
      (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin dE)) × EvenProg.TDBase Tb Gl)
      (prodBitEncoding eI (listBitEncoding (finBitEncoding dE))) (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj)
        (d := dE))}
    (henv : RouteEnvWalks RW envInP) (letterP : Program (ℕ × Bool) ℕ CompileProg.PB CompileProg.NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (x : Context) :
    ((liftKindsProgram (routeLiftedU C f conj s C₀) X letterP letter_run).comp (envTokensWordsProgram envInP)).run x =
      List.ofFn fun j => ((routeLiftedU C f conj s C₀).liftKindAt 1 (RW x).e₀
        (CExpr.selectOf X (RW x).ws (RW x).hE j)).kindIndex := by
  rw [Program.comp_run, envTokensWordsProgram_run henv x, liftKindsProgram_run,
    ← ofFn_liftKindAt_selectOf (routeLiftedU C f conj s C₀) X (RW x).ws (RW x).hE 1, List.map_ofFn]
  rfl

end Kinds

end SymPlGH.Record.Direct
