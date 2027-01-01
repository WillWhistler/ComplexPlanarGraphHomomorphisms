module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkInst
public import SymPlGH.Even.Direct.Route.RouteDomainFrame
public import SymPlGH.Even.Direct.Route.RouteSupportWalk
public import SymPlGH.Even.Direct.Route.RouteFoldTokens
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvProgram

/-!
# The witness frame of the domain of the walk of the text

See Lemma 14.36 (the support witness of
the record of the text) and Lemmas 12.4 and 12.5, read in the labelled frame of Lemma 14.36.

The domain of the walk of the text at a compressed program and a compressed expression with a closed expansion
(`rwD`) is the domain of the text at the twists of its occurrences, so the frame program of the domain of the text
from the tokens of the compressed expression and the word program prints a witness frame of it (`rwD_frameFor`). The
domain read on the tuples of the record of the text is the domain of the walk through the equality of the arities
(`RouteD`), so a witness frame of the domain of the walk is one of the domain on the tuples of the record
(`routeD_frameFor`). An environment program reading off the walks gives the tokens of the expression and the word
program of the walk (`envTokensWordsProgram_run`), so the frame program of the domain of the text after it prints a witness
frame of the domain of the walk read on the tuples of the record (`routeD_frameFor_env`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

section Text

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  {q : ℕ} (hq : (C.datum f conj).slotWidth ≤ q) (M : MoritaLines (C.datum f conj) laws)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (X : CompressedExpansion (C₀.datum f conj).signature)
  (letterP : Program (ℕ × Bool) ℕ CompileProg.PB CompileProg.NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (default : Fin q) (op : Fin q → Fin q → Fin q → Fin q)

/-- **The frame program of the domain of the text prints a witness frame of the domain of the walk**
(Lemmas 12.4, 12.5, 14.36 and 14.37): at a compressed program and a compressed expression with a
closed expansion, from the tokens of the
expression and the word program, when the slot width is positive and the operation is Mal'tsev and preserves the slot
blocks of the permitted lists of every key and the slots of every sort (`textFrameP_for` at the twists of the
occurrences). -/
theorem rwD_frameFor (P : DecoProgram) (c : CExpr (C₀.datum f conj).signature)
    {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps))
    (hq0 : 0 < (C.datum f conj).slotWidth) (hmal : IsMalTsev op)
    (hG : ∀ κ : OccKey (routeLiftedU C f conj s C₀) M, PreservesRelation op
      (SlotBlockRel (C.datum f conj) hq ((routeLiftedU C f conj s C₀).permitted M (routeMat C₀ f conj) A readers
        ((routeLiftedU C f conj s C₀).liftedReader readers hreaders) κ.1 κ.2)))
    (hS : ∀ x, PreservesRelation op (SortSlotsRel (C.datum f conj) hq x)) :
    RecordFrameFor (rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE)
      ((textFrameP laws (routeLiftedU C f conj s C₀) M X letterP letter_run hq (routeMat C₀ f conj) A readers hreaders
        default op).run (c.tokens, eraseDecorated P)) :=
  textFrameP_for laws (routeLiftedU C f conj s C₀) M X letterP letter_run hq (routeMat C₀ f conj) A readers hreaders
    default op (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE τ _ _
    (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) [] hq0 hmal hG hS

end Text

section Cast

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

/-- **A witness frame of the domain of the walk is a witness frame of the domain read on the tuples of the record**
(`RouteD`, through the equality of the arities). -/
theorem routeD_frameFor (x : Context) {fc : RecordFrameCode q} (hD : RecordFrameFor (RW x).D fc) :
    RecordFrameFor (RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island arity RW harity x) fc :=
  recordFrameFor_castTupleRel (harity x) hD

/-- **The tokens and the word program of the walk from the environment**: the tokens of the expression and the word
program of the decorated program of the environment at the empty tuple. -/
def envTokensWordsProgram {lawsE : (C.datum f conj).Laws} {ME : MoritaLines (C.datum f conj) lawsE}
    {hsizeE : ∀ b, 0 < ME.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables ME hsizeE Λ val}
    {LB : SymPlGH.Evaluation.Odd.Record.EvenProg.LedgerOps Λ} {Gl : List ℕ} {dE : ℕ} {eI : BitEncoding Context}
    (envInP : Program (Context × List (Fin dE))
      (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin dE)) × EvenProg.TDBase Tb Gl)
      (prodBitEncoding eI (listBitEncoding (finBitEncoding dE))) (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj)
        (d := dE))) :
    Program Context (List CToken × WordProgram) eI tokensWordsBits :=
  (((EvenProg.tokensP (R := C₀.datum f conj)).comp
      ((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))).fanout
    (CompileProg.eraseProgram.comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))))).comp
    (envInP.comp ((Program.identity eI).fanout (constant eI (listBitEncoding (finBitEncoding dE)) [])))

/-- **The environment program gives the tokens of the expression and the word program of the walk** at every context,
when it reads off the walks (`RouteEnvWalks`). -/
theorem envTokensWordsProgram_run {lawsE : (C.datum f conj).Laws} {ME : MoritaLines (C.datum f conj) lawsE}
    {hsizeE : ∀ b, 0 < ME.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables ME hsizeE Λ val}
    {LB : SymPlGH.Evaluation.Odd.Record.EvenProg.LedgerOps Λ} {Gl : List ℕ} {dE : ℕ} {eI : BitEncoding Context}
    {envInP : Program (Context × List (Fin dE))
      (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin dE)) × EvenProg.TDBase Tb Gl)
      (prodBitEncoding eI (listBitEncoding (finBitEncoding dE))) (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj)
        (d := dE))}
    (henv : RouteEnvWalks RW envInP) (x : Context) :
    (envTokensWordsProgram envInP).run x = ((RW x).c.tokens, (RW x).ws) := by
  obtain ⟨P₀, b, he, hws⟩ := henv x
  simp only [envTokensWordsProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run, he,
    projectFirst_run, projectSecond_run, EvenProg.tokensP_run, CompileProg.eraseProgram_run, hws]

/-- **The frame program of the domain of the text after the environment prints a witness frame of the domain of the
walk read on the tuples of the record** (Lemmas 12.4, 12.5 and 14.36), when the environment reads off the
walks and at every context the frame program prints a witness frame of the domain of the walk from its tokens and its
word program (`rwD_frameFor` at the walks of the texts). -/
theorem routeD_frameFor_env {lawsE : (C.datum f conj).Laws} {ME : MoritaLines (C.datum f conj) lawsE}
    {hsizeE : ∀ b, 0 < ME.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables ME hsizeE Λ val}
    {LB : SymPlGH.Evaluation.Odd.Record.EvenProg.LedgerOps Λ} {Gl : List ℕ} {dE : ℕ} {eI : BitEncoding Context}
    {envInP : Program (Context × List (Fin dE))
      (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin dE)) × EvenProg.TDBase Tb Gl)
      (prodBitEncoding eI (listBitEncoding (finBitEncoding dE))) (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj)
        (d := dE))}
    (henv : RouteEnvWalks RW envInP) (frP : Program (List CToken × WordProgram) (RecordFrameCode q) tokensWordsBits
      (recordFrameCodeBits q)) (hD : ∀ x, RecordFrameFor (RW x).D (frP.run ((RW x).c.tokens, (RW x).ws)))
    (x : Context) :
    RecordFrameFor (RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island arity RW harity x) ((frP.comp (envTokensWordsProgram envInP)).run x) := by
  rw [Program.comp_run, envTokensWordsProgram_run henv x]
  exact routeD_frameFor x (hD x)

end Cast

end SymPlGH.Record.Direct
