module

public import SymPlGH.Even.Direct.Route.RouteLegWalk

/-!
# The walk of a text at a context as the walk at the typed datum

See Lemmas 13.25, 14.36 and 14.37: the walk of the text at a
context is the walk at the typed datum (`RouteLegTD`) when its word program, permutations, offset, root selection,
selection algebras and output handles are those of a decorated program `P₀`, a typed program `PT` at the readings
`DT z` and handles `HoutL`, the program of the environment reads off its expression, `P₀` and a base `b z` at the codes
of every tuple, that base is the base of the environment of an expression at the reading of the tuple (`EnvBase`),
and the walk facts at the environment of the leaves hold (`TDLegWalk`): `RouteLegTD.ofBase`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits)

section Legs

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)

variable {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {lawsT : (C.datum f conj).Laws}
  {MT : MoritaLines (C.datum f conj) lawsT} {hsizeT : ∀ b, 0 < MT.size b} (Tb : EvenTables MT hsizeT Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (leafRP leafOP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (WRes (Fin MT.blocks → Tb.Entry) (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V)) (aToksBits (C.datum f conj) (Equiv.Perm V))))
    (wgRsBits (aToksBits (C.datum f conj) (Equiv.Perm V)) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      (WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))) ×
      List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V)))) (Fin MT.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (prodBitEncoding (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V))
        (aToksBits (C.datum f conj) (Equiv.Perm V))) (aToksBits (C.datum f conj) (Equiv.Perm V)))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (bits : BitEncoding Context)
  (envInP : Program (Context × List (Fin d))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding bits (listBitEncoding (finBitEncoding d)))
    (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj) (d := d)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ}
  (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀) (Cw ew By Kd r : ℕ) (hd : d ≤ r)
  (hs : Fintype.card (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) ≤ r) (dl : Fin r)
  (eSl : BitEncoding (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)))
  (codesP : Program (Context × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))

variable (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)

/-- **The walk of the text at a context is the walk at the typed datum**, from the facts of the environment and the
walk facts at the environment of the leaves at every tuple of the domain (`TDLegWalk.framesOfBase`), on the
relifting algebras at the readings of the tuples. -/
def RouteLegTD.ofBase (x : Context) (P₀ : DecoProgram)
    (b : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → EvenProg.TDBase Tb Gl) (PT : DecoProgram)
    (DT : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → DecoReading (C.datum f conj))
    (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
    (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
    (D₀ : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → DecoReading (C₀.datum f conj))
    (vals' : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → ℕ → (C.datum f conj).Perms)
    (κ : ℕ → Equiv.Perm V)
    (hlo : ∀ x' l, loT (tl x' l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf x'))
    (hdual : ∀ x' l, tl (dualLetter x') ((routeLiftedU C f conj s C₀).σ (X.letterOf x') * l) = dualLetter (tl x' l))
    (hmate : ∀ x', (routeLiftedU C f conj s C₀).σ (X.letterOf (dualLetter x')) =
      ((routeLiftedU C f conj s C₀).σ (X.letterOf x'))⁻¹)
    (HoutL : (z : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) → CExpr (C₀.datum f conj).signature →
      List (Fin d) → ℕ → Equiv.Perm V → (liftSelReliftTD X.letterOf tl loT hτ P₀ (D₀ z) un hcount (vals' z) κ hun
        hunlo hlo hdual hmate hS).Sel → (liftSelReliftTD X.letterOf tl loT hτ P₀ (D₀ z) un hcount (vals' z) κ hun
        hunlo hlo hdual hmate hS).Sel)
    (hws : (RW x).ws = eraseDecorated P₀)
    (hinP : (RW x).inProgram = EvenProg.inPC (routeLiftedU C f conj s C₀) X (eraseDecorated P₀))
    (houtP : (RW x).outP = EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P₀))
    (hoff₀ : (RW x).off₀ = 0)
    (hAL : ∀ z, (RW x).AL z = (liftSelReliftTD X.letterOf tl loT hτ P₀ (D₀ z) un hcount (vals' z) κ hun hunlo hlo
      hdual hmate hS))
    (hσ₀ : ∀ z, (RW x).σ₀ z = ((RW x).AL z).lit []) (hHoutL : HEq (RW x).HoutL HoutL)
    (henv : ∀ z, envInP.run (x, List.ofFn ((RW x).cz z)) = ((((RW x).c, P₀), List.ofFn ((RW x).cz z)), b z))
    (hact1 : ∀ t, act t 1 = 1) (hact' : ∀ g, act 1 g = g)
    (yB : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → List (Fin d))
    (cB : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → CExpr (C.datum f conj).signature)
    (PB : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → DecoProgram)
    (KB : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → ℕ)
    (lens : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → List ℕ)
    (vals : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → List (C.datum f conj).Perms)
    (hEB : ∀ z, (RW x).D z → EvenProg.EnvBase Tb Gl code (yB z) (cB z) PT (DT z) (lens z) (vals z) (KB z)
      (EvenProg.tdEnv Tb Gl code (PB z) (cB z) (yB z) (b z)))
    (W : ∀ z, (RW x).D z → TDLegWalk Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀)
      readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries X code
      (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) (fun z => (liftSelReliftTD
        X.letterOf tl loT hτ P₀ (D₀ z) un hcount (vals' z) κ hun hunlo hlo hdual hmate hS)) (fun _ σ => σ.1)
      Cw ew (List.ofFn ((RW x).cz z)) (RW x).c P₀ z HoutL island
      ((EvenProg.envLP Tb LB Gl (routeLiftedU C f conj s C₀) X letterP letter_run code act code₀).run
        ((((RW x).c, P₀), List.ofFn ((RW x).cz z)), b z)))
    (hPT : PT = typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P₀)
    (hDT : ∀ z, DT z = tdReading (D₀ z) loT un hcount (vals' z) P₀ act κ) :
    RouteLegTD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL carries
      island RW Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run code₀ Cw ew hunlo hS
      hτ x where
  P₀ := P₀
  b := b
  PT := PT
  DT := DT
  tl := tl
  loT := loT
  hcount := hcount
  D₀ := D₀
  vals := vals'
  κ := κ
  hlo := hlo
  hdual := hdual
  hmate := hmate
  HoutL := HoutL
  hws := hws
  hinP := hinP
  houtP := houtP
  hoff₀ := hoff₀
  hAL := hAL
  hσ₀ := hσ₀
  hHoutL := hHoutL
  frames := fun z hz => (W z hz).framesOfBase (henv z)
    (by simp only [List.length_ofFn, nVars, CExpr.length_varKinds X (RW x).ws (RW x).c (RW x).hE]; exact le_refl _)
    hact1 hact' (hEB z hz)
  hPT := hPT
  hDT := hDT

end Legs

end SymPlGH.Record.Direct
