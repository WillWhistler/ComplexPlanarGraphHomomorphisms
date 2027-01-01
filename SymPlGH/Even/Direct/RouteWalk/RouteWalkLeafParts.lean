module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkCondsB
public import SymPlGH.Even.Direct.Route.RouteStripsKeep
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute
public import SymPlGH.Even.Direct.Route.RouteNodeIntervals
public import SymPlGH.Even.Direct.Route.RouteBaseOracle
public import SymPlGH.Even.Direct.Lifted.LiftedElimTensor
public import SymPlGH.Even.Direct.RouteWalk.Notation

/-!
# The laws and the leaf outputs of the walk at a text of the route

See Lemmas 14.36 and 14.37, read in the labelled frame of Lemmas 13.25 and 14.37.

At a text of the route over the expansion with unread rail caps, with the handle at the lifts of the nodes retyped at
the right lift, the walk reads its nodes outside the island cores under the condition of the walk with the strip oracle
values at the word nodes and without strip coupons, and the nodes of the island cores under the condition of the walk
with the strip oracle values (`routeStripOracle`). The strips keep their outputs on their oracle values
(`routeStrips_keep_oracle`, `route_hstrip_at`); these conditions carry the laws of the walk at the typed datum
(`route_walk_laws_at`), the conditions from the root (`route_root_at`) and the outputs of the leaves at the lifts
(`routeHoutLeaves`, `route_hout_leaves_r`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Facts

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} [StarRing L.K]
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws}
  {C₀ : EvenDatumCore K' e names dimOf} {Bm : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {M : MoritaLines (C.datum f conj) laws} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  {Tr : ReplayTable L.K} {NT : NodeTables (C₀.datum f conj).signature} {states : Set MacroState}

/-- **The strip oracle values at the word nodes of a text** (the form of `routeStrip_oracle`): at a strip coupon of the
island data `D`, the oracle value at the offset is a pair of runs carrying the far word and the reversed dual word of
the typed strip word at the right lift, the first run as long as the strip word. -/
def routeStripOracle (D : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states) (ws : WordProgram)
    (trLabel : ℕ) (PT : DecoProgram) (DT : DecoReading (C.datum f conj))
    (Or : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms) (ρ : Equiv.Perm V)
    (J : CExpr (C₀.datum f conj).signature) (off : ℕ) : Prop :=
  ∀ l a b, J = .table l a b → D.stripL l = true → l ≠ trLabel →
    ∀ W, D.stripOf l (portWordAt ws a) (portWordAt ws b) = some W → ∃ x z, Or off = .cat x z ∧
      SelWord.letters (DecoSel.den PT DT (.cat x z)) =
        ((routeLifted C f conj s).word W ρ).map D.tdFar ++ (((routeLifted C f conj s).word W ρ).map D.tdDual).reverse ∧
      DecoSel.len PT x = W.length

/-- **The strips keep their outputs on their strip oracle values** (`RouteIslandC.routeStrips_keep` at the strip oracle
values). -/
theorem routeStrips_keep_oracle (D : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states)
    (I : (routeLiftedU C f conj s C₀).CouponImage (routeMat C₀ f conj)) {PT : DecoProgram}
    {DT : DecoReading (C.datum f conj)} {d : ℕ} (hr : ∀ a, (C.datum f conj).readerCount a ≤ d)
    (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
      SelWord (C.datum f conj))
    (couponLetters : ∀ k g (su : SelWord (C.datum f conj)), su.letters = (C.datum f conj).signature.input k →
      (couponOut k g su).letters = (C.datum f conj).signature.output k)
    (ws : WordProgram) (trLabel : ℕ) (Or : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms) :
    ∀ c off ρ, routeStripOracle D ws trLabel PT DT Or ρ c off → ∀ l a b, c = .table l a b → l ≠ trLabel →
      D.stripL l = true → ∀ e₀ (hU : Expr.Untwisted (routeLiftedU C f conj s C₀).σ e₀) ℓ,
        table₀ l (portWordAt ws a) (portWordAt ws b) = some e₀ →
        slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e₀ hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
          some ℓ →
        ∀ sv : SelWord (C.datum f conj), sv.letters = (routeLiftedU C f conj s C₀).word
            ((portWordAt ws a).map C₀.lo) (leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt ws a).map C₀.lo) ρ) →
          DecoSel.den PT DT (stripOutT PT (Or off) (outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ sv)) =
            outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ sv := fun c off ρ h =>
  D.routeStrips_keep I hr couponOut couponLetters ws trLabel Or
    (Qc := fun c _ off ρ => routeStripOracle D ws trLabel PT DT Or ρ c off) (fun _ _ _ _ h => h) c [] off ρ h


/-- **The strip oracle values at the word nodes of a text read from the lift `1`** (the hypothesis `hQs` of the
conditions from the root): `routeStripOracle` at every word node of the text over the expansion with unread rail caps,
at its right lift and offset. -/
def RouteStripFits (D : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states) (ws : WordProgram)
    (trLabel : ℕ) (PT : DecoProgram) (DT : DecoReading (C.datum f conj))
    (Or : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (hd₀ : ∀ a, C₀.lo (dualLetter a) = (C₀.datum f conj).dual (C₀.lo a)) (c : CExpr (C₀.datum f conj).signature) :
    Prop :=
  WordNodesFit (R₀ := C₀.datum f conj) (RT := C.datum f conj) (routeLiftedU C f conj s C₀)
    (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀) ws (routeStripOracle D ws trLabel PT DT Or) 1 c 0

end Facts

section Instance

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} [StarRing L.K]
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d)
  (hrL : ∀ a, readers a ≤ d) (M : MoritaLines (C.datum f conj) laws)
  (hd₀ : ∀ a, C₀.lo (dualLetter a) = (C₀.datum f conj).dual (C₀.lo a)) (rail : Letter → Bool)
  (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)))
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (closeL : ℕ → Bool)
  (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) =
    (C₀.datum f conj).readerCount a)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (P : DecoProgram) (c : CExpr (C₀.datum f conj).signature) (mk : StartMarks)
  (Tm : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (Ws Wo : List GroupWordNode)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ) (D₀ : List (Fin d) → DecoReading (C₀.datum f conj))
  (I : (routeLiftedU C f conj s C₀).CouponImage (routeMat C₀ f conj))
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ)
  (Ir : List (Fin d) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
  (Or : List (Fin d) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
  (IrB : List (Fin d) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
  {Bm : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K} {Tr : ReplayTable L.K}
  {NT : NodeTables (C₀.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states)
  (Qw : CExpr (C₀.datum f conj).signature → SelWord (C.datum f conj) → Prop)
  {coreL : ℕ → Bool}

open scoped Notation.XE Notation.TT Notation.PTX Notation.DTX Notation.RDX
set_option hygiene false in
local notation "QSX" Y => routeQtS (R₀ := C₀.datum f conj) (routeLiftedU C f conj s C₀) readers act
  (typedDecoProgram (routeLiftedU C f conj s C₀) (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail
    table₀).letterOf tl P)
  (rwDT C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀) loT
    un hcount hτ P c mk Ws
    D₀ Y) C₀.lo hd₀ rail table₀ (eraseDecorated P) trLabel hrd code A loT tl hrL wp (laws := laws)
  (mat := routeMat C₀ f conj)
  (Or Y)
  (IrB Y) (routeStripOracle D (eraseDecorated P) trLabel
    (typedDecoProgram (routeLiftedU C f conj s C₀) (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail
      table₀).letterOf tl P)
    (rwDT C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀)
      loT un hcount hτ P c mk Ws
      D₀ Y)
    (Or Y))
open scoped Notation.ORX Notation.HCX Notation.HRX Notation.HOX Notation.ALX Notation.HRLX
set_option hygiene false in
local notation "QTX" Y => fun t y off ρ => (QSX Y) t y off ρ ∧ isStripT D.stripL trLabel t = false
set_option hygiene false in
/-- The condition of the walk with the strip oracle values, with the oracle `Or` equal to the oracle of the walk at
the offsets of the word nodes below the node. -/
local notation "QSB" Y => fun t y off ρ => (QSX Y) t y off ρ ∧ ∀ k, off ≤ k → k < off + nWord t → Or Y k = (ORX Y) k
set_option hygiene false in
/-- The condition outside the island cores, with the oracle `Or` equal to the oracle of the walk at the offsets of the
word nodes below the node. -/
local notation "QTB" Y => fun t y off ρ => (QTX Y) t y off ρ ∧ ∀ k, off ≤ k → k < off + nWord t → Or Y k = (ORX Y) k

variable
    (hd' : ∀ a, loT (dualLetter a) = (C.datum f conj).dual (loT a))
    (hlo : ∀ x l, loT (tl x l) = (TT).lo l (C₀.lo x))
    (hmate : ∀ x, (TT).σ (C₀.lo (dualLetter x)) = ((TT).σ (C₀.lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) ((TT).σ (C₀.lo x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup (C₀.datum f conj) (C₀.lo a)) = datumCup (C.datum f conj) (loT (tl a ρ)))
    (couponLetters : ∀ k g (su : SelWord (C.datum f conj)), su.letters = (C.datum f conj).signature.input k →
      (couponOut k g su).letters = (C.datum f conj).signature.output k)
    (hco : ∀ ρ k g (tu : TSel readers), TSel.letters tu = (C₀.datum f conj).signature.input k →
      couponOut (I.coupon ρ k) g
          ((TT).selWord readers hreaders tu (leftLift (TT).σ ((C₀.datum f conj).signature.input k) ρ)) =
        (TT).selWord readers hreaders (couponOutL ρ k g tu) (leftLift (TT).σ ((C₀.datum f conj).signature.output k) ρ))
    (hcoL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = (C₀.datum f conj).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (C₀.datum f conj).signature.output k)
    (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g)
    (htabU : ∀ l u v e, table₀ l u v = some e → Expr.Untwisted (TT).σ e)
    (forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
      table₀ l u v = some e → ∀ (ρ : Equiv.Perm V) (hU : Expr.Untwisted (TT).σ e),
        ForcedR (C.datum f conj) laws (LiftedLetters.typedImage I ρ e hU))
    {lo : ℕ → Letter → Fin (C.datum f conj).letters} {tp : Letter → ℕ → Fin (C.datum f conj).signature.coupons}
    {tin : ∀ x N, (C.datum f conj).signature.input (tp x N) = [lo N x, cl N]}
    {tout : ∀ x N, (C.datum f conj).signature.output (tp x N) = [cl (tr x N), lo N x]}
    {capG : ∀ (N : ℕ) (y : Letter), OExpr (C.datum f conj).signature [lo N y, lo (tr y N) (dualLetter y)] []}
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ N, (C.datum f conj).NaturalCoupon laws (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (htrans : ∀ (a b : ℕ × Bool)
      (e : OExpr (C₀.datum f conj).signature ((portWordAt (eraseDecorated P) a).map C₀.lo)
        ((portWordAt (eraseDecorated P) b).map C₀.lo)),
      table₀ trLabel (portWordAt (eraseDecorated P) a) (portWordAt (eraseDecorated P) b) = some e →
      ∀ (ρ : Equiv.Perm V) (hU : Expr.Untwisted (TT).σ e) (i : ℕ) (fb : Bool),
        pw (eraseDecorated PTX) i (!fb) =
          typedWordAt TT C₀.lo tl (portWordAt (eraseDecorated P) a)
            (leftLift (TT).σ ((portWordAt (eraseDecorated P) a).map C₀.lo) ρ) →
        TransportNodeT loT hd' PTX lo cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (hwp : ∀ g, IsWordNode g → wp g = turnCoords XE (letterCupOf (R := C₀.datum f conj) C₀.lo hd₀) (eraseDecorated P) g)

include couponLetters in
/-- **The strips of a text of the route keep their outputs on their oracle values** under the condition of the walk
with the strip oracle values (`RouteIslandC.routeStrips_keep`). -/
theorem route_hstrip_at (Y : List (Fin d)) : ∀ t y off ρ, (QSX Y) t y off ρ →
    ∀ σ : (ALX Y).Sel,
    ∀ l a b, t = .table l a b → l ≠ trLabel → D.stripL l = true → ∀ e (hU : Expr.Untwisted (TT).σ e) ℓ,
      table₀ l (portWordAt (eraseDecorated P) a) (portWordAt (eraseDecorated P) b) = some e →
      SelWord.letters (DecoSel.den PTX (DTX Y) σ.1) =
        (TT).word ((portWordAt (eraseDecorated P) a).map C₀.lo)
          (leftLift (TT).σ ((portWordAt (eraseDecorated P) a).map C₀.lo) ρ) →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
        (selTurns hrd (DecoSel.den PTX (DTX Y) ((Or Y) off))) = some ℓ →
      DecoSel.den PTX (DTX Y) (stripOutT PTX ((Or Y) off) (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ
        (DecoSel.den PTX (DTX Y) σ.1))) =
        outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PTX (DTX Y) σ.1) := by
  intro t y off ρ hq σ l a b ht hl hsl e hU ℓ he hlet hℓ
  have hs : routeStripOracle D (eraseDecorated P) trLabel PTX (DTX Y) (Or Y) ρ t off := hq.2 (by subst ht; trivial)
  have h1 := routeStrips_keep_oracle (PT := PTX) (DT := DTX Y) D I hrd couponOut couponLetters (eraseDecorated P)
    trLabel (Or Y)
  have h2 := h1 t off ρ hs l a b ht hl hsl e hU ℓ he hℓ
  exact h2 _ hlet

include hd' hlo hmate hdual hcup couponLetters hco hcoL hA1 hact htabU forcedT natural keeps htrans hwp in
/-- **The laws of the walk at a tuple of codes** (`routeQt_tdWalkLaws`): under the condition of the walk with the strip
oracle values and without strip coupons outside the island cores, and under the condition of the walk with the strip
oracle values at the nodes of the cores, with the handle at the lifts retyped at the right lift, the strips keeping
their outputs on their oracle values (`route_hstrip_at`). -/
theorem route_walk_laws_at (Y : List (Fin d)) :
    TDWalkLaws TT readers hreaders un hun act _ _ hunlo hS (HCX Y) (XE).letterOf P (HRX Y) XE
      (eraseDecorated P) (EvenProg.inPC TT XE (eraseDecorated P)) (EvenProg.outPC TT XE (eraseDecorated P))
      (fun t y off ρ σ => rtR (R₀ := C₀.datum f conj) TT readers hreaders un hun act _ _ hunlo hS (HCX Y)
        (XE).letterOf P ρ ((HOX Y) t y off ρ σ)) (QTX Y) (QSX Y) := by
  have hQr : ∀ t y off ρ, (QSX Y) t y off ρ → routeQt (R₀ := C₀.datum f conj) TT readers act PTX (DTX Y) C₀.lo hd₀
      rail table₀ (eraseDecorated P) trLabel hrd code A loT tl hrL wp (laws := laws) (mat := routeMat C₀ f conj)
      (Or Y) (IrB Y) t y off ρ := fun _ _ _ _ h => h.1
  have hst := route_hstrip_at C f conj s laws C₀ A act readers hreaders code hrd hrL M hd₀ rail table₀ tl loT un hun hunlo
    hS hcount hτ P c mk Ws wp D₀ I couponOut trLabel Or IrB D hlo hmate hdual couponLetters Y
  refine routeQt_tdWalkLaws (R₀ := C₀.datum f conj) TT readers hreaders un hun act _ _ hunlo hS (HCX Y) I C₀.lo hd₀
    rail table₀ (eraseDecorated P) couponOut cl tr trLabel hrd couponOutL code A loT tl hrL wp hd' hlo hmate hdual hcup
    couponLetters hco hcoL hA1 hact htabU forcedT natural keeps htrans (Or Y) (IrB Y) hwp (XE).letterOf P (HRX Y)
    (HRLX Y) D.stripL hQr hst (Qt := QTX Y) ?_
  exact fun _ _ _ _ h => h.1

include hd' hlo hmate hdual hcup couponLetters hco hcoL hA1 hact htabU forcedT natural keeps htrans hwp in
/-- **The outputs of the leaves at the lifts, retyped at the right lift** (`routeQt_hout` with `den_rtR`): retyping
keeps the untyped selected word of the output. -/
theorem route_hout_leaves_r (Y : List (Fin d)) :
    ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars XE (eraseDecorated P) g = some (E, ps') →
    ∀ (ρ : Equiv.Perm V) (ℓ : Expr.Labels (C.datum f conj).Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
      (C.datum f conj).LiftConsistentNode laws (TT).dim (TT).σ ((TT).passage laws) (routeMat C₀ f conj) A act readers
        ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps' y →
      OracleFits wp (decoAlg PTX (DTX Y)) (Or Y)
        (fun g' (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms) => Qw g' (DecoSel.den PTX (DTX Y) σ)) g off →
      Agrees code hrL E.2.2 ℓ (wordCoords (eraseDecorated P) XE wp g)
        (oracleTurns hrd (decoAlg PTX (DTX Y)) (Or Y) g off) →
      ∀ σ : (ALX Y).Sel, ((ALX Y).den σ).map Sigma.fst = E.1 →
      TDWalkC' TT readers hreaders un hun act _ _ hunlo hS (HCX Y) (XE).letterOf P (HRX Y) XE
        (eraseDecorated P) (EvenProg.outPC TT XE (eraseDecorated P)) (QSX Y) g y off ρ σ →
      (ALX Y).den (rtR (R₀ := C₀.datum f conj) TT readers hreaders un hun act _ _ hunlo hS (HCX Y) (XE).letterOf P ρ
          ((HOX Y) g y off ρ σ)) =
        (TT).outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((ALX Y).den σ) := by
  intro g hg E ps' hE ρ ℓ y off hc hy hfit hw σ hσ hJ
  have hQr : ∀ t y off ρ, (QSX Y) t y off ρ → routeQt (R₀ := C₀.datum f conj) TT readers act PTX (DTX Y) C₀.lo hd₀
      rail table₀ (eraseDecorated P) trLabel hrd code A loT tl hrL wp (laws := laws) (mat := routeMat C₀ f conj)
      (Or Y) (IrB Y) t y off ρ := fun _ _ _ _ h => h.1
  have hst := route_hstrip_at C f conj s laws C₀ A act readers hreaders code hrd hrL M hd₀ rail table₀ tl loT un hun hunlo
    hS hcount hτ P c mk Ws wp D₀ I couponOut trLabel Or IrB D hlo hmate hdual couponLetters Y
  have h1 := routeQt_hout (R₀ := C₀.datum f conj) TT readers hreaders un hun act _ _ hunlo hS (HCX Y) I C₀.lo hd₀
    rail table₀ (eraseDecorated P) couponOut cl tr trLabel hrd couponOutL code A loT tl hrL wp hd' hlo hmate hdual hcup
    couponLetters hco hcoL hA1 hact htabU forcedT natural keeps htrans (Or Y) (IrB Y) hwp (XE).letterOf P (HRX Y)
    (HRLX Y) D.stripL hQr hst g hg hE ρ ℓ y off hc hy hfit hw σ hσ hJ
  have h2 := den_rtR (R₀ := C₀.datum f conj) TT readers hreaders un hun act _ _ hunlo hS (HCX Y) (XE).letterOf P hact
    (HRX Y) ρ ((HOX Y) g y off ρ σ)
  exact h2.trans h1

/-- **The conditions of the walk from the root at a tuple of codes of the domain** (`routeQt_nodesFit`,
`nodesFit_wordNodes`, `nodesFitB_noStrip`, `NodesFitB.and_iv`): the condition of the walk with the strip oracle values
at `Or` holds at every node, and outside the island cores without strip coupons, the strip labels being core labels,
with `Or` equal to the oracle of the walk at the offsets of the word nodes below every node; the facts of the oracle
of the walk pass to `Or` at the offsets of the word nodes of the text (`oracleFits_congr`, `oracleTurns_congr`,
`WordNodesFit.imp_lt`). -/
theorem route_root_at (hOr : ∀ Y k, k < nWord c → Or Y k = (ORX Y) k)
    (hIr : ∀ Y k, k < nWord c → ∀ i g fb, Ir Y k = .ref i g fb → IrB Y k = .ref i g fb)
    (hwb : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g → ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars XE (eraseDecorated P) g = some (E, ps) → ∀ q ∈ wp g, q < Expr.arity E.2.2)
    (hroot : ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (C₀.datum f conj).signature [] []) (ps : List ℕ),
      CExpr.expandVars XE (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps) ∧
      ∃ ℓ : Expr.Labels (C.datum f conj).Perms readers e₀,
        (C.datum f conj).LiftConsistentNode laws (TT).dim (TT).σ ((TT).passage laws) (routeMat C₀ f conj) A act readers
          1 e₀ ℓ ∧ Agrees code hrL e₀ ℓ ps Y ∧
        Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) XE wp c)
          (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) c 0))
    (hfit : ∀ Y, (RDX Y) → OracleFits wp (decoAlg PTX (DTX Y)) (ORX Y)
      (fun g (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms) => Qw g (DecoSel.den PTX (DTX Y) σ)) c 0)
    (hO : ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := C₀.datum f conj) TT PTX (DTX Y) C₀.lo hd₀ rail table₀
      (eraseDecorated P) trLabel loT tl (ORX Y) (Ir Y) 1 c 0)
    (hQs : ∀ Y, (RDX Y) → RouteStripFits D (eraseDecorated P) trLabel PTX (DTX Y) (ORX Y) hd₀ c)
    (hcore : CExpr.CoreTablesIn coreL (isIslandC closeL) c) (hsc : ∀ l, D.stripL l = true → coreL l = true)
    (Y : List (Fin d)) (hY : RDX Y) :
    NodesFitB (EvenProg.outPC TT XE (eraseDecorated P)) (isIslandC closeL) (QTB Y) (QSB Y) c Y 0 1 := by
  obtain ⟨e₀, ps, hE, ℓ, hc, hy, hw⟩ := hroot Y hY
  have hfit' := oracleFits_congr c 0 (fun k _ hk => (hOr Y k (by omega)).symm) (hfit Y hY)
  have hw' : Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) XE wp c)
      (oracleTurns hrd (decoAlg PTX (DTX Y)) (Or Y) c 0) := by
    have e : oracleTurns hrd (decoAlg PTX (DTX Y)) (Or Y) c 0 = oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) c 0 :=
      oracleTurns_congr c 0 fun k _ hk => hOr Y k (by omega)
    exact (congrArg (Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) XE wp c)) e).mpr hw
  have hO' : RouteOracleTyped (R₀ := C₀.datum f conj) TT PTX (DTX Y) C₀.lo hd₀ rail table₀
      (eraseDecorated P) trLabel loT tl (Or Y) (IrB Y) 1 c 0 := by
    refine WordNodesFit.imp_lt TT XE (eraseDecorated P) 1 c 0 (fun ρ' J k _ hk hp hcap => ?_) (hO Y hY)
    obtain ⟨h1, h2⟩ := hp hcap
    rw [hOr Y k (by omega)]
    refine ⟨h1, ?_⟩
    cases J <;> try exact h2
    refine ⟨h2.1, fun hl => ?_⟩
    obtain ⟨i, g, fb, he, hpw⟩ := h2.2 hl
    exact ⟨i, g, fb, hIr Y k (by omega) i g fb he, hpw⟩
  have hQs' : RouteStripFits D (eraseDecorated P) trLabel PTX (DTX Y) (Or Y) hd₀ c := by
    have h := hQs Y hY
    unfold RouteStripFits at h ⊢
    refine WordNodesFit.imp_lt TT XE (eraseDecorated P) 1 c 0 (fun ρ' J k _ hk hp => ?_) h
    unfold routeStripOracle at hp ⊢
    rw [hOr Y k (by omega)]
    exact hp
  have h0 := routeQt_nodesFit (R₀ := C₀.datum f conj) TT readers act _ _ C₀.lo hd₀ rail table₀ (eraseDecorated P)
    trLabel hrd code A loT tl hrL wp hwb (Or Y) (IrB Y) c hE 1 ℓ Y 0 hc hy hfit' hw' hO'
  have h1 := nodesFit_wordNodes (R₀ := C₀.datum f conj) TT C₀.lo hd₀ rail table₀ (eraseDecorated P) c Y 0 1 h0 hQs'
  have h2 := nodesFitB_noStrip (EvenProg.outPC TT XE (eraseDecorated P)) (isIslandC closeL) trLabel hsc c Y 0 1 hcore
    h1
  exact NodesFitB.and_iv (EvenProg.outPC TT XE (eraseDecorated P)) (isIslandC closeL) (fun k => Or Y k = (ORX Y) k)
    c Y 0 1 h2 (fun k _ hk => hOr Y k (by omega))

include hd' hlo hmate hdual hcup couponLetters hco hcoL hA1 hact htabU forcedT natural keeps htrans hwp in
/-- **The outputs of the leaves at the lifts at the oracle `Or`, from the facts at the oracle of the walk**
(`route_hout_leaves_r`): under the condition of the walk with `Or` equal to the oracle of the walk below the leaf, the fit
and the turns of the oracle of the walk at the leaf are those of `Or` (`oracleFits_congr`, `oracleTurns_congr`). -/
theorem route_hout_leaves_b (Y : List (Fin d)) :
    ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars XE (eraseDecorated P) g = some (E, ps') →
    ∀ (ρ : Equiv.Perm V) (ℓ : Expr.Labels (C.datum f conj).Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
      (C.datum f conj).LiftConsistentNode laws (TT).dim (TT).σ ((TT).passage laws) (routeMat C₀ f conj) A act readers
        ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps' y →
      OracleFits wp (decoAlg PTX (DTX Y)) (ORX Y)
        (fun g' (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms) => Qw g' (DecoSel.den PTX (DTX Y) σ)) g off →
      Agrees code hrL E.2.2 ℓ (wordCoords (eraseDecorated P) XE wp g)
        (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) g off) →
      ∀ σ : (ALX Y).Sel, ((ALX Y).den σ).map Sigma.fst = E.1 →
      TDWalkC' TT readers hreaders un hun act _ _ hunlo hS (HCX Y) (XE).letterOf P (HRX Y) XE
        (eraseDecorated P) (EvenProg.outPC TT XE (eraseDecorated P)) (QSB Y) g y off ρ σ →
      (ALX Y).den (rtR (R₀ := C₀.datum f conj) TT readers hreaders un hun act _ _ hunlo hS (HCX Y) (XE).letterOf P ρ
          ((HOX Y) g y off ρ σ)) =
        (TT).outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((ALX Y).den σ) := by
  intro g hg E ps' hE ρ ℓ y off hc hy hfit hw σ hσ hJ
  have hI := (NodesFit.here (outP := EvenProg.outPC TT XE (eraseDecorated P)) g y off ρ hJ.1).2
  have hfit' := oracleFits_congr g off (fun k h1 h2 => (hI k h1 h2).symm) hfit
  have hw' : Agrees code hrL E.2.2 ℓ (wordCoords (eraseDecorated P) XE wp g)
      (oracleTurns hrd (decoAlg PTX (DTX Y)) (Or Y) g off) := by
    have e : oracleTurns hrd (decoAlg PTX (DTX Y)) (Or Y) g off =
        oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) g off :=
      oracleTurns_congr g off hI
    exact (congrArg (Agrees code hrL E.2.2 ℓ (wordCoords (eraseDecorated P) XE wp g)) e).mpr hw
  exact route_hout_leaves_r C f conj s laws C₀ A act readers hreaders code hrd hrL M hd₀ rail table₀ couponOutL tl loT un
    hun hunlo hS hcount hτ P c mk Ws wp D₀ I couponOut cl tr trLabel Or IrB D Qw hd' hlo hmate hdual hcup couponLetters
    hco hcoL hA1 hact htabU forcedT natural keeps htrans hwp Y g hg hE ρ ℓ y off hc hy hfit' hw' σ hσ
    ⟨NodesFit.fst (EvenProg.outPC TT XE (eraseDecorated P)) g y off ρ hJ.1, hJ.2⟩

include hd' hlo hmate hdual hcup couponLetters hco hcoL hA1 hact htabU forcedT natural keeps htrans hwp in
/-- **The facts of the walk at the leaves of a text of the route** (Lemmas 13.25, 14.36 and 14.37): the condition of the
walk with the strip oracle values and without strip coupons outside the island cores (`Qt`), and with the strip oracle
values at the nodes of the cores (`Qo`); the laws of the walk (`route_walk_laws_at`), the conditions from the root
(`route_root_at`), the outputs of the leaves retyped at the right lift (`route_hout_leaves_r`), and the natural and untwisted
coupons and the keeping of the selected parts at the leaves.
The handle reads an oracle `Or` equal to the oracle of the walk at the offsets of the word nodes of the text (`hOr`);
the conditions carry this equality below every node (`route_root_at`), and the outputs of the leaves pass to it
(`route_hout_leaves_b`). The input oracle `IrB` of the handle has the references of `Ir` there (`hIr`). -/
def routeWalkLeafFacts (hOr : ∀ Y k, k < nWord c → Or Y k = (ORX Y) k)
    (hIr : ∀ Y k, k < nWord c → ∀ i g fb, Ir Y k = .ref i g fb → IrB Y k = .ref i g fb)
    (hwb : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g → ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars XE (eraseDecorated P) g = some (E, ps) → ∀ q ∈ wp g, q < Expr.arity E.2.2)
    (hroot : ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (C₀.datum f conj).signature [] []) (ps : List ℕ),
      CExpr.expandVars XE (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps) ∧
      ∃ ℓ : Expr.Labels (C.datum f conj).Perms readers e₀,
        (C.datum f conj).LiftConsistentNode laws (TT).dim (TT).σ ((TT).passage laws) (routeMat C₀ f conj) A act readers
          1 e₀ ℓ ∧ Agrees code hrL e₀ ℓ ps Y ∧
        Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) XE wp c)
          (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) c 0))
    (hfit : ∀ Y, (RDX Y) → OracleFits wp (decoAlg PTX (DTX Y)) (ORX Y)
      (fun g (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms) => Qw g (DecoSel.den PTX (DTX Y) σ)) c 0)
    (hO : ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := C₀.datum f conj) TT PTX (DTX Y) C₀.lo hd₀ rail table₀
      (eraseDecorated P) trLabel loT tl (ORX Y) (Ir Y) 1 c 0)
    (hQs : ∀ Y, (RDX Y) → RouteStripFits D (eraseDecorated P) trLabel PTX (DTX Y) (ORX Y) hd₀ c)
    (hcore : CExpr.CoreTablesIn coreL (isIslandC closeL) c) (hsc : ∀ l, D.stripL l = true → coreL l = true)
    (hnat : ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
      CExpr.expandVars XE (eraseDecorated P) g = some (E, ps') →
        CouponsAll (NaturalAll TT A laws (routeMat C₀ f conj)) E.2.2)
    (hunt : ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
      CExpr.expandVars XE (eraseDecorated P) g = some (E, ps') → Expr.Untwisted (TT).σ E.2.2)
    (hleaf : ∀ g : CExpr (C₀.datum f conj).signature, RouteWalkNode carries (isIslandC closeL) c g →
      IsEvalLeaf carries (isIslandC closeL) g → ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars XE (eraseDecorated P) g = some (E, qs) →
        (TT).KeepsSelL readers hreaders couponOutL laws (routeMat C₀ f conj) A act E.2.2 ∧
          (∀ a ∈ E.1, ∀ l, M.isLine ((TT).lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine ((TT).lo l a)) :
    RouteWalkLeafFacts C f conj s laws C₀ A act readers hreaders code hrd hrL M XE couponOutL carries (isIslandC closeL)
      tl loT un hun hunlo hS hcount hreaders₀ hτ P c mk Tm Ws Wo wp D₀ hlo hdual hmate
      (fun Y => rwHO C f conj s C₀ A act readers hreaders code XE tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo
        hdual hmate Y (fun t y off ρ σ => (HOX Y) t y off ρ σ)) Qw where
  Qt Y := QTB Y
  Qo Y := QSB Y
  walkLaws Y _ := TDWalkLaws.mono (route_walk_laws_at C f conj s laws C₀ A act readers hreaders code hrd hrL M hd₀ rail
    table₀ couponOutL tl loT un hun hunlo hS hcount hτ P c mk Ws wp D₀ I couponOut cl tr trLabel Or IrB D hd' hlo hmate
    hdual hcup couponLetters hco hcoL hA1 hact htabU forcedT natural keeps htrans hwp Y) (fun _ _ _ _ h => h.1)
    (fun _ _ _ _ h => h.1)
  root Y hY := route_root_at C f conj s laws C₀ A act readers hreaders code hrd hrL M hd₀ rail table₀ closeL tl loT un
    hcount hreaders₀ hτ P c mk Tm Ws Wo wp D₀ trLabel Ir Or IrB D Qw hOr hIr hwb hroot hfit hO hQs hcore hsc Y hY
  qtQo _ _ _ _ _ h := ⟨h.1.1, h.2⟩
  hout Y _ := route_hout_leaves_b C f conj s laws C₀ A act readers hreaders code hrd hrL M hd₀ rail table₀ couponOutL
    tl loT un hun hunlo hS hcount hreaders₀ hτ P c mk Tm Ws Wo wp D₀ I couponOut cl tr trLabel Or IrB D Qw hd' hlo hmate
    hdual hcup couponLetters hco hcoL hA1 hact htabU forcedT natural keeps htrans hwp Y
  hnat := hnat
  hunt := hunt
  hleaf := hleaf

end Instance

end SymPlGH.Record.Direct
