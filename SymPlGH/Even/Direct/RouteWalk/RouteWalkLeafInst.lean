module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLeafParts
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkInst
public import SymPlGH.Even.Direct.TD.TDOracleMoved
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleWalk
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPre
public import SymPlGH.Even.Direct.RouteStrip.RouteStripLetters
public import SymPlGH.Even.Direct.LetterFitStripPermsRoute
public import SymPlGH.Even.Direct.Route.RouteSlotKinds
public import SymPlGH.Even.Direct.TD.TDRouteLifts
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteWalk.Notation

/-!
# The facts of the walk at the leaves of a text of the route from the inputs of the walk

See Lemmas 14.36 and 14.37, read in the labelled frame of Lemmas 13.25 and 14.37.

At the walk of a text of the route (`routeWalkAt`) the closed expansion of the text carries, at every tuple of codes of
the domain of the entry, a labelling consistent at the root lift agreeing with the tuple and with the turns of the
oracle (`exists_consistent_agrees`), the turn tuple of the oracle being at the values of the group words
(`routeRoot_of_turnValues`). So the facts of the walk at the leaves (`routeWalkLeafFacts`) take their root from the
turn values of the walk (`routeWalkLeafFactsInst`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Instance


without_info_trees
open scoped Notation.XE

without_info_trees
open scoped Notation.TT

without_info_trees
open scoped Notation.PTX

without_info_trees
open scoped Notation.DTX

without_info_trees
open scoped Notation.RDX

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "QSX" Y => routeQtS (R₀ := C₀.datum f conj) (routeLiftedU C f conj s C₀) readers act
  (typedDecoProgram (routeLiftedU C f conj s C₀) (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail
    table₀).letterOf tl P)
  (rwDT C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀) loT
    un hcount hτ P c mk Ws
    D₀ Y) C₀.lo hd₀ rail table₀ (eraseDecorated P) trLabel hrd code A loT tl hrL wp (laws := laws)
  (mat := routeMat C₀ f conj)
  (rwOr C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀)
    hreaders₀ hτ P c Tm Wo wp Y)
  (Ir Y) (routeStripOracle D (eraseDecorated P) trLabel
    (typedDecoProgram (routeLiftedU C f conj s C₀) (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail
      table₀).letterOf tl P)
    (rwDT C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀)
      loT un hcount hτ P c mk Ws
      D₀ Y)
    (rwOr C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀)
      hreaders₀ hτ P c Tm Wo wp
      Y))

without_info_trees
open scoped Notation.ORX

without_info_trees
open scoped Notation.HCX

without_info_trees
open scoped Notation.HRX

without_info_trees
open scoped Notation.HOX

without_info_trees
open scoped Notation.ALX

without_info_trees
open scoped Notation.HRLX

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "QTX" Y => fun t y off ρ => (QSX Y) t y off ρ ∧ isStripT D.stripL trLabel t = false

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "OBX" Y => tableOracle Tm (fun m => (pairValue hτ.act hτ.mul Wo (liftLeaf (routeLiftedU C f conj s C₀)
  code (EvenProg.outPC (routeLiftedU C f conj s C₀) (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀)
    (eraseDecorated P)) c Y) m).left)

without_info_trees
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

omit [StarRing L.K] in
/-- **At every tuple of codes of the domain the closed expansion carries a labelling consistent at the root lift
agreeing with the tuple and with the turns of the oracle** (Lemmas 14.36 and 14.37; `exists_consistent_agrees`): the
word coordinates are distinct labels of the expansions of the word nodes, and the turn tuple of the oracle is at the
values of the group words, so at the kinds of the word coordinates. -/
theorem routeRoot_of_turnValues {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars XE (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps)) (refOff : ℕ × DecoLetter → Bool)
    (hwb : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
      CExpr.expandVars XE (eraseDecorated P) g = some (E, ps') →
        ∀ p ∈ wp g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
    (hwn : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g → (wp g).Nodup)
    (hpos : ∀ a, 0 < readers a)
    (htvY : ∀ Y, (RDX Y) →
      TurnValuesAtK (TurnRefOK refOff
          (routeTurnData (routeLiftedU C f conj s C₀) tl XE (eraseDecorated P) hreaders₀ c Tm P wp))
        (fun j => ((routeLiftedU C f conj s C₀).liftKinds 1 e₀).getD j .unit) (wordCoords (eraseDecorated P) XE wp c)
        ps
        (turnStartVar mk.1 (routeTurnData (routeLiftedU C f conj s C₀) tl XE (eraseDecorated P) hreaders₀ c Tm P wp))
        (turnValue (Equiv.Perm V) τ Wo P
          (routeTurnData (routeLiftedU C f conj s C₀) tl XE (eraseDecorated P) hreaders₀ c Tm P wp)
          (liftLeaf (routeLiftedU C f conj s C₀) code
            (EvenProg.outPC (routeLiftedU C f conj s C₀) XE (eraseDecorated P)) c Y))
        (turnLit (routeTurnData (routeLiftedU C f conj s C₀) tl XE (eraseDecorated P) hreaders₀ c Tm P wp)) Y
        (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) c 0)) :
    ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (C₀.datum f conj).signature [] []) (ps : List ℕ),
      CExpr.expandVars XE (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps) ∧
      ∃ ℓ : Expr.Labels (C.datum f conj).Perms readers e₀,
        (C.datum f conj).LiftConsistentNode laws (TT).dim (TT).σ ((TT).passage laws) (routeMat C₀ f conj) A act readers
          1 e₀ ℓ ∧ Agrees code hrL e₀ ℓ ps Y ∧
        Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) XE wp c)
          (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) c 0) := by
  intro Y hy
  have h1 := forall₂_kinds_of_turnValuesAtK (TT) hreaders e₀ (htvY Y hy)
  have h2 := exists_consistent_agrees (C.datum f conj) laws (TT).dim (TT).σ ((TT).passage laws) (routeMat C₀ f conj) A
    act readers hpos code hrL XE (eraseDecorated P) wp (EvenProg.outPC (TT) XE (eraseDecorated P))
    (fun g _ _ hg => outPC_expandVars (TT) XE (eraseDecorated P) g hg) hwb hwn hE hy h1
  exact ⟨e₀, ps, hE, h2⟩

omit [StarRing L.K] in
include hmate hdual in
/-- **The oracle values of the walk have the typed letters and the shapes of their word nodes** (Lemma 14.37;
`RouteOracleTyped`, from `wordNodesFit_turnLettersT_oracleShapeT`) where the values of the table of the walk have the
shapes of the oracle values at every word node (`ShapeAt`). -/
theorem routeOracleTyped_of_shapeAt (Y : List (Fin d)) (capOK : ℕ × Bool → Prop)
    (hshape : WordNodesFit (R₀ := C₀.datum f conj) (RT := C.datum f conj) TT XE (eraseDecorated P)
      (ShapeAt (T := TT) XE tl P wp trLabel capOK (OBX Y) (Ir Y)) 1 c 0) :
    RouteOracleTyped (R₀ := C₀.datum f conj) TT PTX (DTX Y) C₀.lo hd₀ rail table₀ (eraseDecorated P) trLabel loT tl
      (ORX Y) (Ir Y) 1 c 0 := by
  have h := wordNodesFit_turnLettersT_oracleShapeT (T := TT) (hreaders := hreaders₀) tl XE hmate hdual trLabel capOK
    (Ir Y) P (DTX Y) wp (OBX Y) c hshape
  refine WordNodesFit.mono (fun ρ J off h' hJ => ?_) 1 c 0 h
  exact h' (fun q hq => absurd hq (hJ q))

/-- **At every strip of the island data the value of the table has the letters of the strip word and its reversed
dual word, the strip word of good letters, and the lifts of its turn coordinates run from the right lift**
(`stripPre_at` at every strip; the hypothesis `hpre` of `routeStripFits_of_stripOracle`): the entry of the strip is
the read gate of its strip word (`RouteIslandC.strip`), read as letters by the value (`NodeLetterFit`), with the lifts
of the node (`RouteNodeLifts`) and the lifts of the expression at the node (`wordNodesFit_nodeSlotLifts`). -/
theorem routeStripPre_of_fits (Tm₀ : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (val : ℕ → (C.datum f conj).Perms)
    (isLeaf : ℕ → Bool) {E₀ : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars XE (eraseDecorated P) c = some (E₀, ps₀))
    (hleafS : ∀ l, D.stripL l = true → isLeaf l = false)
    (hwpS : ∀ l a b (E : Σ u v, OExpr (C₀.datum f conj).signature u v) ps,
      CExpr.expandVars XE (eraseDecorated P) (.table l a b) = some (E, ps) → D.stripL l = true →
        wp (.table l a b) = readSlots E.2.2)
    (hfitL : WordNodesFit (R₀ := C₀.datum f conj) (RT := C.datum f conj) TT XE (eraseDecorated P)
      (fun _ J off => NodeLetterFit XE (eraseDecorated P) wp Tm₀ P J off) 1 c 0)
    (hnl : WordNodesFit (R₀ := C₀.datum f conj) (RT := C.datum f conj) TT XE (eraseDecorated P)
      (RouteNodeLifts TT XE (eraseDecorated P) wp P Tm₀ val isLeaf) 1 c 0) :
    WordNodesFit (R₀ := C₀.datum f conj) (RT := C.datum f conj) TT XE (eraseDecorated P)
      (fun ρ J off => ∀ l a b, J = .table l a b → D.stripL l = true → l ≠ trLabel →
        ∀ W, D.stripOf l (portWordAt (eraseDecorated P) a) (portWordAt (eraseDecorated P) b) = some W →
          (∀ x ∈ W, D.good x) ∧
          decoSelLetters (XE).letterOf P ((Tm₀.lookup off).getD (.lit [])) = W ++ (W.map D.dualL).reverse ∧
          ((slotLiftsC TT XE (eraseDecorated P) wp (EvenProg.outPC TT XE (eraseDecorated P)) 1 c).getD off []).take
              (decoSelLetters (XE).letterOf P ((Tm₀.lookup off).getD (.lit []))).length =
            runLifts ρ ((decoSelLetters (XE).letterOf P ((Tm₀.lookup off).getD (.lit []))).map (TT).σ)) 1 c 0 := by
  have hbr := wordNodesFit_nodeSlotLifts (T := TT) XE (eraseDecorated P) wp
    (slotLiftsC TT XE (eraseDecorated P) wp (EvenProg.outPC TT XE (eraseDecorated P)) 1 c) (nWord c) c 1 0
    (fun k _ => by rw [Nat.zero_add]) (by rw [Nat.zero_add])
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0
      (wordNodesFit_expands TT XE (eraseDecorated P) c 1 0 hE₀) hfitL) hnl) hbr)
  obtain ⟨⟨⟨⟨E, ps, hE⟩, hf⟩, hn⟩, hb, -⟩ := h
  intro l a b hJ hsl _ W hW
  subst hJ
  obtain ⟨e, he, rfl⟩ := table_of_expandVars hE
  obtain ⟨W', hgood, hW', hleg, hv, rfl⟩ := D.strip l _ _ e hsl he
  rw [hW] at hW'
  obtain rfl := Option.some.inj hW'
  have hread : Expr.readLetters (castTarget hv (readFold D.far D.dualL D.nextPort D.gate W
      ((portWordAt (eraseDecorated P) a).map C₀.lo))) = W ++ (W.map D.dualL).reverse := by
    have key : ∀ {v'} (h : (W.map D.far ++ (innerPort D.nextPort W ((portWordAt (eraseDecorated P) a).map C₀.lo) ++
        (W.map D.dualL).reverse)) = v'), Expr.readLetters (castTarget h (readFold D.far D.dualL D.nextPort D.gate W
          ((portWordAt (eraseDecorated P) a).map C₀.lo))) = W ++ (W.map D.dualL).reverse := by
      intro v' h
      subst h
      exact readLetters_readFold_good _ D.gateLaws (D.readSlots_gateOf) hgood _
    exact key hv
  obtain ⟨hlet, hlift⟩ := stripPre_at TT XE (eraseDecorated P) wp P Tm₀ val isLeaf D.gateLaws hgood hleg he hread
    hv.symm (hwpS l a b _ ps hE hsl) (hleafS l hsl) hf hn
  refine ⟨hgood, hlet, ?_⟩
  rw [hb]
  exact hlift

include hmate hdual hlo in
/-- **The strip oracle values of the walk** (`RouteStripFits`, from `wordNodesFit_stripOracle`): over a table split by
the kinds of the word nodes, where at every strip of the island data the value of the table reads one run node forward
and then backward (`hkey`), its letters are the strip word followed by its reversed dual word, the strip word of good
letters, and the lifts of its turn coordinates run from the right lift along its letters (`hpre`). -/
theorem routeStripFits_of_stripOracle (Tm₀ : List (ℕ × DecoSel (C₀.datum f conj) ℕ))
    (hTm : Tm = normTurns P.len (wordKinds D.stripL trLabel c) Tm₀) (Y : List (Fin d))
    (hkey : WordNodesFit (R₀ := C₀.datum f conj) (RT := C.datum f conj) TT XE (eraseDecorated P)
      (fun _ J off => ∀ l a b, J = .table l a b → D.stripL l = true → l ≠ trLabel →
        ∃ n x y, (Tm₀.lookup off).getD (.lit []) = .cat (.ref n x true) (.ref n y false)) 1 c 0)
    (hpre : WordNodesFit (R₀ := C₀.datum f conj) (RT := C.datum f conj) TT XE (eraseDecorated P)
      (fun ρ J off => ∀ l a b, J = .table l a b → D.stripL l = true → l ≠ trLabel →
        ∀ W, D.stripOf l (portWordAt (eraseDecorated P) a) (portWordAt (eraseDecorated P) b) = some W →
          (∀ x ∈ W, D.good x) ∧
          decoSelLetters (XE).letterOf P ((Tm₀.lookup off).getD (.lit [])) = W ++ (W.map D.dualL).reverse ∧
          ((slotLiftsC TT XE (eraseDecorated P) wp (EvenProg.outPC TT XE (eraseDecorated P)) 1 c).getD off []).take
              (decoSelLetters (XE).letterOf P ((Tm₀.lookup off).getD (.lit []))).length =
            runLifts ρ ((decoSelLetters (XE).letterOf P ((Tm₀.lookup off).getD (.lit []))).map (TT).σ)) 1 c 0) :
    RouteStripFits D (eraseDecorated P) trLabel PTX (DTX Y) (ORX Y) hd₀ c := by
  subst hTm
  have h := wordNodesFit_stripOracle (T := TT) XE hreaders₀ P D.stripL trLabel D.stripOf D.ℓ₀ D.gateLaws hmate tl hdual
    (DTX Y) hlo (eraseDecorated P) wp Tm₀
    (fun m => (pairValue hτ.act hτ.mul Wo (liftLeaf (routeLiftedU C f conj s C₀) code
      (EvenProg.outPC (routeLiftedU C f conj s C₀) XE (eraseDecorated P)) c Y) m).left) c hkey hpre
  unfold RouteStripFits routeStripOracle
  refine WordNodesFit.mono (fun ρ J off h' l a b hJ hsl htr W hW => ?_) 1 c 0 h
  exact h' l a b hJ hsl htr W hW

end Instance

end SymPlGH.Record.Direct
