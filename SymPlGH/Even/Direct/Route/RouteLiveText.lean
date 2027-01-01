module

public import SymPlGH.Even.Direct.Route.RouteLiveOracle
public import SymPlGH.Even.Direct.Route.RouteTableCoords
public import SymPlGH.Even.Direct.Route.RouteLiftTables
public import SymPlGH.Even.Direct.Route.RouteLiftCover

/-!
# The live labellings at a text of the route read the turn tuple compatible on `Z_*`

Sections 12 and 14, read in the labelled frame of
Section 13: the network of the strands at the lifts reads the expansion over the kept
entries of the table off COPY (`RouteIslandC.liftX`). At a text whose table nodes are kept entries off COPY, it expands
and has the word coordinates as over the table (`RouteIslandC.expandVars_liftX_mapAddr`,
`wordCoords_turnCoords_congr_tables`), so every labelling consistent at the lift `1` reading `y` with a nonzero record
in the labelled frame reads at the word coordinates of the route the turn tuple compatible with `y` on `Z_*`
(`liveAgrees_route_liftX`, the hypothesis `hliveA` of the root of the walk at the tuple).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (copyL : ℕ)

set_option hygiene false in
/-- The genuine cups of the letters of the datum. -/
local notation "𝔠𝔲" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

set_option hygiene false in
/-- The genuine caps of the letters of the datum. -/
local notation "𝔠𝔞" => letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

/-- **Every live labelling at a text of the route reads the turn tuple compatible on `Z_*`**
(Sections 13 and 14): `liveAgrees_oracle_mapAddr` over the network at the lifts, the text having its
table nodes at kept entries off COPY, so that it expands and has its word coordinates as over the table of the route
(`RouteIslandC.expandVars_liftX_mapAddr`, `wordCoords_turnCoords_congr_tables`). -/
theorem liveAgrees_route_liftX {sm : Fin (C.datum f conj).letters → Bool}
    {couponOutL : Equiv.Perm V → Fin (C.datum f conj).signature.coupons → (TD.datum f conj).Perms →
      TSel (C.datum f conj).readerCount → TSel (C.datum f conj).readerCount}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms} {ws wsR : WordProgram} {d : ℕ}
    {code : (TD.datum f conj).Perms ↪ Fin d} {carries : Fin (C.datum f conj).signature.coupons → Bool}
    {isStrip : ℕ → Bool} {inProgram outP inPR outPR : CExpr (C.datum f conj).signature → Equiv.Perm V}
    {tabC tabCR : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm V → List (Fin d) → TSel (C.datum f conj).readerCount →
      Prop}
    {tabF tabFR : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm V → List (Fin d) → TSel (C.datum f conj).readerCount →
      TSel (C.datum f conj).readerCount}
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) =
      (C.datum f conj).readerCount a)
    (hr : ∀ a, (C.datum f conj).readerCount a ≤ d)
    (I : (routeLifted TD f conj s).LiftedStrandInputs laws sm hreaders couponOutL (routeMat C f conj) B act
      (D.liftX copyL) ws 𝔠𝔲 𝔠𝔞 rail code hr carries isStrip inProgram outP tabC tabF)
    (hA : TwistLaws (TD.datum f conj) B act) (hT : TwistsLetters B (routeLifted TD f conj s) laws)
    (hR : TwistsReaders B (routeLifted TD f conj s) (C.datum f conj).readerCount hreaders) (hact1 : ∀ t, act t 1 = 1)
    (hcupT : ∀ w, readSlots (readCup C.lo 𝔠𝔲 w) =
      (readsSlots ((w ++ WordNode.dualWord w).map C.lo)).map (· + (1 + Expr.arity (wordCup C.lo 𝔠𝔲 w))))
    (hcapS : ∀ a, readSlots (𝔠𝔞 a) = [])
    (hinP : ∀ (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (D.liftX copyL) ws c = some (E, ps) → inProgram c = wordPerm (routeLifted TD f conj s).σ E.1)
    (houtP : ∀ (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v}
      {ps : List ℕ},
      CExpr.expandVars (D.liftX copyL) ws c = some (E, ps) → outP c = wordPerm (routeLifted TD f conj s).σ E.2.1)
    (g : ℕ × Bool → ℕ × Bool) (cR : CExpr (C.datum f conj).signature) (hc : cR.PortsMoved wsR ws g)
    (hkept : cR.TablesAll fun l s t => D.Keep l (portWordAt wsR s) (portWordAt wsR t) ∧ l ≠ copyL)
    (htabC : ∀ l s t, (CExpr.table (S := (C.datum f conj).signature) l s t).PortsMoved wsR ws g →
      tabC l (g s) (g t) = tabCR l s t)
    (htabF : ∀ l s t, (CExpr.table (S := (C.datum f conj).signature) l s t).PortsMoved wsR ws g →
      tabF l (g s) (g t) = tabFR l s t)
    (hin : ∀ c' : CExpr (C.datum f conj).signature, c'.PortsMoved wsR ws g → inProgram (c'.mapAddr g) = inPR c')
    (hout : ∀ c' : CExpr (C.datum f conj).signature, c'.PortsMoved wsR ws g → outP (c'.mapAddr g) = outPR c')
    (hanchR : (routeLifted TD f conj s).AnchoredCL hreaders code act inPR outPR (D.liftX copyL) wsR 𝔠𝔲 couponOutL
      carries tabCR tabFR (fun _ _ _ => []) 1 cR)
    (ho : CExpr.OccReadS carries (cR.mapAddr g))
    (hbl : CExpr.SumBlindC (D.liftX copyL) ws carries isStrip sm (cR.mapAddr g))
    {e₀ : OExpr (C.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (C.routeExpansion f conj rail table) ws (cR.mapAddr g) = some (⟨[], [], e₀⟩, ps))
    (y t : List (Fin d))
    (ht : t.length = (wordCoords ws (C.routeExpansion f conj rail table) (C.routeWp f conj rail table ws)
      (cR.mapAddr g)).length)
    (hcompatZ : (routeLifted TD f conj s).ZStarCL hreaders code act inProgram outP (D.liftX copyL) ws 𝔠𝔲 couponOutL
        carries tabC tabF 1 (cR.mapAddr g) y →
      (routeLifted TD f conj s).StrandCompatibleCL hreaders code act inProgram outP (D.liftX copyL) ws 𝔠𝔲 couponOutL
        carries tabC tabF 1 (cR.mapAddr g) y t []) :
    ∀ ℓ : Expr.Labels (TD.datum f conj).Perms (C.datum f conj).readerCount e₀,
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B act (C.datum f conj).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (TD.datum f conj) laws (routeLifted TD f conj s) (routeMat C f conj) B (C.datum f conj).readerCount
        ((routeLifted TD f conj s).liftedReader (C.datum f conj).readerCount hreaders) e₀ ℓ ≠ 0 →
      Agrees code hr e₀ ℓ (wordCoords ws (C.routeExpansion f conj rail table) (C.routeWp f conj rail table ws)
        (cR.mapAddr g)) t := by
  have hx := D.expandVars_liftX_mapAddr copyL g cR hc hkept
  have htab : (cR.mapAddr g).TablesAll fun l s t =>
      D.liftTable copyL l (portWordAt ws s) (portWordAt ws t) = table l (portWordAt ws s) (portWordAt ws t) :=
    tablesAll_mapAddr_words (P := fun l u v => D.liftTable copyL l u v = table l u v) g cR hc
      (tablesAll_imp (fun _ _ _ h => D.liftTable_eq copyL h) cR hkept)
  have hwc := wordCoords_turnCoords_congr_tables C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail table
    (D.liftTable copyL) ws (cR.mapAddr g) htab
  have hE' : CExpr.expandVars (D.liftX copyL) ws (cR.mapAddr g) = some (⟨[], [], e₀⟩, ps) := hx.trans hE
  have ht' : t.length = (wordCoords ws (D.liftX copyL) (turnCoords (D.liftX copyL) 𝔠𝔲 ws) (cR.mapAddr g)).length :=
    ht.trans (congrArg List.length hwc).symm
  intro ℓ hcons hag hz
  have h := liveAgrees_oracle_mapAddr (C.datum f conj).readerCount rfl hreaders hr I hA hT hR hact1 (fun _ => rfl)
    (fun _ => rfl) hcupT hcapS hinP houtP g cR hc htabC htabF hin hout hanchR ho hbl hE' y t ht' hcompatZ ℓ hcons hag
    hz
  exact hwc ▸ h

end Route

end SymPlGH.Record.Direct
