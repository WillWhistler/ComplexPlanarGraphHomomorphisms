module

public import SymPlGH.Even.Direct.Route.RouteOracleExt
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRefAt

/-!
# The oracle of the base fits the private expression under a word condition and a shape condition

The oracle of the base of the route on an expansion with a table and a rail (`routeOracleExt`) fits an expression
under a condition `Qw` on the selected words of its values and a condition `SR` on the values themselves
(`oracleFits_routeOracleExt_and`): when the kinds fit at every word node (`KindsFitC`), `Qw` holds at the selected
word of the typed oracle at every word node, and `SR` holds at the value of every word node (`ShapesAt`). This is the
field `hfit` of the root data of an entry, with `Qw` the strip pair and `SR` the reading by reference at the strips.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (P : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (val : ℕ → RT.Perms)
  (isLeaf : ℕ → Bool) (c : CExpr (C.datum f conj).signature) {tl : Letter → G → Letter} {loT : Letter → Fin RT.letters}

/-- **The oracle of the base of the route fits the expression under a word condition and a shape condition**: the value of every word node has as many letters as the node has turn
coordinates when the kinds fit at every word node, its selected word satisfies `Qw` when the typed oracle does at every
word node, and the value satisfies `SR` when it does at every word node. -/
theorem oracleFits_routeOracleExt_and (D : DecoReading RT) {E : Σ u v, OExpr (C.datum f conj).signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (C.routeExpansion f conj rail table) ws c = some (E, ps))
    (hfit : KindsFitC TL (C.routeExpansion f conj rail table) ws
      (turnCoords (C.routeExpansion f conj rail table)
        (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws)
      tl loT hreaders₀ turns P 1 c 0)
    (Qw : CExpr (C.datum f conj).signature → SelWord RT → Prop)
    (SR : CExpr (C.datum f conj).signature → DecoSel RT RT.Perms → Prop)
    (hQw : WordNodesFit TL (C.routeExpansion f conj rail table) ws (fun _ J off =>
      Qw J (DecoSel.den (typedDecoProgram TL (C.routeExpansion f conj rail table).letterOf tl P) D
        (tdOracleL TL (C.routeExpansion f conj rail table).letterOf hreaders₀ P (tableOracle turns val)
          (slotLiftsC TL (C.routeExpansion f conj rail table) ws
            (turnCoords (C.routeExpansion f conj rail table)
              (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws)
            (EvenProg.outPC TL (C.routeExpansion f conj rail table) ws) 1 c) off))) 1 c 0)
    (hs : ShapesAt (R := C.datum f conj) (fun c' off' =>
      SR c' (routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c off')) c 0) :
    OracleFits (turnCoords (C.routeExpansion f conj rail table)
        (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws)
      (decoAlg (typedDecoProgram TL (C.routeExpansion f conj rail table).letterOf tl P) D)
      (routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c)
      (fun g σ => Qw g (DecoSel.den (typedDecoProgram TL (C.routeExpansion f conj rail table).letterOf tl P) D σ) ∧
        SR g σ) c 0 :=
  oracleFits_stripRefAt SR c 0
    (oracleFits_congr c 0 (fun k _ hk => (routeOracleExt_of_lt C f conj rail table TL hreaders₀ ws P turns val
        isLeaf c (by omega)).symm)
      (oracleFits_route TL (C.routeExpansion f conj rail table) ws hreaders₀ _ turns P D val Qw c hE hfit hQw)) hs

end SymPlGH.Record.Direct
