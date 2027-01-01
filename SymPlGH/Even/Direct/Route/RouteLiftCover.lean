module

public import SymPlGH.Even.Direct.LiftCover
public import SymPlGH.Even.Direct.Route.RouteLiftNatural
public import SymPlGH.Even.Direct.LabelledRouteData

/-!
# Every coordinate of an expansion of the route is a variable of the text, a turn slot, or fixed by consistency

Lemmas 14.36 and 14.37 (the rails are never selected), Lemma 14.34 (one variable for each strand start and for
each slot image at every local occurrence), read in the labelled frame of Section 13 (gates, transports, cups and caps
need no nontrivial list; the lists of a split, a passage and a reader).

The expansion of the route (`EvenDatumCore.routeExpansion`) reads every cup of a word as the read cup of the genuine
cups of its letters, every cap as the genuine cap at a rail word and the read cap elsewhere, and every table coupon as
an entry of the table of list `1`. At the typed datum the entries of the table have their coupons natural at every
lift (the island data, `RouteIslandC.forced`), and so have the genuine cups and caps of the letters, read at every
lift as the genuine cups and caps of the typed letters (`liftNatural_of_cupTable`, `liftNatural_of_capTable`). So
every coordinate of the expansion of every compressed expression, at every node and every lift, is a variable of the
text, a turn slot of the word coordinates of the route (`EvenDatumCore.routeWp`, the turn coordinates of the
expansion), or fixed by consistency:

* `routeExpansion_cover`: at every compressed expression, every word program and every lift, for any table of the
  route whose entries are forced at the typed datum;
* `routeTerminalC_cover`: at the compiled expression of a state with the readers at the cuts of its circles, with the
  variables of the text of the state;
* `LabelledRouteData.cover`, `LabelledRouteData.terminalC_cover`: the same from the data of the labelled record route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The word coordinates of the route -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The word coordinates of the route** (Lemma 14.34): the turn coordinates of the expansion of the route
(`turnCoords`): the reader slots of the reader layer of a read cup after the genuine cups of the letters, of a cap
(none at a rail word) and of a table entry. -/
def routeWp (rail : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (ws : WordProgram) : CExpr (C.datum f conj).signature → List ℕ :=
  turnCoords (C.routeExpansion f conj rail table)
    (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws

end EvenDatumCore

/-! ## Every coordinate of an expansion of the route is covered -/

section Cover

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation}
  (C : EvenDatumCore K' e names dimOf) (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf))
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (TD.datum f conj).Laws)
  (B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- **The genuine cups and caps of the letters of the route are forced at the typed datum** (Section 13 and Theorem
14.1): at every lift the genuine cup or cap of an untyped letter is read as the genuine cup or cap of its typed
letter. -/
theorem routeLetterTurns_forced (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hB1 : B 1 = 1) :
    (∀ a, ForcedBy (RouteLiftNat C TD f conj s laws B)
      (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)) a)) ∧
    ∀ a, ForcedBy (RouteLiftNat C TD f conj s laws B)
      (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)) a) := by
  refine ⟨fun a => (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr fun ρ => ?_),
    fun a => (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr fun ρ => ?_)⟩
  · exact liftNatural_of_cupTable TD f conj s laws B (routeMat C f conj) mate hB1 hfT
      (datumCup (C.datum f conj) (C.lo a)) (C.lo a) (datumCup_input (C.datum f conj) (C.lo a))
      (datumCup_output (C.datum f conj) (C.lo a))
      (entries_eq_of_heq_idx (d := (routeLifted TD f conj s).dim) (M' := (C.datum f conj).cup (C.lo a))
        (datumCup_input (C.datum f conj) (C.lo a)) (datumCup_output (C.datum f conj) (C.lo a))
        (RecordDatum.heq_signatureMat_datumCup (R := C.datum f conj) (C.lo a)) cupTable
        (by
          rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
          exact (C.cupsGenuine hf (C.lo a) x y).trans (by simp [idxList, cupTable]))) ρ
  · exact liftNatural_of_capTable TD f conj s laws B (routeMat C f conj) mate hB1 hfT
      (datumCap (C.datum f conj) (C.lo a)) (C.lo a) (datumCap_input (C.datum f conj) (C.lo a))
      (datumCap_output (C.datum f conj) (C.lo a))
      (entries_eq_of_heq_idx (d := (routeLifted TD f conj s).dim) (M' := (C.datum f conj).cap (C.lo a))
        (datumCap_input (C.datum f conj) (C.lo a)) (datumCap_output (C.datum f conj) (C.lo a))
        (RecordDatum.heq_signatureMat_datumCap (R := C.datum f conj) (C.lo a)) capTable
        (by
          rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
          exact (C.capsGenuine hf (C.lo a) x y).trans (by simp [idxList, capTable]))) ρ

/-- **Every coordinate of an expansion of the route is a variable of the text, a turn slot or fixed by consistency**
(Sections 13 and 14), at every compressed expression, every word program and every lift, when the
entries of the table are forced at the typed datum up to their read layers: the labels of the occurrences and the
slots of the reads and selections are the variables listed by the expansion, the reader slots of the read cups, caps
and table entries are the word coordinates of the route (`EvenDatumCore.routeWp`), and every other label is fixed by
consistency at its lift. -/
theorem routeExpansion_cover (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hB1 : B 1 = 1)
    (forced : ∀ l us vs e', table l us vs = some e' → ForcedRBy (RouteLiftNat C TD f conj s laws B) e')
    (ws : WordProgram) (c : CExpr (C.datum f conj).signature) (ρ : Equiv.Perm V)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (C.routeExpansion f conj rail table) ws c = some (E, ps)) :
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ ps ∨ j ∈ wordCoords ws (C.routeExpansion f conj rail table) (C.routeWp f conj rail table ws) c) ∨
        (routeLifted TD f conj s).FreeCoord laws (routeMat C f conj) B ρ E.2.2 j := by
  obtain ⟨hcup, hcap⟩ := routeLetterTurns_forced C TD f conj s laws B hf hfT mate hB1
  exact LiftedLetters.cover_expandVars (R₀ := C.datum f conj) (laws := laws) (mat := routeMat C f conj) (A := B)
    (good := RouteLiftNat C TD f conj s laws B) (routeLifted TD f conj s) (C.routeExpansion f conj rail table)
    (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) (fun _ h => h)
    (fun l u v e' he => couponsIn_of_forcedRBy e' (forced l u v e' he)) (fun _ => rfl) hcup
    (fun w e' he => by
      cases he
      exact couponsIn_wordCapAt_of hcap rail w) ws c ρ hE

end Cover

/-! ## From the data of the labelled record route -/

namespace LabelledRouteData

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation
open SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {period : ℕ} {Cy : FramedCyclicPresentation D period}

attribute [local instance] LabelledRouteData.starRing LabelledRouteData.fieldK' LabelledRouteData.fintypeV
  LabelledRouteData.decEqV

/-- **Every coordinate of an expansion of the route is covered**, from the data of the labelled record route
(Sections 13 and 14): at every compressed expression, every word program and every lift, every coordinate is
a variable listed by the expansion, a word coordinate of the route, or fixed by consistency at the twists of the
data; the entries of the table are forced by the island data. -/
theorem cover (I : LabelledRouteData D Cy) (ws : WordProgram) (c : CExpr (I.C.datum I.f I.conj).signature)
    (ρ : Equiv.Perm I.V) {E : Σ u v, OExpr (I.C.datum I.f I.conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (I.C.routeExpansion I.f I.conj I.rail I.table) ws c = some (E, ps)) :
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ ps ∨ j ∈ wordCoords ws (I.C.routeExpansion I.f I.conj I.rail I.table)
        (I.C.routeWp I.f I.conj I.rail I.table ws) c) ∨
        (routeLifted I.TD I.f I.conj I.s).FreeCoord (I.TD.datum_laws I.hfT I.hc) (routeMat I.C I.f I.conj) I.A ρ
          E.2.2 j :=
  routeExpansion_cover I.C I.TD I.f I.conj I.s (I.TD.datum_laws I.hfT I.hc) I.A I.rail I.table I.hf I.hfT I.mate
    I.hA.one I.island.forced ws c ρ hE

end LabelledRouteData

end SymPlGH.Record.Direct
