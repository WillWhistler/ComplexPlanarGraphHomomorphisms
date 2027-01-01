module

public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.Elim.ElimSlots
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.CupDiagDatum
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.Route.RouteLiftedU
public import SymPlGH.Even.Direct.Route.RouteStartFacts

/-!
# The slots, the mates and the dual sorts of the lifted letters of the route

Lemmas 14.36 and 14.37, with Section 13.

The expansion of the route reads every cup and every cap of a word except the caps of the rail words
(`datumExpansionAt`). The ports of the nodes of a terminal state read old letters (`routeDeco_portsOld`), and an old
letter is off the rails (`routeRail_old`), so no port of a node has a rail word: the cap at a port of a node is its read
cap, and the read cup at the dual port and the read cap at the port read the letters of their words at the lifts before
the letters (`routeDeco_slotsAt`, at the coordinates `routeTurnCoords` of the turn slots).

The lifted letters of the route (`routeTL`: `routeLiftedU` at the typed datum of the route, the permutations
`routePerm` of the variants and the untyped datum of the route) permute a dual letter by the inverse permutation
(`routeTL_mate`, from `tablePerm_dual`), and the typed letter of a dual letter at the lift after the letter has the
sort of the typed letter at the lift one (`routeTL_dual`): it is the dual of that typed letter
(`routeLifted_dual`, Section 13), and the dual does not change the sort of a letter of the typed datum
(`EvenDatumCore.letterSort_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A word with no letter on the rails is no rail word.** -/
theorem railWord_eq_false_of_forall {rail : Letter → Bool} {w : Word} (h : ∀ a ∈ w, rail a = false) :
    railWord rail w = false := by
  cases w with
  | nil => rfl
  | cons a w => exact railWord_eq_false List.mem_cons_self (h a List.mem_cons_self)

section Generic

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (C₀ : EvenDatumCore K' e names dimOf)

/-- **The typed letter of a dual letter at the lift after the letter has the sort of the typed letter at the lift
one** (Section 13): it is the dual of that typed letter, and the dual keeps the sort of a letter of the typed datum. -/
theorem routeLifted_letterSort_lo_dual (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (x : Letter) :
    (TD.datum f conj).letterSort ((routeLiftedU TD f conj s C₀).lo ((routeLiftedU TD f conj s C₀).σ (C₀.lo x))
      (C₀.lo (dualLetter x))) = (TD.datum f conj).letterSort ((routeLiftedU TD f conj s C₀).lo 1 (C₀.lo x)) := by
  have h := routeLifted_dual TD (f := f) (conj := conj) s mate 1 (C₀.lo x)
  rw [mul_one] at h
  rw [C₀.lo_dual x, ← h]
  exact (TD.letterSort_dual _).symm

end Generic

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The genuine cups of the letters in the expansion of the route: the cup coupons of their datum letters. -/
abbrev routeLetterCup :
    ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a, (routeEx X).letterOf (dualLetter a)] :=
  letterCupOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
    ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K))

/-- The genuine caps of the letters in the expansion of the route: the cap coupons of their datum letters. -/
abbrev routeLetterCap :
    ∀ a : Letter, OExpr (routeRd X).signature [(routeEx X).letterOf (dualLetter a), (routeEx X).letterOf a] [] :=
  letterCapOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
    ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K))

/-- **The coordinates of the turn slots** of the respelled state in the decorated replay of the route. -/
abbrev routeTurnCoords (p : MacroState) : CExpr (routeRd X).signature → List ℕ :=
  turnCoords (routeEx X) (routeLetterCup X) (routeDecoWords X p)

/-- **The cap at a port of a node of the respelled terminal state is its read cap** in the expansion of the route: the
port reads old letters, which are off the rails. -/
theorem routeDeco_capRead {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2)
    {q : ℕ × Bool} (hq : q ∈ v.2) :
    (routeEx X).cap (portWordAt (routeDecoWords X p) (portAt ((routeDeco X p).addrOf (respellState p)) q)) =
      some (readCap (routeEx X).letterOf (routeLetterCap X)
        (portWordAt (routeDecoWords X p) (portAt ((routeDeco X p).addrOf (respellState p)) q))) := by
  have hrw : railWord (routeRail X)
      (portWordAt (routeDecoWords X p) (portAt ((routeDeco X p).addrOf (respellState p)) q)) = false :=
    railWord_eq_false_of_forall fun a ha => routeRail_old X a (routeDeco_portsOld X hT hprobes v hv q hq a ha)
  show some (wordCapAt _ (routeLetterCap X) (routeRail X) _) = _
  rw [wordCapAt_of_not_railWord hrw]

/-- **The read cups and read caps at the ports of the nodes read at the lifts before their letters** (Section 13 and
Lemma 14.37): at the respelled state of a terminal state of the route, every port of a node is in order for its slots
at the coordinates of the turn slots, at any lifted letters. -/
theorem routeDeco_slotsAt {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H]
    (TL : LiftedLetters RT (routeRd X).letters H) :
    ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2,
      SlotsAt TL (routeEx X) (routeDecoWords X p) (routeTurnCoords X p)
        (portAt ((routeDeco X p).addrOf (respellState p)) q) := by
  intro v hv q hq
  exact slotsAt_of_reads TL (routeEx X) (routeDecoWords X p) (routeLetterCup X) (routeLetterCap X) _ rfl
    (routeDeco_capRead X hT hprobes hv hq) (readSlots_wordCap_of (readSlots_letterCapOf _ _) _)

/-- **The lifted letters of the route** (Section 13): `routeLiftedU` at the typed datum of the route, the
permutations of the variants by the letters of its table and its untyped datum. -/
abbrev routeTL : LiftedLetters (routeTDatum X) (routeRd X).letters (Equiv.Perm (ClassVariant D DL DR C)) :=
  routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (routeDatumAt X (routeTyping X))

/-- **A dual letter permutes the lifts of the route by the inverse permutation.** -/
theorem routeTL_mate (x : Letter) :
    (routeTL X).σ ((routeEx X).letterOf (dualLetter x)) = ((routeTL X).σ ((routeEx X).letterOf x))⁻¹ :=
  routeLifted_σ_lo_dual (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
    (tablePerm_dual D DL DR C X.fixed X.finite) x

/-- **The typed letter of a dual letter of the route at the lift after the letter has the sort of the typed letter at
the lift one.** -/
theorem routeTL_dual (x : Letter) :
    (routeTDatum X).letterSort ((routeTL X).lo ((routeTL X).σ ((routeEx X).letterOf x))
      ((routeEx X).letterOf (dualLetter x))) = (routeTDatum X).letterSort ((routeTL X).lo 1 ((routeEx X).letterOf x)) :=
  routeLifted_letterSort_lo_dual (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
    (tablePerm_dual D DL DR C X.fixed X.finite) x

end Route

end SymPlGH.Record.Direct
