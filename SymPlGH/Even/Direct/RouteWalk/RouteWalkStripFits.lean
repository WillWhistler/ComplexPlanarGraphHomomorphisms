module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTurns
public import SymPlGH.Even.Direct.OracleFitsMapSig
public import SymPlGH.Even.Direct.StripTurnsDiag

/-!
# The strip condition of the oracle of the walk of the route, with the coupons mapped

See Lemmas 13.27, 14.32, 14.36 and 14.37.

The oracle of the walk of the route fits the expression under the strip condition (`StripPairW`) at every tuple of the
domain when the kinds fit and the strip condition holds at every word node (`rwOracleFits`); it then fits the
expression with its coupons mapped, for word coordinates and a condition agreeing at the word nodes
(`oracleFits_mapSig`): `rwOracleFits_strip`, `rwOracleFits_strip_mapSig`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typing table and the reading at the typed datum at the decorations -/

section Walk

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
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d)
  (X : CompressedExpansion (C₀.datum f conj).signature)
  (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) =
    (C₀.datum f conj).readerCount a)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (P : DecoProgram) (c : CExpr (C₀.datum f conj).signature) (mk : StartMarks)
  (Tm : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (Ws Wo : List GroupWordNode)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ) (D₀ : List (Fin d) → DecoReading (C₀.datum f conj))

/-- **The oracle of the walk fits the expression under the strip condition** (the hypothesis `hfitY` of the walk at
the condition `StripPairW` of its word program; Lemmas 14.32, 14.36 and 14.37): when the kinds fit at every word node
and the strip condition holds at the selected word of every word node at every tuple of the domain. -/
theorem rwOracleFits_strip (stripL : ℕ → Bool) {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps))
    (hfit : KindsFitC (routeLiftedU C f conj s C₀) X (eraseDecorated P) wp tl loT hreaders₀ Tm P 1 c 0)
    (Dom : List (Fin d) → Prop)
    (hQw : ∀ Y, Dom Y → WordNodesFit (routeLiftedU C f conj s C₀) X (eraseDecorated P) (fun _ J off =>
      StripPairW (eraseDecorated P) stripL J
        (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y)
        (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y off))) 1 c 0) :
    ∀ Y, Dom Y →
    OracleFits wp (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y)
      (fun g σ => StripPairW (eraseDecorated P) stripL g (DecoSel.den
        (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y) σ)) c 0 :=
  rwOracleFits C f conj s C₀ A act readers hreaders code X tl loT un hcount hreaders₀ hτ P c mk Tm Ws Wo wp D₀
    (StripPairW (eraseDecorated P) stripL) hE hfit Dom hQw

end Walk

end SymPlGH.Record.Direct
