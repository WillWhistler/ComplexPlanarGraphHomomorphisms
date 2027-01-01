module

public import SymPlGH.Even.Direct.Route.RouteIslandCore
public import SymPlGH.Even.Direct.LiftSelTyped

/-!
# The input of a strip entry at the lift of its input word

See Lemma 14.37, at the lifts of the letters (Lemma 13.25: an input read at a
right lift is retyped from the left lift of its untyped letters).

The input word of a strip entry of the island cores of the route is a leg port, and the letters of a leg have the
trivial lift permutation (`TypedGateLaws.leftLift_leg`). So an input typed from the left lift of the input word of a
strip entry is typed from the right lift itself (`RouteIslandC.letters_strip_input`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section StripInput

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

/-- **The left lift of the input word of a strip entry is the right lift** (Lemma 14.37): the input word of a strip
entry is a leg port, whose lift permutation is trivial. -/
theorem leftLift_strip_input {l : ℕ} {us vs : Word}
    {e₀ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)} (hl : D.stripL l = true)
    (he₀ : table l us vs = some e₀) (ρ : Equiv.Perm V) :
    leftLift (routeLifted TD f conj s).σ (us.map C.lo) ρ = ρ := by
  obtain ⟨_, _, _, hleg, _⟩ := D.strip l us vs e₀ hl he₀
  exact D.gateLaws.leftLift_leg hleg ρ

/-- **The typed word of the input word of a strip entry from its left lift is the typed word from the right lift**
(Lemma 14.37). -/
theorem word_strip_input {l : ℕ} {us vs : Word}
    {e₀ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)} (hl : D.stripL l = true)
    (he₀ : table l us vs = some e₀) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).word (us.map C.lo) (leftLift (routeLifted TD f conj s).σ (us.map C.lo) ρ) =
      (routeLifted TD f conj s).word (us.map C.lo) ρ := by
  rw [D.leftLift_strip_input hl he₀ ρ]

end RouteIslandC

end StripInput

end SymPlGH.Record.Direct
