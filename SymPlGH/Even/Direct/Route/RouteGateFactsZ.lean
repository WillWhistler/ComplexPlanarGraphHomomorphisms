module

public import SymPlGH.Even.Direct.Route.RouteIslandAdapter
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Route.RouteGateMirrorFacts

/-!
# The letters of the gates of an island core given by its strip gates

Lemma 14.37 (the gates of the word subdivisions at the far words, intervals of old
ribbons), Lemma 14.37, read in the labelled frame of Lemma 14.24.

When the gates of the data of the island cores are the strip gates at a line test and a base letter, the far letter of
the gate family is the far letter of the line test (`RouteIslandC.far_eq_farOf`), so a good letter, its own far letter
in the gate family, is its own far letter at the line test, and the letter of its gate is its own letter
(`RouteIslandC.loD_gateLetter_good`). The typed letters of the gate letter of a good letter and their duals are then
the typed good letters at the lifts and their duals, line letters by the laws of the gate family
(`RouteIslandC.gateLetter_lines`), and the letter of the gate of a good letter is of an old name when the good letters
are of old names (`RouteIslandC.gateLetter_old_of_good`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Gates

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) {nodup : κ.names.Nodup}
  {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀' : Fin (C.datum f conj).letters}
  (hgate : ∀ a Q, (⟨_, _, D.gate a Q⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
    ⟨_, _, stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀' a Q⟩)

include hgate in
/-- **The far letter of the gate family is the far letter of the line test** when the gates are the strip gates: it is
the first letter of the output word of every gate. -/
theorem far_eq_farOf (a : Fin (C.datum f conj).letters) : D.far a = farOf line ℓ₀' a := by
  have h := congrArg (fun p : Σ u v, OExpr (C.datum f conj).signature u v => p.2.1) (hgate a [])
  simp only [List.singleton_append] at h
  exact (List.cons.inj h).1

include hgate nodup in
/-- **The letter of the gate of a good letter is the letter** (Lemma 14.37): a good letter is its own far letter in the
gate family, hence at the line test. -/
theorem loD_gateLetter_good {a : Fin (C.datum f conj).letters} (ha : D.good a) :
    loD C f conj (gateLetter C f conj line ℓ₀' a) = a := by
  rw [loD_gateLetter (C := C) (f := f) (conj := conj) (nodup := nodup) (line := line) (ℓ₀ := ℓ₀') a,
    ← D.far_eq_farOf hgate a]
  exact D.gateLaws.far_good a ha

include hgate nodup in
/-- **The typed letters of the gate of a good letter and their duals are line letters** (the premises `hlineG`,
`hlineG'` of the native facts of the island cores): the typed letter of the gate letter at a lift is the good letter
lifted there (`lo_routeTypedLetter`), a line letter with its dual by the laws of the gate family. -/
theorem gateLetter_lines :
    (∀ a, D.good a → ∀ ρ, M.isLine (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ))) ∧
    (∀ a, D.good a → ∀ ρ, M.isLine ((TD.datum f conj).dual
      (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ)))) := by
  have e : ∀ a, D.good a → ∀ ρ,
      TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ) = (routeLifted TD f conj s).lo ρ a := by
    intro a ha ρ
    rw [lo_routeTypedLetter TD f conj s C]
    exact congrArg ((routeLifted TD f conj s).lo ρ) (D.loD_gateLetter_good (nodup := nodup) hgate ha)
  refine ⟨fun a ha ρ => ?_, fun a ha ρ => ?_⟩
  · rw [e a ha ρ]
    exact (lineTest_eq_true.mp (D.gateLaws.line_good ρ a ha)).1
  · rw [e a ha ρ]
    exact (lineTest_eq_true.mp (D.gateLaws.line_good ρ a ha)).2

include hgate nodup in
/-- **The letter of the gate of a good letter is of an old name** (the premise `hold` of the native facts of the island
cores), when the good letters of the gate family are of old names (`coreGood`): it is the letter of the good
letter. -/
theorem gateLetter_old_of_good (hgood : ∀ a, D.good a → coreGood T a) :
    ∀ a, D.good a → (gateLetter C f conj line ℓ₀' a).1 ∈ T.oldLetters := by
  intro a ha
  have h : farOf line ℓ₀' a = a := (D.far_eq_farOf hgate a).symm.trans (D.gateLaws.far_good a ha)
  show (RouteCoupons.nameLetterOf (κ := κ) (toNames C f conj (farOf line ℓ₀' a))).1 ∈ T.oldLetters
  rw [h]
  exact hgood a ha

end RouteIslandC

end Gates

end SymPlGH.Record.Direct
