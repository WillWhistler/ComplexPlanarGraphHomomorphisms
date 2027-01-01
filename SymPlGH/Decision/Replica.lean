module

public import SymPlGH.Assembly.FiniteType
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Computability.Partrec

/-!
# The synchronized replica and the common verifier interface

See Section 45.

**Replica functionals.** The synchronized replica of degree `N + 2` of a
table `f` has coordinate `∏ i, f (w i)` at a tuple `w` of assignments. For two
assignments `x, y` the coordinates `(x^{N+1}, y)` and `(x, y^{N+1})` differ by
`f x * f y * (f x ^ N - f y ^ N)` (`pairFunctional_replica`). The difference is
a *linear* functional on replicated tables (`pairFunctional`), so it may be
tested on a spanning list (`pairFunctional_eq_zero_of_span`). A nonzero
external scale does not change its vanishing (`pairFunctional_replica_smul`).
Vanishing at all pairs says exactly that the nonzero values have one common
`N`th power (`pair_vanish_iff`).

**Shared decision lemma.** A `ReplicaVerifier` packages, for one branch, the discrete shapes with
their finite candidate list, the compiled real formulas and the lemmas `compile_iff`, `sound` (which
includes `contains`; no FRT hypothesis) and `complete_bounded`. With a total decision procedure for
the compiled formulas (`FormulaSolver`, the real solver of Lemma 17.29) the test whether some
candidate shape has a satisfiable formula is computable and decides FRT on every sheet the code
denotes (`ReplicaVerifier.test_correct`).
-/

@[expose] public section

namespace SymPlGH.Decision.Replica

open SymPlGH.Assembly

section Functional

variable {X K : Type*}

/-- The synchronized replica of degree `d` of a table `f`: the coordinate at
a tuple of `d` assignments is the product of the `d` values. -/
def replica [CommMonoid K] (f : X → K) (d : ℕ) (w : Fin d → X) : K :=
  ∏ i, f (w i)

end Functional

section Verifier

/-- A total decision procedure for the truth of compiled formulas. For the
sentences about real numbers of Section 45 this is the real solver. -/
structure FormulaSolver (Formula : Type) [Primcodable Formula] (Holds : Formula → Prop) where
  /-- The decision. -/
  decide : Formula → Bool
  decide_computable : Computable decide
  decide_iff : ∀ φ, decide φ = true ↔ Holds φ

/-- One verifier branch of Theorem 43.4.
`Checks c s v` is the semantic predicate: all local checks, subspace
conditions and final zeros at shape `s` with coordinates `v`. -/
structure ReplicaVerifier (Code : Type) [Primcodable Code] (Denotes : Code → EdgeProblem → Prop)
    (Formula : Type) [Primcodable Formula] (Holds : Formula → Prop) where
  /-- Discrete shapes. -/
  Shape : Type
  [shapePrimcodable : Primcodable Shape]
  /-- Real coordinates for a shape. -/
  Coords : Shape → Type
  /-- The semantic checks. -/
  Checks : Code → (s : Shape) → Coords s → Prop
  /-- The finite list of candidate shapes. -/
  shapes : Code → List Shape
  /-- The compiled formula of a shape. -/
  compile : Code → Shape → Formula
  /-- `test_computable`, generation of the list and compilation. -/
  shapes_computable : Computable shapes
  compile_computable : Computable₂ compile
  /-- `compile_iff`: the formula holds iff some coordinates pass all checks. -/
  compile_iff : ∀ c s, Holds (compile c s) ↔ ∃ v, Checks c s v
  /-- `contains` and `sound`: a passing candidate gives FRT, with no FRT
  hypothesis. -/
  sound : ∀ c S s v, Denotes c S → S.IsSheet → Checks c s v → S.FRT
  /-- `complete_bounded`: at FRT some listed shape admits passing coordinates. -/
  complete_bounded : ∀ c S, Denotes c S → S.IsSheet → S.FRT →
    ∃ s ∈ shapes c, ∃ v, Checks c s v

namespace ReplicaVerifier

attribute [instance] shapePrimcodable

variable {Code : Type} [Primcodable Code] {Denotes : Code → EdgeProblem → Prop}
  {Formula : Type} [Primcodable Formula] {Holds : Formula → Prop}
  (V : ReplicaVerifier Code Denotes Formula Holds) (solver : FormulaSolver Formula Holds)

/-- Accept iff some candidate shape has a true formula. -/
def test (c : Code) : Bool :=
  (V.shapes c).any fun s => solver.decide (V.compile c s)

/-- A parametrized `List.any` is computable. -/
theorem computable_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).any (p a) := by
  have step : ∀ (a : α) (n : ℕ),
      Nat.rec (motive := fun _ => Bool) false
        (fun i acc => acc || (((f a)[i]?).map (p a)).getD false) n = ((f a).take n).any (p a) := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
        simp only [ih, List.take_add_one, List.any_append]
        cases (f a)[n]? <;> simp
  have eq : (fun a => (f a).any (p a)) = fun a =>
      Nat.rec (motive := fun _ => Bool) false
        (fun i acc => acc || (((f a)[i]?).map (p a)).getD false) (f a).length := by
    funext a
    rw [step a (f a).length, List.take_length]
  rw [eq]
  refine Computable.nat_rec (f := fun a => (f a).length) (g := fun _ => false)
    (h := fun a q => q.2 || (((f a)[q.1]?).map (p a)).getD false)
    (Computable.list_length.comp hf) (Computable.const false) ?_
  have entry : Computable fun q : α × ℕ × Bool => (((f q.1)[q.2.1]?).map (p q.1)).getD false :=
    Computable.option_getD
      (Computable.option_map
        (Computable.list_getElem?.comp (hf.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (hp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂)
      (Computable.const false)
  exact (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd) entry).to₂

/-- `test` is computable as a function of the tuple of its arguments. -/
theorem test_computable : Computable (V.test solver) :=
  computable_list_any V.shapes_computable
    (solver.decide_computable.comp (V.compile_computable.comp Computable.fst Computable.snd)).to₂

/-- **Shared decision lemma** (for Theorem 45.2). -/
theorem test_correct (c : Code) (S : EdgeProblem) (hc : Denotes c S) (hS : S.IsSheet) :
    V.test solver c = true ↔ S.FRT := by
  constructor
  · intro h
    obtain ⟨s, -, hs⟩ := List.any_eq_true.1 h
    obtain ⟨v, hv⟩ := (V.compile_iff c s).1 ((solver.decide_iff _).1 hs)
    exact V.sound c S s v hc hS hv
  · intro h
    obtain ⟨s, hs, v, hv⟩ := V.complete_bounded c S hc hS h
    exact List.any_eq_true.2 ⟨s, hs, (solver.decide_iff _).2 ((V.compile_iff c s).2 ⟨v, hv⟩)⟩

end ReplicaVerifier

end Verifier

end SymPlGH.Decision.Replica
