module

public import SymPlGH.Paper.Gadgets

/-!
# Neutral vertices, odd degrees and order one

Three consequences of the twin factorisation `gadgetValue_eq_classValue` for
a twinned Hadamard matrix (Section 6):

* a vertex whose degree is a multiple of a period has the moment `t` at every
  class (`IsPeriod.moment_of_dvd`), and a gadget all of whose terminals have
  such degrees has a value that is constant on twin classes
  (`IsPeriod.gadgetValue_neutral`, `IsPeriod.gadgetValue_twin_invariant`);
* if every moment vanishes at every odd degree, a gadget with an inner vertex
  of odd degree has the value zero, and so has a closed graph with a vertex of
  odd degree: only graphs with all degrees even count
  (`gadgetValue_eq_zero_of_odd`, `closedValue_eq_zero_of_odd`,
  `value_eq_zero_of_odd`);
* at order one a gadget value is `(c H(a, a)) ^ |E|` times the phases of the
  terminals and one moment per inner vertex (`gadgetValue_of_order_eq_one`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

/-! ### Neutral terminals -/

/-- **A gadget at neutral terminals**: if the degree of every terminal is a
multiple of a period, the value is `c ^ |E|` times the value on twin classes
at the classes of the colours. -/
theorem IsPeriod.gadgetValue_neutral {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (neutral : ∀ i, ℓ ∣ vertexDegree G (.inl i)) (x : Fin n → Fin q) :
    gadgetValue (Matrix.of M) G x = T.scale ^ Fintype.card E * T.classValue G
      (T.twinClass ∘ x) := by
  rw [T.gadgetValue_eq_classValue]
  congr 1
  rw [Finset.prod_eq_one fun i _ => ?_, mul_one]
  obtain ⟨k, hk⟩ := neutral i
  rw [hk, pow_mul, hℓ.phase_pow, one_pow]

/-- **A gadget value at neutral terminals is constant on twin classes.** -/
theorem IsPeriod.gadgetValue_twin_invariant {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (neutral : ∀ i, ℓ ∣ vertexDegree G (.inl i)) (x x' : Fin n → Fin q)
    (twins : ∀ i, T.twinClass (x i) = T.twinClass (x' i)) :
    gadgetValue (Matrix.of M) G x = gadgetValue (Matrix.of M) G x' := by
  rw [hℓ.gadgetValue_neutral G neutral, hℓ.gadgetValue_neutral G neutral]
  congr 2
  exact funext twins

/-! ### Odd degrees -/

open scoped Classical in
/-- **Only even degrees count**: if every moment vanishes at every odd
degree, a gadget with an inner vertex of odd degree has the value zero. -/
theorem gadgetValue_eq_zero_of_odd (odd : ∀ a d, Odd d → T.moment a d = 0) {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (v : V)
    (hv : Odd (vertexDegree G (.inr v))) (x : Fin n → Fin q) :
    gadgetValue (Matrix.of M) G x = 0 := by
  rw [T.gadgetValue_eq_classValue]
  convert mul_zero _
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (odd _ _ hv), zero_mul]

/-- A closed graph as a gadget without terminals. -/
def closedGadget {W E : Type} (G : MultiGraph W E) : MultiGraph (Fin 0 ⊕ W) E :=
  ⟨fun e => .inr (G.src e), fun e => .inr (G.dst e)⟩

open scoped Classical in
theorem vertexDegree_closedGadget {W E : Type} [Fintype E] (G : MultiGraph W E) (w : W) :
    vertexDegree (closedGadget G) (.inr w) = vertexDegree G w := by
  simp only [vertexDegree_eq_sum, closedGadget, Sum.inr.injEq]

open scoped Classical in
/-- **Only Eulerian graphs count**: if every moment vanishes at every odd
degree, the value `∑_σ ∏_e M(σ(src e), σ(dst e))` of a graph with a vertex of
odd degree is zero. -/
theorem closedValue_eq_zero_of_odd (odd : ∀ a d, Odd d → T.moment a d = 0) {W E : Type}
    [Fintype W] [Fintype E] (G : MultiGraph W E) (w : W) (hw : Odd (vertexDegree G w)) :
    ∑ σ : W → Fin q, ∏ e, M (σ (G.src e)) (σ (G.dst e)) = 0 := by
  have := gadgetValue_eq_zero_of_odd odd (closedGadget G) w
    (by rwa [vertexDegree_closedGadget]) Fin.elim0
  rw [← this]
  rfl

/-- **Only Eulerian graphs count, for the problem of a presentation**: if the
matrix of `P` is a twinned Hadamard matrix all of whose moments vanish at odd
degrees, then `Pl-GH(P)` is zero on every plane graph with a vertex of odd
degree. -/
theorem value_eq_zero_of_odd {q : ℕ} (P : Presentation q)
    (T : TwinnedHadamard P.denotation.table) (odd : ∀ a d, Odd d → T.moment a d = 0)
    (input : PlaneGraphInput) (h : input.val.Valid) (w : Fin input.val.vertices)
    (hw : Odd (vertexDegree (input.val.toGraph h) w)) : value P input = 0 := by
  apply P.field.intoQbar.injective
  rw [map_zero, ← T.closedValue_eq_zero_of_odd odd (input.val.toGraph h) w hw]
  unfold value
  rw [map_sum]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun σ _ => ?_
  rw [map_prod]
  rfl

/-! ### Order one -/

open scoped Classical in
/-- **Order one**: if the Hadamard factor has order one, with its unique index
`a`, a gadget value is `(c H(a, a)) ^ |E|`, times the phase of each terminal
to the power of its degree, times the moment at each inner vertex. In
particular the value of a closed graph is a product of one moment per
vertex. -/
theorem gadgetValue_of_order_eq_one (h : T.order = 1) (a : Fin T.order) {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (x : Fin n → Fin q) :
    gadgetValue (Matrix.of M) G x = (T.scale * T.core a a) ^ Fintype.card E *
      (∏ i, T.phase (x i) ^ vertexDegree G (.inl i)) *
      ∏ v, T.moment a (vertexDegree G (.inr v)) := by
  have hs : ∀ b : Fin T.order, b = a := fun b => Fin.ext (by have := b.2; have := a.2; omega)
  rw [T.gadgetValue_eq_classValue, classValue, Finset.sum_eq_single (fun _ => a)]
  · have he : ∀ e, T.core (Sum.elim (T.twinClass ∘ x) (fun _ => a) (G.src e))
        (Sum.elim (T.twinClass ∘ x) (fun _ => a) (G.dst e)) = T.core a a := fun e => by
      rw [hs (Sum.elim (T.twinClass ∘ x) (fun _ => a) (G.src e)),
        hs (Sum.elim (T.twinClass ∘ x) (fun _ => a) (G.dst e))]
    simp only [he, Finset.prod_const, Finset.card_univ]
    ring
  · intro β _ hβ
    exact absurd (funext fun v => hs (β v)) hβ
  · intro hn
    exact absurd (Finset.mem_univ _) hn

end TwinnedHadamard

end SymPlGH.Paper
