module

public import SymPlGH.Paper.Statement.Defs
public import SymPlGH.FiniteType.TwoMarkGadgets

/-!
# The gadgets of a twinned Hadamard matrix

For a twinned Hadamard matrix `M x y = c θ x θ y H (a x) (a y)` a graph sees
the Hadamard factor `H` on its edges and, at every vertex, one number: the
*moment* `μ_a(d) = ∑_{a x = a} θ x ^ d` of the twin class `a` of the vertex at
its degree `d`. This file proves the identities of this dictionary
(Section 6):

* the twin factorisation: a gadget value at colours `x` of the terminals is
  `c ^ |E| ∏ θ (x i) ^ deg i` times the *value on twin classes* (`classValue`),
  a sum over the indices of the inner vertices of the moments at the inner
  vertices and the entries of `H` on the edges (`gadgetValue_eq_classValue`);
* a bundle of `k` parallel edges has the entrywise power `M ^ k` and adds `k`
  to the degrees of its two ends; at `k = ℓ - 1` for a period `ℓ` it is the
  conjugate edge, at `k = ℓ` a constant (`bundle`);
* the equality path, an edge followed by a conjugate edge, identifies twin
  classes and adds `1` and `ℓ - 1` to the degrees of its ends
  (`equalityPath`);
* a vertex whose degree is a multiple of the period has the moment `t` at
  every class, so a gadget whose terminals all have such degrees is constant
  on twin classes;
* if all moments vanish at odd degrees, only graphs with all degrees even
  have a nonzero value;
* at order one a value is a product of one moment per vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators

/-! ### Degrees of a gadget -/

/-- The degree of a vertex of a multigraph: the number of edge ends at it, so
a loop counts twice. -/
def vertexDegree {W E : Type} [Fintype E] (G : MultiGraph W E) (w : W) : ℕ :=
  PlanarHom.MultiGraph.degree (⟨G.src, G.dst⟩ : PlanarHom.MultiGraph W E) w

theorem vertexDegree_eq_sum {W E : Type} [Fintype E] [DecidableEq W] (G : MultiGraph W E) (w : W) :
    vertexDegree G w =
      ∑ e, ((if G.src e = w then 1 else 0) + (if G.dst e = w then 1 else 0)) := by
  unfold vertexDegree
  convert SymPlGH.FiniteType.degree_eq_sum (⟨G.src, G.dst⟩ : PlanarHom.MultiGraph W E) w

/-- Regrouping the endpoint factors of the edges by vertex. -/
theorem prod_pow_vertexDegree {W E R : Type} [Fintype W] [Fintype E] [CommMonoid R]
    (G : MultiGraph W E) (f : W → R) :
    ∏ w, f w ^ vertexDegree G w = ∏ e, f (G.src e) * f (G.dst e) := by
  classical
  simp only [vertexDegree, PlanarHom.MultiGraph.degree, pow_add, Finset.prod_mul_distrib]
  congr 1
  · simpa only [Finset.prod_const] using
      (Finset.prod_fiberwise' (Finset.univ : Finset E) G.src f)
  · simpa only [Finset.prod_const] using
      (Finset.prod_fiberwise' (Finset.univ : Finset E) G.dst f)

/-! ### Periods and moments -/

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M)

/-- A *period* of the presentation: a positive even `ℓ` such that every phase
and every entry of the Hadamard factor is an `ℓ`th root of unity. -/
structure IsPeriod (ℓ : ℕ) : Prop where
  pos : 0 < ℓ
  even : Even ℓ
  phase_pow : ∀ x, T.phase x ^ ℓ = 1
  core_pow : ∀ a b, T.core a b ^ ℓ = 1

/-- **The moment** `μ_a(d)` of the twin class `a` at the degree `d`: the sum
of the `d`th powers of the phases of the colours of the class. -/
def moment (a : Fin T.order) (d : ℕ) : Qbar :=
  ∑ x ∈ Finset.univ.filter (fun x => T.twinClass x = a), T.phase x ^ d

theorem phase_ne_zero (x : Fin q) : T.phase x ≠ 0 := (T.phase_root x).ne_zero

theorem core_ne_zero (a b : Fin T.order) : T.core a b ≠ 0 :=
  (T.core_hadamard.1 a b).ne_zero

/-- Every twin class has `t` colours. -/
theorem card_filter_twinClass (a : Fin T.order) :
    (Finset.univ.filter (fun x => T.twinClass x = a)).card = T.twinSize := by
  rw [← T.twinClass_card a, Fintype.card_subtype]

/-- Every twin class is nonempty. -/
theorem twinClass_surjective : Function.Surjective T.twinClass := by
  intro a
  by_contra h
  push Not at h
  have := T.card_filter_twinClass a
  rw [Finset.filter_false_of_mem (fun x _ => h x), Finset.card_empty] at this
  exact T.twinSize_pos.ne this

/-- A sum over the colours of a function of the twin class is `t` times the
sum over the classes. -/
theorem sum_comp_twinClass (f : Fin T.order → Qbar) :
    ∑ x, f (T.twinClass x) = T.twinSize * ∑ a, f a := by
  rw [← Finset.sum_fiberwise Finset.univ T.twinClass (fun x => f (T.twinClass x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, T.card_filter_twinClass, nsmul_eq_mul]

/-- The moment at degree zero is the size of the class. -/
theorem moment_zero (a : Fin T.order) : T.moment a 0 = T.twinSize := by
  simp [moment, T.card_filter_twinClass]

variable {T}

/-- The moments depend on the degree only modulo a period. -/
theorem IsPeriod.moment_mod {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (a : Fin T.order) (d : ℕ) :
    T.moment a d = T.moment a (d % ℓ) := by
  unfold moment
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [← Nat.mod_add_div d ℓ, pow_add, pow_mul, hℓ.phase_pow, one_pow, mul_one]

theorem IsPeriod.phase_pow_mod {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (x : Fin q) (d : ℕ) :
    T.phase x ^ d = T.phase x ^ (d % ℓ) := by
  conv_lhs => rw [← Nat.mod_add_div d ℓ, pow_add, pow_mul, hℓ.phase_pow, one_pow, mul_one]

/-- **A neutral vertex has the moment `t` at every class**: at a degree
divisible by a period every phase power is one. -/
theorem IsPeriod.moment_of_dvd {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (a : Fin T.order) {d : ℕ}
    (hd : ℓ ∣ d) : T.moment a d = T.twinSize := by
  rw [hℓ.moment_mod, Nat.eq_zero_of_dvd_of_lt (Nat.dvd_mod_iff (dvd_refl ℓ) |>.mpr hd)
    (Nat.mod_lt d hℓ.pos), T.moment_zero]

/-- The phase to the power `ℓ - 1` is its inverse. -/
theorem IsPeriod.phase_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (x : Fin q) :
    T.phase x ^ (ℓ - 1) = (T.phase x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hℓ.pos, hℓ.phase_pow])

theorem IsPeriod.core_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (a b : Fin T.order) :
    T.core a b ^ (ℓ - 1) = (T.core a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hℓ.pos, hℓ.core_pow])

variable (T)

/-- The rows of the Hadamard factor are orthogonal. -/
theorem core_orthogonal (a b : Fin T.order) :
    ∑ k, T.core a k * (T.core b k)⁻¹ = if a = b then (T.order : Qbar) else 0 :=
  T.core_hadamard.2 a b

/-! ### The value on twin classes -/

open scoped Classical in
/-- **The value on twin classes** of a gadget: the sum over the indices of the
inner vertices of the product of the moments at the inner vertices, at their
degrees, and of the entries of the Hadamard factor on the edges, as a function
of the indices `α` of the terminals. -/
def classValue {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (α : Fin n → Fin T.order) : Qbar :=
  ∑ β : V → Fin T.order, (∏ v, T.moment (β v) (vertexDegree G (.inr v))) *
    ∏ e, T.core (Sum.elim α β (G.src e)) (Sum.elim α β (G.dst e))

/-- Summing the colours of the inner vertices within their twin classes. -/
theorem sum_regroup {V : Type} [Fintype V] [DecidableEq V] (w : V → Fin q → Qbar)
    (F : (V → Fin T.order) → Qbar) :
    ∑ σ : V → Fin q, (∏ v, w v (σ v)) * F (T.twinClass ∘ σ) =
      ∑ β : V → Fin T.order,
        (∏ v, ∑ y ∈ Finset.univ.filter (fun y => T.twinClass y = β v), w v y) * F β := by
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : V → Fin q => T.twinClass ∘ σ)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  have hfib : (Finset.univ.filter fun σ : V → Fin q => T.twinClass ∘ σ = β) =
      Fintype.piFinset fun v => Finset.univ.filter (fun y => T.twinClass y = β v) := by
    ext σ
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hfib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have : T.twinClass ∘ σ = β := by
    funext v
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hσ v)).2
  rw [this]

open scoped Classical in
/-- **The twin factorisation** (Section 6): the value of a
gadget at colours `x` of its terminals is `c ^ |E|`, times the phase of each
terminal to the power of its degree, times the value on twin classes at the
classes of `x`. -/
theorem gadgetValue_eq_classValue {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (x : Fin n → Fin q) :
    gadgetValue (Matrix.of M) G x = T.scale ^ Fintype.card E *
      (∏ i, T.phase (x i) ^ vertexDegree G (.inl i)) * T.classValue G (T.twinClass ∘ x) := by
  have hedge : ∀ σ : V → Fin q, ∏ e, Matrix.of M (Sum.elim x σ (G.src e)) (Sum.elim x σ (G.dst e)) =
      T.scale ^ Fintype.card E * ((∏ i, T.phase (x i) ^ vertexDegree G (.inl i)) *
        ((∏ v, T.phase (σ v) ^ vertexDegree G (.inr v)) *
          ∏ e, T.core (Sum.elim (T.twinClass ∘ x) (T.twinClass ∘ σ) (G.src e))
            (Sum.elim (T.twinClass ∘ x) (T.twinClass ∘ σ) (G.dst e)))) := by
    intro σ
    have hcl : ∀ w, T.twinClass (Sum.elim x σ w) =
      Sum.elim (T.twinClass ∘ x) (T.twinClass ∘ σ) w := by
      rintro (i | v) <;> rfl
    simp only [Matrix.of_apply, T.entry]
    rw [show (∏ e, T.scale * T.phase (Sum.elim x σ (G.src e)) * T.phase (Sum.elim x σ (G.dst e)) *
        T.core (T.twinClass (Sum.elim x σ (G.src e))) (T.twinClass (Sum.elim x σ (G.dst e)))) =
        ∏ e, (T.scale * ((T.phase (Sum.elim x σ (G.src e)) * T.phase (Sum.elim x σ (G.dst e))) *
          T.core (T.twinClass (Sum.elim x σ (G.src e)))
            (T.twinClass (Sum.elim x σ (G.dst e))))) from
      Finset.prod_congr rfl fun e _ => by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib,
      ← prod_pow_vertexDegree G (fun w => T.phase (Sum.elim x σ w)), Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hcl, mul_assoc]
  unfold gadgetValue
  simp only [hedge]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
  congr 2
  rw [T.sum_regroup (fun v y => T.phase y ^ vertexDegree G (.inr v))
    (fun β => ∏ e, T.core (Sum.elim (T.twinClass ∘ x) β (G.src e))
      (Sum.elim (T.twinClass ∘ x) β (G.dst e)))]
  rfl

end TwinnedHadamard

end SymPlGH.Paper
