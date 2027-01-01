module

public import SymPlGH.Paper.Formula.Factor

/-!
# The evaluation formula with pinned vertices

The formula of Theorem 4.1 for a set `P` of pinned vertices, and
Section 48 (point indicators give the pinned values in the formula).

The grid factorization separates the core sum from one Ising sum per bit.
Here the moments of a vertex may depend on the word through an arbitrary
product `∏_ν u_ν(s_ν)` over the bits, not only through a sign character.
The Ising sum of bit `ν` then carries the unary weight `u_ν` at every vertex
(`unaryIsingSum`). Two cases occur:

* at a free vertex the weight is the sign `(-1)^{b(deg v)_ν s_ν}` of the
  character law, and the Ising sum is the sum with sign insertions;
* at a pinned vertex only the pinned colour `x_v` is summed, so the weight is
  the indicator of the bit `(w_{x_v})_ν`, and the Ising sum is conditioned on
  `σ_v = (w_{x_v})_ν` (`pinnedSiteIsingSum`).

At a pinned vertex the zero sheet is pinned to one copy `p_v` of word zero
with the core label of `x_v`, and the local factor is the phase ratio
`(φ_{x_v} / θ_{p_v})^{deg v}`. `pinned_dependent_formula` is the resulting
identity on vertex-dependent colour types.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Paper.Formula
open scoped BigOperators

/-! ### Ising sums with unary weights -/

section Unary

variable {K : Type} [Field K] {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The Ising sum with coupling `κ` and a unary weight `u v` at every
vertex: `∑_σ ∏_v u_v(σ_v) ∏_{ij ∈ E} κ^{σ_i ⊕ σ_j}`. -/
def unaryIsingSum (G : MultiGraph V E) (κ : K) (u : V → Fin 2 → K) : K :=
  ∑ t : V → Fin 2, (∏ v, u v (t v)) * ∏ ε, if t (G.src ε) = t (G.dst ε) then 1 else κ

omit [DecidableEq E] in
/-- Independent grid layers with unary weights: the sum over words of the
grid factors and a product of unary weights over the bits is the product of
the Ising sums with those weights. -/
theorem sum_grid_layers_unary (G : MultiGraph V E) {e : ℕ} (κ : Fin e → K)
    (u : V → Fin e → Fin 2 → K) :
    ∑ s : V → Fin e → Fin 2,
        (∏ ε, gridFactor κ (s (G.src ε)) (s (G.dst ε))) * ∏ v, ∏ ν, u v ν (s v ν) =
      ∏ ν, unaryIsingSum G (κ ν) (fun v => u v ν) := by
  classical
  have hterm (s : V → Fin e → Fin 2) :
      (∏ ε, gridFactor κ (s (G.src ε)) (s (G.dst ε))) * ∏ v, ∏ ν, u v ν (s v ν) =
        ∏ ν, ((∏ v, u v ν (s v ν)) *
          ∏ ε, if s (G.src ε) ν = s (G.dst ε) ν then 1 else κ ν) := by
    simp only [gridFactor]
    rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (ε : E) (ν : Fin e) =>
        if s (G.src ε) ν = s (G.dst ε) ν then (1 : K) else κ ν)]
    rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (v : V) (ν : Fin e) => u v ν (s v ν))]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ν _ => mul_comm _ _
  simp_rw [hterm]
  calc
    (∑ s : V → Fin e → Fin 2, ∏ ν, ((∏ v, u v ν (s v ν)) *
          ∏ ε, if s (G.src ε) ν = s (G.dst ε) ν then 1 else κ ν)) =
        ∑ t : Fin e → V → Fin 2, ∏ ν, ((∏ v, u v ν (t ν v)) *
          ∏ ε, if t ν (G.src ε) = t ν (G.dst ε) then 1 else κ ν) := by
      apply Fintype.sum_equiv (Equiv.piComm (fun (_ : V) (_ : Fin e) => Fin 2))
      intro s
      rfl
    _ = ∏ ν, ∑ t : V → Fin 2, ((∏ v, u v ν (t v)) *
          ∏ ε, if t (G.src ε) = t (G.dst ε) then 1 else κ ν) := by
      rw [Fintype.prod_sum]
    _ = _ := rfl

omit [DecidableEq E] in
/-- **Lemma 4.3 with unary weights on the bits.** If at every vertex the
phase moments of a class `(a, s)` are `moment v a l` times a product
`∏_ν unary v l ν (s_ν)`, the graph sum is the core sum with those moments
times one Ising sum per grid coordinate, with the unary weights at the
degree of each vertex. -/
theorem gridSum_factor_unary (G : MultiGraph V E) {C : V → Type} [∀ v, Fintype (C v)]
    {m e : ℕ} (label : ∀ v, C v → Fin m) (word : ∀ v, C v → Fin e → Fin 2)
    (phase : ∀ v, C v → K) (scale : K) (core : Fin m → Fin m → K) (κ : Fin e → K)
    (moment : V → Fin m → ℕ → K) (unary : V → ℕ → Fin e → Fin 2 → K)
    (law : ∀ v a l s,
      ∑ c ∈ Finset.univ.filter (fun c => label v c = a ∧ word v c = s), phase v c ^ l =
        moment v a l * ∏ ν, unary v l ν (s ν)) :
    ∑ σ : (∀ v, C v), ∏ ε, scale * phase _ (σ (G.src ε)) * phase _ (σ (G.dst ε)) *
        core (label _ (σ (G.src ε))) (label _ (σ (G.dst ε))) *
        gridFactor κ (word _ (σ (G.src ε))) (word _ (σ (G.dst ε))) =
      (∑ a : V → Fin m, (∏ ε, scale * core (a (G.src ε)) (a (G.dst ε))) *
          ∏ v, moment v (a v) (G.degree v)) *
        ∏ ν, unaryIsingSum G (κ ν) (fun v => unary v (G.degree v) ν) := by
  classical
  let cls : ∀ v, C v → Fin m × (Fin e → Fin 2) := fun v c => (label v c, word v c)
  let f : (V → Fin m × (Fin e → Fin 2)) → K := fun k =>
    ∏ ε, scale * core (k (G.src ε)).1 (k (G.dst ε)).1 *
      gridFactor κ (k (G.src ε)).2 (k (G.dst ε)).2
  have hsplit (σ : ∀ v, C v) :
      (∏ ε, scale * phase _ (σ (G.src ε)) * phase _ (σ (G.dst ε)) *
        core (label _ (σ (G.src ε))) (label _ (σ (G.dst ε))) *
        gridFactor κ (word _ (σ (G.src ε))) (word _ (σ (G.dst ε)))) =
        f (fun v => cls v (σ v)) * ∏ v, phase v (σ v) ^ G.degree v := by
    rw [MultiGraph.prod_pow_degree G (fun v => phase v (σ v)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ε _ => ?_
    simp only [cls]
    ring
  simp_rw [hsplit]
  rw [sum_pi_fibres cls f (fun v c => phase v c ^ G.degree v)]
  have hfibre (v : V) (k : Fin m × (Fin e → Fin 2)) :
      ∑ c ∈ Finset.univ.filter (fun c => cls v c = k), phase v c ^ G.degree v =
        moment v k.1 (G.degree v) * ∏ ν, unary v (G.degree v) ν (k.2 ν) := by
    rw [← law v k.1 (G.degree v) k.2]
    congr 1
  simp_rw [hfibre]
  rw [Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => Fin m)
      (fun _ => Fin e → Fin 2)) _
    (fun p => ((∏ ε, scale * core (p.1 (G.src ε)) (p.1 (G.dst ε))) *
        ∏ v, moment v (p.1 v) (G.degree v)) *
      ((∏ ε, gridFactor κ (p.2 (G.src ε)) (p.2 (G.dst ε))) *
        ∏ v, ∏ ν, unary v (G.degree v) ν (p.2 v ν)))]
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_grid_layers_unary]
  · intro k
    simp only [f, Equiv.arrowProdEquivProdArrow_apply, Finset.prod_mul_distrib]
    ring

/-- The weight of one bit at a vertex of a pinned Ising sum: at a pinned
vertex the indicator of the pinned bit, at a free vertex the sign `-1` on bit
one when the vertex is a site and `1` otherwise. -/
def pinnedBitWeight (site : Bool) (pin : Option Bool) (c : Bool) : K :=
  match pin with
  | some b => if c = b then 1 else 0
  | none => if site = true ∧ c = true then -1 else 1

/-- The unary weight of an Ising sum with sign insertions and pins, on spins
`Fin 2`. -/
def pinnedSiteWeight (site : Bool) (pin : Option Bool) (c : Fin 2) : K :=
  pinnedBitWeight site pin (decide (c = 1))

/-- **The pinned Ising sum** `I(G, S; κ | σ|_P = τ)` of the formula of Theorem 4.1 with pins: the
Ising sum with coupling `κ` over the spin assignments agreeing with the pins
`τ`, with a sign `(-1)^{σ_v}` at every free site `v ∈ S`. Sites at pinned
vertices are ignored. -/
def pinnedSiteIsingSum (G : MultiGraph V E) (κ : K) (sites : V → Bool)
    (pins : V → Option Bool) : K :=
  unaryIsingSum G κ (fun v => pinnedSiteWeight (sites v) (pins v))

/-- The Ising sum with sign insertions is the Ising sum with the unary
weight `(-1)^{σ_v}` at every site. -/
theorem unaryIsingSum_spin (G : MultiGraph V E) (κ : K) (sites : V → Bool) :
    unaryIsingSum G κ (fun v c => spin c ^ (if sites v then 1 else 0)) =
      siteInsertedIsingSum G (fun _ => κ) sites := by
  have h1 := sum_grid_layers (K := K) G (fun _ : Fin 1 => κ) (fun v _ => sites v)
  have h2 := sum_grid_layers_unary G (fun _ : Fin 1 => κ)
    (fun v _ c => (spin c : K) ^ (if sites v then 1 else 0))
  unfold signCharacter at h1
  rw [Fin.prod_univ_one] at h1 h2
  exact h2.symm.trans h1

/-- With no pins, the pinned Ising sum is the Ising sum with sign insertions. -/
theorem pinnedSiteIsingSum_none (G : MultiGraph V E) (κ : K) (sites : V → Bool) :
    pinnedSiteIsingSum G κ sites (fun _ => none) = siteInsertedIsingSum G (fun _ => κ) sites := by
  rw [← unaryIsingSum_spin]
  unfold pinnedSiteIsingSum
  congr 1
  funext v c
  unfold pinnedSiteWeight pinnedBitWeight spin
  fin_cases c <;> cases sites v <;> simp

end Unary

/-! ### The formula on vertex-dependent colour types -/

section Formula

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The product of the unary weights of a word read on `Fin (card Ax)`. -/
theorem prod_boolWord {Ax : Type} [Fintype Ax] (u : Ax → Bool → ℂ)
    (s : Fin (Fintype.card Ax) → Fin 2) :
    (∏ j, u j (boolWord s j)) =
      ∏ ν, u ((Fintype.equivFin Ax).symm ν) (decide (s ν = 1)) := by
  refine (Fintype.prod_equiv (Fintype.equivFin Ax) _ _ fun j => ?_)
  unfold boolWord
  simp only [Equiv.symm_apply_apply]

/-- **The evaluation formula with unary bit weights.** As
`dependent_formula`, with the comparison of moments and the character law
replaced by one hypothesis: the moments of `φ` on a class `(a, s)` are
`R(v, d)` times the moment of `θ` on `(a, 0)` times `∏_j u(v, d)_j(s_j)`.
The value of the original edge is the scalar `Λ/μ` per edge, the local
factor per vertex, the value of the zero sheet, and one Ising sum per bit
with the unary weights `u(v, deg v)_j`. -/
theorem dependent_formula_unary (G : MultiGraph V E) {Cr Ax : Type} [Fintype Cr] [DecidableEq Cr]
    [Fintype Ax] [DecidableEq Ax] {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (labX : ∀ v, X v → Cr) (wordX : ∀ v, X v → Ax → Bool) (φ : ∀ v, X v → ℂ)
    (labY : ∀ v, Y v → Cr) (wordY : ∀ v, Y v → Ax → Bool) (θ : ∀ v, Y v → ℂ)
    (Λ μ : ℂ) (hμ : μ ≠ 0) (H : Cr → Cr → ℂ) (κ : Ax → ℂ)
    (R : V → ℕ → ℂ) (u : V → ℕ → Ax → Bool → ℂ)
    (compare : ∀ v a s d, classMoment (labX v) (wordX v) (φ v) a s d =
      R v d * classMoment (labY v) (wordY v) (θ v) a (fun _ => false) d * ∏ j, u v d j (s j)) :
    (∑ σ : (∀ v, X v), ∏ ε, Λ * φ _ (σ (G.src ε)) * φ _ (σ (G.dst ε)) *
        H (labX _ (σ (G.src ε))) (labX _ (σ (G.dst ε))) *
        wordFactor κ (wordX _ (σ (G.src ε))) (wordX _ (σ (G.dst ε)))) =
      (Λ / μ) ^ Fintype.card E * (∏ v, R v (G.degree v)) *
        (∑ σ : (∀ v, {y : Y v // wordY v y = fun _ => false}), ∏ ε,
          μ * θ _ (σ (G.src ε)).1 * θ _ (σ (G.dst ε)).1 *
            H (labY _ (σ (G.src ε)).1) (labY _ (σ (G.dst ε)).1)) *
        ∏ j, unaryIsingSum G (κ j) (fun v c => u v (G.degree v) j (decide (c = 1))) := by
  classical
  let M0 : V → Cr → ℕ → ℂ := fun v a d =>
    classMoment (labY v) (wordY v) (θ v) a (fun _ => false) d
  let eC := Fintype.equivFin Cr
  let eA := Fintype.equivFin Ax
  have hA := gridSum_factor_unary (K := ℂ) G (C := X) (fun v x => eC (labX v x))
    (fun v x => finWord (wordX v x)) φ Λ
    (fun a a' => H (eC.symm a) (eC.symm a'))
    (fun ν => κ (eA.symm ν))
    (fun v a d => R v d * M0 v (eC.symm a) d)
    (fun v d ν c => u v d (eA.symm ν) (decide (c = 1))) (by
      intro v a d s
      rw [classMoment_eq_of_iff (labX v) (wordX v) (φ v) (eC.symm a)
        (boolWord s) d _ (fun x => coordinates_iff' _ _ a s), compare, prod_boolWord])
  have hD := coreSum_eq (K := ℂ) G (C := fun v => {y : Y v // wordY v y = fun _ => false})
    (fun v y => eC (labY v y.1)) (fun v y => θ v y.1) μ
    (fun a a' => H (eC.symm a) (eC.symm a'))
    (fun v a d => M0 v (eC.symm a) d) (by
      intro v a d
      rw [sum_filter_subtype (fun y => wordY v y = fun _ => false)
        (fun y => eC (labY v y) = a) (fun y => θ v y ^ d)]
      exact classMoment_eq_of_iff _ _ _ _ _ d _ fun y => by rw [Equiv.eq_symm_apply])
  have lhs : (∑ σ : (∀ v, X v), ∏ ε, Λ * φ _ (σ (G.src ε)) * φ _ (σ (G.dst ε)) *
        H (labX _ (σ (G.src ε))) (labX _ (σ (G.dst ε))) *
        wordFactor κ (wordX _ (σ (G.src ε))) (wordX _ (σ (G.dst ε)))) =
      ∑ σ : (∀ v, X v), ∏ ε, Λ * φ _ (σ (G.src ε)) * φ _ (σ (G.dst ε)) *
        H (eC.symm (eC (labX _ (σ (G.src ε))))) (eC.symm (eC (labX _ (σ (G.dst ε))))) *
        gridFactor (fun ν => κ (eA.symm ν))
          (finWord (wordX _ (σ (G.src ε)))) (finWord (wordX _ (σ (G.dst ε)))) := by
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => ?_
    rw [gridFactor_finWord, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  have sheet : (∑ σ : (∀ v, {y : Y v // wordY v y = fun _ => false}), ∏ ε,
          μ * θ _ (σ (G.src ε)).1 * θ _ (σ (G.dst ε)).1 *
            H (labY _ (σ (G.src ε)).1) (labY _ (σ (G.dst ε)).1)) =
      ∑ σ : (∀ v, {y : Y v // wordY v y = fun _ => false}), ∏ ε,
          μ * θ _ (σ (G.src ε)).1 * θ _ (σ (G.dst ε)).1 *
            H (eC.symm (eC (labY _ (σ (G.src ε)).1))) (eC.symm (eC (labY _ (σ (G.dst ε)).1))) := by
    simp only [Equiv.symm_apply_apply]
  rw [lhs, hA, sheet, hD]
  have ising : (∏ ν, unaryIsingSum G (κ (eA.symm ν))
        (fun v c => u v (G.degree v) (eA.symm ν) (decide (c = 1)))) =
      ∏ j, unaryIsingSum G (κ j) (fun v c => u v (G.degree v) j (decide (c = 1))) :=
    Fintype.prod_equiv eA.symm _ _ fun _ => rfl
  rw [ising]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have edges : (∏ ε, Λ * H (eC.symm (a (G.src ε))) (eC.symm (a (G.dst ε)))) =
      (Λ / μ) ^ Fintype.card E * ∏ ε, μ * H (eC.symm (a (G.src ε))) (eC.symm (a (G.dst ε))) := by
    have hc : (Λ / μ) ^ Fintype.card E = ∏ _ε : E, (Λ / μ) := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ε _ => ?_
    field_simp
  have verts : (∏ v, R v (G.degree v) * M0 v (eC.symm (a v)) (G.degree v)) =
      (∏ v, R v (G.degree v)) * ∏ v, M0 v (eC.symm (a v)) (G.degree v) :=
    Finset.prod_mul_distrib
  rw [edges, verts]
  ring

end Formula


/-! ### Pinned colour types -/

section Pinned

/-- The colours allowed at a vertex: all colours of `X v` at a free vertex
(`pin v = none`), only the pinned colour at a pinned vertex. -/
def PinTy {V : Type} (X : V → Type) (pin : ∀ v, Option (X v)) (v : V) : Type :=
  {x : X v // ∀ x₀, pin v = some x₀ → x = x₀}

open scoped Classical in
noncomputable instance {V : Type} (X : V → Type) [∀ v, Fintype (X v)] (pin : ∀ v, Option (X v))
    (v : V) : Fintype (PinTy X pin v) :=
  Subtype.fintype _

/-- Class moments are invariant under a relabelling of the colours. -/
theorem classMoment_equiv {X X' Cr Ax : Type} [Fintype X] [Fintype X'] [DecidableEq Cr]
    (e : X' ≃ X) (label : X → Cr) (word : X → Ax → Bool) (φ : X → ℂ) (a : Cr) (s : Ax → Bool)
    (d : ℕ) :
    classMoment (fun x => label (e x)) (fun x => word (e x)) (fun x => φ (e x)) a s d =
      classMoment label word φ a s d := by
  classical
  unfold classMoment
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv e _ _ fun x => rfl

/-- The class moment of a colour type with a single colour `x`, at the
class of `x`. -/
theorem classMoment_of_forall_eq_pos {X Cr Ax : Type} [Fintype X] [DecidableEq Cr]
    (label : X → Cr) (word : X → Ax → Bool) (φ : X → ℂ) (a : Cr) (s : Ax → Bool) (d : ℕ)
    (x : X) (hx : ∀ y, y = x) (h : label x = a ∧ word x = s) :
    classMoment label word φ a s d = φ x ^ d := by
  classical
  unfold classMoment
  rw [Finset.sum_filter, Fintype.sum_eq_single x (fun y hy => absurd (hx y) hy)]
  simp only [h, and_self, ite_true]

/-- The class moment of a colour type with a single colour `x`, at another
class. -/
theorem classMoment_of_forall_eq_neg {X Cr Ax : Type} [Fintype X] [DecidableEq Cr]
    (label : X → Cr) (word : X → Ax → Bool) (φ : X → ℂ) (a : Cr) (s : Ax → Bool) (d : ℕ)
    (x : X) (hx : ∀ y, y = x) (h : ¬ (label x = a ∧ word x = s)) :
    classMoment label word φ a s d = 0 := by
  classical
  unfold classMoment
  refine Finset.sum_eq_zero fun y hy => absurd ?_ h
  rw [← hx y]
  exact (Finset.mem_filter.mp hy).2

/-- At a free vertex the pinned colours are all colours. -/
def pinTyEquivOfNone {V : Type} {X : V → Type} (pin : ∀ v, Option (X v)) {v : V}
    (h : pin v = none) : PinTy X pin v ≃ X v where
  toFun x := x.1
  invFun x := ⟨x, fun x₀ hx₀ => by rw [h] at hx₀; cases hx₀⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At a free vertex the class moments over the pinned colours are those over
all colours. -/
theorem classMoment_pinTy_none {V Cr Ax : Type} [DecidableEq Cr] {X : V → Type} [∀ v, Fintype (X v)]
    (pin : ∀ v, Option (X v)) {v : V} (h : pin v = none) (label : X v → Cr) (word : X v → Ax → Bool)
    (φ : X v → ℂ) (a : Cr) (s : Ax → Bool) (d : ℕ) :
    classMoment (fun x : PinTy X pin v => label x.1) (fun x => word x.1) (fun x => φ x.1) a s d =
      classMoment label word φ a s d :=
  classMoment_equiv (pinTyEquivOfNone pin h) label word φ a s d

/-- The product of the indicators of the bits of a word `w`, at `w`. -/
theorem prod_bit_indicator_self {Ax : Type} [Fintype Ax] (w : Ax → Bool) :
    (∏ j, if w j = w j then (1 : ℂ) else 0) = 1 := by
  simp

/-- The product of the indicators of the bits of a word `w`, at another word. -/
theorem prod_bit_indicator_ne {Ax : Type} [Fintype Ax] {s w : Ax → Bool} (h : s ≠ w) :
    (∏ j, if s j = w j then (1 : ℂ) else 0) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ w j := not_forall.mp fun hall => h (funext hall)
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **The formula of Theorem 4.1 with pins, on vertex-dependent colour types.** At a free
vertex (`pinX v = none`, and then `pinY v = none`) the moments of `φ` are
`R(v, d)` times those of `θ`, which obey the sign character law with
characters `b(v, d)`, as in `dependent_formula`. At a vertex pinned to `x₀`
the lift is pinned to a colour `y₀` of word zero with the core label of
`x₀`, and `R(v, d) = (φ_{x₀} / θ_{y₀})^d`. Then the value of the original
edge over the colourings agreeing with the pins is the scalar `Λ/μ` per
edge, the local factor per vertex, the value of the zero sheet over the
colourings agreeing with the pins `y₀`, and one pinned Ising sum per bit `j`:
coupling `κ_j`, sign insertions at the free vertices `v` with
`b(v, deg v)_j = 1`, and the spin of a pinned vertex fixed to the bit `j` of
the word of its pinned colour. -/
theorem pinned_dependent_formula (G : MultiGraph V E) {Cr Ax : Type} [Fintype Cr] [DecidableEq Cr]
    [Fintype Ax] [DecidableEq Ax] {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (labX : ∀ v, X v → Cr) (wordX : ∀ v, X v → Ax → Bool) (φ : ∀ v, X v → ℂ)
    (labY : ∀ v, Y v → Cr) (wordY : ∀ v, Y v → Ax → Bool) (θ : ∀ v, Y v → ℂ)
    (Λ μ : ℂ) (hμ : μ ≠ 0) (H : Cr → Cr → ℂ) (κ : Ax → ℂ)
    (R : V → ℕ → ℂ) (b : V → ℕ → Ax → Bool)
    (pinX : ∀ v, Option (X v)) (pinY : ∀ v, Option (Y v))
    (free : ∀ v, pinX v = none → pinY v = none ∧
      (∀ a s d, classMoment (labX v) (wordX v) (φ v) a s d =
        R v d * classMoment (labY v) (wordY v) (θ v) a s d) ∧
      ∀ a s d, classMoment (labY v) (wordY v) (θ v) a s d =
        classMoment (labY v) (wordY v) (θ v) a (fun _ => false) d * wordSign (b v d) s)
    (pinned : ∀ v x₀, pinX v = some x₀ → ∃ y₀, pinY v = some y₀ ∧
      wordY v y₀ = (fun _ => false) ∧ labY v y₀ = labX v x₀ ∧ θ v y₀ ≠ 0 ∧
      ∀ d, R v d = (φ v x₀ / θ v y₀) ^ d) :
    (∑ σ : (∀ v, PinTy X pinX v), ∏ ε, Λ * φ _ (σ (G.src ε)).1 * φ _ (σ (G.dst ε)).1 *
        H (labX _ (σ (G.src ε)).1) (labX _ (σ (G.dst ε)).1) *
        wordFactor κ (wordX _ (σ (G.src ε)).1) (wordX _ (σ (G.dst ε)).1)) =
      (Λ / μ) ^ Fintype.card E * (∏ v, R v (G.degree v)) *
        (∑ σ : (∀ v, {y : PinTy Y pinY v // wordY v y.1 = fun _ => false}), ∏ ε,
          μ * θ _ (σ (G.src ε)).1.1 * θ _ (σ (G.dst ε)).1.1 *
            H (labY _ (σ (G.src ε)).1.1) (labY _ (σ (G.dst ε)).1.1)) *
        ∏ j, pinnedSiteIsingSum G (κ j) (fun v => b v (G.degree v) j)
          (fun v => (pinX v).map fun x => wordX v x j) := by
  classical
  have h := dependent_formula_unary G (X := PinTy X pinX) (Y := PinTy Y pinY)
    (fun v x => labX v x.1) (fun v x => wordX v x.1) (fun v x => φ v x.1)
    (fun v y => labY v y.1) (fun v y => wordY v y.1) (fun v y => θ v y.1)
    Λ μ hμ H κ R
    (fun v d j c => pinnedBitWeight (b v d j) ((pinX v).map fun x => wordX v x j) c) (by
      intro v a s d
      rcases Option.eq_none_or_eq_some (pinX v) with hx | ⟨x₀, hx⟩
      · obtain ⟨hy, compare, law⟩ := free v hx
        have hw : ∀ j, pinnedBitWeight (b v d j) ((pinX v).map fun x => wordX v x j) (s j) =
            (if b v d j = true ∧ s j = true then -1 else 1 : ℂ) := fun j => by rw [hx]; rfl
        rw [Finset.prod_congr rfl fun j _ => hw j,
          classMoment_pinTy_none pinX hx (labX v) (wordX v) (φ v),
          classMoment_pinTy_none pinY hy (labY v) (wordY v) (θ v),
          compare, law]
        unfold wordSign
        ring
      · obtain ⟨y₀, hy, word0, lab, hθ, ratio⟩ := pinned v x₀ hx
        have hw : ∀ j, pinnedBitWeight (b v d j) ((pinX v).map fun x => wordX v x j) (s j) =
            (if s j = wordX v x₀ j then 1 else 0 : ℂ) := fun j => by rw [hx]; rfl
        rw [Finset.prod_congr rfl fun j _ => hw j]
        let xp : PinTy X pinX v := ⟨x₀, fun x₁ h₁ => by rw [hx] at h₁; exact Option.some.inj h₁⟩
        let yp : PinTy Y pinY v := ⟨y₀, fun y₁ h₁ => by rw [hy] at h₁; exact Option.some.inj h₁⟩
        have hxp : ∀ z : PinTy X pinX v, z = xp := fun z => Subtype.ext (z.2 x₀ hx)
        have hyp : ∀ z : PinTy Y pinY v, z = yp := fun z => Subtype.ext (z.2 y₀ hy)
        by_cases ha : labX v x₀ = a
        · by_cases hs : s = wordX v x₀
          · subst hs
            rw [classMoment_of_forall_eq_pos _ _ _ a _ d xp hxp ⟨ha, rfl⟩,
              classMoment_of_forall_eq_pos (fun y => labY v y.1) _ _ a _ d yp hyp
                ⟨lab.trans ha, word0⟩, prod_bit_indicator_self, ratio d, mul_one, div_pow,
              div_mul_cancel₀ _ (pow_ne_zero _ hθ)]
          · rw [classMoment_of_forall_eq_neg _ _ _ a _ d xp hxp (fun h => hs h.2.symm),
              prod_bit_indicator_ne hs, mul_zero]
        · rw [classMoment_of_forall_eq_neg _ _ _ a _ d xp hxp (fun h => ha h.1),
            classMoment_of_forall_eq_neg (fun y => labY v y.1) _ _ a _ d yp hyp
              (fun h => ha (lab.symm.trans h.1)), mul_zero, zero_mul])
  exact h

end Pinned


/-! ### Pin lists -/

section PinList

/-- The pin at a vertex read from a list of pins: the colour of the first
entry for that vertex. -/
def pinOfList {V X : Type} [DecidableEq V] (pins : List (V × X)) (v : V) : Option X :=
  (pins.find? fun p => decide (p.1 = v)).map Prod.snd

/-- A list of pins is consistent when two entries for one vertex give the
same colour. -/
def PinsConsistent {V X : Type} (pins : List (V × X)) : Prop :=
  ∀ p ∈ pins, ∀ p' ∈ pins, p.1 = p'.1 → p.2 = p'.2

/-- Agreement with a consistent list of pins read through a map `g`. -/
theorem agrees_map_iff_pinOfList {V X Y : Type} [DecidableEq V] {pins : List (V × X)}
    (consistent : PinsConsistent pins) (g : X → Y) (σ : V → Y) :
    (∀ p ∈ pins, σ p.1 = g p.2) ↔ ∀ v x₀, pinOfList pins v = some x₀ → σ v = g x₀ := by
  constructor
  · intro h v x₀ hv
    unfold pinOfList at hv
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
    have hv' := List.find?_some hp
    simp only [decide_eq_true_eq] at hv'
    rw [← hv']
    exact h p (List.mem_of_find?_eq_some hp)
  · intro h p hp
    obtain ⟨p', hp'⟩ : ∃ p', pins.find? (fun p'' => decide (p''.1 = p.1)) = some p' := by
      cases hfind : pins.find? (fun p'' => decide (p''.1 = p.1)) with
      | none =>
        have := List.find?_eq_none.mp hfind p hp
        simp at this
      | some p' => exact ⟨p', rfl⟩
    have h1 := List.find?_some hp'
    simp only [decide_eq_true_eq] at h1
    have hsame := consistent p' (List.mem_of_find?_eq_some hp') p hp h1
    have hpin : pinOfList pins p.1 = some p'.2 := by
      unfold pinOfList
      rw [hp']
      rfl
    rw [h p.1 p'.2 hpin, hsame]

/-- Agreement with a consistent list of pins. -/
theorem agrees_iff_pinOfList {V X : Type} [DecidableEq V] {pins : List (V × X)}
    (consistent : PinsConsistent pins) (σ : V → X) :
    (∀ p ∈ pins, σ p.1 = p.2) ↔ ∀ v x₀, pinOfList pins v = some x₀ → σ v = x₀ :=
  agrees_map_iff_pinOfList consistent id σ

/-- A sum over the colourings agreeing with a consistent list of pins is the
sum over the pinned colour types. -/
theorem sum_agree_eq_sum_pinTy {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {pins : List (V × X)} (consistent : PinsConsistent pins) (f : (V → X) → ℂ) :
    (∑ σ : V → X, if ∀ p ∈ pins, σ p.1 = p.2 then f σ else 0) =
      ∑ σ : (∀ v, PinTy (fun _ => X) (pinOfList pins) v), f fun v => (σ v).1 := by
  let e : (∀ v, PinTy (fun _ => X) (pinOfList pins) v) ≃
      {σ : V → X // ∀ p ∈ pins, σ p.1 = p.2} :=
    { toFun := fun τ => ⟨fun v => (τ v).1,
        (agrees_iff_pinOfList consistent _).mpr fun v x₀ h => (τ v).2 x₀ h⟩
      invFun := fun σ v => ⟨σ.1 v, fun x₀ h => (agrees_iff_pinOfList consistent σ.1).mp σ.2 v x₀ h⟩
      left_inv := fun τ => rfl
      right_inv := fun σ => rfl }
  refine Eq.trans ?_ (Fintype.sum_equiv e.symm (fun σ => f σ.1) _ fun σ => rfl)
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun σ => by simp) f

/-- If two pins give different colours to one vertex, no colouring agrees
with them. -/
theorem sum_agree_eq_zero {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {pins : List (V × X)}
    (inconsistent : ¬ PinsConsistent pins) (f : (V → X) → ℂ) :
    (∑ σ : V → X, if ∀ p ∈ pins, σ p.1 = p.2 then f σ else 0) = 0 := by
  classical
  refine Finset.sum_eq_zero fun σ _ => ite_eq_right_iff.mpr fun h => absurd ?_ inconsistent
  intro p hp p' hp' he
  rw [← h p hp, ← h p' hp', he]

end PinList

end SymPlGH.Paper.Witnesses
