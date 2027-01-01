module

public import SymPlGH.Hardness.Ordinary.GaussSum
public import SymPlGH.Hardness.Ordinary.Normalize
public import SymPlGH.Problem.BoundaryGraphValue
public import PlanarHom.RankOne

/-!
# Conditioning the Gaussian sums of a graded sheet

Lemma 10.8, first three paragraphs. Let a matrix on
physical colours have the phase shape of a grid:
`M(x,y) = λ θ_x θ_y H(a,b) ∏_ν ζ_ν^{s_ν ⊕ u_ν}` for `x ∈ (a,s)`,
`y ∈ (b,u)`, with `ζ_ν` a power of `i`, and let its twin sums obey the
moment law `Grid` with one sign character per degree. Fix a graph
with marked vertices. Summing physical twins at the inner vertices
factors the boundary value into

* the scalar `λ^{|E|}` and the terminal phases to the mark degrees,
* a sum on the core with the core labels of the marks fixed, and
* one Boolean sum per coordinate `ν` with the marks' bits prescribed,
  edge weights `ζ_ν^{p ⊕ q}` and signs `(-1)^p` at the inner vertices
  whose degree carries the sign character at `ν`
  (`boundaryValue_factorization`).

Each Boolean sum is a Gaussian sum `∑_z i^{Q_b(z)}` whose polar form
does not depend on the prescribed bits (`coordSum_polarForm`), so by
`gaussSum_ratio_isOfFinOrder` its nonzero values differ by fourth roots
of unity. Hence (`conditioned_ratio_isOfFinOrder`): all nonzero
boundary values with the core labels of the marks fixed have
root-of-unity ratios. As in the text this uses no planarity and holds
when some moment vanishes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open Complex PlanarHom SymPlGH
open scoped ComplexConjugate Classical BigOperators

/-- The shape `O2` of a matrix on physical colours `X`, with the
moment law `Grid`: core labels `core x ∈ [m]`, grid bits
`bits x ∈ 𝔽₂^e`, root-of-unity phases, the edge factor
`ζ_ν = i^{rot ν}` at coordinate `ν`, and for each degree `l` a sign
character `sign l` of the grid. -/
structure GradedSheet (X : Type) [Fintype X] (M : Matrix X X ℂ) where
  m : ℕ
  e : ℕ
  core : X → Fin m
  bits : X → Fin e → ZMod 2
  scale : ℂ
  phase : X → ℂ
  H : Fin m → Fin m → ℂ
  rot : Fin e → ZMod 4
  sign : ℕ → Fin e → ZMod 2
  phase_torsion : ∀ x, IsTorsion (phase x)
  entry : ∀ x y, M x y = scale * phase x * phase y * H (core x) (core y) *
    ∏ ν, ipow (rot ν * ((bits x ν + bits y ν).val : ZMod 4))
  moment : ∀ (l : ℕ) (a : Fin m) (s : Fin e → ZMod 2),
    ∑ x ∈ Finset.univ.filter (fun x => core x = a ∧ bits x = s), phase x ^ l =
      (∑ x ∈ Finset.univ.filter (fun x => core x = a ∧ bits x = 0), phase x ^ l) *
        ∏ ν, bitSign (sign l ν * s ν)

/-! ### Two summation identities -/

/-- Summing over colourings fibrewise along a map of colours. -/
theorem sum_colourings_fibre {V X Y R : Type} [Fintype V] [Fintype X] [Fintype Y]
    [DecidableEq Y] [CommSemiring R] (κ : X → Y) (f : V → X → R) (Φ : (V → Y) → R) :
    ∑ col : V → X, (∏ v, f v (col v)) * Φ (κ ∘ col) =
      ∑ k : V → Y, Φ k * ∏ v, ∑ x ∈ Finset.univ.filter (fun x => κ x = k v), f v x := by
  rw [← Finset.sum_fiberwise Finset.univ (fun col : V → X => κ ∘ col)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  have hset : Fintype.piFinset (fun v => Finset.univ.filter (fun x => κ x = k v)) =
      Finset.univ.filter (fun col : V → X => κ ∘ col = k) := by
    ext col
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hset]
  refine Finset.sum_congr rfl fun col hcol => ?_
  rw [(Finset.mem_filter.mp hcol).2, mul_comm]

/-- A sum over grid-valued colourings is a product over coordinates. -/
theorem sum_grid_prod {V R : Type} [Fintype V] [CommSemiring R] {e : ℕ}
    (g : Fin e → (V → ZMod 2) → R) :
    ∑ σ : V → Fin e → ZMod 2, ∏ ν, g ν (fun v => σ v ν) = ∏ ν, ∑ z : V → ZMod 2, g ν z := by
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  exact Equiv.sum_comp (Equiv.piComm fun (_ : V) (_ : Fin e) => ZMod 2)
    (fun x => ∏ ν, g ν (x ν))

/-! ### The factorization -/

variable {X : Type} [Fintype X] {M : Matrix X X ℂ} (F : GradedSheet X M)
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]

/-- The twin sum of class `(a, 0)` at degree `l`. -/
def GradedSheet.W0 (a : Fin F.m) (l : ℕ) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => F.core x = a ∧ F.bits x = 0), F.phase x ^ l

/-- The core sum with the core labels of the marks fixed. -/
def GradedSheet.coreSum (G : MultiGraph (I ⊕ V) E) (κ : I → Fin F.m) : ℂ :=
  ∑ α : V → Fin F.m, (∏ v, F.W0 (α v) (G.degree (.inr v))) *
    ∏ e, F.H (Sum.elim κ α (G.src e)) (Sum.elim κ α (G.dst e))

/-- The Boolean sum at coordinate `ν` with the marks' bits `β`. -/
def GradedSheet.coordSum (G : MultiGraph (I ⊕ V) E) (ν : Fin F.e) (β : I → ZMod 2) : ℂ :=
  ∑ z : V → ZMod 2, (∏ v, bitSign (F.sign (G.degree (.inr v)) ν * z v)) *
    ∏ e, ipow (F.rot ν * ((Sum.elim β z (G.src e) + Sum.elim β z (G.dst e)).val : ZMod 4))

/-- The phase sum over a twin class is its class weight times the product of signs. -/
theorem GradedSheet.twin_sum (l : ℕ) (a : Fin F.m) (s : Fin F.e → ZMod 2) :
    ∑ x ∈ Finset.univ.filter (fun x => (fun x => (F.core x, F.bits x)) x = (a, s)),
      F.phase x ^ l = F.W0 a l * ∏ ν, bitSign (F.sign l ν * s ν) := by
  unfold GradedSheet.W0
  rw [← F.moment]
  congr 1


/-- The class label of a colour. -/
def GradedSheet.label (x : X) : Fin F.m × (Fin F.e → ZMod 2) := (F.core x, F.bits x)

/-- The labelled edge factor: core entries and Boolean edge weights at a
labelling `k` of the inner vertices, the marks keeping their labels. -/
def GradedSheet.edgeLabel (G : MultiGraph (I ⊕ V) E) (b : I → X)
    (k : V → Fin F.m × (Fin F.e → ZMod 2)) : ℂ :=
  (∏ e, F.H (Sum.elim (F.core ∘ b) (fun v => (k v).1) (G.src e))
    (Sum.elim (F.core ∘ b) (fun v => (k v).1) (G.dst e))) *
  ∏ ν, ∏ e, ipow (F.rot ν *
    ((Sum.elim (fun i => F.bits (b i) ν) (fun v => (k v).2 ν) (G.src e) +
      Sum.elim (fun i => F.bits (b i) ν) (fun v => (k v).2 ν) (G.dst e)).val : ZMod 4))

/-- The edge product at one colouring (Lemma 10.8, first bullet). -/
theorem edge_product (G : MultiGraph (I ⊕ V) E) (b : I → X) (col : V → X) :
    ∏ e, M (Sum.elim b col (G.src e)) (Sum.elim b col (G.dst e)) =
      F.scale ^ Fintype.card E * (∏ i, F.phase (b i) ^ G.degree (.inl i)) *
        ((∏ v, F.phase (col v) ^ G.degree (.inr v)) * F.edgeLabel G b (F.label ∘ col)) := by
  have hcore : ∀ w, F.core (Sum.elim b col w) =
      Sum.elim (F.core ∘ b) (fun v => ((F.label ∘ col) v).1) w := by
    rintro (i | v) <;> rfl
  have hbits : ∀ ν w, F.bits (Sum.elim b col w) ν =
      Sum.elim (fun i => F.bits (b i) ν) (fun v => ((F.label ∘ col) v).2 ν) w := by
    intro ν; rintro (i | v) <;> rfl
  have hdeg := MultiGraph.prod_pow_degree G (fun w => F.phase (Sum.elim b col w))
  rw [Fintype.prod_sum_type] at hdeg
  simp only [Sum.elim_inl, Sum.elim_inr] at hdeg
  simp only [F.entry, hcore, hbits]
  unfold GradedSheet.edgeLabel
  rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun ν e => ipow (F.rot ν * ((Sum.elim (fun i => F.bits (b i) ν)
      (fun v => ((F.label ∘ col) v).2 ν) (G.src e) + Sum.elim (fun i => F.bits (b i) ν)
      (fun v => ((F.label ∘ col) v).2 ν) (G.dst e)).val : ZMod 4)))]
  have split : ∀ e, F.scale * F.phase (Sum.elim b col (G.src e)) *
      F.phase (Sum.elim b col (G.dst e)) *
      F.H (Sum.elim (F.core ∘ b) (fun v => ((F.label ∘ col) v).1) (G.src e))
        (Sum.elim (F.core ∘ b) (fun v => ((F.label ∘ col) v).1) (G.dst e)) *
      ∏ ν, ipow (F.rot ν * ((Sum.elim (fun i => F.bits (b i) ν)
        (fun v => ((F.label ∘ col) v).2 ν) (G.src e) + Sum.elim (fun i => F.bits (b i) ν)
        (fun v => ((F.label ∘ col) v).2 ν) (G.dst e)).val : ZMod 4)) =
      F.scale * (F.phase (Sum.elim b col (G.src e)) * F.phase (Sum.elim b col (G.dst e))) *
      (F.H (Sum.elim (F.core ∘ b) (fun v => ((F.label ∘ col) v).1) (G.src e))
        (Sum.elim (F.core ∘ b) (fun v => ((F.label ∘ col) v).1) (G.dst e)) *
      ∏ ν, ipow (F.rot ν * ((Sum.elim (fun i => F.bits (b i) ν)
        (fun v => ((F.label ∘ col) v).2 ν) (G.src e) + Sum.elim (fun i => F.bits (b i) ν)
        (fun v => ((F.label ∘ col) v).2 ν) (G.dst e)).val : ZMod 4))) := fun e => by ring
  simp only [split, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hdeg]
  ring

/-- **(Lemma 10.8), the factorization** of a boundary value. -/
theorem boundaryValue_factorization (G : MultiGraph (I ⊕ V) E) (b : I → X) :
    boundaryGraphValue G (fun _ => M) (fun _ => 1) b =
      F.scale ^ Fintype.card E * (∏ i, F.phase (b i) ^ G.degree (.inl i)) *
        (F.coreSum G (F.core ∘ b) * ∏ ν, F.coordSum G ν (fun i => F.bits (b i) ν)) := by
  change ∑ col : V → X, (∏ _v : V, (1 : ℂ)) *
      ∏ e, M (Sum.elim b col (G.src e)) (Sum.elim b col (G.dst e)) = _
  simp only [Finset.prod_const_one, one_mul, edge_product F G b]
  rw [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  -- fibrewise along the labels
  rw [show (∑ col : V → X, (∏ v, F.phase (col v) ^ G.degree (.inr v)) *
      F.edgeLabel G b (F.label ∘ col)) = _ from
    sum_colourings_fibre F.label (fun v x => F.phase x ^ G.degree (.inr v)) (F.edgeLabel G b)]
  have hfib : ∀ (k : V → Fin F.m × (Fin F.e → ZMod 2)) (v : V),
      ∑ x ∈ Finset.univ.filter (fun x => F.label x = k v), F.phase x ^ G.degree (.inr v) =
        F.W0 (k v).1 (G.degree (.inr v)) *
          ∏ ν, bitSign (F.sign (G.degree (.inr v)) ν * (k v).2 ν) := by
    intro k v
    rw [← F.twin_sum]
    rfl
  simp only [hfib]
  -- split the labelling into core labels and grid bits
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => Fin F.m) (fun _ => Fin F.e → ZMod 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  unfold GradedSheet.coreSum GradedSheet.coordSum
  rw [← sum_grid_prod, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
  unfold GradedSheet.edgeLabel
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin F.e)))]
  ring


/-! ### Each Boolean sum is a Gaussian sum with a fixed polar form -/

/-- The polar of the linear term `r · (c + x)` in `ZMod 4` is twice the reduction of `r` times `a
    b`. -/
theorem bit_polar_edge : ∀ (r : ZMod 4) (c a b : ZMod 2),
    r * ((c + a + b).val : ZMod 4) - r * ((c + a).val : ZMod 4) - r * ((c + b).val : ZMod 4) +
      r * (c.val : ZMod 4) = 2 * ((((r.val : ZMod 2)) * a * b).val : ZMod 4) := by
  decide

/-- The polar of twice a linear bit term vanishes. -/
theorem bit_polar_vertex : ∀ (s a b : ZMod 2),
    2 * ((s * (a + b)).val : ZMod 4) - 2 * ((s * a).val : ZMod 4) - 2 * ((s * b).val : ZMod 4) +
      2 * ((s * 0).val : ZMod 4) = 0 := by
  decide

/-- Twice the value of a sum of bits is the sum of twice the values in `ZMod 4`. -/
theorem two_val_add : ∀ a b : ZMod 2,
    (2 * ((a + b).val : ZMod 4)) = 2 * (a.val : ZMod 4) + 2 * (b.val : ZMod 4) := by
  decide

/-- `d ↦ 2 d` from `𝔽₂` to `ℤ/4`. -/
def twoEmb : ZMod 2 →+ ZMod 4 where
  toFun d := 2 * (d.val : ZMod 4)
  map_zero' := by decide
  map_add' := two_val_add

/-- The map `a ↦ i ^ a` sends sums to products. -/
theorem ipow_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 4) :
    ipow (∑ i ∈ s, f i) = ∏ i ∈ s, ipow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ipow_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, ipow_add, ih]

/-- The coordinate read at a vertex: zero at a mark, the inner bit otherwise. -/
def innerRead : (I ⊕ V) → (V → ZMod 2) →ₗ[ZMod 2] ZMod 2
  | .inl _ => 0
  | .inr v => LinearMap.proj v

omit [Fintype I] [Fintype V] in
/-- A labelling with inner part `z` is the labelling with zero inner part plus the inner reading of
    `z`. -/
theorem elim_split (β : I → ZMod 2) (z : V → ZMod 2) (w : I ⊕ V) :
    Sum.elim β z w = Sum.elim β (fun _ => 0) w + innerRead w z := by
  rcases w with i | v <;> simp [innerRead]

/-- The edge form `ℓ_e(z) = z_u + z_v` on inner bits. -/
def edgeRead (G : MultiGraph (I ⊕ V) E) (e : E) : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  innerRead (G.src e) + innerRead (G.dst e)

/-- The polar form `D(z,h) = ∑_e ρ ℓ_e(z) ℓ_e(h)` at a rotation `r`. -/
def edgePolar (G : MultiGraph (I ⊕ V) E) (r : ZMod 4) :
    (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun z h => ∑ e, (r.val : ZMod 2) * edgeRead G e z * edgeRead G e h)
    (fun z z' h => by simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c z h => by
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun z h h' => by simp only [map_add, mul_add, Finset.sum_add_distrib])
    (fun c z h => by
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

/-- The exponent modulo four of the Boolean sum at coordinate `ν`. -/
def GradedSheet.coordForm (G : MultiGraph (I ⊕ V) E) (ν : Fin F.e) (β : I → ZMod 2)
    (z : V → ZMod 2) : ZMod 4 :=
  ∑ e, F.rot ν * ((Sum.elim β z (G.src e) + Sum.elim β z (G.dst e)).val : ZMod 4) +
    ∑ v, 2 * ((F.sign (G.degree (.inr v)) ν * z v).val : ZMod 4)

omit [Fintype I] in
/-- The coordinate sum is a Gaussian sum of the coordinate form. -/
theorem GradedSheet.coordSum_eq (G : MultiGraph (I ⊕ V) E) (ν : Fin F.e) (β : I → ZMod 2) :
    F.coordSum G ν β = ∑ z, ipow (F.coordForm G ν β z) := by
  unfold GradedSheet.coordSum GradedSheet.coordForm
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ipow_add, ipow_sum, ipow_sum, mul_comm]
  rfl

omit [Fintype I] in
/-- **The polar form does not depend on the prescribed bits** (Lemma 31.4:
a change of boundary bits changes only the constant and even linear
terms). -/
theorem GradedSheet.coordForm_polar (G : MultiGraph (I ⊕ V) E) (ν : Fin F.e)
    (β : I → ZMod 2) (z h : V → ZMod 2) :
    F.coordForm G ν β (z + h) - F.coordForm G ν β z - F.coordForm G ν β h +
      F.coordForm G ν β 0 = 2 * ((edgePolar G (F.rot ν) z h).val : ZMod 4) := by
  have rhs : 2 * ((edgePolar G (F.rot ν) z h).val : ZMod 4) =
      ∑ e, 2 * ((((F.rot ν).val : ZMod 2) * edgeRead G e z * edgeRead G e h).val : ZMod 4) := by
    change twoEmb _ = ∑ e, twoEmb _
    simp only [edgePolar, LinearMap.mk₂_apply, map_sum]
  rw [rhs]
  unfold GradedSheet.coordForm
  have edge : ∀ e, F.rot ν * ((Sum.elim β (z + h) (G.src e) + Sum.elim β (z + h) (G.dst e)).val : ZMod 4) -
      F.rot ν * ((Sum.elim β z (G.src e) + Sum.elim β z (G.dst e)).val : ZMod 4) -
      F.rot ν * ((Sum.elim β h (G.src e) + Sum.elim β h (G.dst e)).val : ZMod 4) +
      F.rot ν * ((Sum.elim β 0 (G.src e) + Sum.elim β 0 (G.dst e)).val : ZMod 4) =
      2 * ((((F.rot ν).val : ZMod 2) * edgeRead G e z * edgeRead G e h).val : ZMod 4) := by
    intro e
    set C := Sum.elim β (fun _ => 0) (G.src e) + Sum.elim β (fun _ => 0) (G.dst e)
    have e1 : ∀ y : V → ZMod 2, Sum.elim β y (G.src e) + Sum.elim β y (G.dst e) =
        C + edgeRead G e y := by
      intro y
      rw [elim_split β y (G.src e), elim_split β y (G.dst e)]
      simp only [C, edgeRead, LinearMap.add_apply]
      ring
    rw [e1, e1, e1, e1, map_add, map_zero, add_zero, ← add_assoc]
    exact bit_polar_edge _ _ _ _
  have vert : ∀ v, 2 * ((F.sign (G.degree (.inr v)) ν * (z + h) v).val : ZMod 4) -
      2 * ((F.sign (G.degree (.inr v)) ν * z v).val : ZMod 4) -
      2 * ((F.sign (G.degree (.inr v)) ν * h v).val : ZMod 4) +
      2 * ((F.sign (G.degree (.inr v)) ν * (0 : V → ZMod 2) v).val : ZMod 4) = 0 := by
    intro v
    exact bit_polar_vertex _ _ _
  rw [← Finset.sum_congr rfl fun e _ => edge e]
  have hv := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => vert v
  rw [Finset.sum_const_zero] at hv
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hv ⊢
  linear_combination hv

/-! ### Gaussian sums over an arbitrary finite set of bits -/

/-- **(Lemma 10.8) over any finite set of inner vertices.** Two nonzero Boolean
sums whose exponents have the same polar form differ by a fourth root of
unity. -/
theorem gaussSumV_ratio_isOfFinOrder {Q Q' : (V → ZMod 2) → ZMod 4}
    (D : (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hQ : ∀ z h, Q (z + h) - Q z - Q h + Q 0 = 2 * ((D z h).val : ZMod 4))
    (hQ' : ∀ z h, Q' (z + h) - Q' z - Q' h + Q' 0 = 2 * ((D z h).val : ZMod 4))
    (h0 : ∑ z, ipow (Q z) ≠ 0) (h0' : ∑ z, ipow (Q' z) ≠ 0) :
    IsOfFinOrder ((∑ z, ipow (Q z)) / ∑ z, ipow (Q' z)) := by
  let Φ : (Fin (Fintype.card V) → ZMod 2) ≃ₗ[ZMod 2] (V → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Fintype.equivFin V)
  have hsum : ∀ R : (V → ZMod 2) → ZMod 4,
      gaussSum (fun w => R (Φ w)) = ∑ z, ipow (R z) := fun R =>
    Equiv.sum_comp Φ.toEquiv (fun z => ipow (R z))
  have hpolar : ∀ R : (V → ZMod 2) → ZMod 4,
      (∀ z h, R (z + h) - R z - R h + R 0 = 2 * ((D z h).val : ZMod 4)) →
      PolarForm (fun w => R (Φ w)) (D.compl₁₂ Φ.toLinearMap Φ.toLinearMap) := by
    intro R hR z h
    simp only [map_add, map_zero, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap]
    exact hR _ _
  rw [← hsum Q] at h0
  rw [← hsum Q'] at h0'
  rw [← hsum Q, ← hsum Q']
  exact gaussSum_ratio_isOfFinOrder (hpolar Q hQ) (hpolar Q' hQ') h0 h0'

omit [Fintype I] in
/-- At one coordinate, two nonzero Boolean sums with any prescribed bits
differ by a fourth root of unity. -/
theorem GradedSheet.coordSum_ratio (G : MultiGraph (I ⊕ V) E) (ν : Fin F.e)
    (β β' : I → ZMod 2) (h0 : F.coordSum G ν β ≠ 0) (h0' : F.coordSum G ν β' ≠ 0) :
    IsOfFinOrder (F.coordSum G ν β / F.coordSum G ν β') := by
  simp only [F.coordSum_eq] at h0 h0' ⊢
  exact gaussSumV_ratio_isOfFinOrder (edgePolar G (F.rot ν))
    (F.coordForm_polar G ν β) (F.coordForm_polar G ν β') h0 h0'


/-! ### Conclusion of the conditioning -/

/-- A power of a root of unity is a root of unity. -/
theorem IsTorsion.pow {z : ℂ} (hz : IsTorsion z) (k : ℕ) : IsTorsion (z ^ k) := by
  rw [isTorsion_iff] at *
  exact hz.pow

/-- A finite product of roots of unity is a root of unity. -/
theorem isTorsion_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, IsTorsion (f i)) :
    IsTorsion (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsTorsion (fun _ _ => IsTorsion.mul) ⟨1, one_pos, one_pow 1⟩ hf

/-- **(Lemma 10.8) (end of the third paragraph)**: all nonzero boundary values
with the core labels of the marks fixed have root-of-unity ratios. -/
theorem conditioned_ratio_isOfFinOrder (G : MultiGraph (I ⊕ V) E) (b b' : I → X)
    (hcore : ∀ i, F.core (b i) = F.core (b' i))
    (h0 : boundaryGraphValue G (fun _ => M) (fun _ => 1) b ≠ 0)
    (h0' : boundaryGraphValue G (fun _ => M) (fun _ => 1) b' ≠ 0) :
    IsOfFinOrder (boundaryGraphValue G (fun _ => M) (fun _ => 1) b /
      boundaryGraphValue G (fun _ => M) (fun _ => 1) b') := by
  rw [boundaryValue_factorization F] at h0 h0'
  rw [boundaryValue_factorization F G b, boundaryValue_factorization F G b']
  have hc : F.core ∘ b = F.core ∘ b' := funext hcore
  rw [hc] at h0 ⊢
  set S := F.scale ^ Fintype.card E
  set C := F.coreSum G (F.core ∘ b')
  set P := ∏ i, F.phase (b i) ^ G.degree (.inl i)
  set P' := ∏ i, F.phase (b' i) ^ G.degree (.inl i)
  set A := ∏ ν, F.coordSum G ν (fun i => F.bits (b i) ν)
  set A' := ∏ ν, F.coordSum G ν (fun i => F.bits (b' i) ν)
  have hSC : S * C ≠ 0 := by
    intro h
    apply h0
    rcases mul_eq_zero.mp h with h | h
    · rw [h]; ring
    · rw [h]; ring
  have hA : A ≠ 0 := fun h => h0 (by rw [h]; ring)
  have hA' : A' ≠ 0 := fun h => h0' (by rw [h]; ring)
  have eq : S * P * (C * A) / (S * P' * (C * A')) =
      (P / P') * ∏ ν, (F.coordSum G ν (fun i => F.bits (b i) ν) /
        F.coordSum G ν (fun i => F.bits (b' i) ν)) := by
    rw [Finset.prod_div_distrib]
    rw [show S * P * (C * A) = (S * C) * (P * A) by ring,
      show S * P' * (C * A') = (S * C) * (P' * A') by ring, mul_div_mul_left _ _ hSC,
      mul_div_mul_comm]
  rw [eq, ← isTorsion_iff]
  refine IsTorsion.mul (IsTorsion.div ?_ ?_) (isTorsion_prod _ _ fun ν _ => ?_)
  · exact isTorsion_prod _ _ fun i _ => (F.phase_torsion _).pow _
  · exact isTorsion_prod _ _ fun i _ => (F.phase_torsion _).pow _
  · rw [isTorsion_iff]
    exact F.coordSum_ratio G ν _ _ (Finset.prod_ne_zero_iff.mp hA ν (Finset.mem_univ _))
      (Finset.prod_ne_zero_iff.mp hA' ν (Finset.mem_univ _))

end SymPlGH.Hardness.Ordinary
