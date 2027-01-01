module

public import SymPlGH.Algebra.SuperStar.SepTrace
public import SymPlGH.Algebra.SuperStar.SeparabilityTensor
public import SymPlGH.Algebra.SuperStar.SwapSeparability

/-!
# Lemma 17.19, the projection onto the span of the units of the summands

For a finite `*`-superalgebra `A` whose parity is diagonal in its coordinates, with the sign `par`, the
projection `Π` of Lemma 17.19 is the composite

  `Π = μ ∘ (μ ⊗ 1) ∘ (1 ⊗ c) ∘ (μ† u ⊗ 1)`

of the product `μ = m`, the cup `μ† u = Σ_i e_i ⊗ e_i*` of the trace form (`cupVec`), and the passage `c` of
`A` through itself, the signed exchange `y ⊗ z ↦ (-1)^{|y||z|} z ⊗ y` (`signedSwap`): `sepComposite`, the
matrix of this composite with the associator, is the separability operator `z ↦ Σ_i (-1)^{|e_i||z|} e_i z e_i*`
(`sepComposite_eq_sep`). For a special `A` (`m mᴴ = 1`) this is the orthogonal projection onto the span of the
block units (`EvenBlocks.isProj_sep`, `sep_conjTranspose`): `sepComposite_isProj`.

The product restricted to the range of `Π` is `μ ∘ (Π ⊗ Π)` there, a composite of the same maps
(`mul_mem_span_blocks`: the product of two elements of the range lies in the range).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix OrderedCoordinateMatrix
open scoped BigOperators Kronecker

namespace FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra} (par : Fin A.N → Bool)

/-- The sign `(-1)^{|y||z|}` of the exchange of two coordinates. -/
def exchSgn (y z : Fin A.N) : ℂ := if par y && par z then -1 else 1

/-- **The passage of `A` through itself in coordinates**: the signed exchange
`e_y ⊗ e_z ↦ (-1)^{|y||z|} e_z ⊗ e_y`. -/
def signedSwap : Matrix (Fin A.N × Fin A.N) (Fin A.N × Fin A.N) ℂ :=
  fun p q => if p = (q.2, q.1) then exchSgn par q.1 q.2 else 0

/-- The cup `μ† u` as a map from the empty word. -/
def cupCol : Matrix (Fin A.N × Fin A.N) Unit ℂ := fun p _ => A.cupVec p

/-- **The matrix of the composite `μ ∘ (μ ⊗ 1) ∘ (1 ⊗ c) ∘ (μ† u ⊗ 1)`**, with the associator and the unitor. -/
def sepComposite : Matrix (Fin A.N) (Fin A.N) ℂ :=
  A.m * (A.m ⊗ₖ (1 : Matrix (Fin A.N) (Fin A.N) ℂ)) *
    ofEquiv (Equiv.prodAssoc (Fin A.N) (Fin A.N) (Fin A.N)).symm *
    ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ signedSwap par) *
    ofEquiv (Equiv.prodAssoc (Fin A.N) (Fin A.N) (Fin A.N)) *
    (cupCol (A := A) ⊗ₖ (1 : Matrix (Fin A.N) (Fin A.N) ℂ)) *
    ofEquiv (Equiv.uniqueProd (Fin A.N) Unit).symm

variable {par}
variable (hγ : A.γ = Matrix.diagonal fun k => if par k then -1 else 1)
include hγ

theorem γ_apply (x : Fin A.N → ℂ) (k : Fin A.N) : (A.γ *ᵥ x) k = (if par k then -1 else 1) * x k := by
  rw [hγ, Matrix.mulVec_diagonal]

theorem ev_apply (x : Fin A.N → ℂ) (k : Fin A.N) : A.ev x k = if par k then 0 else x k := by
  simp only [ev, Pi.smul_apply, Pi.add_apply, γ_apply hγ, smul_eq_mul]
  split_ifs <;> ring

theorem od_apply (x : Fin A.N → ℂ) (k : Fin A.N) : A.od x k = if par k then x k else 0 := by
  simp only [od, Pi.smul_apply, Pi.sub_apply, γ_apply hγ, smul_eq_mul]
  split_ifs <;> ring

/-- The second leg of the cup, signed by the exchange with a coordinate `c`. -/
theorem sum_cup_sgn (a c : Fin A.N) :
    (∑ b, (A.cupVec (a, b) * exchSgn par b c) • (Pi.single b 1 : Fin A.N → ℂ)) =
      A.ev (A.sstar (Pi.single a 1)) + (if par c then (-1 : ℂ) else 1) • A.od (A.sstar (Pi.single a 1)) := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Pi.add_apply, ev_apply hγ, od_apply hγ, cupVec, exchSgn]
  cases hk : par k <;> cases hc : par c <;> simp [hk, hc]

omit hγ in
theorem ofEquiv_mulVec' {X Y : Type} [Fintype X] [DecidableEq Y] (e : X ≃ Y) (v : X → ℂ) :
    ofEquiv e *ᵥ v = fun y => v (e.symm y) := by
  funext y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx
    have : y ≠ e x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · simp

omit hγ in
theorem kron_one_mulVec_fin {X Y Z : Type} [Fintype X] [Fintype Z] [DecidableEq Z] (M : Matrix Y X ℂ)
    (v : X × Z → ℂ) : (M ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ v = fun p => ∑ x, M p.1 x * v (x, p.2) := by
  funext p
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro z _ hz
    simp [Matrix.one_apply, Ne.symm hz]
  · simp

omit hγ in
theorem one_kron_mulVec_fin {X Y Z : Type} [Fintype X] [Fintype Z] [DecidableEq Z] (M : Matrix Y X ℂ)
    (v : Z × X → ℂ) : ((1 : Matrix Z Z ℂ) ⊗ₖ M) *ᵥ v = fun p => ∑ x, M p.2 x * v (p.1, x) := by
  funext p
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp
  · intro z _ hz
    simp [Matrix.one_apply, Ne.symm hz]
  · simp

omit hγ in
theorem signedSwap_mulVec (v : Fin A.N × Fin A.N → ℂ) (x b : Fin A.N) :
    (signedSwap par *ᵥ v) (x, b) = exchSgn par b x * v (b, x) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (b, x)]
  · simp [signedSwap]
  · rintro ⟨y, z⟩ _ hne
    have : ((x, b) : Fin A.N × Fin A.N) ≠ (z, y) := fun h => hne (by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h1, h2])
    simp [signedSwap, this]
  · simp

omit hγ in
theorem mul_single_right_apply (w : Fin A.N → ℂ) (b k : Fin A.N) :
    A.mul w (Pi.single b 1) k = ∑ y, A.m k (y, b) * w y := by
  rw [mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [vecTensor]
  · intro i _ hi
    simp [vecTensor, hi]
  · simp

omit hγ in
/-- **The composite in coordinates**: `Σ_(a,c,b) cup(a,b) (-1)^{|b||c|} z_c (e_a e_c) e_b`. -/
theorem sepComposite_mulVec_eq (z : Fin A.N → ℂ) : sepComposite par *ᵥ z = ∑ a, ∑ c, ∑ b,
    (A.cupVec (a, b) * exchSgn par b c * z c) • A.mul (A.mul (Pi.single a 1) (Pi.single c 1)) (Pi.single b 1) := by
  have h1 : ofEquiv (Equiv.uniqueProd (Fin A.N) Unit).symm *ᵥ z = fun p => z p.2 := by
    rw [ofEquiv_mulVec']; rfl
  have h2 : (cupCol (A := A) ⊗ₖ (1 : Matrix (Fin A.N) (Fin A.N) ℂ)) *ᵥ (fun p : Unit × Fin A.N => z p.2) =
      fun p => A.cupVec p.1 * z p.2 := by
    rw [kron_one_mulVec_fin]; funext p; simp [cupCol]
  have h3 : ofEquiv (Equiv.prodAssoc (Fin A.N) (Fin A.N) (Fin A.N)) *ᵥ
      (fun p : (Fin A.N × Fin A.N) × Fin A.N => A.cupVec p.1 * z p.2) =
      fun p => A.cupVec (p.1, p.2.1) * z p.2.2 := by
    rw [ofEquiv_mulVec']; rfl
  have h4 : ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ signedSwap par) *ᵥ
      (fun p : Fin A.N × (Fin A.N × Fin A.N) => A.cupVec (p.1, p.2.1) * z p.2.2) =
      fun p => exchSgn par p.2.2 p.2.1 * (A.cupVec (p.1, p.2.2) * z p.2.1) := by
    rw [one_kron_mulVec_fin]
    funext p
    have := signedSwap_mulVec (par := par) (fun q : Fin A.N × Fin A.N => A.cupVec (p.1, q.1) * z q.2) p.2.1 p.2.2
    rw [Matrix.mulVec, dotProduct] at this
    exact this
  have h5 : ofEquiv (Equiv.prodAssoc (Fin A.N) (Fin A.N) (Fin A.N)).symm *ᵥ
      (fun p : Fin A.N × (Fin A.N × Fin A.N) => exchSgn par p.2.2 p.2.1 * (A.cupVec (p.1, p.2.2) * z p.2.1)) =
      fun p => exchSgn par p.2 p.1.2 * (A.cupVec (p.1.1, p.2) * z p.1.2) := by
    rw [ofEquiv_mulVec']; rfl
  rw [sepComposite]
  simp only [← Matrix.mulVec_mulVec]
  rw [h1, h2, h3, h4, h5, kron_one_mulVec_fin]
  funext k
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_single_right_apply, mul_single_single,
    Fintype.sum_prod_type, Finset.mul_sum]
  set T : Fin A.N → Fin A.N → Fin A.N → Fin A.N → ℂ := fun k' b a c =>
    A.cupVec (a, b) * exchSgn par b c * z c * (A.m k (k', b) * A.m k' (a, c)) with hT
  have e : ∀ k' b a c, A.m k (k', b) * (A.m k' (a, c) * (exchSgn par b c * (A.cupVec (a, b) * z c))) =
      T k' b a c := fun _ _ _ _ => by rw [hT]; ring
  simp only [e]
  calc ∑ k', ∑ b, ∑ a, ∑ c, T k' b a c = ∑ b, ∑ k', ∑ a, ∑ c, T k' b a c := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ k', ∑ c, T k' b a c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ c, ∑ k', T k' b a c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ k', T k' b a c := Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ b, ∑ k', T k' b a c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The composite is the separability operator** on every vector. -/
theorem sepComposite_mulVec (z : Fin A.N → ℂ) : sepComposite par *ᵥ z = A.sep *ᵥ z := by
  have hR : A.sep *ᵥ z = ∑ a, (A.mul (Pi.single a 1) (A.mul z (A.ev (A.sstar (Pi.single a 1)))) +
      A.mul (Pi.single a 1) (A.mul (A.γ *ᵥ z) (A.od (A.sstar (Pi.single a 1))))) := by
    rw [sep, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun a _ => regular_Φ_mulVec _ _ _
  have hz : z = ∑ c, z c • (Pi.single c 1 : Fin A.N → ℂ) := vec_eq_sum_single z
  have hγz : A.γ *ᵥ z = ∑ c, ((if par c then -1 else 1) * z c) • (Pi.single c 1 : Fin A.N → ℂ) := by
    funext k
    simp only [γ_apply hγ, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp
  rw [sepComposite_mulVec_eq, hR]
  refine Finset.sum_congr rfl fun a _ => ?_
  have step : ∀ c, (∑ b, (A.cupVec (a, b) * exchSgn par b c * z c) •
      A.mul (A.mul (Pi.single a 1) (Pi.single c 1)) (Pi.single b 1)) =
      z c • A.mul (A.mul (Pi.single a 1) (Pi.single c 1)) (A.ev (A.sstar (Pi.single a 1))) +
        ((if par c then -1 else 1) * z c) • A.mul (A.mul (Pi.single a 1) (Pi.single c 1))
          (A.od (A.sstar (Pi.single a 1))) := by
    intro c
    have h := sum_cup_sgn hγ a c
    have e1 : (∑ b, (A.cupVec (a, b) * exchSgn par b c * z c) •
        A.mul (A.mul (Pi.single a 1) (Pi.single c 1)) (Pi.single b 1)) =
        z c • A.mul (A.mul (Pi.single a 1) (Pi.single c 1))
          (∑ b, (A.cupVec (a, b) * exchSgn par b c) • (Pi.single b 1 : Fin A.N → ℂ)) := by
      rw [mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_smul, smul_smul, mul_comm (z c)]
    rw [e1, h, mul_add, smul_add]
    congr 1
    rw [mul_smul, smul_smul, mul_comm (z c)]
  rw [Finset.sum_congr rfl fun c _ => step c, Finset.sum_add_distrib]
  congr 1
  · conv_rhs => rw [hz]
    rw [← mul_assoc', mul_sum, sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_smul, smul_mul]
  · rw [hγz, ← mul_assoc', mul_sum, sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_smul, smul_mul]

/-- **The composite is the separability operator.** -/
theorem sepComposite_eq_sep : sepComposite par = A.sep :=
  mat_ext_mulVec fun z => sepComposite_mulVec hγ z

/-- **Lemma 17.19, the projection `Π`**: for a special `A` (`m mᴴ = 1`) with its graded blocks `Z`, the composite
`μ ∘ (μ ⊗ 1) ∘ (1 ⊗ c) ∘ (μ† u ⊗ 1)` is the orthogonal projection onto the span of the block units: a projection
onto that span, self-adjoint for the inner product of the coordinates (the trace form). -/
theorem sepComposite_isProj (hsp : A.m * A.mᴴ = 1) (Z : A.EvenBlocks) :
    LinearMap.IsProj (Submodule.span ℂ (Set.range Z.z)) (Matrix.toLin' (sepComposite par)) ∧
      (sepComposite par)ᴴ = sepComposite par := by
  rw [sepComposite_eq_sep hγ]
  exact ⟨Z.isProj_sep hsp, sep_conjTranspose⟩

omit hγ in
/-- **The product restricted to the range of `Π`**: the product of two elements of the span of the block units lies
in that span, so the product of `A` restricted to the range of `Π` is `μ ∘ (Π ⊗ Π)` there. -/
theorem mul_mem_span_blocks (Z : A.EvenBlocks) {x y : Fin A.N → ℂ} (hx : x ∈ Submodule.span ℂ (Set.range Z.z))
    (hy : y ∈ Submodule.span ℂ (Set.range Z.z)) : A.mul x y ∈ Submodule.span ℂ (Set.range Z.z) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l', rfl⟩ := hy
      rw [Z.orth]
      split_ifs
      · exact Submodule.subset_span ⟨l, rfl⟩
      · exact Submodule.zero_mem _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y y' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
    | smul c y _ h => rw [mul_smul]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x x' _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | smul c x _ h => rw [smul_mul]; exact Submodule.smul_mem _ c h

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
