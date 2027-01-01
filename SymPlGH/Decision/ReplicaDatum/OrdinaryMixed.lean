module

public import SymPlGH.Decision.ReplicaDatum.Ordinary
public import SymPlGH.Decision.ReplicaDatum.MixedGadget
public import SymPlGH.Decision.ReplicaDatum.MixedTables
public import SymPlGH.Decision.Negative.CandValue

/-!
# Digit powers of an ordinary matrix: twists, finite raw type and the Hadamard core

Section 41 (each colour is replaced by a `d`-tuple and each generator `G` over
`K = ℚ(ζ_N)` by the grouped product `⊗_i σ_{λ_i}(G)`, so that the table of a diagram is
`R_λ(f)(x_1,…,x_d) = ∏_i σ_{λ_i}(f(x_i))`; finite raw type passes to the replica at every fixed boundary,
Lemma 41.2; each factor of `H_λ` has entries in `μ_h` and satisfies the image of `HH^*=qI`) and Section 43 (the
entries of the normalized lift are roots of unity of `ℚ(ζ_l)`).

For an ordinary matrix whose entries are read in `μ_N` the digit `i` of the mixed replica reads the entrywise power
`M^{∘λ_i}`, which on roots of unity is the twist `σ_{λ_i}`:

* `boundaryGraphValue_pow_twist`, `gval_pow_twist`: the value of a graph at the entrywise power is the twist of its
  value, read in `ℚ(ζ_N)`;
* `boundaryGraphValue_digitPowers`: separating the sums over the digits, the value of a graph at the digit product of
  the powers is the product over the digits of its values at the powers;
* `projectiveRay_digitProduct`: digit products of twisted tensors of two tensors on one ray lie on one ray (the
  two-coordinate minors and the zero tests pass digit by digit);
* `ordinaryFRT_of_digitPowers`: finite raw type passes to the digit product of the powers;
  `ordinaryFRT_replicaMatrix`: so the mixed replica matrix `replicaMatrix d λ M` has finite raw type;
* `hadamard_iff_mem_unitary`, `hadamard_entrywise_pow`: a complex Hadamard matrix of order `n` is `√n` times a unitary
  matrix, so the entrywise power of a complex Hadamard matrix with entries in `μ_N`, at an exponent coprime to `N`, is
  complex Hadamard (`unitary_pow_of_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open PlanarHom SymPlGH SymPlGH SymPlGH.FiniteType SymPlGH.Decision.Arithmetic
open scoped BigOperators

/-! ### Twists of graph values -/

section Twist

variable {N : ℕ} {C : Type} [Fintype C]

/-- **The value of a graph at the entrywise power is the twist of its value** (Section 41: on roots of unity
digit `i` reads `z ↦ z^{λ_i}`, the twist `σ_{λ_i}`). -/
theorem boundaryGraphValue_pow_twist (hN : 0 < N) {a : ℕ} (ha : a.Coprime N) {n : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (M : Matrix C C (cycField N)) (hM : ∀ x y, M x y ^ N = 1)
    (x : Fin n → C) :
    boundaryGraphValue G (fun _ => M.map (· ^ a)) (fun _ => 1) x =
      cycTwist N a (boundaryGraphValue G (fun _ => M) (fun _ => 1) x) := by
  have hmap : M.map (· ^ a) = M.map (cycTwist N a).toRingHom := by
    refine Matrix.ext fun u w => ?_
    simp only [Matrix.map_apply]
    exact (cycTwist_root hN ha (hM u w)).symm
  rw [hmap, boundaryGraphValue_map G M (cycTwist N a).toRingHom x]
  rfl

/-- **The two-mark value at the powered data is the twist of the two-mark value** (the vertex weights read in
`ℚ(ζ_N)` are carried by the same twist). -/
theorem gval_twist {a : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (W : Matrix C C (cycField N)) (wt : V → C → cycField N) (x : Fin 2 → C) :
    Negative.gval G (W.map (cycTwist N a)) (fun v c => cycTwist N a (wt v c)) x =
      cycTwist N a (Negative.gval G W wt x) := by
  simp only [Negative.gval, map_sum, map_mul, map_prod, Matrix.map_apply]

/-- **The two-mark value at the powered edge is the twist of the two-mark value** when the edge has entries in
`μ_N`, the weights being carried by the twist. -/
theorem gval_pow_twist (hN : 0 < N) {a : ℕ} (ha : a.Coprime N) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (W : Matrix C C (cycField N)) (hW : ∀ x y, W x y ^ N = 1)
    (wt : V → C → cycField N) (x : Fin 2 → C) :
    Negative.gval G (W.map (· ^ a)) (fun v c => cycTwist N a (wt v c)) x =
      cycTwist N a (Negative.gval G W wt x) := by
  have hmap : W.map (· ^ a) = W.map (cycTwist N a) := by
    refine Matrix.ext fun u w => ?_
    simp only [Matrix.map_apply]
    exact (cycTwist_root hN ha (hW u w)).symm
  rw [hmap, gval_twist]

end Twist

/-! ### Digit products of powers -/

section Digits

variable {C C' K : Type} [Fintype C] [Fintype C'] [CommSemiring K] {d : ℕ}

/-- **Separating the sums over the digits** (Lemma 41.2): the value of a graph at a matrix that is, at replica
colours, the product over the digits of digit matrices is the product over the digits of the values at the digit
matrices. -/
theorem boundaryGraphValue_digitPowers {I V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (I ⊕ V) E)
    (e : C' ≃ (Fin d → C)) (Ms : Fin d → Matrix C C K) {Mq : Matrix C' C' K}
    (hMq : ∀ X Y, Mq X Y = ∏ t, Ms t (e X t) (e Y t)) (x : I → C') :
    boundaryGraphValue G (fun _ => Mq) (fun _ => 1) x =
      ∏ t, boundaryGraphValue G (fun _ => Ms t) (fun _ => 1) (fun i => e (x i) t) := by
  classical
  unfold boundaryGraphValue
  simp only [Finset.prod_const_one, one_mul]
  rw [Finset.prod_univ_sum]
  refine Fintype.sum_equiv ((Equiv.arrowCongr (Equiv.refl V) e).trans
    (Equiv.piComm fun (_ : V) (_ : Fin d) => C)) _ _ fun col => ?_
  simp only [hMq]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun ed _ => ?_
  have h : ∀ u, e (Sum.elim x col u) t =
      Sum.elim (fun i => e (x i) t)
        (((Equiv.arrowCongr (Equiv.refl V) e).trans (Equiv.piComm fun (_ : V) (_ : Fin d) => C)) col t) u := by
    rintro (i | v) <;> rfl
  rw [h, h]

end Digits

/-! ### Rays of digit products of twisted tensors -/

section Rays

variable {N : ℕ} {K : Type} [Field K] {C C' : Type} {d : ℕ} {m : ℕ}

/-- A digit product of functions vanishes exactly when one factor vanishes. -/
theorem digitProduct_eq_zero_iff (e : C' ≃ (Fin d → C)) (g : Fin d → (Fin m → C) → K) :
    ((fun X : Fin m → C' => ∏ t, g t (fun i => e (X i) t)) = 0) ↔ ∃ t, g t = 0 := by
  classical
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    have hx : ∀ t, ∃ x, g t x ≠ 0 := fun t => by
      by_contra hall
      push Not at hall
      exact hne t (funext hall)
    choose x hx using hx
    have := congrFun h0 (fun i => e.symm fun t => x t i)
    simp only [Equiv.apply_symm_apply, Pi.zero_apply] at this
    exact (Finset.prod_ne_zero_iff.2 fun t _ => hx t) this
  · rintro ⟨t, ht⟩
    funext X
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht]; rfl)

/-- **Digit products of twisted tensors of two tensors on one ray lie on one ray** (Lemma 41.2: this homogeneity
gives a well-defined map on rays without any additivity assumption, and zero is preserved): if `o₁, o₂` lie on
one ray, read in `ℚ(ζ_N)` by `φ₁, φ₂`, and the digit tensors `g_{i,t}` read the twists `σ_{λ_t} ∘ φ_i`, then the
digit products of the `g_{i,t}` lie on one ray. -/
theorem projectiveRay_digitProduct (ι : K →+* ℂ) (hd : 0 < d) (lam : Fin d → ℕ) (e : C' ≃ (Fin d → C))
    {o₁ o₂ : (Fin m → C) → K} {φ₁ φ₂ : (Fin m → C) → cycField N}
    (hφ₁ : ∀ x, ι (o₁ x) = (φ₁ x : ℂ)) (hφ₂ : ∀ x, ι (o₂ x) = (φ₂ x : ℂ))
    {g₁ g₂ : Fin d → (Fin m → C) → K}
    (hg₁ : ∀ t x, ι (g₁ t x) = (cycTwist N (lam t) (φ₁ x) : ℂ))
    (hg₂ : ∀ t x, ι (g₂ t x) = (cycTwist N (lam t) (φ₂ x) : ℂ))
    (hray : projectiveRay K o₁ = projectiveRay K o₂) :
    projectiveRay K (fun X : Fin m → C' => ∏ t, g₁ t (fun i => e (X i) t)) =
      projectiveRay K (fun X : Fin m → C' => ∏ t, g₂ t (fun i => e (X i) t)) := by
  rw [projectiveRay_eq_iff_minors] at hray ⊢
  obtain ⟨hz, hm⟩ := hray
  have hinj : ∀ {u w : cycField N}, (u : ℂ) = (w : ℂ) → u = w := fun h => Subtype.ext h
  -- zeros of the field readings
  have hφz : ∀ {o : (Fin m → C) → K} {φ : (Fin m → C) → cycField N}, (∀ x, ι (o x) = (φ x : ℂ)) →
      (o = 0 ↔ φ = 0) := by
    intro o φ hφ
    constructor
    · intro h0
      funext x
      apply hinj
      rw [← hφ x, h0]
      simp
    · intro h0
      funext x
      apply ι.injective
      rw [hφ x, h0]
      simp
  -- zeros of the digit tensors
  have hgz : ∀ {φ : (Fin m → C) → cycField N} {g : Fin d → (Fin m → C) → K},
      (∀ t x, ι (g t x) = (cycTwist N (lam t) (φ x) : ℂ)) → ∀ t, (g t = 0 ↔ φ = 0) := by
    intro φ g hg t
    constructor
    · intro h0
      funext x
      have h1 := hg t x
      rw [h0, Pi.zero_apply, map_zero] at h1
      have h2 : cycTwist N (lam t) (φ x) = 0 := hinj (by rw [← h1]; rfl)
      exact (map_eq_zero_iff _ (cycTwist N (lam t)).toRingHom.injective).1 h2
    · intro h0
      funext x
      apply ι.injective
      rw [hg t x, h0]
      simp
  -- minors of the field readings
  have hmφ : ∀ a b, φ₁ a * φ₂ b = φ₁ b * φ₂ a := by
    intro a b
    apply hinj
    rw [IntermediateField.coe_mul, IntermediateField.coe_mul, ← hφ₁, ← hφ₂, ← hφ₁, ← hφ₂, ← map_mul, ← map_mul,
      hm a b]
  refine ⟨?_, fun X Y => ι.injective ?_⟩
  · rw [digitProduct_eq_zero_iff e g₁, digitProduct_eq_zero_iff e g₂]
    have h1 : (∃ t, g₁ t = 0) ↔ o₁ = 0 := by
      rw [hφz hφ₁]
      exact ⟨fun ⟨t, ht⟩ => (hgz hg₁ t).1 ht, fun h => ⟨⟨0, hd⟩, (hgz hg₁ _).2 h⟩⟩
    have h2 : (∃ t, g₂ t = 0) ↔ o₂ = 0 := by
      rw [hφz hφ₂]
      exact ⟨fun ⟨t, ht⟩ => (hgz hg₂ t).1 ht, fun h => ⟨⟨0, hd⟩, (hgz hg₂ _).2 h⟩⟩
    rw [h1, h2, hz]
  · simp only [map_mul, map_prod, hg₁, hg₂, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← IntermediateField.coe_mul, ← IntermediateField.coe_mul, ← map_mul, ← map_mul, hmφ]

end Rays

/-! ### Finite raw type of the digit product of powers -/

section FRT

variable {N : ℕ} {K : Type} [Field K] {C C' : Type} [Fintype C] [Fintype C'] {d : ℕ}

/-- **Finite raw type passes to the digit product of the powers** (Lemma 41.2: finite raw type passes to the
replica at every fixed boundary): if the entries of `M` are read in `μ_N` and the exponents are positive and coprime
to `N`, a matrix that is, at replica colours, the product over the digits of the `λ_t`-th powers of `M` has finite
raw type when `M` has. -/
theorem ordinaryFRT_of_digitPowers (ι : K →+* ℂ) (hN : 0 < N) (hd : 0 < d) {lam : Fin d → ℕ}
    (hlam : ∀ t, (lam t).Coprime N) (e : C' ≃ (Fin d → C)) {M : Matrix C C K}
    (hroot : ∀ x y, ι (M x y) ^ N = 1) {Mq : Matrix C' C' K}
    (hMq : ∀ X Y, Mq X Y = ∏ t, M (e X t) (e Y t) ^ lam t) (h : OrdinaryFRT M) : OrdinaryFRT Mq := by
  classical
  rw [ordinaryFRT_iff_distinct] at h ⊢
  intro m
  -- the readings of the entries in `ℚ(ζ_N)`
  let M₀ : Matrix C C (cycField N) := fun x y => ⟨ι (M x y), mem_cycField hN (hroot x y)⟩
  have hM₀ : ∀ x y, M₀ x y ^ N = 1 := fun x y => Subtype.ext (by simpa [M₀] using hroot x y)
  have hmat : ∀ a : ℕ, (M.map (· ^ a)).map ι = (M₀.map (· ^ a)).map (cycField N).val.toRingHom := by
    intro a
    refine Matrix.ext fun u w => ?_
    simp only [Matrix.map_apply]
    show ι (M u w ^ a) = ((M₀ u w ^ a : cycField N) : ℂ)
    rw [map_pow]
    rfl
  have hmat1 : M.map ι = M₀.map (cycField N).val.toRingHom := by
    refine Matrix.ext fun u w => ?_
    simp only [Matrix.map_apply]
    rfl
  have hread : ∀ {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin m ⊕ V) E) (a : ℕ)
      (x : Fin m → C), ι (boundaryGraphValue G (fun _ => M.map (· ^ a)) (fun _ => 1) x) =
        ((boundaryGraphValue G (fun _ => M₀.map (· ^ a)) (fun _ => 1) x : cycField N) : ℂ) := by
    intro V E _ _ G a x
    have h1 : ((boundaryGraphValue G (fun _ => M₀.map (· ^ a)) (fun _ => 1) x : cycField N) : ℂ) =
        boundaryGraphValue G (fun _ => (M₀.map (· ^ a)).map (cycField N).val.toRingHom) (fun _ => 1) x :=
      (boundaryGraphValue_map G (M₀.map (· ^ a)) (cycField N).val.toRingHom x).symm
    rw [h1, ← boundaryGraphValue_map G (M.map (· ^ a)) ι x, hmat a]
  have hread1 : ∀ {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin m ⊕ V) E)
      (x : Fin m → C), ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) x) =
        ((boundaryGraphValue G (fun _ => M₀) (fun _ => 1) x : cycField N) : ℂ) := by
    intro V E _ _ G x
    have h1 : ((boundaryGraphValue G (fun _ => M₀) (fun _ => 1) x : cycField N) : ℂ) =
        boundaryGraphValue G (fun _ => M₀.map (cycField N).val.toRingHom) (fun _ => 1) x :=
      (boundaryGraphValue_map G M₀ (cycField N).val.toRingHom x).symm
    rw [h1, ← boundaryGraphValue_map G M ι x, hmat1]
  -- each marked tensor of the replica comes with a graph
  let α := {T : (Fin m → C') → K // T ∈ ordinaryMarkedTensors Mq m}
  have hgraph : ∀ T : α, ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin m ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) ∧ T.1 = boundaryGraphValue G (fun _ => Mq) (fun _ => 1) := by
    rintro ⟨T, V, E, hV, hE, G, hD, A, hA, rfl⟩
    have hA' : A = fun _ => Mq := funext fun e' => hA e'
    subst hA'
    exact ⟨V, E, hV, hE, G, hD, rfl⟩
  choose V E hV hE G hD hT using hgraph
  let o : α → (Fin m → C) → K := fun T => boundaryGraphValue (G T) (fun _ => M) (fun _ => 1)
  refine (finite_rays_of_determined o (fun T : α => T.1) (fun T₁ T₂ hray => ?_) ((h m).subset ?_)).subset ?_
  · -- the ray of a replica tensor is determined by the ray of its original
    have hprod : ∀ T : α, T.1 = fun X : Fin m → C' =>
        ∏ t, boundaryGraphValue (G T) (fun _ => M.map (· ^ lam t)) (fun _ => 1) (fun i => e (X i) t) := by
      intro T
      rw [hT T]
      funext X
      exact boundaryGraphValue_digitPowers (G T) e (fun t => M.map (· ^ lam t))
        (fun X Y => by simp only [hMq, Matrix.map_apply]) X
    rw [hprod T₁, hprod T₂]
    exact projectiveRay_digitProduct ι hd lam e
      (φ₁ := fun x => boundaryGraphValue (G T₁) (fun _ => M₀) (fun _ => 1) x)
      (φ₂ := fun x => boundaryGraphValue (G T₂) (fun _ => M₀) (fun _ => 1) x)
      (g₁ := fun t => boundaryGraphValue (G T₁) (fun _ => M.map (· ^ lam t)) (fun _ => 1))
      (g₂ := fun t => boundaryGraphValue (G T₂) (fun _ => M.map (· ^ lam t)) (fun _ => 1))
      (fun x => hread1 (G T₁) x) (fun x => hread1 (G T₂) x)
      (fun t x => by rw [hread (G T₁) (lam t) x, boundaryGraphValue_pow_twist hN (hlam t) (G T₁) M₀ hM₀ x])
      (fun t x => by rw [hread (G T₂) (lam t) x, boundaryGraphValue_pow_twist hN (hlam t) (G T₂) M₀ hM₀ x])
      hray
  · -- the originals are marked tensors of `M`
    rintro _ ⟨_, ⟨T, rfl⟩, rfl⟩
    exact ⟨o T, ⟨V T, E T, hV T, hE T, G T, hD T, fun _ => M, fun _ => rfl, rfl⟩, rfl⟩
  · -- every ray of a replica tensor is a ray of some `T`
    rintro _ ⟨T, hTm, rfl⟩
    exact ⟨T, ⟨⟨T, hTm⟩, rfl⟩, rfl⟩


/-- **Finite raw type of the mixed replica matrix** (for Theorem 43.9): the digit product of the powers `M^{∘λ_t}` on
`Fin (q ^ d)`, the colours numbered by their digits, has finite raw type with `M`. -/
theorem ordinaryFRT_replicaMatrix (ι : K →+* ℂ) (hN : 0 < N) (hd : 0 < d) {lam : Fin d → ℕ}
    (hlam : ∀ t, (lam t).Coprime N) {q : ℕ} {M : Matrix (Fin q) (Fin q) K} (hroot : ∀ x y, ι (M x y) ^ N = 1)
    (h : OrdinaryFRT M) : OrdinaryFRT (replicaMatrix d lam M) :=
  ordinaryFRT_of_digitPowers ι hN hd hlam (msDigits q d) hroot (fun _ _ => rfl) h

end FRT

/-! ### The Hadamard core of the digit powers -/

section Hadamard

/-- **A complex Hadamard matrix of order `n` is `√n` times a unitary matrix.** -/
theorem hadamard_iff_mem_unitary {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    H * H.conjTranspose = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ↔
      (show Matrix (Fin n) (Fin n) ℂ from fun x y => (Real.sqrt n : ℂ)⁻¹ * H x y) ∈
        unitary (Matrix (Fin n) (Fin n) ℂ) := by
  change _ ↔ Matrix.of (fun x y => (Real.sqrt n : ℂ)⁻¹ * H x y) ∈ Matrix.unitaryGroup (Fin n) ℂ
  rw [Matrix.mem_unitaryGroup_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  have hs : ((Real.sqrt n : ℂ)⁻¹) * star ((Real.sqrt n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have key : Matrix.of (fun x y => (Real.sqrt n : ℂ)⁻¹ * H x y) *
      star (Matrix.of (fun x y => (Real.sqrt n : ℂ)⁻¹ * H x y)) = (n : ℂ)⁻¹ • (H * H.conjTranspose) := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_apply, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hs]
    ring
  rw [key]
  constructor
  · intro h
    rw [h, smul_smul, inv_mul_cancel₀ hn', one_smul]
  · intro h
    have h2 := congrArg (fun A => (n : ℂ) • A) h
    simp only [smul_smul, mul_inv_cancel₀ hn', one_smul] at h2
    exact h2

/-- **The entrywise power of a complex Hadamard matrix with entries in `μ_N` is complex Hadamard** at an exponent
coprime to `N` (Section 41: each factor of `H_λ` has entries in `μ_h` and satisfies the image of `HH^*=qI`). -/
theorem hadamard_entrywise_pow {n N : ℕ} (hN : 0 < N) {a : ℕ} (ha : a.Coprime N) {H : Matrix (Fin n) (Fin n) ℂ}
    (hroot : ∀ x y, H x y ^ N = 1) (hH : H * H.conjTranspose = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    H.map (· ^ a) * (H.map (· ^ a)).conjTranspose = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  (hadamard_iff_mem_unitary _).2 (unitary_pow_of_unitary hN ha hroot ((hadamard_iff_mem_unitary H).1 hH))

end Hadamard

end SymPlGH.Decision.ReplicaDatum
