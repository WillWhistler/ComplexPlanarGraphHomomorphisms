module

public import SymPlGH.Decision.Replica
public import SymPlGH.Decision.Arithmetic.MixedTest
public import SymPlGH.Problem.Binary.BinaryFiniteType

/-!
# The mixed replica: digit readings, head and tail

Section 41, the synchronised power: with the ordered list `λ` of digit exponents, the replica of a table `f`
over `K = ℚ(ζ_N)` is `R_λ(f)(x_1,…,x_d) = ∏_i σ_{λ_i}(f(x_i))`, and for two assignments `x, y` of the entire same
boundary the test is `L_{x,y}(T) = T(x,…,x,y) - T(y,…,y,x)`, the distinguished embedding being last in both
terms.

* `digitReplica read w = ∏ i, read i (w i)`: the product of digit readings; the synchronized replica of identical
  copies is the case of one reading (`replica_eq_digitReplica`).
* `replicaHead p x y`: `x` on the first `p` digits and `y` on the last; `replicaTail p x y := replicaHead p y x`.
  The head and tail values split off the last factor (`digitReplica_replicaHead`, `digitReplica_replicaTail`).
* `headTail_of_span`: tests at coordinates read by a linear map pass on the span of the passing vectors.
* `mixedReplica N λ f`: the replica of a table with values in `ℚ(ζ_N)`, read in `ℂ`. At a head tuple it reads the
  head value of the scalar test (`mixedReplica_replicaHead`), so with `DetectsTorsion N λ` the test passes exactly on
  tables with torsion ratios (`mixedReplica_pass`, `hasTorsionRatios_of_mixedReplica`).
* `mixedReplica_mul_left` (a field multiplier comes out as the product of its twists), `star_mixedReplica`
  (conjugation commutes with the digit twists), `mixedReplica_rev` (reversing the digits with the exponents).
* Torsion ratios pass between a field table, its complex reading and nonzero multiples of it
  (`hasTorsionRatios_coe_iff`, `hasTorsionRatios_of_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Replica

open SymPlGH.Decision.Arithmetic SymPlGH

/-! ### Digit readings -/

section Digits

variable {X Y K : Type*}

/-- **The product of digit readings** (Lemma 41.2): at a tuple of `d` assignments, the product over the digits
of the reading of digit `i` at its assignment. -/
def digitReplica [CommMonoid K] {d : ℕ} (read : Fin d → X → K) (w : Fin d → X) : K :=
  ∏ i, read i (w i)

/-- **The head tuple** `(x, …, x, y)` of `p + 1` digits: `x` on the first `p` digits and `y` on the last, the
distinguished digit. -/
def replicaHead (p : ℕ) (x y : X) : Fin (p + 1) → X := fun i => if (i : ℕ) < p then x else y

/-- **The tail tuple** `(y, …, y, x)`: the head tuple with the two assignments exchanged. -/
def replicaTail (p : ℕ) (x y : X) : Fin (p + 1) → X := replicaHead p y x

/-- The replica tail of `x, y` is the replica head of `y, x`. -/
theorem replicaTail_eq (p : ℕ) (x y : X) : replicaTail p x y = replicaHead p y x := rfl

/-- The replica head is `x` at every coordinate before the last. -/
@[simp] theorem replicaHead_castSucc (p : ℕ) (x y : X) (i : Fin p) : replicaHead p x y i.castSucc = x := by
  simp [replicaHead]

/-- The replica head is `y` at the last coordinate. -/
@[simp] theorem replicaHead_last (p : ℕ) (x y : X) : replicaHead p x y (Fin.last p) = y := by
  simp [replicaHead]

/-- A map applied digitwise to a head tuple gives the head tuple of the images. -/
theorem replicaHead_comp (p : ℕ) (g : X → Y) (x y : X) :
    (fun i => g (replicaHead p x y i)) = replicaHead p (g x) (g y) := by
  funext i
  simp only [replicaHead]
  split_ifs <;> rfl

/-- Applying `g` to a replica tail is the replica tail of the images. -/
theorem replicaTail_comp (p : ℕ) (g : X → Y) (x y : X) :
    (fun i => g (replicaTail p x y i)) = replicaTail p (g x) (g y) :=
  replicaHead_comp p g y x

/-- **The head value splits off the last factor.** -/
theorem digitReplica_replicaHead [CommMonoid K] {p : ℕ} (read : Fin (p + 1) → X → K) (x y : X) :
    digitReplica read (replicaHead p x y) = (∏ i : Fin p, read i.castSucc x) * read (Fin.last p) y := by
  rw [digitReplica, Fin.prod_univ_castSucc]
  simp

variable (K) in
/-- **The linear test** `L_{x,y}(T) = T(head) - T(tail)` (Theorem 41.3). -/
def headTailFunctional [CommRing K] (p : ℕ) (x y : X) : ((Fin (p + 1) → X) → K) →ₗ[K] K :=
  LinearMap.proj (R := K) (φ := fun _ => K) (replicaHead p x y) -
    LinearMap.proj (R := K) (φ := fun _ => K) (replicaTail p x y)

/-- The head-tail functional is the value at the head minus the value at the tail. -/
theorem headTailFunctional_apply [CommRing K] (p : ℕ) (x y : X) (T : (Fin (p + 1) → X) → K) :
    headTailFunctional K p x y T = T (replicaHead p x y) - T (replicaTail p x y) := rfl

/-- **Tests on a spanning set pass on the span**, at coordinates read by a linear map. -/
theorem headTail_of_span [CommRing K] {V : Type*} [AddCommGroup V] [Module K V] (p : ℕ)
    (rd : V →ₗ[K] ((Fin (p + 1) → X) → K)) {T : Set V}
    (hT : ∀ v ∈ T, ∀ x y, rd v (replicaHead p x y) = rd v (replicaTail p x y)) {F : V}
    (hF : F ∈ Submodule.span K T) (x y : X) : rd F (replicaHead p x y) = rd F (replicaTail p x y) := by
  have hle : Submodule.span K T ≤ LinearMap.ker ((headTailFunctional K p x y).comp rd) :=
    Submodule.span_le.2 fun v hv => by
      show headTailFunctional K p x y (rd v) = 0
      rw [headTailFunctional_apply, hT v hv x y, sub_self]
  have h0 : headTailFunctional K p x y (rd F) = 0 := hle hF
  rw [headTailFunctional_apply] at h0
  exact sub_eq_zero.1 h0

end Digits

/-! ### Torsion ratios of readings and multiples -/

section Torsion

variable {I : Type*}

/-- **Torsion ratios pass to nonzero multiples.** -/
theorem hasTorsionRatios_of_mul {K : Type*} [Field K] {τ σ : I → K} {κ : K} (hκ : κ ≠ 0)
    (h : ∀ x, τ x = κ * σ x) (hσ : HasTorsionRatios σ) : HasTorsionRatios τ := by
  intro a b ha hb
  have ha' : σ a ≠ 0 := fun h0 => ha (by rw [h, h0, mul_zero])
  have hb' : σ b ≠ 0 := fun h0 => hb (by rw [h, h0, mul_zero])
  rw [h, h, mul_div_mul_left _ _ hκ]
  exact hσ a b ha' hb'

/-- **Torsion ratios through an injective ring map.** -/
theorem hasTorsionRatios_map_iff {K L : Type*} [Field K] [Field L] (e : K →+* L) (f : I → K) :
    HasTorsionRatios (fun x => e (f x)) ↔ HasTorsionRatios f := by
  constructor
  · intro h a b ha hb
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (h a b ((map_ne_zero e).mpr ha) ((map_ne_zero e).mpr hb))
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, e.injective ?_⟩
    rw [map_pow, map_div₀, hpow, map_one]
  · intro h a b ha hb
    have ha' : f a ≠ 0 := fun h0 => ha (by simp only [h0, map_zero])
    have hb' : f b ≠ 0 := fun h0 => hb (by simp only [h0, map_zero])
    show IsOfFinOrder (e (f a) / e (f b))
    rw [← map_div₀]
    exact e.toMonoidHom.isOfFinOrder (h a b ha' hb')

variable {N : ℕ}

/-- **A field table and its complex reading have the same torsion ratios.** -/
theorem hasTorsionRatios_coe_iff (f : I → cycField N) :
    HasTorsionRatios (fun x => (f x : ℂ)) ↔ HasTorsionRatios f :=
  hasTorsionRatios_map_iff (cycField N).val.toRingHom f

/-- A complex table that is a nonzero multiple of the reading of a field table with torsion ratios has torsion
ratios. -/
theorem hasTorsionRatios_of_fieldRep {τ : I → ℂ} {f : I → cycField N} {κ : ℂ} (hκ : κ ≠ 0)
    (h : ∀ x, τ x = κ * (f x : ℂ)) (hf : HasTorsionRatios f) : HasTorsionRatios τ :=
  hasTorsionRatios_of_mul hκ h ((hasTorsionRatios_coe_iff f).2 hf)

/-- A field table whose reading is a nonzero multiple of a complex table with torsion ratios has torsion ratios. -/
theorem hasTorsionRatios_fieldRep_of {τ : I → ℂ} {f : I → cycField N} {κ : ℂ} (hκ : κ ≠ 0)
    (h : ∀ x, (f x : ℂ) = κ * τ x) (hτ : HasTorsionRatios τ) : HasTorsionRatios f :=
  (hasTorsionRatios_coe_iff f).1 (hasTorsionRatios_of_mul hκ h hτ)

end Torsion

/-! ### The mixed replica of a field table -/

section Mixed

variable {N : ℕ} {X : Type*}

/-- **The mixed replica** of a table with values in `ℚ(ζ_N)` at the digit exponents `λ` (Section 41,
`R_λ(f)(x_1,…,x_d) = ∏_i σ_{λ_i}(f(x_i))`), read in `ℂ`. -/
def mixedReplica (N : ℕ) {d : ℕ} (lam : Fin d → ℕ) (f : X → cycField N) (w : Fin d → X) : ℂ :=
  digitReplica (fun i x => ((cycTwist N (lam i) (f x) : cycField N) : ℂ)) w

/-- The mixed replica of `f` at a tuple is the product of the twisted values of `f` at its entries. -/
theorem mixedReplica_apply {d : ℕ} (lam : Fin d → ℕ) (f : X → cycField N) (w : Fin d → X) :
    mixedReplica N lam f w = ∏ i, ((cycTwist N (lam i) (f (w i)) : cycField N) : ℂ) := rfl

/-- **The mixed replica at a head tuple** is the head value of the scalar test. -/
theorem mixedReplica_replicaHead {p : ℕ} (lam : Fin (p + 1) → ℕ) (f : X → cycField N) (x y : X) :
    mixedReplica N lam f (replicaHead p x y) = (mixedHead N lam (f x) (f y) : ℂ) := by
  rw [mixedReplica, digitReplica_replicaHead, mixedHead]
  simp

/-- **The mixed replica at a tail tuple** is the head value at the exchanged pair. -/
theorem mixedReplica_replicaTail {p : ℕ} (lam : Fin (p + 1) → ℕ) (f : X → cycField N) (x y : X) :
    mixedReplica N lam f (replicaTail p x y) = (mixedHead N lam (f y) (f x) : ℂ) :=
  mixedReplica_replicaHead lam f y x

/-- **The test on a mixed replica** (Lemma 41.2): at the digit exponents of a test detecting torsion, the
head and tail values agree exactly on the axes and at the pairs with a torsion ratio. -/
theorem mixedReplica_head_tail_iff {p : ℕ} {lam : Fin (p + 1) → ℕ} (hlam : DetectsTorsion N lam)
    (f : X → cycField N) (x y : X) :
    mixedReplica N lam f (replicaHead p x y) = mixedReplica N lam f (replicaTail p x y) ↔
      f x = 0 ∨ f y = 0 ∨ IsOfFinOrder (f x / f y) := by
  rw [mixedReplica_replicaHead, mixedReplica_replicaTail, ← hlam]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- **A table with torsion ratios passes the test.** -/
theorem mixedReplica_pass {p : ℕ} {lam : Fin (p + 1) → ℕ} (hlam : DetectsTorsion N lam) {f : X → cycField N}
    (hf : HasTorsionRatios f) (x y : X) :
    mixedReplica N lam f (replicaHead p x y) = mixedReplica N lam f (replicaTail p x y) := by
  rw [mixedReplica_head_tail_iff hlam]
  by_cases hx : f x = 0
  · exact Or.inl hx
  by_cases hy : f y = 0
  · exact Or.inr (Or.inl hy)
  exact Or.inr (Or.inr (hf x y hx hy))

/-- **Passing all tests gives torsion ratios** (Theorem 41.3 and Lemma 41.1: all tests vanish on the
replica of a diagram
exactly when its original table is flat). -/
theorem hasTorsionRatios_of_mixedReplica {p : ℕ} {lam : Fin (p + 1) → ℕ} (hlam : DetectsTorsion N lam)
    {f : X → cycField N}
    (h : ∀ x y, mixedReplica N lam f (replicaHead p x y) = mixedReplica N lam f (replicaTail p x y)) :
    HasTorsionRatios f := by
  intro x y hx hy
  rcases (mixedReplica_head_tail_iff hlam f x y).1 (h x y) with h0 | h0 | h0
  · exact absurd h0 hx
  · exact absurd h0 hy
  · exact h0

/-- The mixed replica of the zero table is zero at a positive number of digits. -/
theorem mixedReplica_zero {d : ℕ} (hd : 0 < d) (lam : Fin d → ℕ) :
    mixedReplica N lam (0 : X → cycField N) = 0 := by
  funext w
  rw [mixedReplica_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp)

/-- **A field multiplier comes out as the product of its twists** (Lemma 41.2: if two nonzero `K`-tables are
proportional, their multiplier belongs to `K`, as one nonzero coordinate shows, and
`R_λ(cf)=(∏_i σ_{λ_i}(c)) R_λ(f)`). -/
theorem mixedReplica_mul_left {d : ℕ} (lam : Fin d → ℕ) (μ : cycField N) (f : X → cycField N) :
    mixedReplica N lam (fun x => μ * f x) =
      (∏ i, ((cycTwist N (lam i) μ : cycField N) : ℂ)) • mixedReplica N lam f := by
  funext w
  simp only [mixedReplica_apply, Pi.smul_apply, smul_eq_mul, map_mul, IntermediateField.coe_mul,
    Finset.prod_mul_distrib]

/-- **Conjugation commutes with the digit twists** (Section 41: the embeddings commute with conjugation). -/
theorem star_mixedReplica (hN : 0 < N) {d : ℕ} {lam : Fin d → ℕ} (hlam : ∀ i, (lam i).Coprime N)
    (f : X → cycField N) (w : Fin d → X) :
    star (mixedReplica N lam f w) = mixedReplica N lam (fun x => cycConj N (f x)) w := by
  simp only [mixedReplica_apply, star_prod, cycTwist_cycConj hN (hlam _), coe_cycConj hN]

/-- **Reversing the digits with the exponents** (Section 41, numbering the colours:
`R_{λ∘ρ}(f)(x_{ρ(1)},…,x_{ρ(d)}) = R_λ(f)(x_1,…,x_d)`). -/
theorem mixedReplica_rev {d : ℕ} (lam : Fin d → ℕ) (f : X → cycField N) (W : Fin d → X) :
    mixedReplica N (fun i => lam (Fin.rev i)) f (fun i => W (Fin.rev i)) = mixedReplica N lam f W :=
  reverseRead (fun i x => ((cycTwist N (lam i) (f x) : cycField N) : ℂ)) W

end Mixed

end SymPlGH.Decision.Replica
