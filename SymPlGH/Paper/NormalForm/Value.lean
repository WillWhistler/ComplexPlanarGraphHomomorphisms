module

public import SymPlGH.Paper.NormalForm.Defs

/-!
# The value of a nonbipartite block in normal form

For a block `A` in normal form, admissible multiplicities `n` and every finite
multigraph `G` (loops, parallel edges and isolated vertices allowed),

  `Z_A(G) = λ^{|E|} ∏_v r(deg v) · Z_D(G) · ∏_j I(G, S_j; κ_j)`

with `D` the Hadamard part with multiplicities `n`, `S_j = {v : b_j(deg v) = 1}`
read off the degrees through the vectors `b(d)` of the sign law, and the local
factor `r(d)` the quotient `∑_k (ρ_k θ_{(0,a,k)})^d / ∑_k n_k θ_{(0,a,k)}^d` at
any index `a` whose profile at `d` is not zero (zero if there is none). This is
an identity: summing over the twins of a class at a vertex of degree `d` gives
a linear function of the profile, and the two laws make it `r(d)`, a sign
`(-1)^{b(d)·s}` and the corresponding sum of `D` (Theorem 4.1 and Lemma 4.2).
Neither the Hadamard condition nor the exclusions on the couplings nor the
reducedness of the magnitudes is used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K] {e m t : ℕ}

section Profiles

variable (θ : (Fin e → Fin 2) → Fin m → Fin t → K) (ρ : Fin t → K)

open Classical in
/-- A sum over the twins of a class of a weight that depends on the magnitude
is a linear function of the profile. -/
theorem sum_magnitudeWeight (g : K → K) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    ∑ k, g (ρ k) * θ s a k ^ d = ∑ r ∈ Finset.univ.image ρ, g r * phaseProfile θ ρ s a d r := by
  classical
  unfold phaseProfile
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (ρ k)]
  · rw [ite_eq_left rfl]
  · intro r _ hr
    rw [ite_eq_right (Ne.symm hr)]
  · intro h
    exact absurd (Finset.mem_image_of_mem ρ (Finset.mem_univ k)) h

/-- Proportional profiles give proportional sums of a magnitude weight. -/
theorem sum_magnitudeWeight_of_profile {s s' : Fin e → Fin 2} {a a' : Fin m} {d d' : ℕ} {μ : K}
    (h : phaseProfile θ ρ s a d = μ • phaseProfile θ ρ s' a' d') (g : K → K) :
    ∑ k, g (ρ k) * θ s a k ^ d = μ * ∑ k, g (ρ k) * θ s' a' k ^ d' := by
  rw [sum_magnitudeWeight, sum_magnitudeWeight, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

open Classical in
/-- A function of the twins that depends only on the magnitude, as a function
of the magnitude. -/
def magnitudeWeight (n : Fin t → ℕ) (r : K) : K :=
  if h : ∃ k, ρ k = r then (n (Classical.choose h) : K) else 0

theorem magnitudeWeight_apply {n : Fin t → ℕ} (hn : ∀ k l, ρ k = ρ l → n k = n l) (k : Fin t) :
    magnitudeWeight ρ n (ρ k) = n k := by
  have h : ∃ k', ρ k' = ρ k := ⟨k, rfl⟩
  unfold magnitudeWeight
  rw [dite_eq_left h, hn _ _ (Classical.choose_spec h)]

/-- The sum `∑_k n_k θ_{(s,a,k)}^d` that the Hadamard part gives at a class. -/
def partMoment (n : Fin t → ℕ) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) : K :=
  ∑ k, (n k : K) * θ s a k ^ d

theorem partMoment_of_profile {n : Fin t → ℕ} (hn : ∀ k l, ρ k = ρ l → n k = n l)
    {s s' : Fin e → Fin 2} {a a' : Fin m} {d d' : ℕ} {μ : K}
    (h : phaseProfile θ ρ s a d = μ • phaseProfile θ ρ s' a' d') :
    partMoment θ n s a d = μ * partMoment θ n s' a' d' := by
  unfold partMoment
  have e1 : ∀ s a d, ∑ k, (n k : K) * θ s a k ^ d = ∑ k, magnitudeWeight ρ n (ρ k) * θ s a k ^ d :=
    fun s a d => Finset.sum_congr rfl fun k _ => by rw [magnitudeWeight_apply ρ hn]
  rw [e1, e1]
  exact sum_magnitudeWeight_of_profile θ ρ h _

theorem twinSum_of_profile {s s' : Fin e → Fin 2} {a a' : Fin m} {d : ℕ} {μ : K}
    (h : phaseProfile θ ρ s a d = μ • phaseProfile θ ρ s' a' d) :
    ∑ k, (ρ k * θ s a k) ^ d = μ * ∑ k, (ρ k * θ s' a' k) ^ d := by
  simp only [mul_pow]
  exact sum_magnitudeWeight_of_profile θ ρ h (fun r => r ^ d)

open Classical in
/-- **The local factor** `r(d)`: the quotient
`∑_k (ρ_k θ_{(0,a,k)})^d / ∑_k n_k θ_{(0,a,k)}^d` at an index `a` whose profile
at degree `d` is not zero, and zero if every profile at `d` vanishes. -/
def profileFactor (n : Fin t → ℕ) (d : ℕ) : K :=
  if h : ∃ a, phaseProfile θ ρ 0 a d ≠ 0 then
    (∑ k, (ρ k * θ 0 (Classical.choose h) k) ^ d) / partMoment θ n 0 (Classical.choose h) d
  else 0

variable {θ ρ}

/-- Under the profile law, the profiles at one degree of the classes with bit
vector `0` are multiples of any one of them that is not zero. -/
theorem profileLaw_proportional (law : ProfileLaw θ ρ) {a₀ : Fin m} {d : ℕ}
    (h₀ : phaseProfile θ ρ 0 a₀ d ≠ 0) (a : Fin m) :
    ∃ μ : K, phaseProfile θ ρ 0 a d = μ • phaseProfile θ ρ 0 a₀ d := by
  obtain ⟨π, hπ⟩ := law d
  obtain ⟨ε, -, hε⟩ := hπ a
  obtain ⟨ε₀, -, hε₀⟩ := hπ a₀
  have hne : ε₀ ≠ 0 := by
    rintro rfl
    exact h₀ (by rw [hε₀, zero_smul])
  exact ⟨ε / ε₀, by rw [hε, hε₀, smul_smul, div_mul_cancel₀ _ hne]⟩

/-- The vector `b(d)` of the sign law at degree `d`. -/
def profileSignVector (sign : SignLaw θ ρ) (d : ℕ) : Fin e → Bool :=
  Classical.choose (sign d)

theorem profileSignVector_spec (sign : SignLaw θ ρ) (d : ℕ) (s : Fin e → Fin 2) (a : Fin m) :
    phaseProfile θ ρ s a d = signCharacter (K := K) (profileSignVector sign d) s •
      phaseProfile θ ρ 0 a d :=
  Classical.choose_spec (sign d) s a

/-- At the classes with bit vector `0`, the sum over the twins is the local
factor times the sum of the Hadamard part. -/
theorem twinSum_zero (law : ProfileLaw θ ρ) {n : Fin t → ℕ}
    (hn : AdmissibleMultiplicities θ ρ n) (a : Fin m) (d : ℕ) :
    ∑ k, (ρ k * θ 0 a k) ^ d = profileFactor θ ρ n d * partMoment θ n 0 a d := by
  by_cases hz : phaseProfile θ ρ 0 a d = 0
  · have h0 : phaseProfile θ ρ 0 a d = (0 : K) • phaseProfile θ ρ 0 a d := by
      rw [hz, smul_zero]
    rw [twinSum_of_profile θ ρ h0, partMoment_of_profile θ ρ hn.2.1 h0]
    ring
  · have h : ∃ a, phaseProfile θ ρ 0 a d ≠ 0 := ⟨a, hz⟩
    have h₀ := Classical.choose_spec h
    obtain ⟨μ, hμ⟩ := profileLaw_proportional law h₀ a
    have hP : partMoment θ n 0 (Classical.choose h) d ≠ 0 := hn.2.2 _ d h₀
    unfold profileFactor
    rw [dite_eq_left h, twinSum_of_profile θ ρ hμ, partMoment_of_profile θ ρ hn.2.1 hμ,
      div_mul_eq_mul_div, eq_div_iff hP]
    ring

/-- **The twin sums of a class** (Lemma 4.2): at every class `(s, a)` and
degree `d`, `∑_k (ρ_k θ_{(s,a,k)})^d = r(d) (-1)^{b(d)·s} ∑_k n_k θ_{(0,a,k)}^d`. -/
theorem twinSum_eq (law : ProfileLaw θ ρ) (sign : SignLaw θ ρ) {n : Fin t → ℕ}
    (hn : AdmissibleMultiplicities θ ρ n) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    ∑ k, (ρ k * θ s a k) ^ d =
      profileFactor θ ρ n d * partMoment θ n 0 a d * signCharacter
        (profileSignVector sign d) s := by
  rw [twinSum_of_profile θ ρ (profileSignVector_spec sign d s a), twinSum_zero law hn]
  ring

end Profiles

/-! ### Sums over colour types -/

theorem sum_filter_triple (f : (Fin e → Fin 2) × Fin m × Fin t → K) (a : Fin m)
    (s : Fin e → Fin 2) :
    ∑ p ∈ Finset.univ.filter (fun p : (Fin e → Fin 2) × Fin m × Fin t => p.2.1 = a ∧ p.1 = s), f p =
      ∑ k, f (s, a, k) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem sum_filter_copies {n : Fin t → ℕ} (f : Fin m → Fin t → K) (a : Fin m) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m × (Σ k : Fin t, Fin (n k)) => y.1 = a), f y.1 y.2.1 =
      ∑ k, (n k : K) * f a k := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  · intro b _ hb
    simp [hb]
  · simp

/-! ### The value formula -/

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

/-- The local factor `r(d)` of the form with multiplicities `n`. -/
def localFactor (n : Fin F.twins → ℕ) (d : ℕ) : K := profileFactor F.phase F.magnitude n d

/-- The vector `b(d) ∈ 𝔽₂^e` of the sign law, as a vector of booleans. -/
def signVector (d : ℕ) : Fin F.bits → Bool := profileSignVector F.signLaw d

/-- The entry formula read at the coordinates of two colours. -/
theorem entry_apply (x y : X) :
    A x y = F.scale * gridFactor F.coupling (F.colour x).1 (F.colour y).1 *
      F.hadamard (F.colour x).2.1 (F.colour y).2.1 * F.magnitude (F.colour x).2.2 *
      F.magnitude (F.colour y).2.2 * F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2 *
      F.phase (F.colour y).1 (F.colour y).2.1 (F.colour y).2.2 := by
  have h := F.entry (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2
    (F.colour y).1 (F.colour y).2.1 (F.colour y).2.2
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h

/-- **The value of a block in normal form** (Theorem 4.1 and Lemma 4.3). For
admissible multiplicities `n` and every finite multigraph `G`, the value of the
block is `λ^{|E|}`, times the local factor `r(deg v)` at every vertex, times the
value of the Hadamard part `D` with multiplicities `n` on the same graph,
times for every Ising bit `j` the Ising sum with coupling `κ_j` and a sign at
the vertices `v` with `b_j(deg v) = 1`. -/
theorem homSum_eq_core [Fintype X] {n : Fin F.twins → ℕ} (hn : F.Admissible n) {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E) :
    homSum G A = F.scale ^ Fintype.card E * (∏ v, F.localFactor n (G.degree v)) *
      homSum G (F.hadamardPart n) *
      ∏ j, siteInsertedIsingSum G (fun _ => F.coupling j)
        (fun v => F.signVector (G.degree v) j) := by
  let T := (Fin F.bits → Fin 2) × Fin F.order × Fin F.twins
  let φ : T → K := fun p => F.magnitude p.2.2 * F.phase p.1 p.2.1 p.2.2
  have h1 : homSum G A = ∑ σ : V → T, ∏ ε, F.scale * φ (σ (G.src ε)) * φ (σ (G.dst ε)) *
      F.hadamard (σ (G.src ε)).2.1 (σ (G.dst ε)).2.1 *
      gridFactor F.coupling (σ (G.src ε)).1 (σ (G.dst ε)).1 := by
    unfold homSum
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) F.colour) _ _ fun σ => ?_
    refine Finset.prod_congr rfl fun ε _ => ?_
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply,
      id_eq, F.entry_apply, φ]
    ring
  have h2 := gridSum_factor (K := K) G (C := fun _ => T) (fun _ p => p.2.1) (fun _ p => p.1)
    (fun _ p => φ p) F.scale F.hadamard F.coupling
    (fun _ a l => F.localFactor n l * partMoment F.phase n 0 a l) (fun _ l => F.signVector l)
    (fun _ a l s =>
      (sum_filter_triple (fun p => φ p ^ l) a s).trans (twinSum_eq F.profileLaw F.signLaw hn s a l))
  have h3 : homSum G (F.hadamardPart n) =
      ∑ a : V → Fin F.order, (∏ ε, 1 * F.hadamard (a (G.src ε)) (a (G.dst ε))) *
        ∏ v, partMoment F.phase n 0 (a v) (G.degree v) := by
    have h := coreSum_eq (K := K) G (C := fun _ => F.PartColour n) (fun _ y => y.1)
      (fun _ y => F.phase 0 y.1 y.2.1) 1 F.hadamard
      (fun _ a l => partMoment F.phase n 0 a l)
      (fun _ a l => sum_filter_copies (fun a k => F.phase 0 a k ^ l) a)
    refine Eq.trans ?_ h
    unfold homSum hadamardPart
    simp only [one_mul]
  rw [h1]
  refine h2.trans ?_
  rw [h3]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, one_mul]
  ring

end NormalForm

end SymPlGH.Paper
