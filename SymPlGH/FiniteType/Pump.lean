module

public import SymPlGH.FiniteType.PumpArrays
public import SymPlGH.FiniteType.Neutral

/-!
# The pump alternative at the caps of a comparison

See Lemma 26.4 in a bounded-power form, for the two readings `B`, `D`
of Lemma 7.9 at a cap (`readB`, `readD` of `SymPlGH.FiniteType.Overlap`),
and its use in Theorem 26.7.

* `S46Unaries X`: the unary tests at the cap of `X`: row
  sums, column sums and squared row norms of `B`, and the row sums of
  `D^{∘k}` for `1 ≤ k ≤ q`, all with torsion ratios.
* `gramB X = B Bᵗ` and `schurD X = D ∘ D̄`, as real matrices; these are
  the two candidates for a pump, unnormalized as in Theorem 26.7.
* `ratiosIn_of_noPump`: if neither is a pump and `D` is realized over a
  field `K` up to a complex scalar, both readings have all ratios of
  nonzero entries in `complexRoots ι`, the input of
  `capFactor_mem_factorSet`.
* `capFactor_mem_factorSet_or_pump`, `flatReadings_or_pump`,
  `finite_rays_or_pump`: the alternative of Theorem 26.7 at one cap, along
  the chain of caps of one comparison, and for a set of word tensors.
  The pump side names the cap and records whether `B Bᵗ` or `D ∘ D̄`
  supplies the pump.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open SymPlGH
open scoped ComplexConjugate BigOperators Matrix

section Readings

variable {C : Type} [Fintype C]

/-- The first reading `B` of Lemma 7.9 as a real array. -/
def readBre {m : ℕ} (X : Disk C (m + 1)) : Matrix C C ℝ :=
  Matrix.of fun x y => ∑ a, ∑ b, Complex.normSq (X (Fin.snoc a x) (Fin.snoc b y))

/-- The `B` readout is real. -/
theorem readB_eq_readBre {m : ℕ} (X : Disk C (m + 1)) (x y : C) :
    readB X x y = (readBre X x y : ℂ) := readB_apply_real X x y

/-- The real `B` readout is nonnegative. -/
theorem readBre_nonneg {m : ℕ} (X : Disk C (m + 1)) (x y : C) : 0 ≤ readBre X x y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- The Gram vectors of the second reading: `D(x,x') = ⟨v_x, v_{x'}⟩`. -/
def dvec {m : ℕ} (X : Disk C (m + 1)) (x : C) : (Fin m → C) × (Fin m → C) → ℂ :=
  fun p => X (Fin.snoc p.1 x) (Fin.snoc p.2 x)

/-- The D reading is the Gram matrix of the disk vectors. -/
theorem readD_eq_gram {m : ℕ} (X : Disk C (m + 1)) : readD X = gram (dvec X) := by
  ext x y
  simp only [readD, gram, cdot, dvec, Matrix.of_apply, Fintype.sum_prod_type]

/-- The squared norm of a disk vector is the diagonal reading. -/
theorem sqNorm_dvec {m : ℕ} (X : Disk C (m + 1)) (x : C) :
    sqNorm (dvec X x) = readBre X x x := by
  simp only [sqNorm, dvec, readBre, Matrix.of_apply, Fintype.sum_prod_type]

/-- The first pump candidate `B Bᵗ` (Lemma 26.4). -/
def gramB {m : ℕ} (X : Disk C (m + 1)) : Matrix C C ℝ := readBre X * (readBre X)ᵀ

/-- The second pump candidate `D ∘ D̄` (Lemma 26.4). -/
def schurD {m : ℕ} (X : Disk C (m + 1)) : Matrix C C ℝ :=
  Matrix.of fun x y => Complex.normSq (readD X x y)

/-- The D Schur product is the Schur product of the disk vectors. -/
theorem schurD_eq_schur {m : ℕ} (X : Disk C (m + 1)) : schurD X = schur (dvec X) := by
  ext x y
  simp only [schurD, schur, Matrix.of_apply, readD_eq_gram]

/-- The unary tests of Lemma 26.4 at the cap of `X`, with `q = card C`. -/
structure S46Unaries {m : ℕ} (X : Disk C (m + 1)) : Prop where
  rowB : HasTorsionRatios fun x => ∑ y, readB X x y
  colB : HasTorsionRatios fun y => ∑ x, readB X x y
  sqRowB : HasTorsionRatios fun x => ∑ y, readB X x y ^ 2
  powD : ∀ k, 0 < k → k ≤ Fintype.card C → HasTorsionRatios fun x => ∑ y, readD X x y ^ k

variable [DecidableEq C]

/-- **(for Lemma 26.4), the `B` half.** Without a pump in `B Bᵗ` the first
reading is uniform on its support. -/
theorem readBre_uniform_of_noPump {m : ℕ} (X : Disk C (m + 1)) (hu : S46Unaries X)
    (hB : ¬ IsPump (gramB X)) :
    ∃ β > 0, ∀ x y, readBre X x y = 0 ∨ readBre X x y = β := by
  have rows : (fun x => ((∑ y, readBre X x y : ℝ) : ℂ)) = fun x => ∑ y, readB X x y := by
    funext x
    simp only [readB_eq_readBre, Complex.ofReal_sum]
  have cols : (fun y => ((∑ x, readBre X x y : ℝ) : ℂ)) = fun y => ∑ x, readB X x y := by
    funext y
    simp only [readB_eq_readBre, Complex.ofReal_sum]
  have sqRows : (fun x => ((∑ y, readBre X x y ^ 2 : ℝ) : ℂ)) =
      fun x => ∑ y, readB X x y ^ 2 := by
    funext x
    simp only [readB_eq_readBre, Complex.ofReal_sum, Complex.ofReal_pow]
  apply exists_uniform_of_noPump (readBre X) (readBre_nonneg X)
  · exact hasTorsionRatios_real_of_complex _ (by rw [rows]; exact hu.rowB)
  · exact hasTorsionRatios_real_of_complex _ (by rw [cols]; exact hu.colB)
  · exact hasTorsionRatios_real_of_complex _ (by rw [sqRows]; exact hu.sqRowB)
  · exact hB

/-- **(for Lemma 26.4), both halves.** Without a pump in `B Bᵗ` or `D ∘ D̄`, the
nonzero entries of `B` are equal and all ratios of nonzero entries of
`D` are roots of unity. -/
theorem readings_torsion_of_noPump {m : ℕ} (X : Disk C (m + 1)) (hu : S46Unaries X)
    (hB : ¬ IsPump (gramB X)) (hD : ¬ IsPump (schurD X)) :
    (∀ x y x' y', readB X x y ≠ 0 → readB X x' y' ≠ 0 → readB X x y / readB X x' y' = 1) ∧
      (∀ x y x' y', readD X x y ≠ 0 → readD X x' y' ≠ 0 →
        IsOfFinOrder (readD X x y / readD X x' y')) := by
  obtain ⟨β, hβ, hunif⟩ := readBre_uniform_of_noPump X hu hB
  refine ⟨fun x y x' y' h h' => ?_, fun x y x' y' h h' => ?_⟩
  · rw [readB_eq_readBre] at h h' ⊢
    rw [readB_eq_readBre]
    have e1 := (hunif x y).resolve_left (fun e => h (by rw [e, Complex.ofReal_zero]))
    have e2 := (hunif x' y').resolve_left (fun e => h' (by rw [e, Complex.ofReal_zero]))
    rw [e1, e2]
    exact div_self (Complex.ofReal_ne_zero.mpr hβ.ne')
  · rw [readD_eq_gram] at h h' ⊢
    apply gram_ratio_isOfFinOrder_of_noPump (dvec X) β hβ
    · intro z
      rw [sqNorm_dvec]
      exact hunif z z
    · rw [← schurD_eq_schur]
      exact hD
    · intro k hk hkq
      have := hu.powD k hk hkq
      rwa [readD_eq_gram] at this
    · exact h
    · exact h'

/-- One is a complex root. -/
theorem one_mem_complexRoots {K : Type} [Field K] (ι : K →+* ℂ) : (1 : ℂ) ∈ complexRoots ι :=
  ⟨1, ⟨1, one_pos, one_pow 1⟩, map_one ι⟩

/-- Every complex root has finite order. -/
theorem complexRoots_isOfFinOrder {K : Type} [Field K] (ι : K →+* ℂ) :
    ∀ u ∈ complexRoots ι, IsOfFinOrder u := by
  rintro _ ⟨z, ⟨n, hn, hz⟩, rfl⟩
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hz, map_one]⟩

omit [Fintype C] [DecidableEq C] in
/-- Torsion ratios of an array realized over `K` up to a complex scalar
lie in `complexRoots ι`. -/
theorem ratiosIn_complexRoots_of_torsion {K : Type} [Field K] (ι : K →+* ℂ)
    (Ex : Set (Matrix C C K)) (T : Matrix C C ℂ) (hT : RealizedBy ι Ex T)
    (htor : ∀ x y x' y', T x y ≠ 0 → T x' y' ≠ 0 → IsOfFinOrder (T x y / T x' y')) :
    RatiosIn (complexRoots ι) T := by
  obtain ⟨t, _, c, rfl⟩ := hT
  intro x y x' y' h1 h2
  have h := htor x y x' y' h1 h2
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h1 h2 h ⊢
  have hc : c ≠ 0 := left_ne_zero_of_mul h1
  have ht1 : t x y ≠ 0 := fun e => h1 (by rw [e, map_zero, mul_zero])
  have ht2 : t x' y' ≠ 0 := fun e => h2 (by rw [e, map_zero, mul_zero])
  have he : c * ι (t x y) / (c * ι (t x' y')) = ι (t x y / t x' y') := by
    rw [map_div₀]
    have : ι (t x' y') ≠ 0 := (map_ne_zero ι).mpr ht2
    field_simp
  rw [he] at h ⊢
  obtain ⟨n, hn, hp⟩ := h.exists_pow_eq_one
  refine ⟨t x y / t x' y', ⟨n, hn, ι.injective ?_⟩, rfl⟩
  rw [map_pow, hp, map_one]

/-- **(for Lemma 26.4) in the form consumed by `capFactor_mem_factorSet`.** If
`D` is realized over `K` up to a complex scalar, the unary tests pass
and neither `B Bᵗ` nor `D ∘ D̄` is a pump, then both readings have all
ratios of nonzero entries in `complexRoots ι`. No field condition on
`B` is needed. -/
theorem ratiosIn_of_noPump {K : Type} [Field K] (ι : K →+* ℂ) (Ex : Set (Matrix C C K))
    {m : ℕ} (X : Disk C (m + 1)) (hu : S46Unaries X) (hDK : RealizedBy ι Ex (readD X))
    (hB : ¬ IsPump (gramB X)) (hD : ¬ IsPump (schurD X)) :
    RatiosIn (complexRoots ι) (readB X) ∧ RatiosIn (complexRoots ι) (readD X) := by
  obtain ⟨hBr, hDr⟩ := readings_torsion_of_noPump X hu hB hD
  refine ⟨fun x y x' y' h h' => ?_, ratiosIn_complexRoots_of_torsion ι Ex _ hDK hDr⟩
  rw [hBr x y x' y' h h']
  exact one_mem_complexRoots ι

/-- **The cap factor or a pump** (Lemma 26.4 with S4.5; Theorem 26.7 at one
cap). At a nonzero disk whose second reading is realized over `K` and
whose unary tests pass, either the factor of the last cap lies in the
finite set `factorSet C (complexRoots ι)`, or `B Bᵗ` is a pump, or
`D ∘ D̄` is a pump. -/
theorem capFactor_mem_factorSet_or_pump_core {K : Type} [Field K] (ι : K →+* ℂ)
    (Ex : Set (Matrix C C K)) {m : ℕ} (X : Disk C (m + 1)) (hX : diskNorm X ≠ 0)
    (hu : S46Unaries X) (hDK : RealizedBy ι Ex (readD X)) :
    diskNorm (capLast X) / diskNorm X ∈ factorSet C (complexRoots ι) ∨
      IsPump (gramB X) ∨ IsPump (schurD X) := by
  by_cases hB : IsPump (gramB X)
  · exact Or.inr (Or.inl hB)
  by_cases hD : IsPump (schurD X)
  · exact Or.inr (Or.inr hD)
  obtain ⟨hBr, hDr⟩ := ratiosIn_of_noPump ι Ex X hu hDK hB hD
  exact Or.inl (capFactor_mem_factorSet _ (complexRoots_isOfFinOrder ι) X hX hBr hDr)

end Readings

section Chain

variable {C : Type} [Fintype C]

/-- A property of the disk before each of the `m` caps of the chain,
required where that disk is nonzero. -/
def AtCaps (P : (m : ℕ) → Disk C (m + 1) → Prop) : (m : ℕ) → Disk C m → Prop
  | 0, _ => True
  | m + 1, X => (diskNorm X ≠ 0 → P m X) ∧ AtCaps P m (capLast X)

/-- Some cap of the chain has a nonzero disk with property `P`. -/
def SomeCap (P : (m : ℕ) → Disk C (m + 1) → Prop) : (m : ℕ) → Disk C m → Prop
  | 0, _ => False
  | m + 1, X => (diskNorm X ≠ 0 ∧ P m X) ∨ SomeCap P m (capLast X)

/-- A pump at a cap, recording which matrix supplies it. -/
def PumpAt (m : ℕ) (X : Disk C (m + 1)) : Prop :=
  letI := Classical.decEq C
  IsPump (gramB X) ∨ IsPump (schurD X)

/-- **Flat readings or a pump along one comparison** (Theorem 26.7). If at
every cap the second reading is realized over `K` and the unary tests
pass, then either both readings are flat over `complexRoots ι` at every
cap, or some nonzero cap has a pump in `B Bᵗ` or `D ∘ D̄`. -/
theorem flatReadings_or_pump {K : Type} [Field K] (ι : K →+* ℂ) (Ex : Set (Matrix C C K)) :
    ∀ (m : ℕ) (Y : Disk C m), ReadingsIn (RealizedBy ι Ex) m Y →
      AtCaps (fun _ Z => S46Unaries Z) m Y →
      FlatReadings (complexRoots ι) m Y ∨ SomeCap PumpAt m Y
  | 0, _, _, _ => Or.inl trivial
  | m + 1, Y, ⟨hR, hRrest⟩, ⟨hU, hUrest⟩ => by
    classical
    rcases flatReadings_or_pump ι Ex m (capLast Y) hRrest hUrest with hflat | hpump
    · by_cases hcur : diskNorm Y ≠ 0 ∧ PumpAt m Y
      · exact Or.inr (Or.inl hcur)
      · refine Or.inl ⟨fun hY => ?_, hflat⟩
        have hnp : ¬ (IsPump (gramB Y) ∨ IsPump (schurD Y)) := by
          intro h
          apply hcur
          refine ⟨hY, ?_⟩
          unfold PumpAt
          convert h
        push Not at hnp
        exact ratiosIn_of_noPump ι Ex Y (hU hY) (hR hY).2 hnp.1 hnp.2
    · exact Or.inr (Or.inr hpump)

/-- **Finitely many rays or a pump** (Theorem 26.5, from Lemmas 7.10 and 26.4). At a word of length
`w` over a number field `K`, if
at every cap of every comparison of two tensors of `S` the readings are
realized over `K` and the unary tests pass, then either `S` has finitely
many rays, at most `(1 + (2^(q^2) (1 + |U|)^(q^2))^w)^((q^w)^2)` with
`U = complexRoots ι`, or some comparison has a cap with a pump in `B Bᵗ`
or `D ∘ D̄`. -/
theorem finite_rays_or_pump {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (Ex : Set (Matrix C C K)) {w : ℕ} (S : Set ((Fin w → C) → ℂ))
    (readings : ∀ F ∈ S, ∀ G ∈ S, ReadingsIn (RealizedBy ι Ex) w (pairDisk F G))
    (unaries : ∀ F ∈ S, ∀ G ∈ S, AtCaps (fun _ Z => S46Unaries Z) w (pairDisk F G)) :
    ((projectiveRay ℂ '' S).Finite ∧
      (projectiveRay ℂ '' S).ncard ≤
        (1 + (2 ^ (Fintype.card C ^ 2) * (1 + (complexRoots ι).ncard) ^ (Fintype.card C ^ 2)) ^
          w) ^ ((Fintype.card C ^ w) ^ 2)) ∨
      ∃ F ∈ S, ∃ G ∈ S, SomeCap PumpAt w (pairDisk F G) := by
  by_cases hp : ∃ F ∈ S, ∃ G ∈ S, SomeCap PumpAt w (pairDisk F G)
  · exact Or.inr hp
  · push Not at hp
    left
    have hU : (complexRoots ι).Finite :=
      (SymPlGH.Problem.finite_roots_of_unity_in_number_field K).image ι
    apply finite_rays_of_flatReadings S (complexRoots ι) hU (complexRoots_isOfFinOrder ι)
    intro F hF G hG
    rcases flatReadings_or_pump ι Ex w _ (readings F hF G hG) (unaries F hF G hG) with h | h
    · exact h
    · exact absurd h (hp F hF G hG)

end Chain

end SymPlGH.FiniteType
