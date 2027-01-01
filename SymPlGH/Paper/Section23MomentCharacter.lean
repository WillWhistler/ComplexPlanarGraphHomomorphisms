module

public import SymPlGH.Structure.Rectangular.PaidLabels
public import SymPlGH.Paper.FormHardnessRestrict
public import SymPlGH.Problem.ConstantDomainClassPalette
public import SymPlGH.Problem.Public.PublicBalancedPointQuery
public import SymPlGH.Problem.Paid.PaidPlacedUnitLevel
public import SymPlGH.Problem.Source.SourceDomainAliasBatch
public import SymPlGH.Paper.IsingFamiliesBothSettings
public import SymPlGH.Hardness.Ordinary.BlockFrame

/-!
# Lemma 23.1: a moment is a character of the bit vector

Lemma 23.1 of the paper, in its general form. Let `B` be a matrix without zero entry, read with
two sides, whose bipartite problem is not `#P`-hard. Let each left colour `x` have a bit vector
`s(x) ∈ 𝔽₂ᵉ`, an index `a(x)` and a nonzero number `θ_x`, such that each pair of a bit vector
and an index is carried by the same number `t` of left colours, and such that the following two
binaries on the left colours form a list that is insertable for the bipartite problem of `B`:
the pullback along `s` of an Ising product `W(ρ_1, …, ρ_e)` with `0 < ρ_j < 1`, and the binary
`[a(x) = a(x')] θ_x conj θ_x'`. Then for each index `a` and degree `d` the function
`s ↦ M_{s,a}(d)`, the sum of `θ_x^d` over the left colours with the bit vector `s` and the index
`a`, is zero or a multiple of a character of `𝔽₂ᵉ`.

The insertable list is a paid typed language (`PaidLabels`) on the domains of the two sides,
holding both binaries at the placement from the left to the left.

Proof. From the two binaries the list provides `1_s` (the unit level of the pullback), `1_a`
(the support of the second binary, a zero-preserving specialization), `β₁ = 1_s ∘ 1_a`,
`β₂` (the entrywise `d`th power of the second binary) and `β₃ = β₁ β₂ β₁` (two paths through a
left vertex), with `β₃(x, x') = [a(x) = a(x')] M_{s(x),a(x)}(d) conj M_{s(x'),a(x')}(d)`, and
`Y ∘ 1_a`. Both `Y ∘ 1_a` and `β₃` vanish between different indices; restricted to the colours
of the index `a` they are the pullbacks of `W(ρ)` and of `f fᴴ`, `f(s) = M_{s,a}(d)`, each bit
vector being carried by `t` colours. So the planar problem of these two matrices on `𝔽₂ᵉ`
reduces to the bipartite problem of `B`, and Theorem 21.8 (Setting 1) applies: a member of the
closure with nonzero trace lies in the component of the all-ones matrix, whose members have a
diagonal Walsh transform. If `f ≠ 0`, `f fᴴ` has the positive trace `∑ |f(s)|²`, and a rank-one
matrix with diagonal Walsh transform is a multiple of `χ_b χ_bᴴ` (Lemma 21.4).

* `PaidLabels.exists_support`, `PaidLabels.exists_powEntry`, `PaidLabels.exists_unitMask`: three
  steps of the list.
* `moment_character`: Lemma 23.1.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MomentCharacter

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Tools
open SymPlGH.Structure.Rectangular
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.Boolean (Cube tensor W)
open SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles SymPlGH.Core
open scoped BigOperators Classical Matrix ComplexConjugate

/-! ### Three steps of an insertable list -/

/-- The support map `z ↦ [z ≠ 0]`, a homomorphism of monoids with zero. -/
def supportHom : ℂ →*₀ ℂ where
  toFun z := if z = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' z w := by
    by_cases hz : z = 0 <;> by_cases hw : w = 0 <;> simp [hz, hw]

section Steps

variable {hostColours q dt : ℕ} {P : Presentation hostColours} {F : ExactFieldPresentation}
  {D : Fin dt → Set (Fin q)}

/-- The support `[N ≠ 0]` of a label, at the same placement. -/
theorem exists_support (L : PaidLabels P F D) {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}
    (h : L.Holds N s t) :
    ∃ L' : PaidLabels P F D, L.Extends L' ∧
      L'.Holds (fun x y => if N x y = 0 then 0 else 1) s t := by
  refine L.exists_spec h _ (isZeroPreservingSpecialization_of_complexHom F.complexEmbedding
    supportHom _ _ fun p => ?_)
  by_cases hp : N p.1 p.2 = 0
  · simp [hp, supportHom]
  · have : F.complexEmbedding (N p.1 p.2) ≠ 0 := (map_ne_zero _).mpr hp
    simp [hp, supportHom, this]

/-- The entrywise `d`th power of a label, `d ≠ 0`, at the same placement. -/
theorem exists_powEntry (L : PaidLabels P F D) {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}
    (h : L.Holds N s t) {d : ℕ} (hd : d ≠ 0) :
    ∃ L' : PaidLabels P F D, L.Extends L' ∧ L'.Holds (fun x y => N x y ^ d) s t := by
  refine L.exists_spec h _ (isZeroPreservingSpecialization_of_complexHom F.complexEmbedding
    (powMonoidWithZeroHom hd) _ _ fun p => ?_)
  simp [map_pow]

/-- The unit level of a label whose complex entries on the domains of its placement are real
in `[0, 1]`: a label equal there to `[N = 1]`. -/
theorem exists_unitMask (L : PaidLabels P F D) {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}
    (h : L.Holds N s t)
    (range : ∀ x : D s, ∀ y : D t, ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      F.complexEmbedding (N x.val y.val / 1) = (v : ℂ)) :
    ∃ L' : PaidLabels P F D, L.Extends L' ∧ ∃ N' : Matrix (Fin q) (Fin q) F.K,
      L'.Holds N' s t ∧ ∀ (x : D s) (y : D t),
        N' x.val y.val = SymPlGH.TwoSorted.unitValueMask (N x.val y.val / 1) := by
  obtain ⟨i, rfl, hp⟩ := h
  obtain ⟨c, M', B', keep, mask, preserves, maskPos, maskRead, ⟨use⟩⟩ :=
    SymPlGH.TwoSorted.exists_paidPlacedUnitLevelMask F L.M L.U D L.Bp L.T i s t hp 1 range L.query
  refine ⟨⟨c, M', B', L.u, L.U, L.T, use⟩, fun j => ⟨keep j, (preserves j).1, fun s' t' h' => ?_⟩,
    M' mask, ⟨mask, rfl, maskPos⟩, maskRead⟩
  change B' (keep j) s' t'
  rw [(preserves j).2]; exact h'

end Steps

/-! ### Sums over the left colours -/

section Algebra

variable {l e m : ℕ} (s : Fin l → Cube e) (a : Fin l → Fin m) (θ : Fin l → ℂ) (d : ℕ)

/-- The moment `M_{u,b}(d)`: the sum of `θ_x^d` over the left colours with the bit vector `u`
and the index `b`. -/
def bitIndexMoment (u : Cube e) (b : Fin m) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => s x = u ∧ a x = b), θ x ^ d

theorem tensor_le_one {ρ : Fin e → ℝ} (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1) (u v : Cube e) :
    tensor ρ u v ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => PlanarHom.Boolean.W_nonneg (hρ j).1.le _ _) fun j _ => by
    unfold W; split_ifs
    · exact le_rfl
    · exact (hρ j).2.le

theorem tensor_eq_one_iff {ρ : Fin e → ℝ} (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1) (u v : Cube e) :
    tensor ρ u v = 1 ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have lt : tensor ρ u v < 1 := by
      unfold tensor
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hW : W (ρ j) (u j) (v j) = ρ j := by simp [W, hj]
      rw [hW]
      have rest : ∏ i ∈ Finset.univ.erase j, W (ρ i) (u i) (v i) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => PlanarHom.Boolean.W_nonneg (hρ i).1.le _ _) fun i _ => by
          unfold W; split_ifs
          · exact le_rfl
          · exact (hρ i).2.le
      have nn : 0 ≤ ∏ i ∈ Finset.univ.erase j, W (ρ i) (u i) (v i) :=
        Finset.prod_nonneg fun i _ => PlanarHom.Boolean.W_nonneg (hρ i).1.le _ _
      nlinarith [(hρ j).1, (hρ j).2]
    linarith
  · rintro rfl; simp

/-- The sums of the binary `β₃ = β₁ β₂ β₁`. -/
theorem triple_sum (x x' : Fin l) :
    (∑ z, (∑ w, (if s x = s w ∧ a x = a w then (1 : ℂ) else 0) *
        (if a w = a z then θ w ^ d * conj (θ z) ^ d else 0)) *
      (if s z = s x' ∧ a z = a x' then (1 : ℂ) else 0)) =
    if a x = a x' then bitIndexMoment s a θ d (s x) (a x) * conj (bitIndexMoment s a θ d (s x') (a x')) else 0 := by
  have inner : ∀ z, (∑ w, (if s x = s w ∧ a x = a w then (1 : ℂ) else 0) *
      (if a w = a z then θ w ^ d * conj (θ z) ^ d else 0)) =
      if a x = a z then bitIndexMoment s a θ d (s x) (a x) * conj (θ z) ^ d else 0 := by
    intro z
    unfold bitIndexMoment
    by_cases h : a x = a z
    · rw [if_pos h, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : s w = s x ∧ a w = a x
      · rw [if_pos ⟨hw.1.symm, hw.2.symm⟩, if_pos (hw.2.trans h), if_pos hw, one_mul]
      · rw [if_neg (fun h' => hw ⟨h'.1.symm, h'.2.symm⟩), if_neg hw, zero_mul]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : s x = s w ∧ a x = a w
      · rw [if_neg (fun h' => h (hw.2.trans h')), mul_zero]
      · rw [if_neg hw, zero_mul]
  simp only [inner]
  generalize bitIndexMoment s a θ d (s x) (a x) = M
  unfold bitIndexMoment
  by_cases h : a x = a x'
  · rw [if_pos h, map_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : s z = s x' ∧ a z = a x'
    · rw [if_pos hz, if_pos (h.trans hz.2.symm), if_pos hz, mul_one, map_pow]
    · rw [if_neg hz, if_neg hz, mul_zero]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : s z = s x' ∧ a z = a x'
    · rw [if_neg (fun h' => h (h'.trans hz.2)), zero_mul]
    · rw [if_neg hz, mul_zero]

end Algebra

/-! ### The left colours in the domains of the two sides -/

section Left

variable {l r : ℕ} {K : Type} [Field K]

local notation "Lx" => SymPlGH.TwoSorted.TwinPhaseCompletionData.leftDomainEquiv l r

theorem sum_indicator_left (g : Fin (l + r) → K) :
    ∑ z, indicator (R := K) (crossDomains l r 0) z * g z = ∑ x : Fin l, g (Lx x).val := by
  have h1 : ∑ z, indicator (R := K) (crossDomains l r 0) z * g z =
      ∑ z ∈ Finset.univ.filter (· ∈ crossDomains l r 0), g z := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ => by unfold indicator; split_ifs <;> simp
  rw [h1, Finset.sum_subtype (p := (· ∈ crossDomains l r 0))
    (Finset.univ.filter (· ∈ crossDomains l r 0)) (fun z => by simp) g]
  exact (Equiv.sum_comp Lx (fun z => g z.val)).symm

end Left

/-! ### The balanced promise with zero charges -/

section Balanced

open PlanarHom.Complexity.PairProjectionMachines SymPlGH.Reduction.Exact

/-- On the balanced promise with all charges zero, the same graph answers the planar promise. -/
def balancedZeroToPlanarQuery {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
    {dimension b : ℕ} (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K) :
    SymPlGH.Reduction.Exact.StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (BalancedPlaneValid (fun _ : Fin b => 0)))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (MixedCode.PlanarValid b 0))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // BalancedPlaneValid (fun _ : Fin b => 0) g} =>
        totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g // g.PlanarValid b 0} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let field := numberFieldEncoding basis
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field
    (BalancedPlaneValid (fun _ : Fin b => 0)) (MixedCode.PlanarValid b 0)
    (totalEvaluation M Fin.elim0 (fun _ => 1)) (totalEvaluation M Fin.elim0 (fun _ => 1))
    (fun g => [g]) (fun _ answers => answers.sum)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding)
    ((fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis))
  · intro g hg query member
    obtain rfl := List.mem_singleton.mp member
    exact hg.1
  · intro _ _
    simp

end Balanced

/-! ### Lemma 23.1 -/

section Main

variable {l r : ℕ}

local notation "Lx" => SymPlGH.TwoSorted.TwinPhaseCompletionData.leftDomainEquiv l r

/-- **Lemma 23.1 (a moment is a character of the bit vector).** Let `B` be a matrix without zero
entry, read with two sides, whose bipartite problem is not `#P`-hard. Let each left colour `x`
have a bit vector `s(x)`, an index `a(x)` and a nonzero number `θ_x`, each pair of a bit vector
and an index carried by `t` left colours, and let the pullback `Y` of `W(ρ)`, `0 < ρ_j < 1`, and
the binary `Gr = [a(x) = a(x')] θ_x conj θ_x'` on the left colours form an insertable list (a
paid typed language `L` holding both from the left to the left). Then for each index `b` and
degree `d` the function `u ↦ M_{u,b}(d)` is zero or a multiple of a character `χ_β`. -/
theorem moment_character (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation)
    {e m : ℕ} (s : Fin l → Cube e) (a : Fin l → Fin m) (θ : Fin l → ℂ) (hθ : ∀ x, θ x ≠ 0)
    {t : ℕ} (tpos : 0 < t)
    (fibre : ∀ u c, (Finset.univ.filter fun x => s x = u ∧ a x = c).card = t)
    (ρ : Fin e → ℝ) (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (E : ExactFieldPresentation)
    (L : PaidLabels (unmarkedPresentation F B).symmetricBlockPresentation E (crossDomains l r))
    (Y Gr : Matrix (Fin (l + r)) (Fin (l + r)) E.K) (hY : L.Holds Y 0 0) (hGr : L.Holds Gr 0 0)
    (readY : ∀ x x', E.complexEmbedding (Y (Lx x).val (Lx x').val) = (tensor ρ (s x) (s x') : ℂ))
    (readGr : ∀ x x', E.complexEmbedding (Gr (Lx x).val (Lx x').val) =
      if a x = a x' then θ x * conj (θ x') else 0)
    (b : Fin m) (d : ℕ) :
    (∀ u, bitIndexMoment s a θ d u b = 0) ∨
      ∃ (β : Cube e) (c : ℂ), ∀ u, bitIndexMoment s a θ d u b = c * booleanCharacter β u := by
  let ι := E.complexEmbedding
  have inj : Function.Injective ι := ι.injective
  by_cases hd : d = 0
  · right
    refine ⟨fun _ => false, t, fun u => ?_⟩
    simp only [bitIndexMoment, hd, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, fibre]
    simp [booleanCharacter]
  by_cases hf : ∀ u, bitIndexMoment s a θ d u b = 0
  · exact Or.inl hf
  right
  push Not at hf
  obtain ⟨u0, hu0⟩ := hf
  -- the unit level of `Y`
  have range : ∀ x y : crossDomains l r 0, ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      ι (Y x.val y.val / 1) = (v : ℂ) := by
    intro x y
    obtain ⟨i, rfl⟩ := (Lx).surjective x
    obtain ⟨j, rfl⟩ := (Lx).surjective y
    exact ⟨tensor ρ (s i) (s j), (PlanarHom.Boolean.tensor_pos (fun k => (hρ k).1) _ _).le,
      tensor_le_one hρ _ _, by rw [div_one]; exact readY i j⟩
  obtain ⟨L1, e1, Os, hOs, readOs⟩ := exists_unitMask L hY range
  have OsLeft : ∀ x x', ι (Os (Lx x).val (Lx x').val) = if s x = s x' then 1 else 0 := by
    intro x x'
    rw [readOs (Lx x) (Lx x'), div_one]
    unfold SymPlGH.TwoSorted.unitValueMask
    have key : Y (Lx x).val (Lx x').val = 1 ↔ s x = s x' := by
      rw [← tensor_eq_one_iff hρ]
      constructor
      · intro h
        have h' := congrArg ι h
        rw [map_one] at h'
        change ι (Y (Lx x).val (Lx x').val) = 1 at h'
        rw [readY] at h'
        exact_mod_cast h'
      · intro h
        apply inj
        rw [map_one]
        change ι (Y (Lx x).val (Lx x').val) = 1
        rw [readY, h]
        simp
    by_cases h : s x = s x'
    · rw [if_pos (key.mpr h), if_pos h, map_one]
    · rw [if_neg (fun h' => h (key.mp h')), if_neg h, map_zero]
  -- the support of `Gr`
  obtain ⟨L2, e2, hOa⟩ := exists_support L1 (hGr.mono e1)
  have OaLeft : ∀ x x', ι (if Gr (Lx x).val (Lx x').val = 0 then 0 else 1) =
      if a x = a x' then 1 else 0 := by
    intro x x'
    have hz : Gr (Lx x).val (Lx x').val = 0 ↔ ¬ a x = a x' := by
      rw [← map_eq_zero_iff ι inj]
      change ι (Gr (Lx x).val (Lx x').val) = 0 ↔ _
      rw [readGr]
      by_cases h : a x = a x'
      · simp [h, hθ x, hθ x']
      · simp [h]
    by_cases h : a x = a x'
    · rw [if_neg (fun h' => hz.mp h' h), if_pos h, map_one]
    · rw [if_pos (hz.mpr h), if_neg h, map_zero]
  -- `β₁ = 1_s ∘ 1_a`
  obtain ⟨L3, e3, hβ1⟩ := L2.exists_mul (hOs.mono e2) hOa
  have β1Left : ∀ x x', ι (Os (Lx x).val (Lx x').val *
      (if Gr (Lx x).val (Lx x').val = 0 then 0 else 1)) =
      if s x = s x' ∧ a x = a x' then 1 else 0 := by
    intro x x'
    rw [map_mul, OsLeft, OaLeft]
    by_cases h1 : s x = s x' <;> by_cases h2 : a x = a x' <;> simp [h1, h2]
  -- `β₂`, the entrywise `d`th power of `Gr`
  obtain ⟨L4, e4, hβ2⟩ := exists_powEntry L3 (hGr.mono (e1.trans (e2.trans e3))) hd
  have β2Left : ∀ x x', ι (Gr (Lx x).val (Lx x').val ^ d) =
      if a x = a x' then θ x ^ d * conj (θ x') ^ d else 0 := by
    intro x x'
    rw [map_pow]
    change ι (Gr (Lx x).val (Lx x').val) ^ d = _
    rw [readGr]
    by_cases h : a x = a x'
    · rw [if_pos h, if_pos h, mul_pow]
    · rw [if_neg h, if_neg h, zero_pow hd]
  -- `β₃ = β₁ β₂ β₁`
  obtain ⟨L5, e5, hP1⟩ := L4.exists_path (hβ1.mono e4) hβ2
  obtain ⟨L6, e6, hβ3⟩ := L5.exists_path hP1 (hβ1.mono (e4.trans e5))
  set β1 : Matrix (Fin (l + r)) (Fin (l + r)) E.K := fun x y =>
    Os x y * (if Gr x y = 0 then 0 else 1) with hβ1def
  set β3 : Matrix (Fin (l + r)) (Fin (l + r)) E.K := fun i j =>
    ∑ z, indicator (crossDomains l r 0) z *
      ((∑ w, indicator (crossDomains l r 0) w * (β1 i w * Gr w z ^ d)) * β1 z j) with hβ3def
  have β3Left : ∀ x x', ι (β3 (Lx x).val (Lx x').val) =
      if a x = a x' then bitIndexMoment s a θ d (s x) (a x) * conj (bitIndexMoment s a θ d (s x') (a x')) else 0 := by
    intro x x'
    rw [← triple_sum s a θ d x x']
    simp only [hβ3def, sum_indicator_left, map_sum, map_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [β1Left, β2Left]
    · exact β1Left z x'
  -- `Y ∘ 1_a`
  obtain ⟨L7, e7, hYo⟩ := L6.exists_mul
    (hY.mono (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))))
    (hOa.mono (e3.trans (e4.trans (e5.trans e6))))
  set Yo : Matrix (Fin (l + r)) (Fin (l + r)) E.K := fun x y =>
    Y x y * (if Gr x y = 0 then 0 else 1) with hYodef
  have YoLeft : ∀ x x', ι (Yo (Lx x).val (Lx x').val) =
      (tensor ρ (s x) (s x') : ℂ) * (if a x = a x' then 1 else 0) := by
    intro x x'
    rw [hYodef]
    simp only
    rw [map_mul, OaLeft]
    change ι (Y (Lx x).val (Lx x').val) * _ = _
    rw [readY]
  have hβ3' : L7.Holds β3 0 0 := hβ3.mono e7
  -- the language of the two labels `Y ∘ 1_a` and `β₃`, placed from the left to the left
  obtain ⟨iY, hMY, hpY⟩ := hYo
  obtain ⟨i3, hM3, hp3⟩ := hβ3'
  let ρ' : Fin 2 → Fin L7.b := ![iY, i3]
  let BT : Fin 2 → Fin 2 → Fin 2 → Prop := fun _ x y => x = 0 ∧ y = 0
  have hB : ∀ i x y, BT i x y → L7.Bp (ρ' i) x y := by
    intro i x y h
    obtain ⟨rfl, rfl⟩ := h
    fin_cases i
    · exact hpY
    · exact hp3
  let L8 : PaidLabels (unmarkedPresentation F B).symmetricBlockPresentation E (crossDomains l r) :=
    ⟨2, L7.M ∘ ρ', BT, L7.u, L7.U, L7.T,
      L7.query.comp (domainBinaryRelabelStructuredFiniteQuery E.planarHomBasis ρ' L7.M L7.U
        (fun _ => 1) (crossDomains l r) BT L7.Bp L7.T hB)⟩
  have M80 : L8.M 0 = Yo := hMY
  have M81 : L8.M 1 = β3 := hM3
  -- restriction to the left colours of the index `b`
  let C : Set (Fin (l + r)) := {z | ∃ x, (Lx x).val = z ∧ a x = b}
  have memC : ∀ x, (Lx x).val ∈ C ↔ a x = b := by
    intro x
    constructor
    · rintro ⟨x1, h, ha⟩
      have : x1 = x := (Lx).injective (Subtype.ext h)
      rw [← this]; exact ha
    · intro h; exact ⟨x, rfl, h⟩
  have zeroOff : ∀ i x x', a x ≠ a x' → L8.M i (Lx x).val (Lx x').val = 0 := by
    intro i x x' hne
    apply inj
    rw [map_zero]
    fin_cases i
    · change ι (L8.M 0 (Lx x).val (Lx x').val) = 0
      rw [M80, YoLeft, if_neg hne, mul_zero]
    · change ι (L8.M 1 (Lx x).val (Lx x').val) = 0
      rw [M81, β3Left, if_neg hne]
  have closed : ∀ i s' t', L8.Bp i s' t' → ∀ x ∈ crossDomains l r s', ∀ y ∈ crossDomains l r t',
      L8.M i x y ≠ 0 → (x ∈ C ↔ y ∈ C) := by
    rintro i s' t' ⟨rfl, rfl⟩ x hx y hy hne
    obtain ⟨x0, hx0⟩ := (Lx).surjective ⟨x, hx⟩
    obtain ⟨y0, hy0⟩ := (Lx).surjective ⟨y, hy⟩
    have ex : (Lx x0).val = x := congrArg Subtype.val hx0
    have ey : (Lx y0).val = y := congrArg Subtype.val hy0
    rw [← ex, ← ey] at hne ⊢
    have same : a x0 = a y0 := by
      by_contra h
      exact hne (zeroOff i x0 y0 h)
    rw [memC, memC, same]
  let L9 := L8.restrict C closed
  -- the classes: bit vectors of the colours of the index `b`
  let D9 : Fin 2 → Set (Fin (l + r)) := fun s' => crossDomains l r s' ∩ C
  let colourOf : D9 0 → Fin l := fun z => (Lx).symm ⟨z.val, z.property.1⟩
  have colourOf_val : ∀ z : D9 0, (Lx (colourOf z)).val = z.val := by
    intro z
    simp [colourOf]
  have colourOf_index : ∀ z : D9 0, a (colourOf z) = b := by
    intro z
    rw [← memC, colourOf_val]; exact z.property.2
  let classOf : D9 0 → Cube e := fun z => s (colourOf z)
  have fibres : ∀ u : Cube e, Nat.card {i : D9 0 // classOf i = u} = t := by
    intro u
    let toL : {i : D9 0 // classOf i = u} ≃ {x : Fin l // s x = u ∧ a x = b} :=
      { toFun := fun i => ⟨colourOf i.1, i.2, colourOf_index i.1⟩
        invFun := fun x => ⟨⟨(Lx x.1).val, (Lx x.1).property, (memC x.1).mpr x.2.2⟩, by
          change s ((Lx).symm ⟨(Lx x.1).val, (Lx x.1).property⟩) = u
          rw [Subtype.coe_eta, Equiv.symm_apply_apply]; exact x.2.1⟩
        left_inv := fun i => by
          apply Subtype.ext; apply Subtype.ext
          exact colourOf_val i.1
        right_inv := fun x => by
          apply Subtype.ext
          change (Lx).symm ⟨(Lx x.1).val, (Lx x.1).property⟩ = x.1
          rw [Subtype.coe_eta, Equiv.symm_apply_apply] }
    rw [Nat.card_congr toL, Nat.card_eq_fintype_card, Fintype.card_subtype, fibre]
  -- representatives of the classes
  have repEx : ∀ u : Cube e, ∃ x, s x = u ∧ a x = b := by
    intro u
    have : 0 < (Finset.univ.filter fun x => s x = u ∧ a x = b).card := by rw [fibre]; exact tpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp this
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  let rep : Cube e → Fin l := fun u => (repEx u).choose
  have rep_s : ∀ u, s (rep u) = u := fun u => (repEx u).choose_spec.1
  have rep_a : ∀ u, a (rep u) = b := fun u => (repEx u).choose_spec.2
  let Ycube : Fin 2 → CubeMatrix e E.K := fun k u v => L9.M k (Lx (rep u)).val (Lx (rep v)).val
  have read8 : ∀ k x x', a x = b → a x' = b → ι (L8.M k (Lx x).val (Lx x').val) =
      if k = 0 then (tensor ρ (s x) (s x') : ℂ)
      else bitIndexMoment s a θ d (s x) b * conj (bitIndexMoment s a θ d (s x') b) := by
    intro k x x' hx hx'
    fin_cases k
    · change ι (L8.M 0 (Lx x).val (Lx x').val) = _
      rw [M80, YoLeft, if_pos (hx.trans hx'.symm), mul_one]; rfl
    · change ι (L8.M 1 (Lx x).val (Lx x').val) = _
      rw [M81, β3Left, if_pos (hx.trans hx'.symm), hx, hx']; rfl
  have reads : ∀ k (i j : D9 0), L9.M (id k) i.val j.val = Ycube k (classOf i) (classOf j) := by
    intro k i j
    apply inj
    change ι (L8.M k i.val j.val) = ι (L8.M k (Lx (rep (classOf i))).val (Lx (rep (classOf j))).val)
    rw [← colourOf_val i, ← colourOf_val j, read8 k _ _ (colourOf_index i) (colourOf_index j),
      read8 k _ _ (rep_a _) (rep_a _), rep_s, rep_s]
  have placed : ∀ k : Fin 2, L9.Bp (id k) 0 0 := fun _ => ⟨rfl, rfl⟩
  have palette := constantDomainClassPaletteStructuredFiniteQuery E.planarHomBasis L9.M L9.U D9
    L9.Bp L9.T id (0 : Fin 2) placed classOf t tpos fibres Ycube reads
  have query := (L9.query.comp palette).comp (balancedZeroToPlanarQuery E.planarHomBasis Ycube)
  -- Theorem 21.8, Setting 1
  have memFrame : ∀ k : Fin 2, Ycube k ∈ mixedFrame
      {A : CubeMatrix e E.K | ∃ k', (fun _ : Fin 2 => (0 : ℤ)) k' = 0 ∧ Ycube k' = A}
      (Set.range (Code.cycleTable Ycube (Fin.elim0 : Fin 0 → Fin 3 → Fin 2))) := fun k =>
    @subset_closure _ (matrixFrameTopology _ _) _ _
      (PlacedBinaryValue.of_binary (SymPlGH.PlanarBinaryGraphValue.of_label _ _ ⟨k, rfl, rfl⟩))
  have read0 : ∀ u v, ι (Ycube 0 u v) = (tensor ρ u v : ℂ) := by
    intro u v
    change ι (L8.M 0 (Lx (rep u)).val (Lx (rep v)).val) = _
    rw [read8 0 _ _ (rep_a u) (rep_a v), if_pos rfl, rep_s, rep_s]
  obtain ⟨g, group, frame, -, same, comp, -, -⟩ :=
    SymPlGH.Paper.IsingFamilies.settingOne (unmarkedPresentation F B).symmetricBlockPresentation E
      Ycube (fun _ => 0) Fin.elim0 notHard (fun k => k.elim0) query (Ycube 0) (memFrame 0) ρ hρ
      read0
  -- the rank-one member `f fᴴ`
  have read1 : ∀ u v, ι (Ycube 1 u v) = bitIndexMoment s a θ d u b * conj (bitIndexMoment s a θ d v b) := by
    intro u v
    change ι (L8.M 1 (Lx (rep u)).val (Lx (rep v)).val) = _
    rw [read8 1 _ _ (rep_a u) (rep_a v), if_neg (show (1 : Fin 2) ≠ 0 by decide), rep_s, rep_s]
  have trace : (Ycube 1).trace ≠ 0 := by
    intro h0
    have h1 := congrArg ι h0
    rw [map_zero, Matrix.trace, map_sum] at h1
    simp only [Matrix.diag, read1, Complex.mul_conj] at h1
    have h2 : (∑ u, Complex.normSq (bitIndexMoment s a θ d u b) : ℝ) = 0 := by exact_mod_cast h1
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => Complex.normSq_nonneg _)).mp h2 u0
      (Finset.mem_univ _)
    exact hu0 (Complex.normSq_eq_zero.mp h3)
  have inComp := comp (Ycube 1) (same ▸ memFrame 1) trace
  obtain ⟨scale, weight, hdiag⟩ := (frame.component _).mp inComp
  have offDiag : ∀ x y, x ≠ y → binaryFourier (Ycube 1) x y = 0 := by
    intro x y hxy
    rw [hdiag, Matrix.diagonal_apply_ne _ hxy]
  have fourier : ∀ x y, binaryFourier (Matrix.of fun u v =>
      bitIndexMoment s a θ d u b * conj (bitIndexMoment s a θ d v b)) x y = ι (binaryFourier (Ycube 1) x y) := by
    intro x y
    rw [binaryFourier_apply, binaryFourier_apply, map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, map_mul, booleanCharacter_map, booleanCharacter_map, read1]
    rfl
  have hU : (fun u => bitIndexMoment s a θ d u b) ≠ 0 := fun h0 => hu0 (congrFun h0 u0)
  obtain ⟨β, c, hc⟩ := SymPlGH.Hardness.Ordinary.eq_smul_character_of_rankOne
    (fun u => bitIndexMoment s a θ d u b) hU fun x y hxy => by
      rw [fourier, offDiag x y hxy, map_zero]
  exact ⟨β, c, hc⟩

end Main

end SymPlGH.Paper.MomentCharacter
