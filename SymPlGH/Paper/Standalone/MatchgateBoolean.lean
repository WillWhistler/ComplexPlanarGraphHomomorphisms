module

public import SymPlGH.Paper.Standalone.MatchgateBits
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryHolographicTractability
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBorderedMatchgatePivot
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCopyParity

/-!
# The Boolean factors are in FP

Lemma 27.15 and the Boolean planar #CSP dichotomy of Cai and Fu: a Boolean palette whose
signatures, after one fixed holographic change of basis, satisfy the ordered matchgate
identities is evaluated in polynomial time by the bordered Pfaffian algorithm
(`hasPolynomialTimeAlgorithm_of_matchgateIdentities`).

* Under the Boolean Hadamard matrix `H`, the left table `hadamardTable ψ` becomes `2^n ψ`
  (`occupied_leftHadamard_hadamardTable`), a matchgate when `ψ` is, and the right equality of
  arity `k ≥ 1` becomes `2^{-k}(1 + (-1)^{|S|})`, a multiple of the even-parity matchgate. Hence
  the palette `bitPalette` of a bit is in FP (`bitPalette_hasPolynomialTimeAlgorithm`).
* Without a change of basis, the tables pinned to the colour zero of `scalarPalette` are
  matchgates (`scalarPalette_hasPolynomialTimeAlgorithm`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Core.Gaussian
open scoped symmDiff Matrix

section Identities

variable {K : Type} [Field K] {n : ℕ}

/-- The matchgate identities are homogeneous: a scalar multiple of a matchgate is one. -/
theorem caiFuMatchgateIdentities_const_mul {ψ : Finset (Fin n) → K}
    (h : CaiFuMatchgateIdentities ψ) (κ : K) :
    CaiFuMatchgateIdentities (fun S => κ * ψ S) := by
  intro a b
  have h0 := h a b
  calc
    _ = κ ^ 2 * ∑ port ∈ a ∆ b, (-1 : K) ^ ((a ∆ b).filter (· < port)).card *
          ψ (a ∆ {port}) * ψ (b ∆ {port}) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun port _ => ?_
      ring
    _ = 0 := by rw [h0, mul_zero]

/-- A table supported on the empty set satisfies the matchgate identities. -/
theorem caiFuMatchgateIdentities_of_support_empty {g : Finset (Fin n) → K}
    (hg : ∀ S, S ≠ ∅ → g S = 0) : CaiFuMatchgateIdentities g := by
  intro a b
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases ha : a ∆ {i} = ∅
  · by_cases hb : b ∆ {i} = ∅
    · exfalso
      have ha' : a = {i} := symmDiff_eq_bot.mp ha
      have hb' : b = {i} := symmDiff_eq_bot.mp hb
      rw [ha', hb', symmDiff_self] at hi
      exact Finset.notMem_empty i hi
    · rw [hg _ hb, mul_zero]
  · rw [hg _ ha, mul_zero, zero_mul]

theorem card_symmDiff_add_two_mul (A B : Finset (Fin n)) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : A ∆ B = (A \ B) ∪ (B \ A) := rfl
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  rw [h1, Finset.card_union_of_disjoint hd]
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  omega

theorem even_card_symmDiff_singleton_iff (A : Finset (Fin n)) (i : Fin n) :
    Even (A ∆ {i}).card ↔ ¬ Even A.card := by
  have h := card_symmDiff_add_two_mul A {i}
  rw [Finset.card_singleton] at h
  have h1 : Even ((A ∆ {i}).card + 2 * (A ∩ {i}).card) ↔ Even (A ∆ {i}).card := by
    rw [Nat.even_add]
    simp
  rw [← h1, h, Nat.even_add_one]

theorem sum_range_neg_one_pow_two_mul (j : ℕ) :
    ∑ t ∈ Finset.range (2 * j), (-1 : K) ^ t = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, pow_succ, pow_mul]
    simp

/-- The alternating sum over a set of even size, in the increasing order of its members. -/
theorem sum_neg_one_pow_rank_of_even (D : Finset (Fin n)) (hD : Even D.card) :
    ∑ i ∈ D, (-1 : K) ^ (D.filter (· < i)).card = 0 := by
  rw [← SymPlGH.Algorithm.Pfaffian.sum_orderEmbOfFin D rfl]
  simp_rw [SymPlGH.Algorithm.Pfaffian.card_filter_lt_orderEmbOfFin]
  rw [Fin.sum_univ_eq_sum_range (fun t => (-1 : K) ^ t)]
  obtain ⟨j, hj⟩ := hD
  rw [hj, ← two_mul]
  exact sum_range_neg_one_pow_two_mul j

/-- A multiple of the even-parity table satisfies the matchgate identities. -/
theorem caiFuMatchgateIdentities_evenParity (κ : K) :
    CaiFuMatchgateIdentities (fun S : Finset (Fin n) => if Even S.card then κ else 0) := by
  intro a b
  by_cases hab : ¬ Even a.card ∧ ¬ Even b.card
  · have hD : Even (a ∆ b).card := by
      have h := card_symmDiff_add_two_mul a b
      have hsum : Even (a.card + b.card) :=
        (Nat.not_even_iff_odd.mp hab.1).add_odd (Nat.not_even_iff_odd.mp hab.2)
      rw [← h] at hsum
      exact (Nat.even_add.mp hsum).mpr (even_two_mul _)
    calc
      _ = κ * κ * ∑ i ∈ a ∆ b, (-1 : K) ^ ((a ∆ b).filter (· < i)).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 := (even_card_symmDiff_singleton_iff a i).mpr hab.1
        have h2 := (even_card_symmDiff_singleton_iff b i).mpr hab.2
        simp only [h1, h2, ite_true]
        ring
      _ = 0 := by rw [sum_neg_one_pow_rank_of_even _ hD, mul_zero]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rcases not_and_or.mp hab with ha | hb
    · have h1 : ¬ Even (a ∆ {i}).card :=
        fun h => (even_card_symmDiff_singleton_iff a i).mp h (not_not.mp ha)
      simp only [h1, ite_false, mul_zero, zero_mul]
    · have h2 : ¬ Even (b ∆ {i}).card :=
        fun h => (even_card_symmDiff_singleton_iff b i).mp h (not_not.mp hb)
      simp only [h2, ite_false, mul_zero]

end Identities

section Transforms

variable {K : Type} [Field K]

/-- The Boolean word of a colouring by `0, 1`. -/
def wordEquiv (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Bool) :=
  Equiv.arrowCongr (Equiv.refl _)
    ⟨finTwoBit, bitFinTwo, bitFinTwo_finTwoBit, finTwoBit_bitFinTwo⟩

@[simp] theorem wordEquiv_apply {n : ℕ} (u : Fin n → Fin 2) (j : Fin n) :
    wordEquiv n u j = finTwoBit (u j) := rfl

theorem hadamardMatrix_eq_boolSign (u o : Fin 2) :
    (caiFuHadamardMatrix (F := K)) u o = boolSign (finTwoBit u && finTwoBit o) := by
  fin_cases u <;> fin_cases o <;> rfl

theorem character_comm {n : ℕ} (a x : Fin n → Bool) :
    character (K := K) a x = character x a := by
  unfold character
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Bool.and_comm]

theorem prod_hadamardMatrix {n : ℕ} (u o : Fin n → Fin 2) :
    ∏ p, (caiFuHadamardMatrix (F := K)) (u p) (o p) =
      character (wordEquiv n u) (wordEquiv n o) := by
  unfold character
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hadamardMatrix_eq_boolSign]
  rfl

theorem finTwoBit_indicator {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun j => finTwoBit (if j ∈ S then 1 else 0) = true) = S := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj, finTwoBit]

/-- Under the Boolean Hadamard matrix, the table `hadamardTable ψ` becomes `2^n ψ`. -/
theorem occupied_leftHadamard_hadamardTable {n : ℕ} (ψ : Finset (Fin n) → K)
    (S : Finset (Fin n)) :
    (SymPlGH.Problem.Holographic.leftSignature (caiFuHadamardMatrix (F := K))
      (⟨n, fun u => hadamardTable ψ (fun j => finTwoBit (u j))⟩ :
        SymPlGH.Statement.Signature K 2)).table
        (fun p : Fin n => if p ∈ S then 1 else 0) = 2 ^ n * ψ S := by
  set o : Fin n → Fin 2 := fun p => if p ∈ S then 1 else 0
  change (∑ u : Fin n → Fin 2, hadamardTable ψ (fun j => finTwoBit (u j)) *
      ∏ p, (caiFuHadamardMatrix (F := K)) (u p) (o p)) = _
  simp_rw [prod_hadamardMatrix]
  unfold hadamardTable
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ w : Fin n → Bool, ψ (Finset.univ.filter fun j => w j = true) *
          ∑ v : Fin n → Bool, character (K := K) v w * character v (wordEquiv n o) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (wordEquiv n) _ _ fun u => ?_
      rw [character_comm w, mul_assoc]
      rfl
    _ = ∑ w : Fin n → Bool, ψ (Finset.univ.filter fun j => w j = true) *
          if w = wordEquiv n o then (2 : K) ^ n else 0 := by
      simp_rw [sum_character_mul_character]
    _ = _ := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have : (Finset.univ.filter fun j => wordEquiv n o j = true) = S := finTwoBit_indicator S
      rw [this, mul_comm]

theorem hadamardMatrix_inv [CharZero K] :
    (caiFuHadamardMatrix (F := K))⁻¹ = (2 : K)⁻¹ • caiFuHadamardMatrix (F := K) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, caiFuHadamardMatrix, booleanHadamardEntry]

/-- On no legs every table satisfies the matchgate identities. -/
theorem caiFuMatchgateIdentities_fin_zero (g : Finset (Fin 0) → K) :
    CaiFuMatchgateIdentities g := by
  intro a b
  have hab : a ∆ b = ∅ := Finset.eq_empty_of_forall_notMem fun i => i.elim0
  rw [hab, Finset.sum_empty]

theorem character_const_true {n : ℕ} (S : Finset (Fin n)) :
    character (K := K) (fun j => decide (j ∈ S)) (fun _ => true) = (-1) ^ S.card := by
  unfold character boolSign
  simp only [Bool.and_true, decide_eq_true_eq]
  rw [Finset.prod_ite]
  simp

theorem character_const_false {n : ℕ} (x : Fin n → Bool) :
    character (K := K) x (fun _ => false) = 1 := by
  simp [character, boolSign]

theorem wordEquiv_indicator {n : ℕ} (S : Finset (Fin n)) :
    wordEquiv n (fun p => if p ∈ S then 1 else 0) = fun j => decide (j ∈ S) := by
  funext j
  by_cases hj : j ∈ S <;> simp [hj, finTwoBit]

/-- The Boolean equality of positive arity is the sum of the two constant colourings. -/
theorem boolEquality_eq_sum_const {k : ℕ} (hk : 0 < k) (u : Fin k → Fin 2) :
    (if ∀ j j', u j = u j' then (1 : K) else 0) =
      (if u = (fun _ => 1) then 1 else 0) + (if u = (fun _ => 0) then 1 else 0) := by
  have h01 : ¬ ((fun _ : Fin k => (0 : Fin 2)) = fun _ => 1) := fun h => by
    have := congrFun h ⟨0, hk⟩
    exact absurd this (by decide)
  by_cases hu : ∀ j j', u j = u j'
  · have hconst : u = fun _ => u ⟨0, hk⟩ := funext fun j => hu j _
    rw [ite_true_of hu, hconst]
    generalize u ⟨0, hk⟩ = t
    fin_cases t
    · simp [h01]
    · simp [Ne.symm h01]
  · have h1 : ¬ u = fun _ => 1 := fun h => hu (by simp [h])
    have h0 : ¬ u = fun _ => 0 := fun h => hu (by simp [h])
    rw [ite_false_of hu, ite_false_of h1, ite_false_of h0, add_zero]

/-- Under the inverse Boolean Hadamard matrix, the equality of arity `k ≥ 1` becomes
`2^{-k} (1 + (-1)^{|S|})`, a multiple of the even-parity table. -/
theorem occupied_rightHadamard_equality [CharZero K] {k : ℕ} (hk : 0 < k) (S : Finset (Fin k)) :
    (SymPlGH.Problem.Holographic.rightSignature (caiFuHadamardMatrix (F := K))
      (⟨k, fun u => if ∀ j j', u j = u j' then 1 else 0⟩ : SymPlGH.Statement.Signature K 2)).table
        (fun p : Fin k => if p ∈ S then 1 else 0) =
      if Even S.card then 2 * (2 : K)⁻¹ ^ k else 0 := by
  set o : Fin k → Fin 2 := fun p => if p ∈ S then 1 else 0
  change (∑ u : Fin k → Fin 2, (if ∀ j j', u j = u j' then (1 : K) else 0) *
      ∏ p, ((caiFuHadamardMatrix (F := K))⁻¹) (o p) (u p)) = _
  have hprod (u : Fin k → Fin 2) : ∏ p, ((caiFuHadamardMatrix (F := K))⁻¹) (o p) (u p) =
      (2 : K)⁻¹ ^ k * character (wordEquiv k o) (wordEquiv k u) := by
    rw [hadamardMatrix_inv]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_hadamardMatrix]
  simp_rw [hprod, boolEquality_eq_sum_const hk, add_mul, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e1 : wordEquiv k (fun _ => (1 : Fin 2)) = fun _ => true := rfl
  have e0 : wordEquiv k (fun _ => (0 : Fin 2)) = fun _ => false := rfl
  rw [e1, e0, wordEquiv_indicator, character_const_true, character_const_false]
  rcases Nat.even_or_odd S.card with he | ho
  · rw [he.neg_one_pow]
    simp only [he, ite_true]
    ring
  · rw [ho.neg_one_pow]
    simp only [Nat.not_even_iff_odd.mpr ho, ite_false]
    ring

theorem leftSignature_one_table {n : ℕ} (T : (Fin n → Fin 2) → K) (out : Fin n → Fin 2) :
    (SymPlGH.Problem.Holographic.leftSignature (1 : Matrix (Fin 2) (Fin 2) K)
      (⟨n, T⟩ : SymPlGH.Statement.Signature K 2)).table out = T out := by
  change (∑ u : Fin n → Fin 2, T u * ∏ p, (1 : Matrix (Fin 2) (Fin 2) K) (u p) (out p)) = _
  simp only [Matrix.one_apply, prod_ite_eq_fun, one_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem rightSignature_one_table {n : ℕ} (T : (Fin n → Fin 2) → K) (out : Fin n → Fin 2) :
    (SymPlGH.Problem.Holographic.rightSignature (1 : Matrix (Fin 2) (Fin 2) K)
      (⟨n, T⟩ : SymPlGH.Statement.Signature K 2)).table out = T out := by
  change (∑ u : Fin n → Fin 2, T u * ∏ p, ((1 : Matrix (Fin 2) (Fin 2) K)⁻¹) (out p) (u p)) = _
  simp only [inv_one, Matrix.one_apply, prod_ite_eq_fun, one_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem indicator_eq_zero_iff {n : ℕ} (S : Finset (Fin n)) :
    ((fun p : Fin n => if p ∈ S then (1 : Fin 2) else 0) = fun _ => 0) ↔ S = ∅ := by
  constructor
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    have := congrFun h p
    simp [hp] at this
  · rintro rfl
    funext p
    simp

theorem caiFuMatchgateIdentities_pinned {n : ℕ} (c : K) :
    CaiFuMatchgateIdentities (fun S : Finset (Fin n) =>
      if (fun p : Fin n => if p ∈ S then (1 : Fin 2) else 0) = (fun _ => 0) then c else 0) := by
  apply caiFuMatchgateIdentities_of_support_empty
  intro S hS
  simp only [(indicator_eq_zero_iff S).not.mpr hS, ite_false]

end Transforms

section Programs

/-- **Matchgate palettes through a holographic change**: if, after one fixed invertible change of
basis, every signature of a Boolean palette satisfies the ordered matchgate identities, its planar
Holant problem is in polynomial time. -/
theorem hasPolynomialTimeAlgorithm_of_matchgateIdentities (Q : Presentation 2)
    (A : Matrix (Fin 2) (Fin 2) Q.K) (hA : IsUnit A.det)
    (hl : ∀ σ ∈ Q.palette.left, CaiFuMatchgateIdentities (fun S : Finset (Fin σ.arity) =>
      (SymPlGH.Problem.Holographic.leftSignature A σ).table
        (fun p : Fin σ.arity => if p ∈ S then 1 else 0)))
    (hr : ∀ σ ∈ Q.palette.right, CaiFuMatchgateIdentities (fun S : Finset (Fin σ.arity) =>
      (SymPlGH.Problem.Holographic.rightSignature A σ).table
        (fun p : Fin σ.arity => if p ∈ S then 1 else 0))) :
    HasPolynomialTimeAlgorithm Q := by
  have charts : Nonempty (OrdinaryBorderedMatchgatePalette
      (SymPlGH.Problem.Holographic.presentation Q A)) := by
    refine ⟨⟨fun i => Classical.choice ?_, fun i => Classical.choice ?_⟩⟩
    · rw [caiFuMatchgateChart_iff_MGI]
      have hmem : (SymPlGH.Problem.Holographic.presentation Q A).palette.left.get i ∈
          Q.palette.left.map (SymPlGH.Problem.Holographic.leftSignature A) := List.get_mem _ i
      obtain ⟨σ, hσ, he⟩ := List.mem_map.mp hmem
      rw [← he]
      exact hl σ hσ
    · rw [caiFuMatchgateChart_iff_MGI]
      have hmem : (SymPlGH.Problem.Holographic.presentation Q A).palette.right.get i ∈
          Q.palette.right.map (SymPlGH.Problem.Holographic.rightSignature A) := List.get_mem _ i
      obtain ⟨σ, hσ, he⟩ := List.mem_map.mp hmem
      rw [← he]
      exact hr σ hσ
  obtain ⟨c⟩ := charts
  exact SymPlGH.Bridge.Gaussian.holographicallyBorderedMatchgate_hasPolynomialTimeAlgorithm Q A hA c

variable {K : Type} {d : ℕ}

/-- **The Boolean palette of one bit is in FP**: its left tables are Boolean Walsh transforms
of matchgates and its right signatures are equalities; the Hadamard basis makes both
matchgates. -/
theorem bitPalette_hasPolynomialTimeAlgorithm (Q : Presentation 2) (pal : Palette K d)
    (ψ : (σ : SymPlGH.Statement.Signature K d) → Finset (Fin σ.arity) → Q.K)
    (hψ : ∀ σ ∈ pal.left, CaiFuMatchgateIdentities (ψ σ))
    (hQ : Q.palette = bitPalette pal (fun σ => hadamardTable (ψ σ))) :
    HasPolynomialTimeAlgorithm Q := by
  have : CharZero Q.K := algebraRat.charZero Q.K
  apply hasPolynomialTimeAlgorithm_of_matchgateIdentities Q (caiFuHadamardMatrix (F := Q.K))
    (caiFuHadamardMatrix_isUnit Q)
  · intro σ hσ
    rw [hQ] at hσ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
    simp_rw [occupied_leftHadamard_hadamardTable]
    exact caiFuMatchgateIdentities_const_mul (hψ τ hτ) _
  · intro σ hσ
    rw [hQ] at hσ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
    rcases Nat.eq_zero_or_pos τ.arity with h0 | hk
    · revert hτ
      generalize τ.arity = n at *
      subst h0
      intro _
      exact caiFuMatchgateIdentities_fin_zero _
    · simp_rw [occupied_rightHadamard_equality hk]
      exact caiFuMatchgateIdentities_evenParity _

/-- **The scalar palette is in FP**: pinned tables are matchgates in the standard basis. -/
theorem scalarPalette_hasPolynomialTimeAlgorithm (Q : Presentation 2) (pal : Palette K d)
    (c : SymPlGH.Statement.Signature K d → Q.K) (hQ : Q.palette = scalarPalette pal c) :
    HasPolynomialTimeAlgorithm Q := by
  apply hasPolynomialTimeAlgorithm_of_matchgateIdentities Q 1 (by simp)
  · intro σ hσ
    rw [hQ] at hσ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
    simp_rw [leftSignature_one_table]
    exact caiFuMatchgateIdentities_pinned _
  · intro σ hσ
    rw [hQ] at hσ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
    simp_rw [rightSignature_one_table]
    exact caiFuMatchgateIdentities_pinned _

end Programs

end SymPlGH.Paper.Standalone
