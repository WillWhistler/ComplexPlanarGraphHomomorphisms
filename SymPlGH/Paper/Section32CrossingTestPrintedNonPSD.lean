module

public import SymPlGH.Paper.Section32CrossingTest

/-!
# The crossing test for `Y` not positive semidefinite, by the printed proof (Lemma 32.5)

The square `Y · 1_E · Y` of a symmetric `Y` through the class indicator `1_E` of a partition is
positive semidefinite, symmetric and, for `Y` with nonnegative entries, nonnegative; its matrix of
class sums is the square `L²` of the matrix `L` of class sums of `Y` (`outerSumR_square`).
If `L²` satisfies the rank-one equation at its nonzero entries, then every component of `L` whose
support is not bipartite has rank at most one (`nonPSD_of_square`): a nonbipartite component `C`
of `L` is connected by even walks, hence by nonzero entries of `L²`, and the rank-one equation on
`L²` makes the columns of `L` on `C` proportional.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CrossingTestPrinted

open SymPlGH.Cable SymPlGH.Drawn SymPlGH.TwoSorted SymPlGH.Real SymPlGH.Core SymPlGH.Statement
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Outer SymPlGH.Problem.GraphMatrix
open SymPlGH.Paper.CrossingTestNonPSD Matrix
open scoped BigOperators ComplexConjugate Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The indicator matrix `1_E` of a partition: `1` on related pairs, `0` elsewhere. -/
def annInd (E : Setoid ι) : Matrix ι ι ℝ := fun u v => if E.r u v then (1 : ℝ) else 0

/-- The class indicator vector of the `k`-th class. -/
def classRow (E : Setoid ι) : Matrix (Fin (setoidCount E)) ι ℝ :=
  fun k u => if E.r (setoidRep E k) u then (1 : ℝ) else 0

omit [DecidableEq ι] in
theorem annInd_eq_sum (E : Setoid ι) (a b : ι) :
    annInd E a b = ∑ k, classRow E k a * classRow E k b := by
  unfold annInd classRow
  rw [Finset.sum_eq_single (setoidIndex E a)]
  · have ha : E.r (setoidRep E (setoidIndex E a)) a := E.symm (setoidRep_rel E a)
    by_cases hab : E.r a b
    · simp [hab, ha, E.trans ha hab]
    · have hnb : ¬ E.r (setoidRep E (setoidIndex E a)) b := fun h => hab (E.trans (E.symm ha) h)
      simp [hab, ha, hnb]
  · intro k _ hk
    have : ¬ E.r (setoidRep E k) a := by
      intro h
      apply hk
      rw [← setoidIndex_setoidRep E k]
      exact (setoidIndex_eq_iff E _ _).mpr h
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq ι] in
theorem annInd_eq (E : Setoid ι) : annInd E = (classRow E)ᴴ * classRow E := by
  funext a b
  rw [annInd_eq_sum, Matrix.mul_apply]
  rfl

omit [DecidableEq ι] in
theorem annInd_posSemidef (E : Setoid ι) : (annInd E).PosSemidef := by
  rw [annInd_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq ι] in
/-- `Y · 1_E · Y` is positive semidefinite for symmetric `Y`. -/
theorem square_posSemidef (E : Setoid ι) (Y : Matrix ι ι ℝ) (symmY : Y.IsSymm) :
    (Y * annInd E * Y).PosSemidef := by
  have h : Yᴴ = Y := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact symmY
  have := (annInd_posSemidef E).conjTranspose_mul_mul_same Y
  rwa [h] at this

omit [DecidableEq ι] in
/-- `Y · 1_E · Y` is symmetric for symmetric `Y`. -/
theorem square_isSymm (E : Setoid ι) (Y : Matrix ι ι ℝ) (symmY : Y.IsSymm) :
    (Y * annInd E * Y).IsSymm := by
  have h := (square_posSemidef E Y symmY).isHermitian
  unfold Matrix.IsHermitian at h
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

omit [DecidableEq ι] in
/-- `Y · 1_E · Y` has nonnegative entries for `Y` with nonnegative entries. -/
theorem square_nonneg (E : Setoid ι) (Y : Matrix ι ι ℝ) (nnY : ∀ u v, 0 ≤ Y u v) :
    ∀ u v, 0 ≤ (Y * annInd E * Y) u v := by
  intro u v
  simp only [Matrix.mul_apply]
  refine Finset.sum_nonneg fun b _ => mul_nonneg (Finset.sum_nonneg fun a _ => ?_) (nnY _ _)
  refine mul_nonneg (nnY _ _) ?_
  unfold annInd; split_ifs <;> norm_num

omit [DecidableEq ι] in
theorem annInd_mulVec (E : Setoid ι) (w : ι → ℝ) :
    annInd E *ᵥ w = ∑ k, (classVec E (setoidRep E k) ⬝ᵥ w) • classVec E (setoidRep E k) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, annInd_eq_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  unfold classRow classVec
  ring

/-- **The matrix of class sums of `Y · 1_E · Y` is `L²`**, for `L` the matrix of class sums of
`Y`. -/
theorem outerSumR_square (E : Setoid ι) (Y : Matrix ι ι ℝ) (z z' : ι) :
    outerSumR E (Y * annInd E * Y) z z' =
      ∑ k : Fin (setoidCount E),
        partSums E Y (setoidIndex E z) k * partSums E Y k (setoidIndex E z') := by
  rw [outerSumR_eq_dot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, annInd_mulVec,
    Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, partSums, partSums,
    ← outerSumR_congr E Y (setoidRep_rel E z) (Setoid.refl' E (setoidRep E k)),
    ← outerSumR_congr E Y (Setoid.refl' E (setoidRep E k)) (setoidRep_rel E z'),
    outerSumR_eq_dot, outerSumR_eq_dot]
  ring

/-! ### The printed proof: even walks and proportional columns -/

section Walks

variable {d : ℕ} (L : Fin d → Fin d → ℝ)

/-- Two steps of the support of `L`. -/
def TwoStep (i j : Fin d) : Prop := ∃ k, L i k ≠ 0 ∧ L k j ≠ 0

/-- An edge, an even walk and an edge make an even walk. -/
theorem twoStep_of_edge_even_edge {a b c e : Fin d} (hab : L a b ≠ 0)
    (hbc : Relation.ReflTransGen (TwoStep L) b c) (hce : L c e ≠ 0) :
    Relation.ReflTransGen (TwoStep L) a e := by
  induction hbc generalizing e with
  | refl => exact Relation.ReflTransGen.single ⟨b, hab, hce⟩
  | tail _ hst ih =>
    obtain ⟨k, h1, h2⟩ := hst
    exact (ih h1).tail ⟨_, h2, hce⟩

theorem twoStep_symm (symL : ∀ i j, L i j = L j i) {i j : Fin d} (h : TwoStep L i j) :
    TwoStep L j i := by
  obtain ⟨k, h1, h2⟩ := h
  exact ⟨k, by rwa [symL], by rwa [symL]⟩

theorem even_symm (symL : ∀ i j, L i j = L j i) {i j : Fin d}
    (h : Relation.ReflTransGen (TwoStep L) i j) : Relation.ReflTransGen (TwoStep L) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (twoStep_symm L symL hst) ih

/-- Every vertex of a nonbipartite component of the support of a symmetric `L` is reached from
the root by an even walk. -/
theorem even_of_nonbipartite (symL : ∀ i j, L i j = L j i) (root : Fin d)
    (nonbip : ¬ IsBipartiteSymmetricSupportComponent L root) (x : Fin d)
    (hx : x ∈ symmetricSupportComponent L root) :
    Relation.ReflTransGen (TwoStep L) root x := by
  let Ev : Fin d → Prop := fun i => Relation.ReflTransGen (TwoStep L) root i
  let Od : Fin d → Prop := fun i => ∃ y, Ev y ∧ L y i ≠ 0
  have parity : ∀ i, i ∈ symmetricSupportComponent L root → Ev i ∨ Od i := by
    intro i hi
    induction hi with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases ih with he | ⟨y, hy, hyb⟩
      · exact Or.inr ⟨_, he, hbc⟩
      · exact Or.inl (hy.tail ⟨_, hyb, hbc⟩)
  by_cases both : ∃ w, Ev w ∧ Od w
  · obtain ⟨w, hwe, y, hye, hyw⟩ := both
    rcases parity x hx with he | ⟨y', hy'e, hy'x⟩
    · exact he
    · have hwy' : Relation.ReflTransGen (TwoStep L) w y' :=
        (even_symm L symL hwe).trans hy'e
      exact hye.trans (twoStep_of_edge_even_edge L hyw hwy' hy'x)
  · exfalso
    apply nonbip
    refine ⟨fun i => decide (Ev i), fun i j hi hj hij => ?_⟩
    by_cases hei : Ev i
    · have hoj : Od j := ⟨i, hei, hij⟩
      have hej : ¬ Ev j := fun h => both ⟨j, h, hoj⟩
      simp [hei, hej]
    · rcases parity i hi with h | ⟨y, hy, hyi⟩
      · exact absurd h hei
      · have hej : Ev j := hy.tail ⟨i, hyi, hij⟩
        simp [hei, hej]

end Walks

/-- **Lemma 32.5, the clause for `Y` not positive semidefinite, by the printed proof.** If the
matrix of class sums of `Y · 1_E · Y` satisfies the rank-one equation at its nonzero entries, then
every component of `A = partSums E Y` whose support is not bipartite has rank at most one. -/
theorem nonPSD_of_square (E : Setoid ι) (Y : Matrix ι ι ℝ) (symmY : Y.IsSymm)
    (nnY : ∀ u v, 0 ≤ Y u v)
    (sq : ∀ z z', outerSumR E (Y * annInd E * Y) z z' ≠ 0 →
      outerSumR E (Y * annInd E * Y) z z' * outerSumR E (Y * annInd E * Y) z' z =
        outerSumR E (Y * annInd E * Y) z z * outerSumR E (Y * annInd E * Y) z' z')
    (root : Fin (setoidCount E))
    (nonbip : ¬ IsBipartiteSymmetricSupportComponent (partSums E Y) root) :
    (symmetricPrincipalSupportMatrix (partSums E Y) root).rank ≤ 1 := by
  set L := partSums E Y with hLdef
  have symL : ∀ i j, L i j = L j i := fun i j => outerSumR_symm E symmY _ _
  have nnL : ∀ i j, 0 ≤ L i j := fun i j => outerSumR_nonneg E nnY _ _
  let col : Fin (setoidCount E) → Fin (setoidCount E) → ℝ := fun j k => L k j
  let P : Fin (setoidCount E) → Fin (setoidCount E) → ℝ := fun i j => ∑ k, L i k * L k j
  have hP : ∀ i j, outerSumR E (Y * annInd E * Y) (setoidRep E i) (setoidRep E j) = P i j := by
    intro i j
    rw [outerSumR_square, setoidIndex_setoidRep, setoidIndex_setoidRep]
  have Pdot : ∀ i j, P i j = ∑ k, col i k * col j k := fun i j =>
    Finset.sum_congr rfl fun k _ => by simp only [col]; rw [symL i k]
  have Psymm : ∀ i j, P i j = P j i := fun i j => by
    rw [Pdot, Pdot]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have Peq : ∀ i j, P i j ≠ 0 → P i j * P i j = P i i * P j j := by
    intro i j h
    have := sq (setoidRep E i) (setoidRep E j) (by rwa [hP])
    rw [hP, hP, hP, hP, Psymm j i] at this
    exact this
  -- Cauchy–Schwarz equality: a nonzero entry of `P` makes two columns proportional.
  have prop : ∀ i j, P i j ≠ 0 → col j = (P i j / P i i) • col i := by
    intro i j h
    have hii : P i i ≠ 0 := by
      intro h0; apply h
      have := Peq i j h
      rw [h0, zero_mul] at this
      exact mul_self_eq_zero.mp this
    set c := P i j / P i i with hc
    have hsum : ∑ k, (col j k - c * col i k) ^ 2 = 0 := by
      have expand : ∑ k, (col j k - c * col i k) ^ 2 =
          P j j - 2 * c * P i j + c ^ 2 * P i i := by
        rw [Pdot j j, Pdot i j, Pdot i i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [expand, hc]
      field_simp
      have := Peq i j h
      nlinarith [this]
    funext k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (col j k - c * col i k))).mp
      hsum k (Finset.mem_univ k)
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (col j k - c * col i k), pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp hk]
  -- Columns reached by even walks lie in the span of the root column.
  have even_span : ∀ x, Relation.ReflTransGen (TwoStep L) root x →
      col x ∈ Submodule.span ℝ {col root} := by
    intro x hx
    induction hx with
    | refl => exact Submodule.subset_span rfl
    | tail _ hst ih =>
      rename_i a b _
      obtain ⟨k, h1, h2⟩ := hst
      have hpos : P a b ≠ 0 := by
        apply ne_of_gt
        have hterm : 0 < L a k * L k b :=
          mul_pos (lt_of_le_of_ne (nnL _ _) (Ne.symm h1)) (lt_of_le_of_ne (nnL _ _) (Ne.symm h2))
        exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun k => L a k * L k b)
          (fun k _ => mul_nonneg (nnL _ _) (nnL _ _)) (Finset.mem_univ k))
      rw [prop a b hpos]
      exact Submodule.smul_mem _ _ ih
  -- The columns of the principal block lie in the span of the restricted root column.
  let C := symmetricSupportComponent L root
  let w : C → ℝ := fun i => col root i.val
  have hcols : Set.range (symmetricPrincipalSupportMatrix L root).col ⊆
      (Submodule.span ℝ {w} : Set (C → ℝ)) := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (even_span j.val (even_of_nonbipartite L symL root nonbip j.val j.property))
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    funext i
    have := congrFun ha i.val
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    simp only [w, Matrix.col_apply, symmetricPrincipalSupportMatrix]
    rw [this]
  rw [← Matrix.finrank_span_range_col]
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range (symmetricPrincipalSupportMatrix L root).col))
      ≤ Module.finrank ℝ (Submodule.span ℝ {w}) :=
        Submodule.finrank_mono (Submodule.span_le.mpr hcols)
    _ ≤ 1 := by
        refine le_trans (finrank_span_le_card ({w} : Set (C → ℝ))) ?_
        simp

end SymPlGH.Paper.CrossingTestPrinted
