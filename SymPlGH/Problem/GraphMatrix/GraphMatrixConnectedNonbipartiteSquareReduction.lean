module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGAdaptiveHardSource
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveAdaptiveHardSource
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRectangularRankMinor

@[expose] public section

attribute [local simp] Function.swap

/-!
# Squaring a connected nonbipartite support matrix

The two-step support of a connected symmetric nonbipartite relation is
connected. For a nonnegative matrix, each such two-step edge is a positive
entry of the matrix square. This reduces the connected nonnegative case of
the Bulatov–Grohe source to the already isolated positive-matrix source,
using the paid series-square graph query.
-/

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement

private def TwoStepAdj {α : Type*} (R : α → α → Prop) (i j : α) : Prop :=
  ∃ k, R i k ∧ R k j

private theorem twoStepReach_all_of_connected_nonbipartite
    {α : Type*} (R : α → α → Prop)
    (hsymm : ∀ i j, R i j → R j i)
    (root : α)
    (hconnected : ∀ j, Relation.ReflTransGen R root j)
    (hnonbip : ¬ ∃ colour : α → Bool,
      ∀ i j, R i j → colour i ≠ colour j) :
    ∀ j, Relation.ReflTransGen (TwoStepAdj R) root j := by
  classical
  let C : α → Prop := fun x =>
    Relation.ReflTransGen (TwoStepAdj R) root x
  let D : α → Prop := fun x => ∃ y, C y ∧ R y x
  have htwoSymm : Std.Symm (TwoStepAdj R) := by
    constructor
    intro i j hij
    obtain ⟨k, hik, hkj⟩ := hij
    exact ⟨k, hsymm k j hkj, hsymm i k hik⟩
  have hcover : ∀ x, C x ∨ D x := by
    intro x
    induction hconnected x with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail hpath hedge ih =>
        rename_i middle last
        rcases ih with hc | ⟨c, hc, hcm⟩
        · exact Or.inr ⟨middle, hc, hedge⟩
        · exact Or.inl (hc.tail ⟨middle, hcm, hedge⟩)
  have hDstep : ∀ {x y}, D x → TwoStepAdj R x y → D y := by
    intro x y hdx hxy
    obtain ⟨z, hcz, hzx⟩ := hdx
    obtain ⟨k, hxk, hky⟩ := hxy
    have hck : C k := hcz.tail ⟨x, hzx, hxk⟩
    exact ⟨k, hck, hky⟩
  have hCDpath : ∀ {x y}, C x → D x →
      Relation.ReflTransGen (TwoStepAdj R) x y → C y ∧ D y := by
    intro x y hcx hdx hpath
    induction hpath with
    | refl => exact ⟨hcx, hdx⟩
    | tail hpath hedge ih =>
        exact ⟨ih.1.tail hedge, hDstep ih.2 hedge⟩
  have hD_of_overlap : ∀ {x}, C x → D x → ∀ y, C y → D y := by
    intro x hcx hdx y hcy
    letI : Std.Symm (TwoStepAdj R) := htwoSymm
    have hxy : Relation.ReflTransGen (TwoStepAdj R) x y :=
      (symm hcx).trans hcy
    exact (hCDpath hcx hdx hxy).2
  have hall_of_overlap : ∀ {x}, C x → D x → ∀ y, C y := by
    intro x hcx hdx y
    rcases hcover y with hcy | ⟨z, hcz, hzy⟩
    · exact hcy
    · obtain ⟨w, hcw, hwz⟩ := hD_of_overlap hcx hdx z hcz
      exact hcw.tail ⟨z, hwz, hzy⟩
  by_contra hnotall
  have hseparate : ∀ i j, C i → R i j → ¬ C j := by
    intro i j hci hij hcj
    have hdi : D i := ⟨j, hcj, hsymm i j hij⟩
    exact hnotall (hall_of_overlap hci hdi)
  apply hnonbip
  refine ⟨fun i => decide (C i), ?_⟩
  intro i j hij
  rcases hcover i with hci | hdi
  · have hncj : ¬ C j := hseparate i j hci hij
    simp [hci, hncj]
  · obtain ⟨z, hcz, hzi⟩ := hdi
    have hcj : C j := hcz.tail ⟨i, hzi, hij⟩
    have hnci : ¬ C i := by
      intro hci
      exact hnotall (hall_of_overlap hci ⟨z, hcz, hzi⟩)
    simp [hnci, hcj]

private theorem exists_neighbor_of_reach_ne
    {α : Type*} (R : α → α → Prop)
    {i j : α} (hpath : Relation.ReflTransGen R i j) :
    j ≠ i → ∃ k, R i k := by
  induction hpath with
  | refl =>
      intro hne
      exact (hne rfl).elim
  | tail hpath hedge ih =>
      rename_i middle last
      intro _
      by_cases hmi : middle = i
      · subst middle
        exact ⟨last, hedge⟩
      · exact ih hmi

private theorem square_entry_realization
    {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K)
    (realize : K →+* ℝ) (i j : Fin n) :
    realize ((M * M) i j) =
      ∑ k, realize (M i k) * realize (M k j) := by
  simp [Matrix.mul_apply]

/-- Every state of a connected nonbipartite nonnegative matrix has a
positive diagonal in the exact matrix square. -/
theorem connectedNonbipartite_square_positiveDiagonal
    {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K)
    (realize : K →+* ℝ)
    (hinjective : Function.Injective realize)
    (hsymm : ∀ i j, M i j = M j i)
    (hnonneg : ∀ i j, 0 ≤ realize (M i j))
    (root : Fin n)
    (hconnected : symmetricSupportComponent M root = Set.univ)
    (hrank : 2 ≤ M.rank) :
    ∀ i, 0 < realize ((M * M) i i) := by
  have hn : 1 < Fintype.card (Fin n) := by
    have hle := M.rank_le_card_height
    simpa only [Fintype.card_fin] using lt_of_lt_of_le hrank hle
  intro i
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card hn i
  have hi : i ∈ symmetricSupportComponent M root := by
    rw [hconnected]
    trivial
  have hj : j ∈ symmetricSupportComponent M root := by
    rw [hconnected]
    trivial
  have hpath := symmetricSupportComponent_connected M hsymm root
    ⟨i, hi⟩ ⟨j, hj⟩
  obtain ⟨k, hik'⟩ :=
    exists_neighbor_of_reach_ne (SymmetricSupportAdj M) hpath hji
  have hik : M i k ≠ 0 := hik'
  have hki : M k i ≠ 0 := by simpa only [hsymm k i] using hik
  have hrpos (a b : Fin n) (hab : M a b ≠ 0) :
      0 < realize (M a b) := by
    have hreal : realize (M a b) ≠ 0 := by
      intro heq
      apply hab
      apply hinjective
      simpa using heq
    exact lt_of_le_of_ne (hnonneg a b) (Ne.symm hreal)
  rw [square_entry_realization]
  apply Finset.sum_pos' (fun x _ => mul_nonneg (hnonneg i x) (hnonneg x i))
  exact ⟨k, Finset.mem_univ _, mul_pos (hrpos i k hik) (hrpos k i hki)⟩

/-- For a connected nonbipartite support, two-step walks connect all
states, and nonnegative weights turn each step into a nonzero square entry. -/
theorem connectedNonbipartite_square_connected
    {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K)
    (realize : K →+* ℝ)
    (hinjective : Function.Injective realize)
    (hsymm : ∀ i j, M i j = M j i)
    (hnonneg : ∀ i j, 0 ≤ realize (M i j))
    (root : Fin n)
    (hconnected : symmetricSupportComponent M root = Set.univ)
    (hnonbip : ¬ IsBipartiteSymmetricSupportComponent M root) :
    symmetricSupportComponent (M * M) root = Set.univ := by
  let R := SymmetricSupportAdj M
  have hR_symm : ∀ i j, R i j → R j i := by
    intro i j hij
    simpa only [R, SymmetricSupportAdj, hsymm j i] using hij
  have hR_connected : ∀ j, Relation.ReflTransGen R root j := by
    intro j
    have hj : j ∈ symmetricSupportComponent M root := by
      rw [hconnected]
      trivial
    exact hj
  have hR_nonbip : ¬ ∃ colour : Fin n → Bool,
      ∀ i j, R i j → colour i ≠ colour j := by
    intro hcolour
    apply hnonbip
    obtain ⟨colour, hflip⟩ := hcolour
    refine ⟨colour, ?_⟩
    intro i j _ _ hij
    exact hflip i j hij
  have htwo := twoStepReach_all_of_connected_nonbipartite
    R hR_symm root hR_connected hR_nonbip
  have hrpos (a b : Fin n) (hab : M a b ≠ 0) :
      0 < realize (M a b) := by
    have hreal : realize (M a b) ≠ 0 := by
      intro heq
      apply hab
      apply hinjective
      simpa using heq
    exact lt_of_le_of_ne (hnonneg a b) (Ne.symm hreal)
  have hsquareEdge : ∀ i j, TwoStepAdj R i j →
      SymmetricSupportAdj (M * M) i j := by
    intro i j ⟨k, hik, hkj⟩
    have hpos : 0 < realize ((M * M) i j) := by
      rw [square_entry_realization]
      apply Finset.sum_pos' (fun x _ => mul_nonneg (hnonneg i x) (hnonneg x j))
      exact ⟨k, Finset.mem_univ _, mul_pos (hrpos i k hik) (hrpos k j hkj)⟩
    intro hzero
    have : realize ((M * M) i j) = 0 := by simpa [hzero]
    exact (ne_of_gt hpos) this
  apply Set.eq_univ_iff_forall.mpr
  intro j
  have hj := htwo j
  induction hj with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpath hedge ih =>
      rename_i middle last
      exact ih.tail (hsquareEdge middle last hedge)

private theorem connectedNonbipartite_square_rankTwo
    {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K)
    (realize : K →+* ℝ)
    (hinjective : Function.Injective realize)
    (hsymm : ∀ i j, M i j = M j i)
    (hrank : 2 ≤ M.rank) :
    2 ≤ (M * M).rank := by
  let N : Matrix (Fin n) (Fin n) ℝ := M.map realize
  have hNrank : 2 ≤ N.rank := by
    obtain ⟨i, r, j, s, hminor⟩ :=
      exists_nonzero_rectangular_minor_of_rank_two M hrank
    apply rank_two_of_nonzero_rectangular_minor N i r j s
    intro hminorN
    apply hminor
    apply hinjective
    simpa only [map_mul, N, Matrix.map_apply] using hminorN
  have hNtranspose : N.transpose = N := by
    ext i j
    change realize (M j i) = realize (M i j)
    rw [hsymm j i]
  have hNpowerRank : 2 ≤ (N * N).rank := by
    have hrewrite : N * N = N.transpose * N := by
      rw [hNtranspose]
    rw [hrewrite, Matrix.rank_transpose_mul_self]
    exact hNrank
  have hentry (i j : Fin n) :
      realize ((M * M) i j) = (N * N) i j := by
    simp [N, Matrix.mul_apply]
  obtain ⟨i, r, j, s, hminor⟩ :=
    exists_nonzero_rectangular_minor_of_rank_two (N * N) hNpowerRank
  apply rank_two_of_nonzero_rectangular_minor (M * M) i r j s
  intro hminorM
  apply hminor
  have hmapped := congrArg realize hminorM
  simpa only [map_mul, hentry] using hmapped

/-- The positive-matrix adaptive hard source suffices for every
connected, nonbipartite symmetric nonnegative exact matrix. -/
theorem BGConnectedMatrixAdaptiveHardSource.of_positive
    (hpositive : BGPositiveMatrixAdaptiveHardSource) :
    BGConnectedMatrixAdaptiveHardSource := by
  intro n P M realize hinjective hsymm hnonneg root
    hconnected hnonbip hrank
  let A : Matrix (Fin n) (Fin n) P.K := M
  have hAtranspose : A.transpose = A := by
    ext i j
    change M j i = M i j
    exact hsymm j i
  have hBtranspose : (A * A).transpose = A * A := by
    rw [Matrix.transpose_mul, hAtranspose]
  have hBsymm : ∀ i j, (A * A) i j = (A * A) j i := by
    intro i j
    have hij := congrArg
      (fun B : Matrix (Fin n) (Fin n) P.K => B i j) hBtranspose
    simpa only [Matrix.transpose_apply] using hij.symm
  have hBnonneg : ∀ i j, 0 ≤ realize ((A * A) i j) := by
    intro i j
    rw [square_entry_realization A]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hnonneg i k) (hnonneg k j))
  have hBdiag : ∀ i, 0 < realize ((A * A) i i) :=
    connectedNonbipartite_square_positiveDiagonal A realize hinjective
      hsymm hnonneg root hconnected hrank
  have hBconnected : symmetricSupportComponent (A * A) root = Set.univ :=
    connectedNonbipartite_square_connected A realize hinjective
      hsymm hnonneg root hconnected hnonbip
  have hBrank : 2 ≤ (A * A).rank :=
    connectedNonbipartite_square_rankTwo A realize hinjective hsymm hrank
  have hBhard := graphMatrixStructuredTuringHard_of_connected_positive_diagonal
    hpositive P (A * A) realize hinjective hBsymm hBnonneg hBdiag
    root hBconnected hBrank
  exact graphMatrixStructuredTuringHard_of_square P A hBhard

/-- The component numbering and pinning transfers
turn the positive source into the full Bulatov–Grohe interface. -/
theorem BGRealizedAdaptiveHardSource.of_positive
    (hpositive : BGPositiveMatrixAdaptiveHardSource) :
    BGRealizedAdaptiveHardSource :=
  BGRealizedAdaptiveHardSource.of_connectedPrincipal
    (BGConnectedPrincipalAdaptiveHardSource.of_connectedMatrix
      (BGConnectedMatrixAdaptiveHardSource.of_positive hpositive))

end SymPlGH.Problem.GraphMatrix
