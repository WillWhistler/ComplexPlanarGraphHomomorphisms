module

public import SymPlGH.Paper.Companions.OrderEight

/-!
# Lemma 50.11: no matrix of the bicharacter form has the values of `C₈`

A matrix `M` on a finite set of colours has the *bicharacter form* if
`M(x, x') = θ(x) θ(x') b(a(x), a(x'))` for a nondegenerate symmetric bicharacter `b` of a
finite abelian group `Ξ`, a map `a` of the colours onto `Ξ` and complex numbers `θ(x)`. Then the
value of `M` differs from that of `C₈` on one of the following plane multigraphs: a vertex with
`k` loops, `0 ≤ k ≤ 8`; two vertices joined by `k` parallel edges, `1 ≤ k ≤ 64`; and two vertices
joined by two parallel edges, with a loop at the first. In particular no nonbipartite twinned
Hadamard matrix of group type has the value of `C₈` on every plane multigraph.

The numbers `θ(x)` are arbitrary. The values on the first two kinds of graphs make every entry of
`M` a fourth root of unity, so that no `θ(x)` vanishes in the end; the comparison uses only the
form itself.
-/

@[expose] public section

namespace SymPlGH.Paper.PrintedForms

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example SymPlGH.Paper.OrderEight
open SymPlGH.Paper.Companions

/-- A matrix has the **bicharacter form** on the finite abelian group `Ξ` if
`D(x, x') = θ(x) θ(x') b(a(x), a(x'))` for a map `a` of the colours onto `Ξ`, a nondegenerate
symmetric bicharacter `b` of `Ξ` and complex numbers `θ(x)`. -/
def HasBicharacterFormPrinted {C : Type} (D : Matrix C C ℂ) (Ξ : Type) [AddCommGroup Ξ] : Prop :=
  ∃ (a : C → Ξ) (b : Ξ → Ξ → ℂ) (θ : C → ℂ), Function.Surjective a ∧
    IsNondegenerateSymmetricBicharacter b ∧ ∀ x x', D x x' = θ x * θ x' * b (a x) (a x')

/-- No matrix of the bicharacter form agrees with `C₈` on the comparison graphs. -/
theorem not_agreesOnComparisonGraphs_orderEight_of_bicharacterFormPrinted {C Ξ : Type}
    [Fintype C] [AddCommGroup Ξ] [Fintype Ξ] {D : Matrix C C ℂ}
    (hD : HasBicharacterFormPrinted D Ξ) : ¬ AgreesOnComparisonGraphs D orderEightComplex := by
  rintro ⟨hloop, hbundle, hthird⟩
  obtain ⟨a, b, θ, ha, hb, hform⟩ := hD
  have hform' : ∀ x x', D x x' = 1 * θ x * θ x' * b (a x) (a x') := fun x x' => by
    rw [hform, one_mul]
  simp only [partitionFunction_loopGraph] at hloop
  simp only [partitionFunction_bundleGraph] at hbundle
  rw [partitionFunction_bundleLoopGraph, partitionFunction_bundleLoopGraph,
    sum_orderEightComplex_bundleLoop] at hthird
  -- eight colours
  have hcard : Fintype.card C = 8 := by
    have := hloop 0 (by norm_num)
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at this
    exact_mod_cast this
  let e : C ≃ Fin 8 := Fintype.equivFinOfCardEq hcard
  -- the entries
  have h4 : ∀ x y, D x y ^ 4 = 1 := by
    intro x y
    let f : Fin 8 × Fin 8 → ℂ := fun p => D (e.symm p.1) (e.symm p.2)
    let g : Fin 8 × Fin 8 → ℂ := fun p => orderEightComplex p.1 p.2
    have hfg : ∀ k, 1 ≤ k → k ≤ Fintype.card (Fin 8 × Fin 8) →
        ∑ p, f p ^ k = ∑ p, g p ^ k := by
      intro k hk1 hk
      simp only [Fintype.card_prod, Fintype.card_fin] at hk
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← hbundle k hk1 (by omega),
        ← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact e.symm.sum_comp (fun y => D (e.symm x) y ^ k)
    obtain ⟨q, hq⟩ := exists_eq_of_sum_pow_eq f g hfg (e x, e y)
    simp only [f, g, Equiv.symm_apply_apply] at hq
    rw [hq]
    exact orderEightComplex_pow_four q.1 q.2
  -- the diagonal
  have hdiag : ∀ x, D x x = 1 ∨ D x x = Complex.I := by
    intro x
    let f : Fin 8 → ℂ := fun i => D (e.symm i) (e.symm i)
    let g : Fin 8 → ℂ := fun i => orderEightComplex i i
    have hfg : ∀ k, 1 ≤ k → k ≤ Fintype.card (Fin 8) → ∑ i, f i ^ k = ∑ i, g i ^ k := by
      intro k _ hk
      rw [Fintype.card_fin] at hk
      rw [← hloop k hk]
      exact e.symm.sum_comp (fun y => D y y ^ k)
    obtain ⟨j, hj⟩ := exists_eq_of_sum_pow_eq f g hfg (e x)
    simp only [f, g, Equiv.symm_apply_apply] at hj
    rw [hj, orderEightComplex_diag]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have htrace : ∑ x, D x x = 4 + 4 * Complex.I := by
    have := hloop 1 (by norm_num)
    simp only [pow_one] at this
    rw [this, sum_orderEightComplex_diag]
  exact false_of_bicharacterFormOnto_of_entries ha hb hform' hcard h4 hdiag htrace hthird

/-- **Lemma 50.11 (no matrix of the bicharacter form has the values of `C₈`).** Let `M` be a
matrix of the bicharacter form, `M(x, x') = θ(x) θ(x') b(a(x), a(x'))` with `a` onto a finite
abelian group, `b` a nondegenerate symmetric bicharacter and arbitrary complex numbers `θ(x)`.
Then the value of `M` differs from that of `C₈` on one of the following plane multigraphs: a
vertex with `k` loops, `0 ≤ k ≤ 8`; two vertices joined by `k` parallel edges, `1 ≤ k ≤ 64`; and
two vertices joined by two parallel edges, with a loop at the first. In particular no
nonbipartite twinned Hadamard matrix of group type has the value of `C₈` on every plane
multigraph. -/
theorem groupType_printed :
    (∀ (k : ℕ), (loopGraph k).IsPlane) ∧ (∀ (k : ℕ), (bundleGraph k).IsPlane) ∧
      bundleLoopGraph.IsPlane ∧
    (∀ {C Ξ : Type} [Fintype C] [AddCommGroup Ξ] [Fintype Ξ] (D : Matrix C C ℂ),
      HasBicharacterFormPrinted D Ξ → ¬ AgreesOnComparisonGraphs D orderEightComplex) ∧
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M),
      IsAbelianCharacterTable T.core → ¬ HasPlanarValuesOfOrderEight (Matrix.of M)) :=
  ⟨loopGraph_isPlane, bundleGraph_isPlane, bundleLoopGraph_isPlane,
    fun _ hD => not_agreesOnComparisonGraphs_orderEight_of_bicharacterFormPrinted hD,
    fun T hT => not_hasPlanarValuesOfOrderEight_twinnedHadamard T hT⟩

end SymPlGH.Paper.PrintedForms
