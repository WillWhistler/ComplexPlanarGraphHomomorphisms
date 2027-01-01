module

public import SymPlGH.Tensor.Symmetry.Spectral
public import SymPlGH.Literature.CompactOpeningExpectState

/-!
# Factoring through a class of objects by finitely many maps

See Lemma 43.6, second paragraph
(the choice of the maps `b`). In a `ℂ`-linear dagger category with a faithful
positive functional on every endomorphism algebra, fix an object `X` with
finite-dimensional endomorphisms and a family `O` of objects. The span `J` of the
endomorphisms `h ≫ g` of `X` factoring through objects of `O` is a two-sided
`*`-ideal of `End X`. Writing `a = ∑ b_i^* b_i` over a basis of `J`, the support
projection `e` of `a` lies in `J` and fixes `J`; since `x^* x ∈ J` for every
`x : W ⟶ X` from an object of `O`, positivity gives `x ≫ e = x`. Expanding `e ∈ J`
yields finitely many `h_l : X ⟶ B_l`, `g_l : B_l ⟶ X` with `B_l` in `O` such that
every such `x` equals `∑ (x ≫ h_l) ≫ g_l` (`exists_factorization`). This replaces
the decomposition of `R_i^∨ R_j` into simples in the text.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces.Sharp

open CategoryTheory
open SymPlGH.ComplexDagger

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

/-- A sum of squares vanishes only when every term vanishes. -/
theorem eq_zero_of_sum_squares {X : C} (τ : d.RowState X) {ι : Type*} (s : Finset ι)
    {Y : ι → C} (f : ∀ i, X ⟶ Y i) (h : ∑ i ∈ s, f i ≫ d.adjoint (f i) = 0) :
    ∀ i ∈ s, f i = 0 := by
  have hsum : ∑ i ∈ s, (τ.functional (f i ≫ d.adjoint (f i))).re = 0 := by
    rw [← Complex.re_sum, ← map_sum, h, map_zero, Complex.zero_re]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => τ.positive (Y i) (f i)).mp hsum
  intro i hi
  exact τ.faithful (Y i) (f i) (Complex.ext (hz i hi) (τ.square_im_eq_zero (f i)))

/-- The endomorphisms of `X` factoring through objects of `O`. -/
def throughSet {ι : Type*} (O : ι → C) (X : C) : Set (X ⟶ X) :=
  {k | ∃ (w : ι) (h : X ⟶ O w) (g : O w ⟶ X), k = h ≫ g}

/-- The span of the maps through the class is closed under composition on the left. -/
theorem comp_mem_span_left {ι : Type*} (O : ι → C) {X : C} (m : X ⟶ X) {k : X ⟶ X}
    (hk : k ∈ Submodule.span ℂ (throughSet O X)) :
    m ≫ k ∈ Submodule.span ℂ (throughSet O X) := by
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨w, h, g, rfl⟩ := hk
    exact Submodule.subset_span ⟨w, m ≫ h, g, by simp⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Preadditive.comp_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c hx

/-- The span of the maps through the class is closed under composition on the right. -/
theorem comp_mem_span_right {ι : Type*} (O : ι → C) {X : C} (m : X ⟶ X) {k : X ⟶ X}
    (hk : k ∈ Submodule.span ℂ (throughSet O X)) :
    k ≫ m ∈ Submodule.span ℂ (throughSet O X) := by
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨w, h, g, rfl⟩ := hk
    exact Submodule.subset_span ⟨w, h, g ≫ m, by simp⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Preadditive.add_comp]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c hx

/-- **Finite factorization through a class of objects** (Lemma 43.6, the maps `b`). -/
theorem exists_factorization (rows : ∀ X : C, d.RowState X) (X : C)
    [FiniteDimensional ℂ (X ⟶ X)] {ι : Type*} (O : ι → C) :
    ∃ (N : ℕ) (k : Fin N → ι) (h : ∀ l, X ⟶ O (k l)) (g : ∀ l, O (k l) ⟶ X),
      ∀ (w : ι) (x : O w ⟶ X), x = ∑ l, (x ≫ h l) ≫ g l := by
  classical
  set J := Submodule.span ℂ (throughSet O X) with hJ
  let b := Module.finBasis ℂ J
  let a : X ⟶ X := ∑ i, d.adjoint (b i : X ⟶ X) ≫ (b i : X ⟶ X)
  have sa : d.adjoint a = a := by
    simp only [a, map_sum, d.adjoint_comp, d.adjoint_adjoint]
  obtain ⟨Λ, E, live, orth, selfAdj, total, spec, -⟩ :=
    Tensor.Symmetry.exists_spectralProjections (rows X) a sa
  have aE : ∀ μ ∈ Λ, a ≫ E μ = μ • E μ := by
    intro μ hμ
    rw [spec, Preadditive.sum_comp, Finset.sum_eq_single μ]
    · rw [Linear.smul_comp, orth μ hμ μ hμ]; simp
    · intro ν hν ne
      rw [Linear.smul_comp, orth ν hν μ hμ]; simp [ne]
    · intro h; exact absurd hμ h
  let e : X ⟶ X := ∑ μ ∈ Λ.filter (· ≠ 0), E μ
  let q : X ⟶ X := ∑ μ ∈ Λ.filter (· = 0), E μ
  have eq_q : q = 𝟙 X - e := by
    rw [← total, ← Finset.sum_filter_add_sum_filter_not Λ (· = 0)]
    simp [q, e]
  have aJ : a ∈ J := Submodule.sum_mem _ fun i _ => comp_mem_span_left O _ (b i).2
  have eJ : e ∈ J := by
    refine Submodule.sum_mem _ fun μ hμ => ?_
    obtain ⟨hμΛ, hμ0⟩ := Finset.mem_filter.mp hμ
    have : E μ = μ⁻¹ • (a ≫ E μ) := by
      rw [aE μ hμΛ, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (comp_mem_span_right O _ aJ)
  have qsa : d.adjoint q = q := by
    simp only [q, map_sum]
    exact Finset.sum_congr rfl fun μ hμ => selfAdj μ (Finset.mem_filter.mp hμ).1
  have aq : a ≫ q = 0 := by
    simp only [q, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    obtain ⟨hμΛ, hμ0⟩ := Finset.mem_filter.mp hμ
    rw [aE μ hμΛ, hμ0, zero_smul]
  have bq : ∀ i, (b i : X ⟶ X) ≫ q = 0 := by
    have hs : ∑ i, (q ≫ d.adjoint (b i : X ⟶ X)) ≫ d.adjoint (q ≫ d.adjoint (b i : X ⟶ X)) = 0 := by
      simp only [d.adjoint_comp, d.adjoint_adjoint, qsa, Category.assoc]
      rw [← Preadditive.comp_sum]
      simp only [← Category.assoc]
      rw [← Preadditive.sum_comp]
      change q ≫ a ≫ q = 0
      rw [aq, Limits.comp_zero]
    intro i
    have := eq_zero_of_sum_squares (rows X) Finset.univ _ hs i (Finset.mem_univ i)
    have := congrArg d.adjoint this
    rwa [d.adjoint_comp, d.adjoint_adjoint, qsa, map_zero] at this
  have Jq : ∀ k ∈ J, k ≫ q = 0 := by
    intro k hk
    have hk' : k = ∑ i, (b.repr ⟨k, hk⟩ i) • (b i : X ⟶ X) := by
      have := congrArg Subtype.val (b.sum_repr ⟨k, hk⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    rw [hk', Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [Linear.smul_comp, bq i, smul_zero]
  have fix : ∀ (w : ι) (x : O w ⟶ X), x ≫ e = x := by
    intro w x
    have hxq : x ≫ q = 0 := by
      have hm : d.adjoint x ≫ x ∈ J := Submodule.subset_span ⟨w, d.adjoint x, x, rfl⟩
      have h0 : d.adjoint (x ≫ q) ≫ d.adjoint (d.adjoint (x ≫ q)) = 0 := by
        rw [d.adjoint_adjoint, d.adjoint_comp, qsa, Category.assoc,
          show d.adjoint x ≫ x ≫ q = (d.adjoint x ≫ x) ≫ q by rw [Category.assoc],
          Jq _ hm, Limits.comp_zero]
      have := (rows X).faithful (O w) _ (by rw [h0, map_zero])
      have := congrArg d.adjoint this
      rwa [d.adjoint_adjoint, map_zero] at this
    have : x ≫ q = x - x ≫ e := by rw [eq_q, Preadditive.comp_sub, Category.comp_id]
    rw [hxq] at this
    exact (sub_eq_zero.mp this.symm).symm
  obtain ⟨N, c, s, hs⟩ := Submodule.mem_span_set'.mp eJ
  choose k h g hk using fun l => (s l).2
  refine ⟨N, k, fun l => c l • h l, g, fun w x => ?_⟩
  conv_lhs => rw [← fix w x, ← hs]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hk l, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, Category.assoc]

end SymPlGH.Decision.Spaces.Sharp
