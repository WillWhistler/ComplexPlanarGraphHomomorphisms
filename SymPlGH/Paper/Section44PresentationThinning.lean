module

public import SymPlGH.Decision.Spaces.Graded.WrapMem
public import SymPlGH.Decision.Loops.Cut.SumParts

/-!
# A presentation has at most `dim End X` summands (Section 41.4, (VB2))

Rule (VB2) of Section 41.4, *Within the bounds*, bounds the terms of a presentation of an object `X` by the square of
its dimension. A presentation `Σ_i w_i j_i j_i^* = 1` of `X` can be thinned to at most `dim_ℂ End(X)` of its
summands, with the same words and presenting maps and new positive weights (`exists_thin_pres`): among the subsets of
summands with positive weights presenting `X` take one of least size; the self-adjoint maps `A_i = j_i j_i^*` of a
least subset are linearly independent over `ℂ`. Indeed a complex relation `Σ c_i A_i = 0` with `c_k ≠ 0`, multiplied
by `c̄_k` and added to its adjoint, is the real relation with coefficients `b_i = 2 Re(c̄_k c_i)`, `b_k > 0`; moving
the weights along it until the first one vanishes gives a smaller subset.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedRows

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Loops.Cut

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Elim

variable {X : C} {ι : Type} (A : ι → (X ⟶ X)) (hA : ∀ i, d.adjoint (A i) = A i)

/-- A subset of the summands with positive weights summing to the identity. -/
def Feasible (I : Finset ι) : Prop :=
  ∃ w : ι → ℝ, (∀ i ∈ I, 0 < w i) ∧ ∑ i ∈ I, (w i : ℂ) • A i = 𝟙 X

include hA in
/-- **A complex relation among self-adjoint maps gives a real relation** with a positive coefficient at a given
index of nonzero coefficient. -/
theorem real_relation (I : Finset ι) (c : ι → ℂ) (hc : ∑ i ∈ I, c i • A i = 0) (k : ι) (hk : c k ≠ 0) :
    ∃ b : ι → ℝ, 0 < b k ∧ ∑ i ∈ I, (b i : ℂ) • A i = 0 := by
  have hadj : ∑ i ∈ I, (starRingEnd ℂ) (c i) • A i = 0 := by
    have := congrArg (fun f => d.adjoint f) hc
    simp only [map_sum, LinearMap.map_smulₛₗ, hA, map_zero] at this
    exact this
  refine ⟨fun i => 2 * ((starRingEnd ℂ) (c k) * c i).re, ?_, ?_⟩
  · have : ((starRingEnd ℂ) (c k) * c k).re = Complex.normSq (c k) := by
      rw [mul_comm, Complex.mul_conj]; simp
    simp only [this]
    have := Complex.normSq_pos.2 hk
    linarith
  · have e : ∀ i, ((2 * ((starRingEnd ℂ) (c k) * c i).re : ℝ) : ℂ) =
        (starRingEnd ℂ) (c k) * c i + c k * (starRingEnd ℂ) (c i) := by
      intro i
      have h1 : (starRingEnd ℂ) (c k) * c i + c k * (starRingEnd ℂ) (c i) =
          (starRingEnd ℂ) (c k) * c i + (starRingEnd ℂ) ((starRingEnd ℂ) (c k) * c i) := by
        simp [mul_comm]
      rw [h1, Complex.add_conj]
    have : ∑ i ∈ I, (((2 * ((starRingEnd ℂ) (c k) * c i).re : ℝ)) : ℂ) • A i =
        (starRingEnd ℂ) (c k) • ∑ i ∈ I, c i • A i + c k • ∑ i ∈ I, (starRingEnd ℂ) (c i) • A i := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e i, smul_smul, smul_smul, add_smul]
    rw [this, hc, hadj, smul_zero, smul_zero, add_zero]

include hA in
/-- **A feasible subset of least size has linearly independent maps.** -/
theorem linearIndependent_of_min (I : Finset ι) (hI : Feasible A I)
    (hmin : ∀ I' : Finset ι, Feasible A I' → I.card ≤ I'.card) :
    LinearIndependent ℂ (fun i : I => A i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  by_contra hne
  let c : ι → ℂ := fun i => if h : i ∈ I then g ⟨i, h⟩ else 0
  have hc : ∑ i ∈ I, c i • A i = 0 := by
    rw [← hg, ← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [c, i.2]
  have hck : c i0.1 ≠ 0 := by simpa [c, i0.2] using hne
  obtain ⟨b, hbk, hb⟩ := real_relation A hA I c hc i0.1 hck
  obtain ⟨w, hwp, hw⟩ := hI
  -- the indices of positive coefficient and the least ratio
  set Pf := I.filter fun i => 0 < b i
  have hPf : Pf.Nonempty := ⟨i0.1, Finset.mem_filter.2 ⟨i0.2, hbk⟩⟩
  obtain ⟨h, hhP, hhmin⟩ := Finset.exists_min_image Pf (fun i => w i / b i) hPf
  have hhI : h ∈ I := (Finset.mem_filter.1 hhP).1
  have hbh : 0 < b h := (Finset.mem_filter.1 hhP).2
  set α := w h / b h
  have hα : 0 < α := div_pos (hwp h hhI) hbh
  let w' : ι → ℝ := fun i => w i - α * b i
  have hw'0 : ∀ i ∈ I, 0 ≤ w' i := by
    intro i hi
    by_cases hbi : 0 < b i
    · have := hhmin i (Finset.mem_filter.2 ⟨hi, hbi⟩)
      have : α * b i ≤ w i := by
        rw [le_div_iff₀ hbi] at this; linarith
      show 0 ≤ w i - α * b i; linarith
    · have := hwp i hi
      have : α * b i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le (not_lt.1 hbi)
      show 0 ≤ w i - α * b i; linarith
  have hw'h : w' h = 0 := by
    show w h - α * b h = 0
    simp only [α]; field_simp; ring
  have hsum' : ∑ i ∈ I, (w' i : ℂ) • A i = 𝟙 X := by
    have : ∑ i ∈ I, (w' i : ℂ) • A i = ∑ i ∈ I, (w i : ℂ) • A i - (α : ℂ) • ∑ i ∈ I, (b i : ℂ) • A i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w', smul_smul]; push_cast; rw [sub_smul]
    rw [this, hw, hb, smul_zero, sub_zero]
  set I' := I.filter fun i => 0 < w' i
  have hfeas : Feasible A I' := by
    refine ⟨w', fun i hi => (Finset.mem_filter.1 hi).2, ?_⟩
    rw [← hsum', Finset.sum_filter_of_ne]
    intro i hi hne'
    by_contra hneg
    apply hne'
    have : w' i = 0 := le_antisymm (not_lt.1 hneg) (hw'0 i hi)
    rw [this]; simp
  have hlt : I'.card < I.card := by
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    have := (Finset.mem_filter.1 (hsub hhI)).2
    rw [hw'h] at this
    exact lt_irrefl _ this
  exact absurd (hmin I' hfeas) (not_le.2 hlt)

end Elim

variable {τ : Type} {L : τ → C} {T : WordCat L d}

/-- The self-adjoint maps `j_i j_i^*` of a presentation. -/
theorem adjoint_jj {X : C} (p : Pres T X) (i : p.ι) :
    d.adjoint (p.j i ≫ d.adjoint (p.j i)) = p.j i ≫ d.adjoint (p.j i) := by
  rw [d.adjoint_comp, d.adjoint_adjoint]

/-- **A presentation thinned to at most `dim End X` summands** (Section 41.4, (VB2)): a presentation of `X` with
at most `min (#summands) (dim_ℂ (X ⟶ X))` summands, each an old summand (the same word and presenting map) with a new
positive weight. -/
theorem exists_thin_pres {X : C} [FiniteDimensional ℂ (X ⟶ X)] (p : Pres T X) :
    ∃ p' : Pres T X, Fintype.card p'.ι ≤ Fintype.card p.ι ∧ Fintype.card p'.ι ≤ Module.finrank ℂ (X ⟶ X) ∧
      ∀ i', ∃ i, p'.P i' = p.P i := by
  classical
  let A : p.ι → (X ⟶ X) := fun i => p.j i ≫ d.adjoint (p.j i)
  have hA : ∀ i, d.adjoint (A i) = A i := adjoint_jj p
  have huniv : Feasible A (Finset.univ : Finset p.ι) := ⟨p.w, fun i _ => p.w_pos i, p.iso⟩
  obtain ⟨I, hIm, hImin⟩ := Finset.exists_min_image ((Finset.univ : Finset (Finset p.ι)).filter (Feasible A))
    Finset.card ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, huniv⟩⟩
  have hI : Feasible A I := (Finset.mem_filter.1 hIm).2
  have hmin : ∀ I' : Finset p.ι, Feasible A I' → I.card ≤ I'.card :=
    fun I' h => hImin I' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hli := linearIndependent_of_min A hA I hI hmin
  obtain ⟨w, hwp, hw⟩ := hI
  let p' : Pres T X :=
    { ι := I
      P := fun i => p.P i.1
      j := fun i => p.j i.1
      w := fun i => w i.1
      w_pos := fun i => hwp i.1 i.2
      iso := by rw [← hw, ← Finset.sum_coe_sort I]
      proj := fun i k => p.proj i.1 k.1 }
  refine ⟨p', ?_, ?_, fun i' => ⟨i'.1, rfl⟩⟩
  · show Fintype.card I ≤ _
    rw [Fintype.card_coe]; exact Finset.card_le_univ _
  · show Fintype.card I ≤ _
    exact hli.fintype_card_le_finrank

/-- **A thinned presentation with a summand**: at most `max 1 (dim_ℂ (X ⟶ X))` summands, at most `max 1 (#p)`, each
word an old word (or the empty word of the zero placeholder of `Pres.pad`). -/
theorem exists_thin_pres_pad {X : C} [FiniteDimensional ℂ (X ⟶ X)] (p : Pres T X) :
    ∃ p' : Pres T X, Fintype.card p'.ι ≤ max 1 (Fintype.card p.ι) ∧
      Fintype.card p'.ι ≤ max 1 (Module.finrank ℂ (X ⟶ X)) ∧ Nonempty p'.ι ∧
      ∀ {n : ℕ}, 1 ≤ n → (∀ i, wleaves (p.P i) ≤ n) → ∀ i', wleaves (p'.P i') ≤ n := by
  obtain ⟨q, hq1, hq2, hqP⟩ := exists_thin_pres p
  refine ⟨Pres.pad q, (Pres.pad_card q).trans (max_le_max le_rfl hq1),
    (Pres.pad_card q).trans (max_le_max le_rfl hq2), Pres.pad_nonempty q, fun hn h => ?_⟩
  refine Pres.pad_leaves q hn fun i' => ?_
  obtain ⟨i, hi⟩ := hqP i'
  rw [hi]; exact h i

end SymPlGH.Paper.PrintedRows
