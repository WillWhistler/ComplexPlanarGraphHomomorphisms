module

public import SymPlGH.Algebra.SuperPoly.Monomials
public import SymPlGH.Algebra.SuperPoly.EmbeddingIso

/-!
# The total degree of the free graded-commutative algebra

The free graded-commutative algebra `FreeSuper X` is graded by the total degree, the sum of the class
multidegree (`totGrading`), and each total degree is the direct sum of the class multidegrees with that
sum. In the model of class-sorted tensors, the class multidegrees of total degree `n` are the class counts
of the monotone class sequences of length `n`, each reached once (`eq_sum_monotone`).

This is the `ℕ`-grading of Lemma 15.24 used for the projection argument.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

variable (X : SuperVars)

/-- The total degree of a basis vector. -/
def totDeg (b : (EvenVar X →₀ ℕ) × Finset (OddVar X)) : ℕ := ∑ c, basisDeg X b c

/-- **The grading by total degree.** -/
def totGrading : ℕ → Submodule ℂ (FreeSuper X) := basisGrading (freeBasis X) (totDeg X)

/-- The graded piece of multidegree `d` lies in the total-grading piece of degree `∑ c, d c`. -/
theorem freeGrading_le_totGrading (d : X.C → ℕ) :
    freeGrading X d ≤ totGrading X (∑ c, d c) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, hb, rfl⟩
  have h := basis_mem_basisGrading (freeBasis X) (totDeg X) b
  simp only [Set.mem_ofPred_eq] at hb
  rwa [totDeg, hb] at h

/-- The graded algebra structure of the total degree. -/
@[instance_reducible]
def totGradedAlgebra : GradedAlgebra (totGrading X) :=
  basisGradedAlgebra (freeBasis X) (totDeg X)
    (by
      have h := basis_mem_basisGrading (freeBasis X) (totDeg X) (0, ∅)
      rwa [freeBasis_zero_empty, show totDeg X (0, ∅) = 0 by simp [totDeg, basisDeg]] at h)
    (fun k l => by
      have h := freeGrading_le_totGrading X (basisDeg X k + basisDeg X l) (freeBasis_mul_mem X k l)
      rwa [show (∑ c, (basisDeg X k + basisDeg X l) c) = totDeg X k + totDeg X l by
        simp [totDeg, Finset.sum_add_distrib]] at h)

section Tuples

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  (cls : W → C) (p : W → ZMod 2) (ε : C → ZMod 2)


/-- The projection onto a class multidegree, along the other basis vectors. -/
def mproj (d : C → ℕ) : FreeSuper (tupleVars cls p ε) →ₗ[ℂ] FreeSuper (tupleVars cls p ε) :=
  (freeBasis (tupleVars cls p ε)).constr ℂ fun b =>
    if basisDeg (tupleVars cls p ε) b = d then freeBasis (tupleVars cls p ε) b else 0

/-- The multidegree projection of a basis element is the element itself or zero according to its
    multidegree. -/
theorem mproj_basis (d : C → ℕ) (b : (EvenVar (tupleVars cls p ε) →₀ ℕ) ×
    Finset (OddVar (tupleVars cls p ε))) :
    mproj cls p ε d (freeBasis (tupleVars cls p ε) b) =
      if basisDeg (tupleVars cls p ε) b = d then freeBasis (tupleVars cls p ε) b else 0 := by
  simp [mproj, Module.Basis.constr_basis]

/-- The multidegree projection lands in the graded piece of that multidegree. -/
theorem mproj_mem (d : C → ℕ) (a : FreeSuper (tupleVars cls p ε)) :
    mproj cls p ε d a ∈ freeGrading (tupleVars cls p ε) d := by
  rw [← (freeBasis (tupleVars cls p ε)).linearCombination_repr a, Finsupp.linearCombination_apply,
    map_finsuppSum]
  refine Submodule.finsuppSum_mem _ _ _ _ fun b _ => ?_
  rw [map_smul, mproj_basis]
  split_ifs with h
  · exact Submodule.smul_mem _ _ (h ▸ basis_mem_basisGrading _ _ b)
  · simp

/-- The projection to multidegree `d` of an element of multidegree `d'` is the element itself if
    `d' = d` and zero otherwise. -/
theorem mproj_of_mem {d d' : C → ℕ} {a : FreeSuper (tupleVars cls p ε)}
    (ha : a ∈ freeGrading (tupleVars cls p ε) d') :
    mproj cls p ε d a = if d' = d then a else 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq] at hb
    rw [mproj_basis, hb]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul c x _ hx => rw [map_smul, hx]; split_ifs <;> simp

/-- Two monotone colourings with the same class counts are equal. -/
theorem classCountN_injective {n : ℕ} {col col' : Fin n → C} (h : Monotone col) (h' : Monotone col')
    (hc : classCountN col = classCountN col') : col = col' :=
  monotone_eq_of_count h h' fun c => by
    rw [count_ofFn_eq_sum, count_ofFn_eq_sum]
    exact congrFun hc c

/-- Every class multidegree of a basis vector of total degree `n` is the class count of exactly one
monotone class sequence of length `n`. -/
theorem existsUnique_monotone {n : ℕ} (b : (EvenVar (tupleVars cls p ε) →₀ ℕ) ×
    Finset (OddVar (tupleVars cls p ε))) (hb : totDeg (tupleVars cls p ε) b = n) :
    ∃ col : Fin n → C, Monotone col ∧ classCountN col = basisDeg (tupleVars cls p ε) b := by
  obtain ⟨n', v, hodd, hidx, hmono⟩ := exists_tuple_of_index (X := tupleVars cls p ε) b
  have hdeg := basisDeg_monoIdx (X := tupleVars cls p ε) v hodd
  rw [hidx] at hdeg
  have hn : n' = n := by
    rw [← hb, totDeg, hdeg]
    exact (sum_classCountN (fun i => cls (v i))).symm
  subst hn
  exact ⟨fun i => cls (v i), hmono, hdeg.symm⟩

/-- **A total degree is the sum of the class multidegrees of the monotone class sequences.** -/
theorem eq_sum_monotone {n : ℕ} {a : FreeSuper (tupleVars cls p ε)}
    (ha : a ∈ totGrading (tupleVars cls p ε) n) :
    a = ∑ col : Fin n → C, if Monotone col then mproj cls p ε (classCountN col) a else 0 := by
  classical
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq] at hb
    simp only [mproj_basis]
    obtain ⟨col₀, hmono₀, hcol₀⟩ := existsUnique_monotone cls p ε b hb
    rw [Finset.sum_eq_single col₀]
    · simp [hmono₀, hcol₀]
    · intro col _ hne
      by_cases hm : Monotone col
      · have : basisDeg (tupleVars cls p ε) b ≠ classCountN col := fun h =>
          hne (classCountN_injective hm hmono₀ (h.symm.trans hcol₀.symm))
        simp [hm, this]
      · simp [hm]
    · simp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [hx, hy] at *
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun col _ => ?_
    split_ifs <;> simp [map_add]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    split_ifs <;> simp [map_smul]

end Tuples

end SymPlGH.Algebra.SuperPoly
