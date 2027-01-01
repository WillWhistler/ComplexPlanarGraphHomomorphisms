module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.ProductBasis
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Algebraic

/-!
# The product group of the labelled factors of a site

See Section 15.

`FactorBasis X`: a family of homogeneous unitaries in a graded factor `X`, linearly independent,
with `u_0 = 1`, multiplying by the group law up to scalars, with algebraic entries, either
spanning `X` or trivial. For pairwise supercommuting graded-simple factors whose ordered
products span `M_n`, the ordered products of such families are a projective group basis
(`isProjectiveBasis_prod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix

variable {r : Type} [Fintype r] [DecidableEq r] {par : r → ZMod 2}

/-- A projective group family of homogeneous unitaries of a graded factor. -/
structure FactorBasis (X : Algebra.Super.GradedStarSub par) : Type 1 where
  D : Type
  [group : AddCommGroup D]
  [fintype : Fintype D]
  [decEq : DecidableEq D]
  u : D → Matrix r r ℂ
  deg : D → ZMod 2
  mem : ∀ a, u a ∈ X.carrier
  unitary : ∀ a, (u a)ᴴ * u a = 1
  unit : u 0 = 1
  homogeneous : ∀ a, Algebra.Super.IsHom par (deg a) (u a)
  law : ∀ a b, ∃ c : ℂ, u a * u b = c • u (a + b)
  indep : LinearIndependent ℂ u
  algebraic : ∀ a i j, IsAlgebraic ℚ (u a i j)
  cover : Submodule.span ℂ (Set.range u) = Subalgebra.toSubmodule X.carrier ∨ ∀ a, u a = 1

attribute [instance] FactorBasis.group FactorBasis.fintype FactorBasis.decEq

/-- The trivial family `{1}`. -/
def FactorBasis.trivial [Nonempty r] (X : Algebra.Super.GradedStarSub par) : FactorBasis X where
  D := Unit
  u _ := 1
  deg _ := 0
  mem _ := X.carrier.one_mem
  unitary _ := by simp
  unit := rfl
  homogeneous _ := Algebra.Super.isHom_one
  law _ _ := ⟨1, by simp⟩
  indep := linearIndependent_unique_iff.mpr one_ne_zero
  algebraic _ i j := by
    rw [Matrix.one_apply]; split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  cover := Or.inr fun _ => rfl

/-- A factor basis element equal to the identity has degree zero. -/
theorem deg_eq_zero_of_eq_one [Nonempty r] {X : Algebra.Super.GradedStarSub par}
    (B : FactorBasis X) {a : B.D} (h : B.u a = 1) : B.deg a = 0 := by
  obtain ⟨i⟩ := ‹Nonempty r›
  have := B.homogeneous a i i (by rw [h, one_apply_eq]; exact one_ne_zero)
  rw [← this, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Ordered products of matrices with algebraic entries have algebraic entries. -/
theorem prod_algMat : ∀ (m : ℕ) (x : Fin m → Matrix r r ℂ), (∀ i, ShiftClock.AlgMat (x i)) →
    ShiftClock.AlgMat (List.ofFn x).prod
  | 0, x, _ => by simpa using ShiftClock.algMat_one
  | m + 1, x, h => by
    rw [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul (prod_algMat m _ fun i => h i.succ)

variable {m : ℕ} {X : Fin m → Algebra.Super.GradedStarSub par} (B : ∀ i, FactorBasis (X i))

/-- The ordered product of a tuple of basis elements. -/
def prodU (g : (i : Fin m) → (B i).D) : Matrix r r ℂ := (List.ofFn fun i => (B i).u (g i)).prod

/-- The degree of the ordered product. -/
def prodDeg (g : (i : Fin m) → (B i).D) : ZMod 2 := ∑ i, (B i).deg (g i)

/-- The product basis element at a single coordinate is the factor basis element. -/
theorem prodU_single (i : Fin m) (a : (B i).D) : prodU B (Pi.single i a) = (B i).u a := by
  unfold prodU
  rw [prod_eq_single m _ i (fun j hj => by rw [Pi.single_eq_of_ne hj, (B j).unit]),
    Pi.single_eq_same]

variable (sc : ∀ i j, i ≠ j → ∀ x ∈ (X i).carrier, ∀ y ∈ (X j).carrier,
  Algebra.Super.Supercommutes par x y)
include sc

/-- The product basis satisfies a projective group law. -/
theorem prodU_law (g h : (i : Fin m) → (B i).D) :
    ∃ c : ℂ, prodU B g * prodU B h = c • prodU B (g + h) := by
  choose c hc using fun i => (B i).law (g i) (h i)
  obtain ⟨s, -, hs⟩ := prod_mul_prod m (fun i => (B i).u (g i)) (fun i => (B i).u (h i))
    (fun i j hji => ⟨_, by
      rcases Algebra.Super.zmod2_cases ((B i).deg (g i) * (B j).deg (h j)) with e | e <;>
        simp [e, Algebra.Super.sgn_zero, Algebra.Super.sgn_one],
      (Algebra.Super.supercommutes_hom_iff ((B i).homogeneous _) ((B j).homogeneous _)).mp
        (sc i j (ne_of_gt hji) _ ((B i).mem _) _ ((B j).mem _))⟩)
  refine ⟨s * ∏ i, c i, ?_⟩
  unfold prodU
  rw [hs, show (fun i => (B i).u (g i) * (B i).u (h i)) = fun i => c i • (B i).u ((g + h) i) from
    funext hc, prod_smul, smul_smul]

/-- The scalar in the multiplication law of product basis elements is nonzero. -/
theorem prodU_law_ne_zero [Nonempty r] {g h : (i : Fin m) → (B i).D} {c : ℂ}
    (e : prodU B g * prodU B h = c • prodU B (g + h)) : c ≠ 0 := by
  rintro rfl
  rw [zero_smul] at e
  have u := ShiftClock.unitary_mul (prod_unitary m _ fun i => (B i).unitary (g i))
    (prod_unitary m _ fun i => (B i).unitary (h i))
  exact ShiftClock.ne_zero_of_unitary u e

variable (simple : ∀ i, Algebra.Super.GradedSimple (X i))
  (span : Submodule.span ℂ {x | ∃ f : Fin m → Matrix r r ℂ, (∀ i, f i ∈ (X i).carrier) ∧
    x = (List.ofFn f).prod} = ⊤)
include simple span

/-- **Every nonidentity ordered product has trace zero.** -/
theorem trace_prodU [Nonempty r] {k : (i : Fin m) → (B i).D} (hk : k ≠ 0) :
    trace (prodU B k) = 0 := by
  classical
  by_contra ht
  have unitU : ∀ g, (prodU B g)ᴴ * prodU B g = 1 := fun g =>
    prod_unitary m _ fun i => (B i).unitary (g i)
  have unitU' : ∀ g, prodU B g * (prodU B g)ᴴ = 1 := fun g => mul_eq_one_comm.mp (unitU g)
  -- `U_k` commutes with every `U_h`
  have comm : ∀ h, prodU B h * prodU B k = prodU B k * prodU B h := by
    intro h
    obtain ⟨a, ha⟩ := prodU_law B sc h k
    obtain ⟨b, hb⟩ := prodU_law B sc k h
    have b0 := prodU_law_ne_zero B sc hb
    have e : prodU B h * prodU B k = (a / b) • (prodU B k * prodU B h) := by
      rw [ha, hb, smul_smul, div_mul_cancel₀ _ b0, add_comm]
    have tr : trace (prodU B h * prodU B k * (prodU B h)ᴴ) = trace (prodU B k) := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, unitU, Matrix.mul_one]
    rw [e, Matrix.smul_mul, trace_smul, Matrix.mul_assoc, unitU', Matrix.mul_one,
      smul_eq_mul] at tr
    have : a / b = 1 := by
      have := mul_right_cancel₀ ht (tr.trans (one_mul _).symm)
      exact this
    rw [e, this, one_smul]
  -- `U_k` is even
  have hom : Algebra.Super.IsHom par (prodDeg B k) (prodU B k) :=
    prod_isHom m _ _ fun i => (B i).homogeneous (k i)
  have even : prodDeg B k = 0 := by
    rcases Algebra.Super.zmod2_cases (prodDeg B k) with e | e
    · exact e
    · exact absurd (Algebra.Super.trace_eq_zero_of_odd (e ▸ hom)) ht
  -- `U_k` commutes with every factor
  have factor : ∀ i, ∀ x ∈ (X i).carrier, prodU B k * x = x * prodU B k := by
    intro i x hx
    rcases (B i).cover with hcov | htriv
    · have hx' : x ∈ Submodule.span ℂ (Set.range (B i).u) := by
        rw [hcov]; exact hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        rw [← prodU_single B i a]; exact (comm _).symm
      | zero => simp
      | add y z _ _ hy hz => rw [Matrix.mul_add, Matrix.add_mul, hy, hz]
      | smul c y _ hy => rw [Matrix.mul_smul, Matrix.smul_mul, hy]
    · have hom_case : ∀ (q : ZMod 2) (y : Matrix r r ℂ), Algebra.Super.IsHom par q y →
          y ∈ (X i).carrier → prodU B k * y = y * prodU B k := by
        intro q y hy hyX
        have key := prod_supercomm (x := y) (q := q) m (fun j => (B j).u (k j))
          (fun j => (B j).deg (k j)) (fun j => by
            by_cases hji : j = i
            · subst hji
              rw [htriv, deg_eq_zero_of_eq_one _ (htriv _), zero_mul, Algebra.Super.sgn_zero,
                one_smul, Matrix.one_mul, Matrix.mul_one]
            · exact (Algebra.Super.supercommutes_hom_iff ((B j).homogeneous _) hy).mp
                (sc j i hji _ ((B j).mem _) _ hyX))
        change prodU B k * y = _ at key
        rw [key, show (∑ j, (B j).deg (k j)) = prodDeg B k from rfl, even, zero_mul,
          Algebra.Super.sgn_zero, one_smul]
        rfl
      rw [← Algebra.Super.evenPart_add_oddPart (par := par) x, Matrix.mul_add, Matrix.add_mul,
        hom_case 0 _ (Algebra.Super.isHom_evenPart x) (Algebra.Super.evenPart_mem hx),
        hom_case 1 _ (Algebra.Super.isHom_oddPart x) (Algebra.Super.oddPart_mem hx)]
  -- hence with everything, so it is scalar
  have central : ∀ A : Matrix r r ℂ, prodU B k * A = A * prodU B k := by
    intro A
    have hA : A ∈ Submodule.span ℂ {x | ∃ f : Fin m → Matrix r r ℂ, (∀ i, f i ∈ (X i).carrier) ∧
        x = (List.ofFn f).prod} := by rw [span]; exact Submodule.mem_top
    induction hA using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, hf, rfl⟩ := hy
      exact (prod_commute m f _ fun j => (factor j (f j) (hf j)).symm).symm
    | zero => simp
    | add y z _ _ hy hz => rw [Matrix.mul_add, Matrix.add_mul, hy, hz]
    | smul c y _ hy => rw [Matrix.mul_smul, Matrix.smul_mul, hy]
  obtain ⟨s, hs⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
    (fun i j => (central (Matrix.single i j 1)).symm)
  have hscal : prodU B k = s • (1 : Matrix r r ℂ) := by
    rw [← hs]; simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  -- a coordinate with `k_i ≠ 0`
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  set k' := k - Pi.single i (k i)
  have hk' : k' i = 0 := by simp [k']
  obtain ⟨c, hc⟩ := prodU_law B sc (Pi.single i (k i)) k'
  rw [show Pi.single i (k i) + k' = k by simp [k'], hscal, prodU_single] at hc
  -- `u_i(k_i)` lies in the graded commutant of `X_i`
  have inC : prodU B k' ∈ Algebra.Super.gradedCommutant par (X i).carrier :=
    prod_mem_gC m _ fun j => by
      by_cases hji : j = i
      · subst hji; rw [hk', (B j).unit]; exact Algebra.Super.gC_one
      · exact fun y hy => sc j i hji _ ((B j).mem _) y hy
  have eq : (B i).u (k i) = (c * s) • (prodU B k')ᴴ := by
    calc (B i).u (k i) = (B i).u (k i) * prodU B k' * (prodU B k')ᴴ := by
          rw [Matrix.mul_assoc, unitU', Matrix.mul_one]
      _ = (c * s) • (prodU B k')ᴴ := by rw [hc, smul_smul, Matrix.smul_mul, Matrix.one_mul]
  have mem : (B i).u (k i) ∈ Algebra.Super.gradedCommutant par (X i).carrier := by
    rw [eq]; exact Algebra.Super.gC_smul (Algebra.Super.gC_star inC) _
  obtain ⟨μ, hμ⟩ := simple i _ ((B i).mem _) mem
  -- contradiction with independence
  have pair : LinearIndependent ℂ ![(B i).u (k i), (B i).u 0] := by
    have h2 := (B i).indep.comp ![k i, 0] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all)
    convert h2 using 1
    ext j
    fin_cases j <;> rfl
  have := (LinearIndependent.pair_iff.mp pair 1 (-μ) (by
    rw [(B i).unit, hμ, one_smul, neg_smul, add_neg_cancel])).1
  exact one_ne_zero this

/-- **The ordered products form a projective group basis.** -/
theorem isProjectiveBasis_prod [Nonempty r] :
    Structure.IsProjectiveBasis par (prodU B) (prodDeg B) where
  unitary g := prod_unitary m _ fun i => (B i).unitary (g i)
  unit := prod_eq_one m _ fun i => (B i).unit
  homogeneous g := prod_isHom m _ _ fun i => (B i).homogeneous (g i)
  law := prodU_law B sc
  orth g h hgh := by
    obtain ⟨c, hc⟩ := prodU_law B sc g (h - g)
    have c0 := prodU_law_ne_zero B sc hc
    rw [add_sub_cancel] at hc
    have unitg : (prodU B g)ᴴ * prodU B g = 1 := prod_unitary m _ fun i => (B i).unitary (g i)
    have e : (prodU B g)ᴴ * prodU B h = c⁻¹ • prodU B (h - g) := by
      have hU : prodU B h = c⁻¹ • (prodU B g * prodU B (h - g)) := by
        rw [hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
      rw [hU, Matrix.mul_smul, ← Matrix.mul_assoc, unitg, Matrix.one_mul]
    rw [e, trace_smul, trace_prodU B sc simple span (sub_ne_zero.mpr (Ne.symm hgh)), smul_zero]
  algebraic g i j := ShiftClock.mem_algNum.mp (prod_algMat m _ (fun k =>
    ShiftClock.algMat_of_isAlgebraic ((B k).algebraic (g k))) i j)

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
