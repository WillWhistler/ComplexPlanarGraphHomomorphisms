module

public import SymPlGH.Paper.Section32NestedPrintedDisc

/-!
# The sum of the disc values is insertable (Lemma 32.7)

The network of the proof of Lemma 32.7: the cycle through `a`, `y₁`, `a'`, `y₂` whose four
sides are the paths that define `v` and their conjugates (`pathOutQbar`, `pathInQbar`), with the
chord `1_X` between `y₁` and `y₂` (`discWheat`). It is a plane network over the edge and the pullbacks of
`T` and `1_X` (`discWheat_planar`), the phases of the four sides cancel (`discWheat_image`), and
its class matrix is a known multiple of the sum of the disc values (`exactAdjoinable_discSum`).
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.NestedPrinted

open Matrix SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Channel SymPlGH.TwoSorted
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.Core
open scoped BigOperators Matrix ComplexConjugate Classical

section Generic

variable {ι : Type} [Fintype ι]

/-- The value of the four-cycle with sides `v`, `v̄` and chord `J`, on indices. -/
def discC (H : Matrix ι ι ℂ) (J T : Matrix ι ι ℝ) (a a' : ι) : ℂ :=
  ∑ c, ∑ d, (J c d : ℂ) * (conj (nestedVec H T a c) * nestedVec H T a d * nestedVec H T a' c *
    conj (nestedVec H T a' d))

/-- **The sum of the disc values is `|X|` times the four-cycle with chord `1_X`.** -/
theorem discSum_eq_discC (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (w : ℕ)
    (wX : ClassAverageWidth X w) (a a' : ι) :
    ((discSum H X T a a' : ℝ) : ℂ) =
      (w : ℂ) * discC H (fun u v => if X.r u v then (1 : ℝ) else 0) T a a' := by
  have count : ∀ c d : ι, (∑ y₀ : ι, (if X.r y₀ c then (1 : ℂ) else 0) * (if X.r y₀ d then 1 else 0)) =
      (w : ℂ) * ((if X.r c d then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    intro c d
    by_cases h : X.r c d
    · have e : ∀ y₀, (if X.r y₀ c then (1 : ℂ) else 0) * (if X.r y₀ d then 1 else 0) =
          if X.r c y₀ then 1 else 0 := by
        intro y₀
        by_cases h1 : X.r c y₀
        · rw [if_pos (X.symm' h1), if_pos (X.trans' (X.symm' h1) h), if_pos h1, mul_one]
        · rw [if_neg (fun h' => h1 (X.symm' h')), if_neg h1, zero_mul]
      rw [Finset.sum_congr rfl fun y₀ _ => e y₀, Finset.sum_boole, if_pos h, Complex.ofReal_one,
        mul_one, ← wX c]
      unfold matrixAverageClass
      simp
    · rw [if_neg h, Complex.ofReal_zero, mul_zero]
      refine Finset.sum_eq_zero fun y₀ _ => ?_
      by_cases h1 : X.r y₀ c
      · rw [if_neg (fun h' => h (X.trans' (X.symm' h1) h')), mul_zero]
      · rw [if_neg h1, zero_mul]
  set J : Matrix ι ι ℝ := fun u v => if X.r u v then (1 : ℝ) else 0 with hJ
  set v := nestedVec H T with hv
  have hJs : ∀ c d, J c d = J d c := fun c d => by
    simp only [hJ]
    by_cases h : X.r c d
    · rw [if_pos h, if_pos (X.symm' h)]
    · rw [if_neg h, if_neg fun h' => h (X.symm' h')]
  calc ((discSum H X T a a' : ℝ) : ℂ)
      = ∑ y₀, (∑ c, conj (if X.r y₀ c then star (v a c) * v a' c else 0)) *
          (∑ d, if X.r y₀ d then star (v a d) * v a' d else 0) := by
        simp only [discSum, Complex.ofReal_sum, nestedNorm, Complex.normSq_eq_conj_mul_self,
          nestedEntry, map_sum, hv]
    _ = ∑ y₀, ∑ c, ∑ d, (if X.r y₀ c then (1 : ℂ) else 0) * (if X.r y₀ d then 1 else 0) *
          (v a c * conj (v a' c) * (conj (v a d) * v a' d)) := by
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases h1 : X.r y₀ c <;> by_cases h2 : X.r y₀ d <;> simp [h1, h2]
    _ = ∑ c, ∑ d, (∑ y₀, (if X.r y₀ c then (1 : ℂ) else 0) * (if X.r y₀ d then 1 else 0)) *
          (v a c * conj (v a' c) * (conj (v a d) * v a' d)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ c, ∑ d, (w : ℂ) * ((J d c : ℝ) : ℂ) *
          (conj (v a d) * v a c * v a' d * conj (v a' c)) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [count c d, hJs d c]
        ring
    _ = (w : ℂ) * discC H J T a a' := by
        unfold discC
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← hv]
        ring

end Generic

section Physical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

local notation "emb" => SymPlGH.Bridge.qbarComplexEmbedding

/-- The four-cycle on physical colours: sides the paths of `v` and `v̄`, chord the pullback of
`RJ`. -/
def discWheat (L : OrdLift P) (R RJ : Matrix (Fin L.order) (Fin L.order) Qbar) :
    Matrix (Fin q) (Fin q) Qbar :=
  fun i j => ∑ c, ∑ d, classPullback L RJ c d *
    (pathOutQbar L R i c * pathInQbar L R i d * pathInQbar L R j c * pathOutQbar L R j d)

/-- The four-cycle is a plane network over the edge and the pullbacks of `R` and `RJ`. -/
theorem discWheat_planar (R RJ : Matrix (Fin L.order) (Fin L.order) Qbar) :
    PlanarBinaryGraphValue (insert (edgeQbar P) (Set.range fun i => classPullback L (![R, RJ] i)))
      (discWheat L R RJ) := by
  set S := insert (edgeQbar P) (Set.range fun i => classPullback L (![R, RJ] i))
  have e : PlanarBinaryGraphValue S (edgeQbar P) := .of_label _ _ (Set.mem_insert _ _)
  have t : PlanarBinaryGraphValue S (classPullback L R) :=
    .of_label _ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have jj : PlanarBinaryGraphValue S (classPullback L RJ) :=
    .of_label _ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have bundle := e.pointwise_pow (L.period - 1) (Nat.sub_pos_of_lt L.toPeriodicLift.two_le_period)
  have out := bundle.transpose.mul (e.hadamard t)
  have inn := e.transpose.mul (bundle.hadamard t)
  have hO : ((Matrix.of fun i j => edgeQbar P i j ^ (L.period - 1)).transpose *
      Matrix.of fun i j => edgeQbar P i j * classPullback L R i j) =
      Matrix.of fun z y => pathOutQbar L R z y := by
    ext z y
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, pathOutQbar, classPullback]
  have hI : ((edgeQbar P).transpose * Matrix.of fun i j =>
      Matrix.of (fun i j => edgeQbar P i j ^ (L.period - 1)) i j * classPullback L R i j) =
      Matrix.of fun z y => pathInQbar L R z y := by
    ext z y
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, pathInQbar, classPullback]
  rw [hO] at out
  rw [hI] at inn
  have W := PlanarBinaryGraphValue.wheatstone
    ![(Matrix.of fun z y => pathOutQbar L R z y)ᵀ, (Matrix.of fun z y => pathInQbar L R z y)ᵀ,
      (Matrix.of fun z y => pathInQbar L R z y)ᵀ, (Matrix.of fun z y => pathOutQbar L R z y)ᵀ]
    (classPullback L RJ)
    (fun k => by fin_cases k <;> first | exact out.transpose | exact inn.transpose) jj
  convert W using 1
  ext i j
  simp [discWheat]

variable {R RJ : Matrix (Fin L.order) (Fin L.order) Qbar} {T J : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **The value of the four-cycle**: the phases of the four sides cancel. -/
theorem discWheat_image (hread : ∀ a b, emb (R a b) = T a b) (hJ : ∀ a b, emb (RJ a b) = J a b)
    (i j : Fin q) :
    emb (discWheat L R RJ i j) = (L.scale ^ (L.period - 1) * L.scale) ^ 4 * (L.rowSize : ℂ) ^ 6 *
      discC L.core J T (L.rowClass i) (L.rowClass j) := by
  set κ := L.scale ^ (L.period - 1) * L.scale
  set v := nestedVec L.core T
  let F : Fin L.order → Fin L.order → ℂ := fun c d => (J c d : ℂ) *
    (conj (v (L.rowClass i) c) * v (L.rowClass i) d * v (L.rowClass j) c * conj (v (L.rowClass j) d))
  have term : ∀ c d : Fin q, emb (classPullback L RJ c d * (pathOutQbar L R i c * pathInQbar L R i d *
      pathInQbar L R j c * pathOutQbar L R j d)) =
      κ ^ 4 * (L.rowSize : ℂ) ^ 4 * F (L.rowClass c) (L.rowClass d) := by
    intro c d
    rw [map_mul, map_mul, map_mul, map_mul, pathOutQbar_image hread, pathInQbar_image hread,
      pathInQbar_image hread, pathOutQbar_image hread]
    simp only [classPullback, hJ, F, v, κ]
    have := phase_ne_zero P L c
    have := phase_ne_zero P L d
    have := phase_ne_zero P L i
    have := phase_ne_zero P L j
    field_simp
  simp only [discWheat, map_sum]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => term c d]
  simp only [← Finset.mul_sum]
  rw [sum_rowClass₂ (L := L) F, nsmul_eq_mul]
  unfold discC
  simp only [F, v]
  push_cast
  ring

/-- The class matrix of the four-cycle. -/
def discClass (L : OrdLift P) (R RJ : Matrix (Fin L.order) (Fin L.order) Qbar) :
    Matrix (Fin L.order) (Fin L.order) Qbar :=
  fun a b => discWheat L R RJ (classRep P L a) (classRep P L b)

theorem classPullback_discClass (hread : ∀ a b, emb (R a b) = T a b)
    (hJ : ∀ a b, emb (RJ a b) = J a b) : classPullback L (discClass L R RJ) = discWheat L R RJ := by
  ext x y
  apply SymPlGH.Bridge.qbarComplexEmbedding.injective
  simp only [classPullback, discClass]
  rw [discWheat_image hread hJ, discWheat_image hread hJ, classRep_spec, classRep_spec]

/-- **The sum of the disc values of an insertable matrix is insertable** (Lemma 32.7): it
is `|X|` times the four-cycle with sides `v`, `v̄` and the chord `1_X`, up to a known scale. -/
theorem exactAdjoinable_discSum (X : Setoid (Fin L.order)) (w : ℕ) (wX : ClassAverageWidth X w)
    (avT : ExactAdjoinable L T)
    (indX : ExactAdjoinable L (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0)) :
    ExactAdjoinable L (discSum L.core X T) := by
  obtain ⟨R, hR, hread⟩ := avT
  obtain ⟨RJ, hRJ, hJ⟩ := indX
  have hC : ClassAdjoinable L (discClass L R RJ) :=
    .physicalNetwork ![R, RJ] (fun i => by fin_cases i; exacts [hR, hRJ])
      (by rw [classPullback_discClass hread hJ]; exact discWheat_planar R RJ)
  obtain ⟨γc, hγc⟩ := exists_qbar_reading (isAlgebraic_scale L)
  let γ : Qbar := (γc ^ (L.period - 1) * γc) ^ 4 * (L.rowSize : Qbar) ^ 6
  have hγ : emb γ = (L.scale ^ (L.period - 1) * L.scale) ^ 4 * (L.rowSize : ℂ) ^ 6 := by
    simp only [γ, map_mul, map_pow, hγc, map_natCast]
  have hs := L.scale_ne_zero
  have hr : (L.rowSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  have hγ0 : (L.scale ^ (L.period - 1) * L.scale) ^ 4 * (L.rowSize : ℂ) ^ 6 ≠ 0 := by
    positivity
  refine ⟨((w : Qbar) * γ⁻¹) • discClass L R RJ, hC.smul _, fun a b => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, map_inv₀, hγ, map_natCast, discClass,
    discWheat_image hread hJ, classRep_spec, classRep_spec, discSum_eq_discC L.core X T w wX a b]
  field_simp

end Physical

end SymPlGH.Paper.NestedPrinted
