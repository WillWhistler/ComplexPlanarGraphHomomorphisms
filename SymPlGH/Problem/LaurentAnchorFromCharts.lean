module

public import SymPlGH.Core.LaurentProjectedAnchor
public import SymPlGH.Core.GramComponentIntertwining
public import SymPlGH.Core.GramComponentProjectorPhase
public import SymPlGH.Core.Rational.RationalComplexBox
public import SymPlGH.Problem.GenericLaurentPhases

/-!
# A fixed top-space compression for an exact Laurent family

One rational complex box fixes both Gram support patterns and
their phases. The component projectors coincide on that box,
so a single pair of orthonormal component bases gives the scalar
Gram identities used by Laurent continuation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Core
open scoped Classical Matrix

variable {T : Type} [Fintype T] {m n : ℕ}

private theorem gram_mul_unitTopProjection {X I : Type} [Fintype X]
    {H : Matrix X X ℂ} (C : GramComponentPhaseChart H I) :
    H * C.componentTopProjection = (C.cap : ℂ) • C.componentTopProjection := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec]
  exact C.componentTopProjection_range_atCap v

set_option backward.isDefEq.respectTransparency false in
/-- The phase charts and the two anchor properties at fixed-field
points determine a common projected table on the full Laurent torus. -/
theorem exists_finiteLaurent_projectedAnchor_of_phaseCharts
    [Nonempty (Fin m)] [Nonempty (Fin n)]
    (F : ExactFieldPresentation) (embed : F.K →+* ℂ)
    (conjugate : F.K →+* F.K) (starRead : ∀ a, embed (conjugate a) = star (embed a))
    (imaginary : F.K) (imagRead : embed imaginary = Complex.I)
    (phase : Fin m → Fin n → F.K) (exponents : Fin m → Fin n → T → ℤ)
    (avoid : MvPolynomial T ℂ) (avoidLive : avoid ≠ 0) :
    let A (z : T → ℂ) := Matrix.of (finiteLaurentRowTable (fun i j => embed (phase i j)) exponents z)
    let G (z : T → ℂ) := A z * (A z)ᴴ
    let H (z : T → ℂ) := (A z)ᴴ * A z
    (∀ z : T → F.K, (∀ t, z t ≠ 0) → MvPolynomial.eval (embed ∘ z) avoid ≠ 0 →
      ∃ (a b : ℕ)
        (left : GramComponentPhaseChart (G (embed ∘ z)) (Fin a))
        (_right : GramComponentPhaseChart (H (embed ∘ z)) (Fin b)),
        (∀ i j, G (embed ∘ z) i j ≠ 0 →
          IsOfFinOrder (G (embed ∘ z) i j / (‖G (embed ∘ z) i j‖ : ℂ))) ∧
        (∀ i j, H (embed ∘ z) i j ≠ 0 →
          IsOfFinOrder (H (embed ∘ z) i j / (‖H (embed ∘ z) i j‖ : ℂ))) ∧
        (∀ i j, (left.componentTopProjection * A (embed ∘ z)) i j ≠ 0) ∧
        left.componentTopProjection * A 1 ≠ 0) →
    ∃ (z₀ : T → F.K) (a : ℕ)
      (left : GramComponentPhaseChart (G (embed ∘ z₀)) (Fin a))
      (right : GramComponentPhaseChart (H (embed ∘ z₀)) (Fin a)),
      (∀ t, z₀ t ≠ 0) ∧ MvPolynomial.eval (embed ∘ z₀) avoid ≠ 0 ∧
      (∀ i j, (left.componentTopProjection * A 1) i j ≠ 0) ∧
      ∀ z : T → ℂ, (∀ t, z t ≠ 0) →
        left.componentTopProjection * A z = A z * right.componentTopProjection ∧
        ∃ c : ℂ, left.componentTopProjection * A z = c • (left.componentTopProjection * A 1) := by
  intro A G H classify
  obtain ⟨U, reference, openU, _, referenceIn, ⟨seed,rfl⟩, stable⟩ :=
    exists_fixedFieldLaurentGramPhase_neighbourhood F embed conjugate starRead imaginary imagRead
      phase exponents avoid avoidLive (by
        intro z live generic
        obtain ⟨_,_,_,_,left,right,_,_⟩ := classify z live generic
        exact ⟨fun i j support => isOfFinOrder_iff_pow_eq_one.mp (left i j support),
          fun i j support => isOfFinOrder_iff_pow_eq_one.mp (right i j support)⟩)
  have seedLive (t : T) : seed t ≠ 0 :=
    (map_ne_zero embed).mp ((stable (embed ∘ seed) referenceIn).1 t)
  have seedGeneric := (stable (embed ∘ seed) referenceIn).2.1
  obtain ⟨a,b,left,right,_,_,exactAnchor,baseNonzero⟩ := classify seed seedLive seedGeneric
  have count := gramComponentCount_eq (A (embed ∘ seed)) left right
  have equal : a = b := by simpa only [Fintype.card_fin] using count
  subst b
  let P := left.componentTopProjection
  let Q := right.componentTopProjection
  let V := left.rowSumChart.componentColumns
  let W := right.rowSumChart.componentColumns
  let root : Fin a := left.component (Classical.choice inferInstance)
  have Vproj : V * Vᴴ = P :=
    left.rowSumChart.componentColumns_projector.trans left.componentTopProjection_eq_weighted.symm
  have Wproj : W * Wᴴ = Q :=
    right.rowSumChart.componentColumns_projector.trans right.componentTopProjection_eq_weighted.symm
  have isoV : Vᴴ * V = 1 := left.rowSumChart.componentColumns_isometry
  have isoW : Wᴴ * W = 1 := right.rowSumChart.componentColumns_isometry
  have keep : P * V = V := by rw [← Vproj,Matrix.mul_assoc,isoV,Matrix.mul_one]
  obtain ⟨re,im,reInfinite,imInfinite,reRat,imRat,reNonzero,box⟩ :=
    exists_rationalComplexBox_of_isOpen openU referenceIn
  have samples (u v : T → ℝ) (hu : ∀ t, u t ∈ re t) (hv : ∀ t, v t ∈ im t) :
      let z (t : T) : ℂ := (u t : ℂ) + Complex.I * (v t : ℂ)
      P * A z = A z * Q ∧ ∃ c : ℂ, c ≠ 0 ∧ G z * V = c • V := by
    let _ : CharZero F.K := algebraRat.charZero F.K
    choose ur hUr using (fun t => reRat t (hu t))
    choose vr hVr using (fun t => imRat t (hv t))
    let z (t : T) : F.K := ur t + imaginary * (vr t : F.K)
    have read : (fun t => (u t : ℂ) + Complex.I * (v t : ℂ)) = embed ∘ z := by
      funext t
      simp only [Function.comp_apply,z,map_add,map_mul,map_ratCast,imagRead]
      rw [← hUr t,← hVr t,Complex.ofReal_ratCast,Complex.ofReal_ratCast]
    intro z'
    change z' = embed ∘ z at read
    have member : embed ∘ z ∈ U := read ▸ box u v hu hv
    obtain ⟨nonzero,generic,leftSupport,rightSupport,leftPhase,rightPhase⟩ := stable (embed ∘ z) member
    have zLive (t : T) : z t ≠ 0 := (map_ne_zero embed).mp (nonzero t)
    obtain ⟨_,_,L,R,_,_,_,_⟩ := classify z zLive generic
    have localLeft : L.componentTopProjection = P :=
      L.componentTopProjection_eq_of_support_phase left leftSupport
        (fun i j h => leftPhase i j ((leftSupport i j).mp h))
    have localRight : R.componentTopProjection = Q :=
      R.componentTopProjection_eq_of_support_phase right rightSupport
        (fun i j h => rightPhase i j ((rightSupport i j).mp h))
    have commute := gramTopProjections_intertwine (A (embed ∘ z)) L.rowSumChart R.rowSumChart
      (gramComponentCaps_eq (A (embed ∘ z)) L R)
    rw [← L.componentTopProjection_eq_weighted, ← R.componentTopProjection_eq_weighted,
      localLeft,localRight] at commute
    have eigen := gram_mul_unitTopProjection L
    rw [localLeft] at eigen
    refine read.symm ▸ ⟨commute, (L.cap : ℂ), Complex.ofReal_ne_zero.mpr L.positiveCap.ne', ?_⟩
    calc
      G (embed ∘ z) * V = G (embed ∘ z) * (P * V) := congrArg (G (embed ∘ z) * ·) keep.symm
      _ = _ := by rw [← Matrix.mul_assoc,eigen,Matrix.smul_mul,keep]
  have gluing (u v : T → ℝ) (hu : ∀ t, u t ∈ re t) (hv : ∀ t, v t ∈ im t) :
      let z (t : T) : ℂ := (u t : ℂ) + Complex.I * (v t : ℂ)
      (V * Vᴴ) * A z = A z * (W * Wᴴ) ∧
        ∃ c : ℂ, c ≠ 0 ∧ G z * V = c • V := by
    rw [Vproj,Wproj]
    exact samples u v hu hv
  have compression : IsUnit (Vᴴ * A (embed ∘ seed) * W) :=
    gramTopCompression_isUnit (A (embed ∘ seed)) left.rowSumChart right.rowSumChart
      (gramComponentCaps_eq (A (embed ∘ seed)) left right)
  have continuation := finiteLaurent_projectedAnchor_of_box
    (fun i j => embed (phase i j)) exponents V W root isoV isoW re im
    reInfinite imInfinite reNonzero gluing (embed ∘ seed)
    (fun t => (map_ne_zero embed).mpr (seedLive t)) compression
    (by rw [Vproj]; exact exactAnchor) (by rw [Vproj]; exact baseNonzero)
  rw [Vproj,Wproj] at continuation
  exact ⟨seed,a,left,right,seedLive,seedGeneric,continuation⟩

end SymPlGH.TwoSorted
