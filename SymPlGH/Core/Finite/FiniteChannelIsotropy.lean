module

public import SymPlGH.Core.ChannelPartialIsometry
public import SymPlGH.Core.ChannelReadoutProjection
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Finite isotropy from binary channel readouts

The two finite readouts determine the trace near the identity
projection. Equality of that trace forces equality of the maps.
Taking adjoint products gives a uniform separation bound, so the
compact matrix ball contains only finitely many of the maps.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

private theorem locally_constant_on_finite_image
    {A Y : Type*} [MetricSpace A] [TopologicalSpace Y] [T1Space Y]
    (S : Set A) (f : A → Y) (continuous : Continuous f)
    (finite : (f '' S).Finite) (a : A) :
    ∃ δ > 0, ∀ b ∈ S, dist b a < δ → f b = f a := by
  let bad := f '' S \ {f a}
  have closed : IsClosed bad := (finite.subset Set.sdiff_subset).isClosed
  have openSet : IsOpen (f ⁻¹' badᶜ) := closed.isOpen_compl.preimage continuous
  have good : a ∈ f ⁻¹' badᶜ := by simp [bad]
  obtain ⟨δ, positive, region⟩ := Metric.isOpen_iff.mp openSet a good
  refine ⟨δ, positive, fun b hb distance => ?_⟩
  by_contra different
  exact region distance ⟨⟨b,hb,rfl⟩, different⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem eq_projection_of_isotropy_trace
    (E U : Matrix J J ℂ) (eh : E.IsHermitian) (ei : IsIdempotentElem E)
    (initial : Uᴴ * U = E) (final : U * Uᴴ = E)
    (trace : Matrix.trace U = Matrix.trace E) : U = E := by
  have initialIdempotent : IsIdempotentElem (Uᴴ * U) := initial ▸ ei
  have right : U * E = U := initial ▸ mul_adjointProduct_eq_of_idempotent U initialIdempotent
  have left : E * U = U := by
    rw [← final, Matrix.mul_assoc, initial, right]
  have eh' : Eᴴ = E := eh
  have adj : Uᴴ * E = Uᴴ := by
    have h := congrArg Matrix.conjTranspose left
    simpa only [Matrix.conjTranspose_mul, eh'] using h
  have normIdentity : (U - E)ᴴ * (U - E) = E - Uᴴ - (U - E) := by
    rw [Matrix.conjTranspose_sub, eh', Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      initial, adj, left, ei.eq]
  have zeroTrace : Matrix.trace ((U - E)ᴴ * (U - E)) = 0 := by
    rw [normIdentity, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_conjTranspose, trace, ← Matrix.trace_conjTranspose, eh']
    simp
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp zeroTrace)

private theorem finite_isotropy_of_local_trace
    (G : Set (Matrix J J ℂ)) (E : Matrix J J ℂ)
    (eh : E.IsHermitian) (ei : IsIdempotentElem E)
    (returns : ∀ U ∈ G, Uᴴ * U = E ∧ U * Uᴴ = E)
    (closed : ∀ U ∈ G, ∀ V ∈ G, Uᴴ * V ∈ G)
    (δ : ℝ) (positive : 0 < δ)
    (traceNear : ∀ U ∈ G, dist U E < δ → Matrix.trace U = Matrix.trace E) :
    G.Finite := by
  let R := ‖E‖ + 1
  have rpos : 0 < R := by dsimp [R]; positivity
  have normBound (U : Matrix J J ℂ) (hU : U ∈ G) : ‖U‖ ≤ R := by
    have bound : ‖Uᴴ * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self (x := U)
    rw [(returns U hU).1] at bound
    dsimp [R]
    nlinarith [sq_nonneg (‖U‖ - 1 / 2)]
  let ε := δ / R
  have epos : 0 < ε := div_pos positive rpos
  have separated (U V : Matrix J J ℂ) (hU : U ∈ G) (hV : V ∈ G) (near : dist U V < ε) :
      U = V := by
    let W := Uᴴ * V
    have hW := closed U hU V hV
    have nearE : dist W E < δ := by
      have hd : ‖V - U‖ < ε := by simpa only [dist_comm U V, dist_eq_norm] using near
      calc
        dist W E = ‖Uᴴ * (V - U)‖ := by
          rw [dist_eq_norm, Matrix.mul_sub, (returns U hU).1]
        _ ≤ ‖Uᴴ‖ * ‖V - U‖ := norm_mul_le _ _
        _ ≤ R * ‖V - U‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          change ‖star U‖ ≤ R
          rw [norm_star]
          exact normBound U hU
        _ < δ := by
          have h := (lt_div_iff₀ rpos).mp hd
          simpa only [mul_comm] using h
    have same := eq_projection_of_isotropy_trace E W eh ei (returns W hW).1
      (returns W hW).2 (traceNear W hW nearE)
    have support (A : Matrix J J ℂ) (hA : A ∈ G) : A * E = A ∧ E * A = A := by
      have ⟨left, right⟩ := returns A hA
      have idempotent : IsIdempotentElem (Aᴴ * A) := left ▸ ei
      have s : A * E = A := left ▸ mul_adjointProduct_eq_of_idempotent A idempotent
      refine ⟨s, ?_⟩
      rw [← right, Matrix.mul_assoc, left, s]
    calc
      U = U * E := (support U hU).1.symm
      _ = U * W := congrArg (U * ·) same.symm
      _ = E * V := by rw [show W = Uᴴ * V from rfl, ← Matrix.mul_assoc, (returns U hU).2]
      _ = V := (support V hV).2
  have subset : G ⊆ Metric.closedBall (0 : Matrix J J ℂ) R := by
    intro U hU
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using normBound U hU
  have bounded : TotallyBounded G := (isCompact_closedBall _ _).totallyBounded.subset subset
  obtain ⟨centres, finite, cover⟩ := Metric.totallyBounded_iff.mp bounded (ε / 2) (by positivity)
  have nearCentre (U : G) : ∃ c : centres, dist U.1 c.1 < ε / 2 := by
    have mem := cover U.2
    simp only [Set.mem_iUnion, Metric.mem_ball] at mem
    obtain ⟨c, hc, hU⟩ := mem
    exact ⟨⟨c,hc⟩, hU⟩
  choose center distance using nearCentre
  have injective : Function.Injective center := by
    intro U V same
    have centreEq : (center U).1 = (center V).1 := congrArg Subtype.val same
    have triangle := dist_triangle U.1 (center U).1 V.1
    have first := distance U
    have second := distance V
    rw [← centreEq, dist_comm V.1] at second
    exact Subtype.ext (separated U.1 V.1 U.2 V.2 (by linarith))
  let _ : Finite centres := finite.to_subtype
  let _ : Finite G := Finite.of_injective center injective
  exact Set.toFinite G

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The finite-readout argument at a fixed initial and final
projection. The shared diagonal supplies the nonzero entry used
to normalize the trace readout near the identity. -/
theorem finite_channel_isotropy_of_readouts
    (G : Set (Matrix (I × I) (I × I) ℂ))
    (E : Matrix (I × I) (I × I) ℂ)
    (eh : E.IsHermitian) (ei : IsIdempotentElem E)
    (returns : ∀ U ∈ G, Uᴴ * U = E ∧ U * Uᴴ = E)
    (closed : ∀ U ∈ G, ∀ V ∈ G, Uᴴ * V ∈ G)
    (i : I) (fixedEntry : E (i,i) (i,i) ≠ 0)
    (mass : ℂ) (massNe : mass ≠ 0)
    (fixedMass : ∀ U ∈ G, ∑ j, channelDiagonalReadout U i j = mass)
    (diagonalRays : (projectiveRay ℂ '' (channelDiagonalReadout '' G)).Finite)
    (traceRays : (projectiveRay ℂ '' (channelTraceReadout '' G)).Finite) :
    G.Finite := by
  let B := @channelDiagonalReadout I
  let D := @channelTraceReadout I
  let row : Matrix I I ℂ →ₗ[ℂ] ℂ := ∑ j, Matrix.entryLinearMap ℂ ℂ i j
  have finiteB : (B '' G).Finite := by
    apply finite_of_projectiveRays_with_fixed_functional _ diagonalRays row mass massNe
    rintro _ ⟨U, hU, rfl⟩
    simpa only [row, LinearMap.sum_apply, Matrix.entryLinearMap_apply] using fixedMass U hU
  have contB : Continuous B := continuous_matrix fun x y =>
    (continuous_apply (x,x)).comp (continuous_apply (y,y))
  obtain ⟨β, βpos, nearB⟩ := locally_constant_on_finite_image G B contB finiteB E
  let G₁ := {U ∈ G | B U = B E}
  have finD : (D '' G₁).Finite := by
    have image := traceRays.subset (Set.image_mono (Set.image_mono (show G₁ ⊆ G from fun _ h => by exact h.1)))
    apply finite_of_projectiveRays_with_fixed_functional _ image
      (Matrix.entryLinearMap ℂ ℂ i i) (E (i,i) (i,i)) fixedEntry
    rintro _ ⟨U, hU, rfl⟩
    exact congrArg (fun M : Matrix I I ℂ => M i i) hU.2
  have contD : Continuous D := continuous_matrix fun x y =>
    (continuous_apply (x,y)).comp (continuous_apply (x,y))
  obtain ⟨γ, γpos, nearD⟩ := locally_constant_on_finite_image G₁ D contD finD E
  apply finite_isotropy_of_local_trace G E eh ei returns closed (min β γ) (lt_min βpos γpos)
  intro U hU hNear
  have first := nearB U hU (hNear.trans_le (min_le_left _ _))
  have second := nearD U ⟨hU, first⟩ (hNear.trans_le (min_le_right _ _))
  have h := congrArg (fun M : Matrix I I ℂ => ∑ x, ∑ y, M x y) second
  simpa only [D, channelTraceReadout, Matrix.of_apply, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type] using h

end SymPlGH
