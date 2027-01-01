module

public import SymPlGH.Core.Finite.FiniteChannelIsotropy
public import SymPlGH.Core.Finite.FiniteCommutingIdempotents

/-!
# Finitely many channels between anchored objects

Finite binary readouts make the two return projections range over
finite sets. With both returns fixed, multiplication by the adjoint
of one morphism injects the others into its finite isotropy set.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix ComplexOrder

/-- At one projected object, the actual endomorphisms use a fixed
matrix-unit basis, anchor, and nonzero diagonal-readout row mass. -/
structure ChannelEndomorphismFamily (I : Type*) [Fintype I] [DecidableEq I] where
  operators : Set (Matrix (I × I) (I × I) ℂ)
  mul_mem : ∀ A ∈ operators, ∀ B ∈ operators, A * B ∈ operators
  adjoint_mem : ∀ A ∈ operators, Aᴴ ∈ operators
  root : I
  anchor : I × I → ℂ
  anchor_live : anchor (root,root) ≠ 0
  fixed_anchor : ∀ A ∈ operators, A *ᵥ anchor = anchor
  mass : ℂ
  mass_nonzero : mass ≠ 0
  readout_row : ∀ A ∈ operators, ∑ j, channelDiagonalReadout A root j = mass
  diagonalRays : (projectiveRay ℂ '' (channelDiagonalReadout '' operators)).Finite
  traceRays : (projectiveRay ℂ '' (channelTraceReadout '' operators)).Finite

namespace ChannelEndomorphismFamily

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The positive series powers are endomorphisms as well, so the
binary readout argument applies to every positive return. -/
theorem idempotent_of_posSemidef (F : ChannelEndomorphismFamily I)
    (A : Matrix (I × I) (I × I) ℂ) (member : A ∈ F.operators)
    (positive : A.PosSemidef) : IsIdempotentElem A := by
  have powers (n : ℕ) : A ^ (n + 1) ∈ F.operators := by
    induction n with
    | zero => simpa only [zero_add, pow_one] using member
    | succ n ih =>
      rw [pow_succ]
      exact F.mul_mem _ ih _ member
  apply psd_idempotent_of_finite_channel_readouts A positive F.root
    F.anchor (F.fixed_anchor A member) F.anchor_live F.mass F.mass_nonzero
    (fun n => F.readout_row _ (powers n))
  · apply F.diagonalRays.subset (Set.image_mono _)
    rintro _ ⟨n,rfl⟩
    exact ⟨A ^ (n + 1), powers n, rfl⟩
  · apply F.traceRays.subset (Set.image_mono _)
    rintro _ ⟨n,rfl⟩
    exact ⟨A ^ (n + 1), powers n, rfl⟩

/-- The orthogonal projections that occur at one object. -/
def projections (F : ChannelEndomorphismFamily I) : Set (Matrix (I × I) (I × I) ℂ) :=
  {A ∈ F.operators | A.IsHermitian ∧ IsIdempotentElem A}

/-- There are finitely many projections. -/
theorem projections_finite (F : ChannelEndomorphismFamily I) :
    F.projections.Finite := by
  apply finite_commuting_matrix_idempotents _ (fun _ h => (Set.mem_sep_iff.mp h).2.2)
  intro E e F' f
  have he : Eᴴ = E := e.2.1
  have hf : F'ᴴ = F' := f.2.1
  let T := E * F'
  have hT : T ∈ F.operators := F.mul_mem E e.1 F' f.1
  have flat := F.idempotent_of_posSemidef (Tᴴ * T)
    (F.mul_mem _ (F.adjoint_mem T hT) _ hT) (Matrix.posSemidef_conjTranspose_mul_self T)
  have sandwich : Tᴴ * T = F' * E * F' := by
    change (E * F')ᴴ * (E * F') = _
    rw [Matrix.conjTranspose_mul, he, hf]
    calc
      _ = F' * (E * E) * F' := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e.2.2.eq]
  rw [sandwich] at flat
  exact commute_of_idempotentSandwich E F' e.2.1 f.2.1 e.2.2 f.2.2 flat

omit [DecidableEq J] in
private theorem adjoint_mul_returns
    (A B : Matrix (J × J) (I × I) ℂ)
    (E : Matrix (I × I) (I × I) ℂ) (P : Matrix (J × J) (J × J) ℂ)
    (ei : IsIdempotentElem E) (ainitial : Aᴴ * A = E) (binitial : Bᴴ * B = E)
    (afinal : A * Aᴴ = P) (bfinal : B * Bᴴ = P) :
    (Aᴴ * B)ᴴ * (Aᴴ * B) = E ∧ (Aᴴ * B) * (Aᴴ * B)ᴴ = E := by
  have supportA : P * A = A := afinal ▸ finalProjection_mul_eq_of_initial A (ainitial ▸ ei)
  have supportB : P * B = B := bfinal ▸ finalProjection_mul_eq_of_initial B (binitial ▸ ei)
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Bᴴ * ((A * Aᴴ) * B) := by simp only [Matrix.mul_assoc]
      _ = E := by rw [afinal, supportB, binitial]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Aᴴ * ((B * Bᴴ) * A) := by simp only [Matrix.mul_assoc]
      _ = E := by rw [bfinal, supportA, ainitial]

/-- Endomorphisms with both returns equal to a given projection. -/
def isotropy (F : ChannelEndomorphismFamily I) (E : Matrix (I × I) (I × I) ℂ) :
    Set (Matrix (I × I) (I × I) ℂ) :=
  {A ∈ F.operators | Aᴴ * A = E ∧ A * Aᴴ = E}

/-- The isotropy group is finite. -/
theorem isotropy_finite (F : ChannelEndomorphismFamily I) {E : Matrix (I × I) (I × I) ℂ}
    (projection : E ∈ F.projections) : (F.isotropy E).Finite := by
  have positive : E.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self E
    have eh : Eᴴ = E := projection.2.1
    simpa only [eh, projection.2.2.eq] using h
  have live : E (F.root,F.root) (F.root,F.root) ≠ 0 :=
    psd_diagonal_ne_zero_of_fixedVec E positive _ F.anchor (F.fixed_anchor E projection.1) F.anchor_live
  have closed : ∀ U ∈ F.isotropy E, ∀ V ∈ F.isotropy E, Uᴴ * V ∈ F.isotropy E := by
    intro U uh V vh
    refine ⟨F.mul_mem _ (F.adjoint_mem _ uh.1) _ vh.1, ?_⟩
    exact adjoint_mul_returns U V E E projection.2.2 uh.2.1 vh.2.1 uh.2.2 vh.2.2
  have subset : F.isotropy E ⊆ F.operators := fun _ h => h.1
  exact finite_channel_isotropy_of_readouts (F.isotropy E) E projection.2.1 projection.2.2
    (fun _ h => by exact h.2) closed F.root live F.mass F.mass_nonzero (fun _ h => F.readout_row _ h.1)
    (F.diagonalRays.subset (Set.image_mono (Set.image_mono subset)))
    (F.traceRays.subset (Set.image_mono (Set.image_mono subset)))

/-- Families of morphisms with lawful return compositions at their
two fixed objects have finitely many values. -/
theorem morphisms_finite (F : ChannelEndomorphismFamily I) (G : ChannelEndomorphismFamily J)
    (S : Set (Matrix (J × J) (I × I) ℂ))
    (initialMem : ∀ A ∈ S, Aᴴ * A ∈ F.operators)
    (finalMem : ∀ A ∈ S, A * Aᴴ ∈ G.operators)
    (returnMem : ∀ A ∈ S, ∀ B ∈ S, Aᴴ * B ∈ F.operators) :
    S.Finite := by
  let fibre (E : Matrix (I × I) (I × I) ℂ) (P : Matrix (J × J) (J × J) ℂ) :=
    {A ∈ S | Aᴴ * A = E ∧ A * Aᴴ = P}
  have finiteFibre (E : Matrix (I × I) (I × I) ℂ)
      (projection : E ∈ F.projections) (P : Matrix (J × J) (J × J) ℂ) :
      (fibre E P).Finite := by
    by_cases h : (fibre E P).Nonempty
    · obtain ⟨A, ha⟩ := h
      apply Set.Finite.of_injOn (f := fun B => Aᴴ * B) (t := F.isotropy E) _ _ (F.isotropy_finite projection)
      · intro B hb
        refine ⟨returnMem A ha.1 B hb.1, ?_⟩
        exact adjoint_mul_returns A B E P projection.2.2 ha.2.1 hb.2.1 ha.2.2 hb.2.2
      · intro B hb C hc eq
        have supportB : P * B = B :=
          hb.2.2 ▸ finalProjection_mul_eq_of_initial B (hb.2.1 ▸ projection.2.2)
        have supportC : P * C = C :=
          hc.2.2 ▸ finalProjection_mul_eq_of_initial C (hc.2.1 ▸ projection.2.2)
        have lifted := congrArg (A * ·) eq
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha.2.2, supportB, supportC] at lifted
        exact lifted
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact Set.finite_empty
  apply ((F.projections_finite.prod G.projections_finite).biUnion
    (fun p hp => finiteFibre p.1 hp.1 p.2)).subset
  intro A ha
  have leftPsd := Matrix.posSemidef_conjTranspose_mul_self A
  have rightPsd := Matrix.posSemidef_self_mul_conjTranspose A
  have left : Aᴴ * A ∈ F.projections :=
    ⟨initialMem _ ha, leftPsd.isHermitian, F.idempotent_of_posSemidef _ (initialMem _ ha) leftPsd⟩
  have right : A * Aᴴ ∈ G.projections :=
    ⟨finalMem _ ha, rightPsd.isHermitian, G.idempotent_of_posSemidef _ (finalMem _ ha) rightPsd⟩
  have hp : (Aᴴ * A, A * Aᴴ) ∈ F.projections ×ˢ G.projections := ⟨left,right⟩
  exact Set.mem_biUnion hp (show A ∈ fibre (Aᴴ * A) (A * Aᴴ) from ⟨ha,rfl,rfl⟩)

end ChannelEndomorphismFamily
end SymPlGH
