module

public import SymPlGH.Problem.Ordinary.OrdinaryChoiProjection
public import SymPlGH.Problem.Native.NativeExpectationTranspose

/-!
# The common ordinary anchored expectation

On the original two-slot contour, finite graph rays force the
product of two anchored expectations to be its own projection.
The common fixed-algebra projection is an actual ordinary graph
value up to an exact scalar, and it is invariant under transpose.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]

/-- A normalized actual ordinary Kraus channel fixing the identity
and the uniform rank-one matrix. -/
structure PlacedAnchoredChannel (L : OrderedTensorLibrary C K) (embed : K →+* ℂ)
    (A : Matrix (C × C) (C × C) ℂ) : Prop where
  placement : L.PairPlacement embed A
  kraus : ∃ (J : Type) (_ : Fintype J) (U : Matrix (C × C) J ℂ) (mass : ℕ),
    0 < mass ∧ A = normalizedGramChannel U mass
  identity : A *ᵥ entries (1 : Matrix C C ℂ) = entries 1
  traceIdentity : Aᴴ *ᵥ entries (1 : Matrix C C ℂ) = entries 1
  uniform : A *ᵥ (fun _ => 1) = (fun _ => 1)

namespace PlacedAnchoredChannel

variable {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}

/-- Actual series composition preserves the three channel anchors. -/
theorem series {A B : Matrix (C × C) (C × C) ℂ}
    (a : PlacedAnchoredChannel L embed A) (b : PlacedAnchoredChannel L embed B) :
    PlacedAnchoredChannel L embed (B * A) := by
  refine ⟨a.placement.series b.placement, ?_, ?_, ?_, ?_⟩
  · obtain ⟨J, _, U, m, positiveA, hA⟩ := a.kraus
    obtain ⟨L, _, V, n, positiveB, hB⟩ := b.kraus
    exact ⟨L × J, inferInstance, composeKrausFactors V U, m*n, Nat.mul_pos positiveA positiveB,
      by rw [hA,hB,normalizedGramChannel_compose]⟩
  · rw [← Matrix.mulVec_mulVec, a.identity, b.identity]
  · rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, b.traceIdentity, a.traceIdentity]
  · rw [← Matrix.mulVec_mulVec, a.uniform, b.uniform]

/-- Projected actual channels on one ordinary contour commute,
and their product projects onto the intersection. -/
theorem projection_product {A B : Matrix (C × C) (C × C) ℂ} (inhabited : Nonempty C)
    (finite : (projectiveRay K '' L.values 4).Finite)
    (a : PlacedAnchoredChannel L embed A) (ha : A.IsHermitian) (pa : IsIdempotentElem A)
    (b : PlacedAnchoredChannel L embed B) (hb : B.IsHermitian) (pb : IsIdempotentElem B) :
    PlacedAnchoredChannel L embed (A * B) ∧ (A * B).IsHermitian ∧
      IsIdempotentElem (A * B) := by
  have product := b.series a
  have mate : (A * B)ᴴ = B * A := by
    rw [Matrix.conjTranspose_mul, show Aᴴ = A from ha, show Bᴴ = B from hb]
  have adjoint : PlacedAnchoredChannel L embed (A * B)ᴴ := by
    rw [mate]
    exact a.series b
  have live : (fun _ : C × C => (1 : ℂ)) ≠ 0 := by
    obtain ⟨c⟩ := inhabited
    exact fun zero => one_ne_zero (congrFun zero (c,c))
  have rays := (product.series adjoint).placement.finite_powerRays finite
  have returns := channel_returns_of_finite_fixed_powerRays (A*B) _ _ live
    product.uniform adjoint.uniform rays
  have sandwich : IsIdempotentElem (B * A * B) := by
    have reduced : (A * B)ᴴ * (A * B) = B * A * B := by
      rw [mate, Matrix.mul_assoc B A, ← Matrix.mul_assoc A A, pa.eq, ← Matrix.mul_assoc B A B]
    exact reduced ▸ returns.1
  have commute := commute_of_idempotentSandwich A B ha hb pa pb sandwich
  refine ⟨product, mate.trans commute.eq.symm, ?_⟩
  change (A * B) * (A * B) = A * B
  rw [← sq, commute.mul_pow, pow_two A, pow_two B, pa.eq, pb.eq]

/-- The actual ordinary expectations in the original colour chart. -/
def expectationFamily (L : OrderedTensorLibrary C K) (embed : K →+* ℂ) :
    Set (Matrix (C × C) (C × C) ℂ) :=
  {E | PlacedAnchoredChannel L embed E ∧ E.IsHermitian ∧ IsIdempotentElem E}

/-- Turning the two cuts gives a new actual anchored expectation
with the same exact multiplier. -/
theorem expectation_transpose {E : Matrix (C × C) (C × C) ℂ}
    (member : E ∈ expectationFamily L embed) :
    Eᵀ ∈ expectationFamily L embed := by
  obtain ⟨native, hermitian, projection⟩ := member
  have starTable : Eᵀ = E.map (starRingEnd ℂ) := by
    ext i j
    have h := congrArg star (congrArg (fun M : Matrix (C × C) (C × C) ℂ => M i j) hermitian.eq)
    simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_star, starRingEnd_apply] using h
  have skew : Eᵀᴴ = Eᵀ := hermitian.transpose
  have unit : Eᵀ *ᵥ entries (1 : Matrix C C ℂ) = entries 1 := by
    rw [starTable]
    apply TwoSorted.mapStar_fixed _ _ native.identity
    rintro ⟨i,j⟩
    simp [entries, Matrix.one_apply]
  refine ⟨⟨native.placement.transpose, ?_, unit, by rwa [skew], ?_⟩, hermitian.transpose, ?_⟩
  · obtain ⟨J, _, U, m, positive, h⟩ := native.kraus
    refine ⟨J, inferInstance, U.map (starRingEnd ℂ), m, positive, ?_⟩
    rw [starTable, h, TwoSorted.normalizedGramChannel_mapStar]
  · rw [starTable]
    exact TwoSorted.mapStar_fixed _ (fun _ => star_one ℂ) native.uniform
  · change Eᵀ * Eᵀ = Eᵀ
    rw [← Matrix.transpose_mul, projection.eq]

/-- Some actual anchored expectation is the common projection
for the whole ordinary family, with its transpose on the same cut. -/
theorem exists_transposeStable_commonExpectation (inhabited : Nonempty C)
    (finite : (projectiveRay K '' L.values 4).Finite)
    (seed : (expectationFamily L embed).Nonempty) :
    ∃ E ∈ expectationFamily L embed, Eᵀ = E ∧
      ∀ F ∈ expectationFamily L embed, E * F = E ∧ F * E = E := by
  have closed : ∀ E ∈ expectationFamily L embed, ∀ F ∈ expectationFamily L embed,
      E * F ∈ expectationFamily L embed := by
    intro E hE F hF
    exact projection_product inhabited finite hE.1 hE.2.1 hE.2.2 hF.1 hF.2.1 hF.2.2
  obtain ⟨E, member, common⟩ :=
    exists_commonProjection_of_productClosed _ seed (fun _ h => by exact h.2) closed
  refine ⟨E, member, ?_, common⟩
  have corner := common Eᵀ (expectation_transpose member)
  have h := congrArg Matrix.transpose corner.2
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, corner.2] at h
  exact h.symm

end PlacedAnchoredChannel

/-- The ordinary unweighted graph case uses the common anchored
channel argument on its original library. -/
abbrev OrdinaryAnchoredChannel (tables : Set (Matrix C C K)) (embed : K →+* ℂ) :=
  PlacedAnchoredChannel (OrderedTensorLibrary.ordinary tables) embed

namespace OrdinaryAnchoredChannel

variable {tables : Set (Matrix C C K)} {embed : K →+* ℂ}

/-- The series composite of anchored channels is anchored. -/
theorem series {A B : Matrix (C × C) (C × C) ℂ}
    (a : OrdinaryAnchoredChannel tables embed A) (b : OrdinaryAnchoredChannel tables embed B) :
    OrdinaryAnchoredChannel tables embed (B * A) := PlacedAnchoredChannel.series a b

/-- If the projective rays of four-pin boundary values are finite, the product of two anchored
    Hermitian projections is again an anchored Hermitian projection. -/
theorem projection_product {A B : Matrix (C × C) (C × C) ℂ} (inhabited : Nonempty C)
    (finite : (projectiveRay K '' orderedBoundaryGraphValues tables 4).Finite)
    (a : OrdinaryAnchoredChannel tables embed A) (ha : A.IsHermitian) (pa : IsIdempotentElem A)
    (b : OrdinaryAnchoredChannel tables embed B) (hb : B.IsHermitian) (pb : IsIdempotentElem B) :
    OrdinaryAnchoredChannel tables embed (A * B) ∧ (A * B).IsHermitian ∧
      IsIdempotentElem (A * B) :=
  PlacedAnchoredChannel.projection_product inhabited finite a ha pa b hb pb

/-- The anchored expectation family of the ordinary tensor library of the given tables. -/
def expectationFamily (tables : Set (Matrix C C K)) (embed : K →+* ℂ) :=
  PlacedAnchoredChannel.expectationFamily (OrderedTensorLibrary.ordinary tables) embed

/-- The transpose of an expectation of the family is in the family. -/
theorem expectation_transpose {E : Matrix (C × C) (C × C) ℂ}
    (member : E ∈ expectationFamily tables embed) :
    Eᵀ ∈ expectationFamily tables embed := PlacedAnchoredChannel.expectation_transpose member

/-- Under finite type, there is a common transpose-stable expectation. -/
theorem exists_transposeStable_commonExpectation (inhabited : Nonempty C)
    (finite : (projectiveRay K '' orderedBoundaryGraphValues tables 4).Finite)
    (seed : (expectationFamily tables embed).Nonempty) :
    ∃ E ∈ expectationFamily tables embed, Eᵀ = E ∧
      ∀ F ∈ expectationFamily tables embed, E * F = E ∧ F * E = E :=
  PlacedAnchoredChannel.exists_transposeStable_commonExpectation inhabited finite seed

end OrdinaryAnchoredChannel

end SymPlGH
