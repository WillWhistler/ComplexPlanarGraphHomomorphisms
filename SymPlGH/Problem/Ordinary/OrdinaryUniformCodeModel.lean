module

public import SymPlGH.Problem.Ordinary.OrdinaryAnchoredExpectation
public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# The common code of an ordinary finite-type palette

The common expectation and its rotated Choi projection give
the two partial traces in the same split matrix chart. Turning
their centre product calibrates the remaining block dimension.
The physical uniform anchor then forces multiplicity one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]

/-- The actual ordinary common expectation and its code
projection in the original two-slot coordinates. -/
structure PlacedUniformCodeModel (L : OrderedTensorLibrary C K) (embed : K →+* ℂ) where
  expectation : Matrix (C × C) (C × C) ℂ
  member : expectation ∈ PlacedAnchoredChannel.expectationFamily L embed
  transpose : expectationᵀ = expectation
  common : ∀ F ∈ PlacedAnchoredChannel.expectationFamily L embed,
    expectation * F = expectation ∧ F * expectation = expectation
  split : SplitExpectationModel C expectation
  oneMultiplicity : ∀ a, split.multiplicity a = 1
  uniformSize : ∀ a b, split.size a = split.size b
  codePlacement : L.PairPlacement embed split.commutantChannel

/-- Finite ordinary rays on the four-port contour give the
actual common projector onto equal-rank physical atoms. -/
theorem OrderedTensorLibrary.exists_uniformCodeModel {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}
    (inhabited : Nonempty C) (finite : (projectiveRay K '' L.values 4).Finite)
    (seed : (PlacedAnchoredChannel.expectationFamily L embed).Nonempty) :
    Nonempty (PlacedUniformCodeModel L embed) := by
  obtain ⟨E, member, transpose, common⟩ :=
    PlacedAnchoredChannel.exists_transposeStable_commonExpectation inhabited finite seed
  obtain ⟨actual, hermitian, idempotent⟩ := member
  have unital := actual.identity
  have counital := actual.traceIdentity
  obtain ⟨J, _, U, mass, positive, ERead⟩ := actual.kraus
  obtain ⟨D⟩ : Nonempty (SplitExpectationModel C E) := by
    rw [ERead] at unital counital hermitian idempotent ⊢
    exact exists_splitExpectationModel U positive unital counital hermitian idempotent
  obtain ⟨i⟩ := inhabited
  have etaLive : (fun _ : C × C => (1 : ℂ)) ≠ 0 :=
    fun zero => one_ne_zero (congrFun zero (i,i))
  have live : E ≠ 0 := fun zero => etaLive (by
    simpa only [zero, Matrix.zero_mulVec] using actual.uniform.symm)
  obtain ⟨c, cPos, Q, qHermitian, qIdempotent, _, choi, placed⟩ :=
    OrderedTensorLibrary.exists_choiProjection E actual.placement ⟨J, inferInstance, U, mass, ERead⟩ live finite
  have code : Q = D.commutantChannel :=
    D.commutantChannel_eq_of_choiProjection transpose hermitian Q qHermitian qIdempotent (c : ℂ)
      (Complex.ofReal_ne_zero.mpr cPos.ne') choi
  rw [code] at placed
  have centre := placed.series actual.placement
  rw [D.mul_commutantChannel_eq_centreChannel] at centre
  have centreLive : D.centreChannel ≠ 0 := by
    intro zero
    have row := D.centreChannel_identity
    rw [zero, Matrix.zero_mulVec] at row
    exact zero_ne_one (by simpa only [entries, Pi.zero_apply, Matrix.one_apply_eq] using congrFun row (i,i))
  have centreFactor : ∃ (Z : Type) (_ : Fintype Z) (V : Matrix (C × C) Z ℂ) (m : ℕ),
      D.centreChannel = normalizedGramChannel V m :=
    ⟨SplitBlockKrausLabels (fun a => D.size a * D.multiplicity a), inferInstance, _, 1, rfl⟩
  obtain ⟨b, _, Z, _, ZIdempotent, _, centreChoi, _⟩ :=
    OrderedTensorLibrary.exists_choiProjection D.centreChannel centre centreFactor centreLive finite
  have equal (a a' : Fin D.blockCount) :
      D.size a = D.size a' ∧ D.multiplicity a = D.multiplicity a' :=
    splitBlockSizeMultiplicity_equal D.size D.multiplicity D.size_pos D.multiplicity_pos
      ((D.size_div_multiplicity_eq_of_choiProjection Q qIdempotent (c : ℂ) choi a).trans
        (D.size_div_multiplicity_eq_of_choiProjection Q qIdempotent (c : ℂ) choi a').symm)
      ((D.size_mul_multiplicity_inv_of_centreChoi Z ZIdempotent (b : ℂ) centreChoi a).trans
        (D.size_mul_multiplicity_inv_of_centreChoi Z ZIdempotent (b : ℂ) centreChoi a').symm)
  obtain ⟨vacuum, one⟩ := D.exists_multiplicity_one_of_uniform ⟨i⟩ actual.uniform
  exact ⟨⟨E, ⟨actual, hermitian, idempotent⟩, transpose, common, D,
    fun a => (equal a vacuum).2.trans one, fun a b => (equal a b).1, placed⟩⟩

/-- The common code model in the original unweighted graph library. -/
abbrev OrdinaryUniformCodeModel (tables : Set (Matrix C C K)) (embed : K →+* ℂ) :=
  PlacedUniformCodeModel (OrderedTensorLibrary.ordinary tables) embed

end SymPlGH
