module

public import SymPlGH.Core.SplitExpectationModel
public import SymPlGH.Core.SplitBlockKrausSpan

/-!
# The two expectations from a real Choi projection

The normalized Choi turn is the projection onto the original
Kraus span when the channel is real. In the split model this
is the opposite partial trace. Composing the two expectations
then gives the block-centre expectation.
-/

@[expose] public section

namespace SymPlGH.SplitExpectationModel

open ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I]
  {T : Matrix (I×I) (I×I) ℂ} (D : SplitExpectationModel I T)

local notation "W" => D.unitary
local notation "d" => D.size
local notation "m" => D.multiplicity
local notation "H" => SplitBlockCarrier d m

/-- The opposite partial trace in the original host coordinates. -/
noncomputable def commutantChannel : Matrix (I×I) (I×I) ℂ :=
  normalizedGramChannel (transportedKrausFactor W (splitBlockCommutantKrausFactor d m)) 1

/-- The scalar trace on each whole block in the original coordinates. -/
noncomputable def centreChannel : Matrix (I×I) (I×I) ℂ :=
  normalizedGramChannel (transportedKrausFactor W (splitBlockCentreKrausFactor d m)) 1

/-- The commutant channel is Hermitian. -/
theorem commutantChannel_hermitian : D.commutantChannel.IsHermitian := by
  apply transportedGramChannel_hermitian
  exact reindexedGramChannel_hermitian _ _ _ (splitBlockKrausChannel_hermitian m d)

/-- The commutant channel is idempotent. -/
theorem commutantChannel_idempotent : IsIdempotentElem D.commutantChannel := by
  apply transportedGramChannel_idempotent _ _ _ D.isometry
  exact reindexedGramChannel_idempotent _ _ _ (splitBlockKrausChannel_idempotent m d D.size_pos)

private theorem commutantChannel_fixed_iff_coefficients (X : Matrix I I ℂ) :
    D.commutantChannel *ᵥ entries X = entries X ↔
      ∃ c : SplitBlockKrausLabels m → ℂ, entries X =
        krausColumnFactor (transportedKrausFactor W (splitBlockKrausFactor d m)) *ᵥ c := by
  let Y := Wᴴ*X*W
  let U := splitBlockKrausFactor d m
  let U' := splitBlockCommutantKrausFactor d m
  have channelAct : applyNormalizedGramChannel (transportedKrausFactor W U') 1 X =
      W * splitBlockCommutantExpectation d m Y * Wᴴ := by
    rw [apply_transportedKrausFactor,apply_splitBlockCommutantKraus]
  have projector : D.commutantChannel *ᵥ entries X = entries X ↔
      splitBlockCommutantExpectation d m Y = Y := by
    change entries (applyNormalizedGramChannel (transportedKrausFactor W U') 1 X) = entries X ↔ _
    rw [channelAct]
    constructor
    · intro e
      have h : W * splitBlockCommutantExpectation d m Y * Wᴴ = X := by
        ext i j
        exact congrFun e (i,j)
      have hf := congrArg (fun M : Matrix I I ℂ => Wᴴ*M*W) h
      rwa [unitary_inner_cancel W D.isometry] at hf
    · intro e
      rw [e,unitary_outer_cancel W D.coisometry X]
  have expansion (c : SplitBlockKrausLabels m → ℂ) :
      krausColumnFactor (transportedKrausFactor W U) *ᵥ c =
        entries (W * (∑ z, c z • adjacentKraus U z) * Wᴴ) := by
    rw [krausColumnFactor_mulVec]
    simp only [adjacentKraus_transportedKrausFactor,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [projector,splitBlockCommutantExpectation_fixed_iff d m D.size_pos Y,
    ← exists_mulVec_splitBlockKraus_iff d m D.multiplicity_pos Y]
  constructor
  · rintro ⟨c,cRead⟩
    refine ⟨c,?_⟩
    change entries X = krausColumnFactor (transportedKrausFactor W U) *ᵥ c
    rw [krausColumnFactor_mulVec] at cRead
    have h : Y = ∑ z, c z • adjacentKraus U z := by
      ext i j
      exact congrFun cRead (i,j)
    rw [expansion c, ← h,unitary_outer_cancel W D.coisometry X]
  · rintro ⟨c,cRead⟩
    refine ⟨c,?_⟩
    change entries X = krausColumnFactor (transportedKrausFactor W U) *ᵥ c at cRead
    rw [expansion c] at cRead
    have eq : X = W * (∑ z, c z • adjacentKraus U z) * Wᴴ := by
      ext i j
      exact congrFun cRead (i,j)
    change entries (Wᴴ*X*W) = krausColumnFactor U *ᵥ c
    rw [eq,unitary_inner_cancel W D.isometry,krausColumnFactor_mulVec]

/-- For a complex Hermitian expectation, the transposed
channel's Choi range is its commutant in the original coordinates. -/
theorem commutantChannel_eq_of_transposedChoiProjection
    (hermitian : T.IsHermitian)
    (Q : Matrix (I×I) (I×I) ℂ) (qHerm : Q.IsHermitian)
    (qProject : IsIdempotentElem Q) (c : ℂ) (live : c ≠ 0)
    (read : adjacentChoiOperator Tᵀ = c • Q) :
    Q = D.commutantChannel := by
  have turn : Tᵀ = T.map (starRingEnd ℂ) := by
    ext i j
    exact (congrArg (fun B : Matrix (I×I) (I×I) ℂ => B j i) hermitian.eq).symm
  let U := transportedKrausFactor W (splitBlockKrausFactor d m)
  have turned : (adjacentChoiOperator (normalizedGramChannel U 1)).map (starRingEnd ℂ) = c • Q := by
    change adjacentChoiOperator ((normalizedGramChannel
      (transportedKrausFactor W (splitBlockKrausFactor d m)) 1).map (starRingEnd ℂ)) = _
    rw [← D.read,← turn]
    exact read
  have factors : (adjointAdjacentFactor U).map (starRingEnd ℂ) = krausColumnFactor U := by
    ext p z
    exact star_star _
  have gram : krausColumnFactor U * (krausColumnFactor U)ᴴ = c • Q := by
    rw [adjacentChoiOperator_normalizedGramChannel,Nat.cast_one,inv_one,one_smul,
      Matrix.map_mul,Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),factors] at turned
    exact turned
  apply eq_of_hermitianProjection_same_fixed Q D.commutantChannel qHerm
    D.commutantChannel_hermitian qProject D.commutantChannel_idempotent
  intro v
  let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
  change Q *ᵥ entries X = entries X ↔ D.commutantChannel *ᵥ entries X = entries X
  rw [fixed_of_factorGram_iff_mulVec _ Q qProject c live gram,
    D.commutantChannel_fixed_iff_coefficients]

/-- A transpose-invariant expectation has the same Choi read
without turning its two ordered matrix ports. -/
theorem commutantChannel_eq_of_choiProjection
    (transpose : Tᵀ = T) (hermitian : T.IsHermitian)
    (Q : Matrix (I×I) (I×I) ℂ) (qHerm : Q.IsHermitian)
    (qProject : IsIdempotentElem Q) (c : ℂ) (live : c ≠ 0)
    (read : adjacentChoiOperator T = c • Q) :
    Q = D.commutantChannel := by
  apply D.commutantChannel_eq_of_transposedChoiProjection hermitian Q qHerm qProject c live
  rwa [transpose]

/-- Multiplying the two projections gives the centre trace on
their common original matrix host. -/
theorem mul_commutantChannel_eq_centreChannel : T * D.commutantChannel = D.centreChannel := by
  let U := splitBlockKrausFactor d m
  let V := splitBlockCommutantKrausFactor d m
  let C := splitBlockCentreKrausFactor d m
  apply Matrix.mulVec_injective
  funext v
  let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
  rw [← Matrix.mulVec_mulVec]
  calc
    _ = normalizedGramChannel (transportedKrausFactor W U) 1 *ᵥ (D.commutantChannel *ᵥ v) :=
      congrArg (fun A => A *ᵥ (D.commutantChannel *ᵥ v)) D.read
    _ = _ := by
      change entries (applyNormalizedGramChannel (transportedKrausFactor W U) 1
        (applyNormalizedGramChannel (transportedKrausFactor W V) 1 X)) =
          entries (applyNormalizedGramChannel (transportedKrausFactor W C) 1 X)
      rw [apply_transportedKrausFactor W U,apply_transportedKrausFactor W V,apply_transportedKrausFactor W C,
        unitary_inner_cancel W D.isometry,apply_splitBlockKrausFactor,apply_splitBlockCommutantKraus,
        apply_splitBlockCentreKraus,splitBlockExpectation_commutant_eq_centre]

/-- The centre expectation is unital in the same chart. -/
theorem centreChannel_identity :
    D.centreChannel *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := by
  let U := splitBlockCentreKrausFactor d m
  change entries (applyNormalizedGramChannel (transportedKrausFactor W U) 1 1) = entries 1
  rw [apply_transportedKrausFactor,Matrix.mul_one,D.isometry,apply_splitBlockCentreKraus]
  have centre : splitBlockCentreExpectation d m (1 : Matrix H H ℂ) = 1 := by
    rw [splitBlockCentreExpectation]
    apply Eq.trans ?_ Matrix.blockDiagonal'_one
    congr 1
    funext a
    have block : (1 : Matrix H H ℂ).blockDiag' a = 1 := by
      ext i j
      simp only [Matrix.blockDiag'_apply,Matrix.one_apply,Sigma.mk.inj_iff,heq_eq_eq,true_and]
    have live : (d a : ℂ) * (m a : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (D.size_pos a).ne')
        (Nat.cast_ne_zero.mpr (D.multiplicity_pos a).ne')
    rw [block,Matrix.trace_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Nat.cast_mul,inv_mul_cancel₀ live,one_smul]
    rfl
  rw [centre,Matrix.mul_one,D.coisometry]

/-- A centre Choi projection reads the inverse full dimension
of every occupied block. -/
theorem size_mul_multiplicity_inv_of_centreChoi
    (Q : Matrix (I×I) (I×I) ℂ) (projector : IsIdempotentElem Q)
    (c : ℂ) (read : adjacentChoiOperator D.centreChannel = c • Q)
    (a : Fin D.blockCount) :
    ((d a : ℂ) * (m a : ℂ))⁻¹ = c := by
  let U := transportedKrausFactor W (splitBlockCentreKrausFactor d m)
  let F := adjointAdjacentFactor U
  have col : Fᴴ*F = Matrix.diagonal
      (fun z : SplitBlockKrausLabels (fun a => d a * m a) => ((d z.1 : ℂ)*(m z.1 : ℂ))⁻¹) := by
    change (adjointAdjacentFactor (transportedKrausFactor W (splitBlockCentreKrausFactor d m)))ᴴ *
      adjointAdjacentFactor (transportedKrausFactor W (splitBlockCentreKrausFactor d m)) = _
    rw [transportedKrausFactor_rotated_columnGram _ _ D.isometry,splitBlockCentreKraus_rotated_columnGram]
  have row : F*Fᴴ = c • Q := by
    change adjacentChoiOperator (normalizedGramChannel U 1) = _ at read
    rw [adjacentChoiOperator_normalizedGramChannel,Nat.cast_one,inv_one,one_smul] at read
    exact read
  let z : Fin (d a * m a) := ⟨0,Nat.mul_pos (D.size_pos a) (D.multiplicity_pos a)⟩
  exact diagonalColumnGram_eq_of_rangeProjection F _ col Q projector c row ⟨a,z,z⟩
    (inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (D.size_pos a).ne')
      (Nat.cast_ne_zero.mpr (D.multiplicity_pos a).ne')))

end SymPlGH.SplitExpectationModel
