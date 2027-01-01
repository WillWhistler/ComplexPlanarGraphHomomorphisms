module

public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import SymPlGH.Core.SplitBlockUnitaryCoordinates
public import SymPlGH.Core.SplitBlockExpectationProjection
public import SymPlGH.Core.TransportedGramProjection
public import SymPlGH.Core.UniformKrausColumnNorms
public import SymPlGH.Core.SplitBlockAnchorRank

/-!
# Split coordinates for an anchored conditional expectation

Its fixed algebra is the star-commutant of the Kraus matrices.
In split star coordinates the orthogonal projection onto that
algebra is the normalized block partial trace.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH.CopyPartition
open ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]

/-- Verification coordinates of one exact conditional expectation.
The unitary supplies verification coordinates for the channel. -/
structure SplitExpectationModel (I : Type*) [Fintype I] [DecidableEq I]
    (T : Matrix (I×I) (I×I) ℂ) where
  blockCount : ℕ
  size : Fin blockCount → ℕ
  multiplicity : Fin blockCount → ℕ
  size_pos : ∀ a, 0 < size a
  multiplicity_pos : ∀ a, 0 < multiplicity a
  unitary : Matrix I (SplitBlockCarrier size multiplicity) ℂ
  isometry : unitaryᴴ * unitary = 1
  coisometry : unitary * unitaryᴴ = 1
  read : T = normalizedGramChannel (transportedKrausFactor unitary
    (splitBlockKrausFactor size multiplicity)) 1

omit [Fintype Z] [DecidableEq I] in
/-- For an isometry `W`, compressing `W Y W*` by `W` recovers `Y`. -/
theorem unitary_inner_cancel {H : Type*} [Fintype H] [DecidableEq H]
    (W : Matrix I H ℂ) (iso : Wᴴ * W = 1) (Y : Matrix H H ℂ) :
    Wᴴ * (W * Y * Wᴴ) * W = Y := by
  calc
    _ = (Wᴴ*W) * Y * (Wᴴ*W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [iso,Matrix.one_mul,Matrix.mul_one]

omit [Fintype Z] in
/-- Conjugating by a coisometry and its adjoint cancels. -/
theorem unitary_outer_cancel {H : Type*} [Fintype H]
    (W : Matrix I H ℂ) (coiso : W * Wᴴ = 1) (X : Matrix I I ℂ) :
    W * (Wᴴ * X * W) * Wᴴ = X := by
  calc
    _ = (W*Wᴴ) * X * (W*Wᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [coiso,Matrix.one_mul,Matrix.mul_one]

omit [Fintype Z] in
/-- In physical coordinates the fixed space is the represented
split matrix algebra. -/
theorem transportedSplitExpectation_fixed_iff
    {k : ℕ} (d m : Fin k → ℕ) (m_pos : ∀ a, 0 < m a)
    (W : Matrix I (SplitBlockCarrier d m) ℂ) (iso : Wᴴ * W = 1) (coiso : W * Wᴴ = 1)
    (X : Matrix I I ℂ) :
    normalizedGramChannel (transportedKrausFactor W (splitBlockKrausFactor d m)) 1 *ᵥ entries X =
      entries X ↔ ∃ A : SplitMatrixProduct d, X =
        W * Matrix.blockDiagonal' (fun a => A a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) * Wᴴ := by
  let Y := Wᴴ * X * W
  let U := splitBlockKrausFactor d m
  have action :
      applyNormalizedGramChannel (transportedKrausFactor W U) 1 X =
        W * splitBlockExpectation d m Y * Wᴴ := by
    rw [apply_transportedKrausFactor,apply_splitBlockKrausFactor]
  constructor
  · intro fix
    have h : applyNormalizedGramChannel (transportedKrausFactor W U) 1 X = X := by
      ext i j
      exact congrFun fix (i,j)
    have fixedSplit : splitBlockExpectation d m Y = Y := by
      have transfer := congrArg (fun A : Matrix I I ℂ => Wᴴ*A*W) (action.symm.trans h)
      rw [unitary_inner_cancel W iso] at transfer
      exact transfer
    obtain ⟨B,read⟩ := (splitBlockExpectation_fixed_iff d m m_pos Y).mp fixedSplit
    exact ⟨B, by
      calc
        X = W*Y*Wᴴ := (unitary_outer_cancel W coiso X).symm
        _ = _ := by rw [read]⟩
  · rintro ⟨B,read⟩
    have Yread : Y = Matrix.blockDiagonal' (fun a => B a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) := by
      dsimp only [Y]
      rw [read,unitary_inner_cancel W iso]
    have fix := (splitBlockExpectation_fixed_iff d m m_pos Y).mpr ⟨B,Yread⟩
    have h : applyNormalizedGramChannel (transportedKrausFactor W U) 1 X = X := by
      rw [action,fix,unitary_outer_cancel W coiso X]
    exact congrArg entries h

/-- The Kraus commutant of a Hermitian bistochastic projection
has a split expectation model. -/
theorem exists_splitExpectationModel (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (identity : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (traceIdentity : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (hermitian : (normalizedGramChannel U mass).IsHermitian)
    (projection : IsIdempotentElem (normalizedGramChannel U mass)) :
    Nonempty (SplitExpectationModel I (normalizedGramChannel U mass)) := by
  let T := normalizedGramChannel U mass
  let B := StarSubalgebra.centralizer ℂ (Set.range (adjacentKraus U))
  have fixed (X : Matrix I I ℂ) : T *ᵥ entries X = entries X ↔ X ∈ B := by
    rw [normalizedGramChannel_fixed_iff_commutes_of_identities U positive identity traceIdentity]
    change _ ↔ X ∈ StarSubalgebra.centralizer ℂ _
    rw [StarSubalgebra.mem_centralizer_iff,Set.forall_mem_range]
    exact ⟨fun c j => ⟨(c j).1.eq.symm,(c j).2.eq.symm⟩,
      fun c j => ⟨(c j).1.symm,(c j).2.symm⟩⟩
  let includeB : B →ₐ[ℂ] Matrix I I ℂ := B.toSubalgebra.val
  obtain ⟨k,d,nonzero,chart,stars⟩ :=
    adjointClosedMatrixRepresentation_compatibleSplit includeB Subtype.val_injective
      (fun X => ⟨star X,rfl⟩)
  let rho := includeB.comp chart.symm.toAlgHom
  have d_pos (a : Fin k) : 0 < d a := Nat.pos_of_ne_zero (nonzero a).out
  have starLaw (A : SplitMatrixProduct d) : rho (fun a => (A a)ᴴ) = (rho A)ᴴ := by
    let X := chart.symm A
    have ar : chart (star X) = fun a => (A a)ᴴ := by
      funext a
      rw [stars X (star X) rfl a]
      change (chart (chart.symm A) a)ᴴ = _
      rw [chart.apply_symm_apply]
    rw [← ar]
    change includeB (chart.symm (chart (star X))) = (includeB X)ᴴ
    rw [chart.symm_apply_apply]
    rfl
  obtain ⟨m,W,m_pos,iso,coiso,split⟩ :=
    exists_splitBlockUnitaryCoordinates d rho starLaw d_pos
      (Subtype.val_injective.comp chart.symm.injective)
  let G := normalizedGramChannel (transportedKrausFactor W (splitBlockKrausFactor d m)) 1
  have equal : T = G := by
    apply eq_of_hermitianProjection_same_fixed T G hermitian
      (transportedGramChannel_hermitian W _ _ (splitBlockKrausChannel_hermitian d m)) projection
      (transportedGramChannel_idempotent W _ _ iso (splitBlockKrausChannel_idempotent d m m_pos))
    intro v
    let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
    change T *ᵥ entries X = entries X ↔ G *ᵥ entries X = entries X
    rw [fixed,transportedSplitExpectation_fixed_iff d m m_pos W iso coiso]
    constructor
    · intro mem
      exact ⟨chart ⟨X,mem⟩, by
        have h := split (chart ⟨X,mem⟩)
        change includeB (chart.symm (chart ⟨X,mem⟩)) = _ at h
        rwa [chart.symm_apply_apply] at h⟩
    · rintro ⟨A,h⟩
      rw [← split A] at h
      exact h.symm ▸ (chart.symm A).2
  exact ⟨⟨k,d,m,d_pos,m_pos,W,iso,coiso,equal⟩⟩

namespace SplitExpectationModel

variable {T : Matrix (I×I) (I×I) ℂ} (D : SplitExpectationModel I T)

omit [Fintype Z] in
/-- Each represented block contributes one occupied Choi column
of squared norm size divided by multiplicity. -/
theorem size_div_multiplicity_eq_of_choiProjection
    (Q : Matrix (I×I) (I×I) ℂ) (projection : IsIdempotentElem Q)
    (c : ℂ) (read : adjacentChoiOperator T = c • Q) (a : Fin D.blockCount) :
    (D.size a : ℂ) / (D.multiplicity a : ℂ) = c := by
  let U := transportedKrausFactor D.unitary (splitBlockKrausFactor D.size D.multiplicity)
  let F := adjointAdjacentFactor U
  have col : Fᴴ*F = Matrix.diagonal
      (fun z : SplitBlockKrausLabels D.multiplicity => (D.size z.1 : ℂ) / (D.multiplicity z.1 : ℂ)) := by
    change (adjointAdjacentFactor (transportedKrausFactor D.unitary
      (splitBlockKrausFactor D.size D.multiplicity)))ᴴ *
      adjointAdjacentFactor (transportedKrausFactor D.unitary
        (splitBlockKrausFactor D.size D.multiplicity)) = _
    rw [transportedKrausFactor_rotated_columnGram _ _ D.isometry,splitBlockKrausFactor_rotated_columnGram]
  have row : F*Fᴴ = c • Q := by
    rw [D.read,adjacentChoiOperator_normalizedGramChannel,Nat.cast_one,inv_one,one_smul] at read
    exact read
  let z : Fin (D.multiplicity a) := ⟨0,D.multiplicity_pos a⟩
  exact diagonalColumnGram_eq_of_rangeProjection F _ col Q projection c row ⟨a,z,z⟩
    (div_ne_zero (Nat.cast_ne_zero.mpr (D.size_pos a).ne')
      (Nat.cast_ne_zero.mpr (D.multiplicity_pos a).ne'))

omit [Fintype Z] in
/-- A fixed uniform rank-one anchor occupies a block of
multiplicity one. -/
theorem exists_multiplicity_one_of_uniform
    (inhabited : Nonempty I)
    (uniform : T *ᵥ (fun _ => 1) = (fun _ => 1)) :
    ∃ a, D.multiplicity a = 1 := by
  let eta : I → ℂ := fun _ => 1
  let W := D.unitary
  let z := Wᴴ *ᵥ eta
  have live : z ≠ 0 := by
    intro zero
    obtain ⟨i⟩ := inhabited
    have h := congrArg (W *ᵥ ·) zero
    change W *ᵥ (Wᴴ *ᵥ eta) = W *ᵥ 0 at h
    rw [Matrix.mulVec_mulVec, D.coisometry, Matrix.one_mulVec,Matrix.mulVec_zero] at h
    exact one_ne_zero (congrFun h i)
  let X := Matrix.vecMulVec eta (star eta)
  have anchor : entries X = (fun _ => 1) := by
    funext ⟨i,j⟩
    simp only [X,eta,entries,Matrix.vecMulVec_apply,Pi.star_apply,star_one,mul_one]
  have fixed : T *ᵥ entries X = entries X := by rwa [anchor]
  rw [D.read] at fixed
  obtain ⟨B,block⟩ :=
    (transportedSplitExpectation_fixed_iff D.size D.multiplicity D.multiplicity_pos
      W D.isometry D.coisometry X).mp fixed
  have conjugate : Wᴴ * X * W = Matrix.vecMulVec z (star z) := by
    change Wᴴ * Matrix.vecMulVec eta (star eta) * W = _
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
    have h := Matrix.vecMul_conjTranspose Wᴴ (star eta)
    rw [Matrix.conjTranspose_conjTranspose,star_star] at h
    rw [h]
  have result := congrArg (fun Y : Matrix I I ℂ => Wᴴ * Y * W) block
  rw [conjugate,unitary_inner_cancel W D.isometry] at result
  exact exists_multiplicity_one_of_rankOne_mem_split D.size D.multiplicity z live B result

end SplitExpectationModel

end SymPlGH
