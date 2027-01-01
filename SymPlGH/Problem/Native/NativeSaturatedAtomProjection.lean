module

public import SymPlGH.Problem.Native.NativeSaturatedNormalizer
public import SymPlGH.Core.OnePortGramProjection

/-!
# The exact projection of a native saturated current

The conjugated left-host unitary carries the code projection
to the saturated current projection. The physical unitary
coordinates identify its atom lines and preserve its rank.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "hostWord[" s "]" => MarkedRectangularOperator.neutralChannelWord s
local notation "codeFactor" => transportedKrausFactor C.split.unitary
  (splitBlockKrausFactor C.split.size C.split.multiplicity)

private theorem commutantChannel_rank_of_choi (c : ℂ) (live : c ≠ 0)
    (Q : Matrix (I×I) (I×I) ℂ) (projection : IsIdempotentElem Q)
    (read : adjacentChoiOperator C.expectation = c • Q) : Q.rank = C.split.blockCount := by
  let d := C.split.size
  let m := C.split.multiplicity
  let F := adjointAdjacentFactor codeFactor
  have row : F*Fᴴ = c • Q := by
    have eq := (congrArg adjacentChoiOperator C.split.read).symm.trans read
    rwa [adjacentChoiOperator_normalizedGramChannel,Nat.cast_one,inv_one,one_smul] at eq
  have col : Fᴴ*F = c • (1 : Matrix (SplitBlockKrausLabels m) (SplitBlockKrausLabels m) ℂ) := by
    change (adjointAdjacentFactor codeFactor)ᴴ * adjointAdjacentFactor codeFactor = _
    rw [transportedKrausFactor_rotated_columnGram _ _ C.split.isometry,splitBlockKrausFactor_rotated_columnGram]
    ext a b
    by_cases same : a = b
    · subst b
      simpa only [Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
        using C.split.size_div_multiplicity_eq_of_choiProjection Q projection c read a.1
    · simp [same,Matrix.smul_apply]
  have t := Matrix.trace_mul_comm F Fᴴ
  rw [row,col,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul] at t
  have count : Fintype.card (SplitBlockKrausLabels m) = C.split.blockCount := by
    simp [Fintype.card_sigma,Fintype.card_prod,C.oneMultiplicity,m]
  have x := mul_left_cancel₀ live t
  rw [Core.matrixIdempotent_trace_eq_rank _ projection.eq,Matrix.trace_one,count] at x
  exact_mod_cast x

private theorem commutantChannel_fixed_iff_sum (X : Matrix I I ℂ) :
    C.split.commutantChannel *ᵥ entries X = entries X ↔
      ∃ c : Fin C.split.blockCount → ℂ, X = ∑ a, c a • C.split.codeAtom a := by
  constructor
  · exact C.split.coefficients_of_code_fixed C.oneMultiplicity X
  · rintro ⟨c,rfl⟩
    have split : entries (∑ a, c a • C.split.codeAtom a) =
        ∑ a, c a • entries (C.split.codeAtom a) := by
      funext p
      simp only [entries,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.smul_apply]
    rw [split]
    change C.split.commutantChannel.mulVecLin (∑ a, c a • entries (C.split.codeAtom a)) = _
    rw [map_sum]
    simp only [map_smul,Matrix.mulVecLin_apply,C.split.commutantChannel_fixes_atom]

omit C in
private theorem unitaryConjugate_fixed {L Q : Matrix (I×I) (I×I) ℂ}
    (iso : Lᴴ*L=1) (coiso : L*Lᴴ=1) (v : I×I → ℂ) :
    (L*Q*Lᴴ) *ᵥ v = v ↔ Q *ᵥ (Lᴴ *ᵥ v) = Lᴴ *ᵥ v := by
  constructor
  · intro h
    have act := congrArg (Lᴴ *ᵥ ·) h
    have cancel : Lᴴ * (L*Q*Lᴴ) = Q * Lᴴ := by
      calc
        _ = (Lᴴ*L)*Q*Lᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [iso,Matrix.one_mul]
    rwa [Matrix.mulVec_mulVec,cancel,← Matrix.mulVec_mulVec] at act
  · intro h
    have act := congrArg (L *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,coiso,Matrix.one_mulVec] at act

/-- The physical projection onto the exact saturated span
has one line per common code atom. The same physical unitary
permutes those atoms, and the literal rotation supplies its exact scalar. -/
theorem exists_nativeSaturatedAtomProjection_withAtomPermutation
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour hostWord[side] hostWord[side])).Finite)
    {T : Matrix (I×I) (I×I) ℂ}
    (native : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed T)
    (mate : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed Tᴴ) :
    ∃ W : Matrix I I ℂ, Wᴴ*W=1 ∧ W*Wᴴ=1 ∧
      (∃ σ : Equiv.Perm (Fin C.split.blockCount),
        ∀ a, W*C.split.codeAtom a*Wᴴ = C.split.codeAtom (σ a)) ∧
      ∃ Q : Matrix (I×I) (I×I) ℂ,
      Q.IsHermitian ∧ IsIdempotentElem Q ∧ Q.rank = C.split.blockCount ∧
      (∃ c : ℝ, 0 < c ∧ adjacentChoiOperator (T * C.expectation) = (c : ℂ) • Q) ∧
      (∀ X : Matrix I I ℂ, Q *ᵥ entries X = entries X ↔
        ∃ c : Fin C.split.blockCount → ℂ, X = ∑ a, c a • (W*C.split.codeAtom a)) ∧
      ∃ G : MarkedRectangularOperator R hostWord[side] hostWord[side] (fun _ => 0) (fun _ => 0),
        ∃ s : P.field.K, s ≠ 0 ∧
          (G.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
            embed s • Q := by
  let S := T*C.expectation
  obtain ⟨W,iso,coiso,spatial⟩ := C.exists_commonCodeSaturation_spatial complete inhabited finite native mate
  let V := W.map (starRingEnd ℂ)
  have vi : Vᴴ*V=1 := by
    change (W.map (starRingEnd ℂ))ᴴ * W.map (starRingEnd ℂ) = _
    rw [← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),← Matrix.map_mul,iso]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have vc : V*Vᴴ=1 := by
    change W.map (starRingEnd ℂ) * (W.map (starRingEnd ℂ))ᴴ = _
    rw [← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),← Matrix.map_mul,coiso]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let L := leftHostMultiplier V
  obtain ⟨li,lc⟩ := leftHostMultiplier_unitary V vi vc
  obtain ⟨c,cPos,E,eh,ei,_,eRead,_⟩ :=
    C.member.1.exists_nativeChoiProjection colour embed complete finite C.expectation inhabited
  have code := C.split.commutantChannel_eq_of_choiProjection C.transpose C.member.2.1 E eh ei _
    (Complex.ofReal_ne_zero.mpr cPos.ne') eRead
  obtain ⟨nativeSat,_,initial,final⟩ := C.common_code_saturation complete inhabited finite native mate
  have atomPermutation := C.spatialCurrent_atomPermutation inhabited S initial final W iso spatial
  obtain ⟨b,bPos,Q,qh,qi,_,qRead,placed⟩ :=
    nativeSat.exists_nativeChoiProjection colour embed complete finite S inhabited
  have rotation : adjacentChoiOperator S = L * adjacentChoiOperator C.expectation * Lᴴ := by
    calc
      _ = adjacentChoiOperator (normalizedGramChannel (leftKrausFactor W codeFactor) 1) :=
        congrArg adjacentChoiOperator spatial
      _ = L * adjacentChoiOperator (normalizedGramChannel codeFactor 1) * Lᴴ :=
        adjacentChoiOperator_leftKrausFactor W codeFactor
      _ = _ := congrArg (fun A => L * adjacentChoiOperator A * Lᴴ) C.split.read.symm
  have normalization := qRead
  rw [qRead,eRead,Matrix.mul_smul,Matrix.smul_mul] at rotation
  have moved : IsIdempotentElem (L*E*Lᴴ) := by
    change (L*E*Lᴴ)*(L*E*Lᴴ) = L*E*Lᴴ
    calc
      _ = L * E * (Lᴴ*L) * E * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [li,Matrix.mul_one,Matrix.mul_assoc L E E,ei.eq]
  have qEq : Q = L*E*Lᴴ := by
    apply eq_of_projectiveRay_eq_of_idempotent (K := ℂ) qi moved
    have ray := congrArg (projectiveRay ℂ) rotation
    rwa [projectiveRay_smul_nonzero ℂ _ (Complex.ofReal_ne_zero.mpr bPos.ne'),
      projectiveRay_smul_nonzero ℂ _ (Complex.ofReal_ne_zero.mpr cPos.ne')] at ray
  have rank : Q.rank = C.split.blockCount := by
    have trace : Q.trace = E.trace := by
      rw [qEq,Matrix.trace_mul_comm _ Lᴴ,← Matrix.mul_assoc Lᴴ L,li,Matrix.one_mul]
    have rn : Q.rank = E.rank := by
      rw [Core.matrixIdempotent_trace_eq_rank _ qi.eq,Core.matrixIdempotent_trace_eq_rank _ ei.eq] at trace
      exact_mod_cast trace
    exact rn.trans (C.commutantChannel_rank_of_choi _ (Complex.ofReal_ne_zero.mpr cPos.ne') E ei eRead)
  refine ⟨V,vi,vc,atomPermutation,Q,qh,qi,rank,⟨b,bPos,normalization⟩,?_,placed⟩
  intro X
  rw [qEq,unitaryConjugate_fixed li lc]
  rw [leftHostMultiplier_paired,leftHostMultiplier_mulVec,code,C.commutantChannel_fixed_iff_sum]
  constructor
  · rintro ⟨a,t⟩
    refine ⟨a,?_⟩
    have h := congrArg (V * ·) t
    rw [← Matrix.mul_assoc,vc,Matrix.one_mul,Matrix.mul_sum] at h
    simpa only [Matrix.mul_smul] using h
  · rintro ⟨a,t⟩
    refine ⟨a,?_⟩
    rw [t,Matrix.mul_sum]
    simp only [Matrix.mul_smul,← Matrix.mul_assoc Vᴴ V,vi,Matrix.one_mul]

/-- The physical projection onto the exact saturated span
has one line per common code atom. Its field multiplier is
provided by the literal Choi rotation of the native saturation. -/
theorem exists_nativeSaturatedAtomProjection
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour hostWord[side] hostWord[side])).Finite)
    {T : Matrix (I×I) (I×I) ℂ}
    (native : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed T)
    (mate : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed Tᴴ) :
    ∃ W : Matrix I I ℂ, Wᴴ*W=1 ∧ W*Wᴴ=1 ∧ ∃ Q : Matrix (I×I) (I×I) ℂ,
      Q.IsHermitian ∧ IsIdempotentElem Q ∧ Q.rank = C.split.blockCount ∧
      (∃ c : ℝ, 0 < c ∧ adjacentChoiOperator (T * C.expectation) = (c : ℂ) • Q) ∧
      (∀ X : Matrix I I ℂ, Q *ᵥ entries X = entries X ↔
        ∃ c : Fin C.split.blockCount → ℂ, X = ∑ a, c a • (W*C.split.codeAtom a)) ∧
      ∃ G : MarkedRectangularOperator R hostWord[side] hostWord[side] (fun _ => 0) (fun _ => 0),
        ∃ s : P.field.K, s ≠ 0 ∧
          (G.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
            embed s • Q := by
  obtain ⟨W,iso,coiso,_,rest⟩ := C.exists_nativeSaturatedAtomProjection_withAtomPermutation complete inhabited finite native mate
  exact ⟨W,iso,coiso,rest⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
