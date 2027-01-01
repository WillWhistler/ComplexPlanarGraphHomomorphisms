module

public import SymPlGH.Problem.Ordinary.OrdinaryAnchoredExpectation
public import SymPlGH.Problem.Ordinary.OrdinaryRectangularParallel

/-!
# The identity member of the ordinary anchored family

The two parallel copies of an original-palette equality wire
instantiate the anchored family on the ordered four-port cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]

/-- Two parallel equality paths read the pair identity with the
square of the same exact nonzero normalization. -/
theorem OrderedTensorLibrary.pairPlacement_one (L : OrderedTensorLibrary C K) {embed : K →+* ℂ}
    (T : Matrix (Fin 1 → C) (Fin 1 → C) K) (actual : L.Rectangular T)
    (s : K) (live : s ≠ 0) (read : T.map embed = embed s • 1) :
    L.PairPlacement embed (1 : Matrix (C × C) (C × C) ℂ) := by
  let split : (Fin 2 → C) ≃ (Fin 1 → C) × (Fin 1 → C) := (Fin.appendEquiv 1 1).symm
  refine ⟨(T ⊗ₖ T).submatrix split split, L.parallel actual actual, s*s, mul_ne_zero live live, ?_⟩
  have mapped : ((T ⊗ₖ T).submatrix split split).map embed =
      ((T.map embed) ⊗ₖ (T.map embed)).submatrix split split := by
    ext y x
    exact map_mul embed _ _
  have scaled :
      ((embed s • (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ)) ⊗ₖ
        (embed s • (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ))) =
      (embed s * embed s) • (1 : Matrix ((Fin 1 → C) × (Fin 1 → C)) _ ℂ) := by
    rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.one_kronecker_one, smul_smul]
  have indexed :
      ((embed s * embed s) • (1 : Matrix ((Fin 1 → C) × (Fin 1 → C)) _ ℂ)).submatrix
        split split = (embed s * embed s) • (1 : Matrix (Fin 2 → C) _ ℂ) := by
    change (embed s * embed s) • ((1 : Matrix ((Fin 1 → C) × (Fin 1 → C)) _ ℂ).submatrix
      split split) = _
    rw [Matrix.submatrix_one_equiv]
  rw [mapped, read, scaled, indexed, Matrix.submatrix_one_equiv, map_mul]

/-- Two parallel equality paths read the pair identity with the
square of the same exact nonzero normalization. -/
theorem ordinaryPairPlacement_one {tables : Set (Matrix C C K)} {embed : K →+* ℂ}
    (T : Matrix (Fin 1 → C) (Fin 1 → C) K) (actual : IsOrdinaryRectangularValue tables T)
    (s : K) (live : s ≠ 0) (read : T.map embed = embed s • 1) :
    OrdinaryPairPlacement tables embed (1 : Matrix (C × C) (C × C) ℂ) :=
  (OrderedTensorLibrary.ordinary tables).pairPlacement_one T actual s live read

omit [Fintype C] in
private theorem identity_kraus :
    normalizedGramChannel (Matrix.of fun (p : C × C) (_ : Unit) => (1 : Matrix C C ℂ) p.2 p.1) 1 =
      (1 : Matrix (C × C) (C × C) ℂ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [normalizedGramChannel, Matrix.smul_apply, Nat.cast_one, inv_one, one_smul,
    adjacentChoiOperator, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ac : a = c <;> by_cases bd : b = d <;> simp_all

/-- A placed pair identity is an anchored expectation, with the
identity Kraus factor and the original uniform anchor. -/
theorem PlacedAnchoredChannel.one_mem_expectationFamily {L : OrderedTensorLibrary C K}
    {embed : K →+* ℂ}
    (placed : L.PairPlacement embed (1 : Matrix (C × C) (C × C) ℂ)) :
    (1 : Matrix (C × C) (C × C) ℂ) ∈ PlacedAnchoredChannel.expectationFamily L embed := by
  refine ⟨⟨placed, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨Unit, inferInstance, _, 1, Nat.one_pos, identity_kraus.symm⟩
  · exact Matrix.one_mulVec _
  · rw [Matrix.conjTranspose_one, Matrix.one_mulVec]
  · exact Matrix.one_mulVec _
  · exact Matrix.isHermitian_one
  · exact IsIdempotentElem.one

namespace OrdinaryAnchoredChannel

/-- A placed ordinary equality path supplies the identity
expectation on the source pair, with all three anchors. -/
theorem one_mem_expectationFamily {tables : Set (Matrix C C K)} {embed : K →+* ℂ}
    (T : Matrix (Fin 1 → C) (Fin 1 → C) K) (actual : IsOrdinaryRectangularValue tables T)
    (s : K) (live : s ≠ 0) (read : T.map embed = embed s • 1) :
    (1 : Matrix (C × C) (C × C) ℂ) ∈ expectationFamily tables embed :=
  PlacedAnchoredChannel.one_mem_expectationFamily
    (L := .ordinary tables) (ordinaryPairPlacement_one T actual s live read)

end OrdinaryAnchoredChannel

end SymPlGH
