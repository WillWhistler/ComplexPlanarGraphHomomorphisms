module

public import SymPlGH.Problem.Masked.MaskedChargedPassageLaws
public import SymPlGH.Problem.Balanced.BalancedClassCrossOrthogonality
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal
public import SymPlGH.Core.MixedProbeCableUnitary
public import SymPlGH.Core.TwoCurrentChartRestriction

/-!
# The neutral diagonal cable on the original carrier

The same paid charged passage and its mate act on the two sites
of a matrix host. The orthogonal support identities make its
restriction to the literal diagonal a unitary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix BigOperators Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} (C : MaskedHadamardClassNumbering H S)

abbrev MaskedNeutralCable.D := Fin (Fintype.card I / S.card)
open MaskedNeutralCable

private theorem compressedBalancedMap_mul_adjoint_zero (support : BalancedClassSupport H S)
    (b : I) {a c : I} (off : a ≠ c) :
    C.compressedBalancedMap a b * (C.compressedBalancedMap c b)ᴴ = 0 := by
  let J := C.classInclusion
  let P := balancedClassMean H S
  let L := balancedPartialMap H S
  have stays : L a b * P = L a b := by
    calc
      _ = (P * L a b * P) * P := congrArg (· * P) (support.supported a b).symm
      _ = P * L a b * P := by
        rw [Matrix.mul_assoc (P * L a b),show P * P = P from support.projection.isIdempotentElem]
      _ = _ := support.supported a b
  calc
    _ = Jᴴ * (L a b * (J * Jᴴ) * (L c b)ᴴ) * J := by
      simp only [compressedBalancedMap,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,J,L]
    _ = _ := by
      rw [C.classInclusion_range,show balancedClassMean H S = P from rfl,stays,
        support.mul_adjoint_leftZero b off,Matrix.mul_zero,Matrix.zero_mul]

/-- The neutral passage through one original diagonal carrier. -/
def neutralPassage : Matrix (I × D (I := I) (S := S)) (D (I := I) (S := S) × I) ℂ :=
  Matrix.of fun a b =>
    (C.compressedBalancedMap a.1 b.2 * (C.compressedBalancedMap a.1 b.2)ᴴ) b.1 a.2

private theorem mixedProbePassage_diagonal_entry
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (support : BalancedClassSupport H S)
    (i j : D (I := I) (S := S)) (b a c : I) :
    mixedProbePassage C.chargedPassage C.chargedPassage ((a,c),j) (i,(b,b)) =
      if a = c then C.neutralPassage (a,j) (i,b) else 0 := by
  have mate (k : D (I := I) (S := S)) :
      passageBlock C.chargedPassage k j b c = star (passageBlock C.chargedPassage k j c b) :=
    (congrArg (fun M : Matrix I I ℂ => M b c) (C.chargedPassage_block_hermitian F hadamard j k)).symm
  rw [mixedProbePassage_apply]
  simp only [mate]
  change (C.compressedBalancedMap a b * (C.compressedBalancedMap c b)ᴴ) i j = _
  by_cases same : a = c
  · subst c
    rw [ite_eq_left (Eq.refl a)]
    rfl
  · rw [ite_eq_right same,C.compressedBalancedMap_mul_adjoint_zero support b same,Matrix.zero_apply]

/-- The coordinate diagonal inclusion intertwines the neutral
passage and the two signed passages on the matrix host. -/
theorem neutralPassage_diagonal
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (support : BalancedClassSupport H S) :
    let J := coordinateCopy (C := I)
    let Id := (1 : Matrix (D (I := I) (S := S)) (D (I := I) (S := S)) ℂ)
    mixedProbePassage C.chargedPassage C.chargedPassage * (Id ⊗ₖ J) =
      (J ⊗ₖ Id) * C.neutralPassage := by
  intro J Id
  rw [matrixCarrierNaturality_iff_block]
  intro j i
  ext ⟨a,c⟩ b
  have left :
      (passageBlock (mixedProbePassage C.chargedPassage C.chargedPassage) j i * J) (a,c) b =
        mixedProbePassage C.chargedPassage C.chargedPassage ((a,c),j) (i,(b,b)) := by
    simp only [J,Matrix.mul_apply,coordinateCopy,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,passageBlock]
  have right :
      (J * passageBlock C.neutralPassage j i) (a,c) b =
        if a = c then C.neutralPassage (a,j) (i,b) else 0 := by
    rw [Matrix.mul_apply]
    by_cases same : a = c
    · subst c
      simp [J,coordinateCopy,passageBlock,ite_mul]
    · have off (x : I) : (a,c) ≠ (x,x) :=
        fun h => same ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
      simp [J,coordinateCopy,off,same]
  rw [left,right,C.mixedProbePassage_diagonal_entry F hadamard support]

/-- Restricting the unitary cable to that original diagonal gives
both unitary equations in the physical carrier and code bases. -/
theorem neutralPassage_unitary
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (support : BalancedClassSupport H S) :
    C.neutralPassageᴴ * C.neutralPassage = 1 ∧ C.neutralPassage * C.neutralPassageᴴ = 1 := by
  let J := coordinateCopy (C := I)
  let Id := (1 : Matrix (D (I := I) (S := S)) (D (I := I) (S := S)) ℂ)
  let V := mixedProbePassage C.chargedPassage C.chargedPassage
  have slide : V * (Id ⊗ₖ J) = (J ⊗ₖ Id) * C.neutralPassage := C.neutralPassage_diagonal F hadamard support
  have jIso : Jᴴ * J = 1 := coordinateCopy_isometry
  have chargedIso := C.chargedPassage_unitary F hadamard
  have vIso : Vᴴ * V = 1 := (mixedProbePassage_unitary C.chargedPassage C.chargedPassage
    chargedIso.1 chargedIso.2 chargedIso.1 chargedIso.2).1
  have contains (x : _ → ℂ) :
      ∃ y, V *ᵥ ((Id ⊗ₖ J) *ᵥ x) = (J ⊗ₖ Id) *ᵥ y :=
    ⟨C.neutralPassage *ᵥ x,by rw [Matrix.mulVec_mulVec,slide,← Matrix.mulVec_mulVec]⟩
  have restriction := restrictBetweenCurrentCharts_unitary J J jIso jIso V vIso contains
  have actual : restrictBetweenCurrentCharts J J V = C.neutralPassage := by
    unfold restrictBetweenCurrentCharts
    rw [slide,← Matrix.mul_assoc,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,jIso,Matrix.one_mul,Matrix.one_kronecker_one,Matrix.one_mul]
  exact ⟨actual ▸ restriction.2.1,actual ▸ restriction.2.2.1⟩

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering
