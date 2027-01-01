module

public import SymPlGH.Core.SplitBlockCentreTrace
public import SymPlGH.Core.ReindexedKrausFactor

/-!
# Kraus factors for the commutant and centre expectations

Swapping the two tensor coordinates gives the commutant
expectation. Treating each whole block as its multiplicity
coordinate gives the centre expectation and its Choi norms.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical

variable {A : Type*} [Fintype A] [DecidableEq A] (d m : A → ℕ)

/-- The block expectation with the defining and multiplicity
indices interchanged, transported to the original coordinates. -/
noncomputable def splitBlockCommutantKrausFactor :
    Matrix (SplitBlockCarrier d m × SplitBlockCarrier d m) (SplitBlockKrausLabels d) ℂ :=
  reindexedKrausFactor (swapSplitBlockFactors d m) (splitBlockKrausFactor m d)

/-- The split block commutant channel sends `Y` to its split block commutant expectation. -/
theorem apply_splitBlockCommutantKraus
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ) :
    applyNormalizedGramChannel (splitBlockCommutantKrausFactor d m) 1 Y =
      splitBlockCommutantExpectation d m Y := by
  rw [splitBlockCommutantKrausFactor, apply_reindexedKrausFactor, apply_splitBlockKrausFactor]
  rfl

def centrePair (a : A) : Fin (d a) × Fin (m a) ≃ Fin 1 × Fin (d a * m a) :=
  finProdFinEquiv.trans (Equiv.uniqueProd (Fin (d a * m a)) (Fin 1)).symm

def centreBlockNumbering :
    SplitBlockCarrier d m ≃ SplitBlockCarrier (fun _ => 1) (fun a => d a * m a) :=
  Equiv.sigmaCongrRight (centrePair d m)

/-- The Choi factor of the scalar expectation on each whole
block. The Kraus labels now range over matrix units of that block. -/
noncomputable def splitBlockCentreKrausFactor :
    Matrix (SplitBlockCarrier d m × SplitBlockCarrier d m)
      (SplitBlockKrausLabels fun a => d a * m a) ℂ :=
  reindexedKrausFactor (centreBlockNumbering d m) (splitBlockKrausFactor (fun _ => 1) (fun a => d a * m a))

/-- The split block centre channel sends `Y` to its split block centre expectation. -/
theorem apply_splitBlockCentreKraus
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ) :
    applyNormalizedGramChannel (splitBlockCentreKrausFactor d m) 1 Y = splitBlockCentreExpectation d m Y := by
  rw [splitBlockCentreKrausFactor, apply_reindexedKrausFactor, apply_splitBlockKrausFactor]
  ext ⟨a,i,u⟩ ⟨b,j,v⟩
  let e := centreBlockNumbering d m
  let A₁ := Y.submatrix e.symm e.symm
  change splitBlockExpectation (fun _ => 1) (fun a => d a * m a) A₁
    ⟨a,0,finProdFinEquiv (i,u)⟩ ⟨b,0,finProdFinEquiv (j,v)⟩ = _
  by_cases same : a = b
  · subst b
    rw [splitBlockExpectation_apply_on,splitBlockCentreExpectation,Matrix.blockDiagonal'_apply_eq,
      Matrix.smul_apply,smul_eq_mul,Nat.cast_mul]
    have blockSum :
        (∑ z : Fin (d a * m a), A₁ ⟨a,(0,z)⟩ ⟨a,(0,z)⟩) = (Y.blockDiag' a).trace := by
      simp only [Matrix.trace,Matrix.diag_apply]
      exact Fintype.sum_equiv (finProdFinEquiv.symm : Fin (d a * m a) ≃ Fin (d a) × Fin (m a))
        _ _ (fun z => rfl)
    rw [blockSum]
    have unit : (1 : Matrix (Fin (d a * m a)) (Fin (d a * m a)) ℂ)
        (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) =
        (1 : Matrix (Fin (d a) × Fin (m a)) (Fin (d a) × Fin (m a)) ℂ) (i,u) (j,v) := by
      simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq]
    rw [unit,mul_assoc]
  · rw [splitBlockExpectation,splitBlockCentreExpectation,
      Matrix.blockDiagonal'_apply_ne _ _ _ same,Matrix.blockDiagonal'_apply_ne _ _ _ same]

/-- A centre block with physical dimension d*m has every
occupied Choi-column norm squared equal to 1/(d*m). -/
theorem splitBlockCentreKraus_rotated_columnGram :
    (adjointAdjacentFactor (splitBlockCentreKrausFactor d m))ᴴ *
      adjointAdjacentFactor (splitBlockCentreKrausFactor d m) =
        Matrix.diagonal (fun z : SplitBlockKrausLabels (fun a => d a * m a) =>
          ((d z.1 : ℂ) * (m z.1 : ℂ))⁻¹) := by
  rw [splitBlockCentreKrausFactor,reindexedKrausFactor_rotated_columnGram,
    splitBlockKrausFactor_rotated_columnGram]
  simp only [Nat.cast_one,Nat.cast_mul,one_div]

end SymPlGH
