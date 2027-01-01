module

public import SymPlGH.Evaluation.Odd.Detectors.LiftCoordinates
public import SymPlGH.Evaluation.Odd.Fine.LiftProjections

/-!
# The two fine lifts of the detectors (Lemma 15.16 and Section 44)

Lemma 15.16 (a total-zero projection `P_B` of Section 15 on `B`, the vacuum projection when `B` is one
letter, and the construction of the lift `X`) and Section 44
(the detector `Z_P`, the lift of the total-zero summand of `D D`).

At a `FineCodeData` and a fine strand `i`:

* `FineCodeData.HostNatural₁ i A`: a matrix on the strand commuting with every exchange through the
  strand, with the exchanges of the strand and with the code passages through it;
  `FineCodeData.HostNatural₂ i A`: a matrix on the pair commuting with the cable of every strand through
  the pair and with the inverse cable of the pair through every strand. The vacuum projection and the
  total-zero projection `P_DD` are such matrices (`vacuumProj_hostNatural`, `totalZeroPair_hostNatural`).
* Given coordinates of `P` and `P²` of a probe `P` (`ProbeCoordinates`) in which the vacuum projection, respectively
  `P_DD`, is a natural and actual matrix: the vacuum lift and the lift of the total-zero summand of
  `D D` (`vacuumLift`, `pairLift`), which fix the tensor of units (`vacuumLift_fix`, `pairLift_fix`) and
  are their own mates under the cups of `P` and `P²` when these carry a matrix to its transpose, the
  letters of `P²` reversed (`vacuumLift_selfMate`, `pairLift_selfMate`). These two projections pass the
  S-host and the old passages (Lemma 15.16, by Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- The total-zero projections of the pair are self-adjoint. -/
theorem totalZeroPair_conjTranspose (i : Bool) : (d.totalZeroPair i)ᴴ = d.totalZeroPair i :=
  (d.totalZeroPair_hermitian i).eq

/-- `P_DD` is fixed by its transpose with the two letters reversed. -/
theorem totalZeroPair_reversedTranspose (i : Bool) :
    ((d.totalZeroPair i)ᵀ).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) = d.totalZeroPair i := by
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [Matrix.submatrix_apply, Matrix.transpose_apply]
  exact (d.totalZeroPair_selfMate i a b c e).symm

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Fine
open SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Matrix Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {dg : MonoidalDagger C} {act : ActualClass dg} {D : ChainData dg act} {s : D.ProbeSide}

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  (d : FineCodeData X CR CL) (i : Bool)

section Vacuum

variable (Φ : ProbeCoordinates s 1 (FineProbeLabel S T i)) (hn : Φ.natural (d.vacuumProj i))
  (hb : Φ.bank (d.vacuumProj i))

end Vacuum

section Pair

variable (Φ : ProbeCoordinates s 2 (FineProbeLabel S T i × FineProbeLabel S T i))
  (hn : Φ.natural (d.totalZeroPair i)) (hb : Φ.bank (d.totalZeroPair i))

/-- **The lift of the total-zero summand of `D D`** (Section 44, the detector `Z_P`). -/
def pairLift : TotalZeroLift s :=
  Φ.lift (d.totalZeroPair i) hn hb (d.totalZeroPair_conjTranspose i) (d.totalZeroPair_idem i)

end Pair

end SymPlGH.Evaluation.Odd.Detectors
