module

public import SymPlGH.Core.HadamardPowerClosureCoefficientMap
public import SymPlGH.Problem.Actual.ActualCrossTranspose
public import SymPlGH.Problem.Actual.ActualCrossConeMembership
public import SymPlGH.Statement.QbarConjugation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint cross table in the actual cone

Every positive parallel power stays in the same typed cone.
Field conjugation therefore preserves the cone closure by the
Hadamard power relations. Relabelling the two exposed vertices
then gives the adjoint in the opposite cone.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH SymPlGH.Bridge
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- Applying any ring endomorphism of `Qbar` entrywise to a table in the polynomial closure of the
    actual binary cone gives a table in that closure. -/
theorem polynomialClosure_actualBinaryCone_coefficientMap {s t : Fin 2}
    {A : Dom s × Dom t → Qbar} (hA : A ∈ polynomialClosure (D.actualBinaryCone s t))
    (f : Qbar →+* Qbar) :
    (fun i => f (A i)) ∈ polynomialClosure (D.actualBinaryCone s t) := by
  have powers (n : ℕ) : (fun i => A i ^ (n+1)) ∈ polynomialClosure (D.actualBinaryCone s t) := by
    induction n with
    | zero => simpa only [zero_add,pow_one] using hA
    | succ n ih =>
      have exactPower : (fun i => A i ^ (n+1+1)) = (fun i => A i ^ (n+1)) * A :=
        funext fun i => pow_succ (A i) (n+1)
      rw [exactPower]
      exact D.polynomialClosure_actualBinaryCone_parallel ih hA
  rw [← polynomialClosure_idempotent (D.actualBinaryCone s t)]
  apply polynomialClosure_mono _ (coefficientMap_mem_positiveHadamardPowerClosure A f)
  rintro _ ⟨n,rfl⟩
  exact powers n

/-- Form the exact adjoint of a rectangular table at the fixed
embedding of the algebraic closure. -/
def exactCrossAdjoint {s t : Fin 2} (A : Matrix (Dom s) (Dom t) Qbar) : Matrix (Dom t) (Dom s) Qbar :=
  A.transpose.map SymPlGH.Statement.qbarConj

/-- The complex image of the exact cross adjoint is the conjugate transpose of the complex image. -/
theorem exactCrossAdjoint_complex {s t : Fin 2} (A : Matrix (Dom s) (Dom t) Qbar) :
    (exactCrossAdjoint A).map qbarComplexEmbedding = (A.map qbarComplexEmbedding)ᴴ := by
  ext i j
  simp only [exactCrossAdjoint, Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    SymPlGH.Statement.qbarConj_embed]

/-- The polynomial closure of the actual binary cone is closed under adjoints. -/
theorem polynomialClosure_actualBinaryCone_adjoint {s t : Fin 2} {A : Matrix (Dom s) (Dom t) Qbar}
    (hA : (fun p : Dom s × Dom t => A p.1 p.2) ∈ polynomialClosure (D.actualBinaryCone s t)) :
    (fun p : Dom t × Dom s => exactCrossAdjoint A p.1 p.2) ∈ polynomialClosure (D.actualBinaryCone t s) := by
  have transposed := D.polynomialClosure_actualBinaryCone_transpose hA
  exact D.polynomialClosure_actualBinaryCone_coefficientMap transposed SymPlGH.Statement.qbarConj

/-- The cross table dressed by the unit table `N`. -/
def dressedCrossTable (N : Dom 0 × Dom 1 → Qbarˣ) :
    Matrix (Dom 0) (Dom 1) Qbar :=
  Matrix.of fun i j => F.intoQbar (D.nativeTable i.val j.val) * (N (i,j) : Qbar)

/-- The dressed cross table lies in the closure of the actual binary cone. -/
theorem dressedCrossTable_mem_actualBinaryConeClosure
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N) :
    (fun p : Dom 0 × Dom 1 => D.dressedCrossTable N p.1 p.2) ∈ polynomialClosure (D.actualBinaryCone 0 1) := by
  have base := subset_polynomialClosure _ (D.nativeTable_mem_actualBinaryCone (by decide : (0 : Fin 2) ≠ 1))
  have target := relations.mem_actualBinaryConeClosure large
  exact D.polynomialClosure_actualBinaryCone_parallel base target

end SymPlGH.TwoSorted.TwinPhaseCompletionData
