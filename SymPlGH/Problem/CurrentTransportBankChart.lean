module

public import SymPlGH.Problem.Actual.ActualCurrentBank

/-!
# Read the transport in the fixed bank chart

The actual transport determines the output support label.
Only its coordinates change when that support is read in
the bank's chosen original chart. The placed map, its exact
scale and the old carrier ports stay the same.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D] [DecidableEq D]
  {side oppositeSide : Bool} {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {word : Fin b → Bool}
  {C : NativeUniformCodeModel R side colour embed}

local notation "Atom" => Fin C.split.blockCount
local notation "A₀" => C.split.codeAtom
local notation "host" => neutralChannelWord side
local notation "η" => (1 : I → ℂ)
local notation "Id" => (1 : Matrix D D ℂ)
local notation "δ" => coordinateCopy (C := I)
local notation "cable[" A "]" => mixedProbePassage A (oppositeProbePassage A)

namespace NativeBasedCurrentPlacement

variable {root : Fin C.split.blockCount} {classes : Setoid I}

/-- Comparing two charts of the same occupied current changes
each atom column by a unitary phase and fixes the marked one. -/
theorem chartChange_sameRange
    (M N : NativeBasedCurrentPlacement C root classes) (line : A₀ root *ᵥ η = η)
    (same : M.occupiedRange = N.occupiedRange) :
    let J := C.carriedAtomProbeChart M.representative root
    let K := C.carriedAtomProbeChart N.representative root
    let U := Kᴴ * J
    K * U = J ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ J * Jᴴ = K * Kᴴ ∧
      (∀ a b, a ≠ b → U a b = 0) ∧ U root root = 1 ∧
      ∀ a, M.representative * A₀ a * M.representativeᴴ =
        N.representative * A₀ a * N.representativeᴴ := by
  intro J K U
  have ki : Kᴴ * K = 1 := C.carriedAtomProbeChart_isometry N.representative N.iso N.coiso root
  have ji : Jᴴ * J = 1 := C.carriedAtomProbeChart_isometry M.representative M.iso M.coiso root
  change LinearMap.range J.mulVecLin = LinearMap.range K.mulVecLin at same
  have chart : K * U = J := by
    ext p a
    have mem : J.col a ∈ LinearMap.range J.mulVecLin := by
      refine ⟨Pi.single a 1, ?_⟩
      change J *ᵥ Pi.single a 1 = J.col a
      exact Matrix.mulVec_single_one J a
    rw [same] at mem
    obtain ⟨v,read⟩ := mem
    change K *ᵥ v = J.col a at read
    have keep : (K * U).col a = J.col a := by
      rw [show U = Kᴴ * J from rfl, Matrix.col_mul_eq_mulVec_col, Matrix.col_mul_eq_mulVec_col,
        ← read, Matrix.mulVec_mulVec v Kᴴ K, ki, Matrix.one_mulVec]
    exact congrFun keep p
  have iso : Uᴴ * U = 1 := by
    calc
      _ = (K * U)ᴴ * (K * U) := by
        rw [Matrix.conjTranspose_mul K U, Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Kᴴ, ki, Matrix.one_mul]
      _ = 1 := by rw [chart, ji]
  have coiso : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Atom)).mp iso
  have projections : J * Jᴴ = K * Kᴴ := by
    rw [← chart, Matrix.conjTranspose_mul, Matrix.mul_assoc K,
      ← Matrix.mul_assoc U Uᴴ, coiso, Matrix.one_mul]
  obtain ⟨diag,fixed,atoms⟩ := C.carriedCurrent_chartChange_atomReads root line
    M.representative N.representative N.iso M.unit N.unit U chart
  exact ⟨chart,iso,coiso,projections,diag,fixed,
    C.carriedCurrent_chartChange_conjugates _ _ U iso diag atoms⟩

end NativeBasedCurrentPlacement

namespace NativeWholeCurrentTransport

variable {control : CheckerboardEncoderControl R side colour embed}
  {root : Fin C.split.blockCount} {classes : Setoid I} {input : NativeBasedCurrentPlacement C root classes}
  {old : NativeOldWordPassage R side colour embed word D}
  {opposite : Matrix (D × I) (I × D) ℂ}
  {incoming outgoing : Bool → PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed}

/-- The output label is the actual occupied range produced by
the transport. The caller does not choose a label. -/
def outputBankLabel
    (T : NativeWholeCurrentTransport C control root classes input old opposite incoming outgoing) :
    ActualCurrentBank C root classes :=
  ActualCurrentBank.label T.output

/-- The transport in the selected output coordinates, with the
old carrier left in place. -/
def bankTransport
    (T : NativeWholeCurrentTransport C control root classes input old opposite incoming outgoing) :
    Matrix (Atom × D) (D × Atom) ℂ :=
  let target := ActualCurrentBank.selected T.outputBankLabel
  let U := (C.carriedAtomProbeChart target.representative root)ᴴ *
    C.carriedAtomProbeChart T.output.representative root
  (U ⊗ₖ Id) * T.transport

/-- Read the same actual whole transport in its canonical output
bank chart. The old output's atom permutation and normalized
projection are preserved. Both typed tables still use the
original placed map with its original field scales. -/
theorem read_inBankChart
    (T : NativeWholeCurrentTransport C control root classes input old opposite incoming outgoing)
    (line : A₀ root *ᵥ η = η) :
    let label := T.outputBankLabel
    let target := ActualCurrentBank.selected label
    let J := C.carriedAtomProbeChart input.representative root
    let K := C.carriedAtomProbeChart target.representative root
    let U := Kᴴ * C.carriedAtomProbeChart T.output.representative root
    let β := T.bankTransport
    (∀ a, target.representative * A₀ a * target.representativeᴴ = A₀ (T.atomPermutation a)) ∧
    K * Kᴴ = C.carriedAtomProbeChart T.output.representative root *
      (C.carriedAtomProbeChart T.output.representative root)ᴴ ∧
    (target.projectorScale : P.field.K) • T.output.projector.table =
      (T.output.projectorScale : P.field.K) • target.projector.table ∧
    (∀ a b, a ≠ b → U a b = 0) ∧ U root root = 1 ∧
    cable[old.passage] * (Id ⊗ₖ J) = (K ⊗ₖ Id) * β ∧
    βᴴ * β = 1 ∧ β * βᴴ = 1 ∧
    β * (cornerRegisterEmbedding (sourceVacuum (X := D) root) : Matrix (D × Atom) D ℂ) =
      (cornerRegisterEmbedding (targetVacuum (X := D) root) : Matrix (Atom × D) D ℂ) ∧
    old.passage * (Id ⊗ₖ ((δ)ᴴ * J)) = (((δ)ᴴ * K) ⊗ₖ Id) * β ∧
    T.placed.table.map embed = embed (T.scale : P.field.K) •
      (orderedProductChart (C.physicalCarriedAtomChart target.representative root) old.chart * β *
        (orderedProductChart old.chart (C.physicalCarriedAtomChart input.representative root))ᴴ) ∧
    (T.placed.adjoint control.mirror).table.map embed = embed (control.conjugate (T.scale : P.field.K)) •
      (orderedProductChart old.chart (C.physicalCarriedAtomChart input.representative root) * βᴴ *
        (orderedProductChart (C.physicalCarriedAtomChart target.representative root) old.chart)ᴴ) := by
  intro label target J K U β
  let prior := C.carriedAtomProbeChart T.output.representative root
  have sameRange : T.output.occupiedRange = target.occupiedRange :=
    (ActualCurrentBank.selected_range label).symm
  obtain ⟨chart,uIso,uCoiso,projections,diag,fixed,atoms⟩ :=
    T.output.chartChange_sameRange target line sameRange
  change K * U = prior at chart
  change Uᴴ * U = 1 at uIso
  change U * Uᴴ = 1 at uCoiso
  have projectionsRead := C.carriedCurrent_projectorTables_scaled root
    T.output.representative target.representative projections T.output.projector target.projector
    T.output.projectorScale target.projectorScale T.output.projectorRead target.projectorRead
  let Q := U ⊗ₖ Id
  have lift : (K ⊗ₖ Id) * Q = prior ⊗ₖ Id := by
    rw [show Q = U ⊗ₖ Id from rfl, ← Matrix.mul_kronecker_mul, chart, Matrix.mul_one]
  have slide : cable[old.passage] * (Id ⊗ₖ J) = (K ⊗ₖ Id) * β := by
    rw [show β = Q * T.transport from rfl, ← Matrix.mul_assoc, lift]
    exact T.slide
  have qIso : Qᴴ * Q = 1 := by
    rw [show Q = U ⊗ₖ Id from rfl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, uIso, Matrix.one_mul, Matrix.one_kronecker_one]
  have qCoiso : Q * Qᴴ = 1 := by
    rw [show Q = U ⊗ₖ Id from rfl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, uCoiso, Matrix.one_mul, Matrix.one_kronecker_one]
  have bIso : βᴴ * β = 1 := by
    rw [show β = Q * T.transport from rfl, Matrix.conjTranspose_mul Q T.transport,
      Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, qIso, Matrix.one_mul, T.iso]
  have bCoiso : β * βᴴ = 1 := by
    rw [show β = Q * T.transport from rfl, Matrix.conjTranspose_mul Q T.transport,
      Matrix.mul_assoc Q, ← Matrix.mul_assoc T.transport, T.coiso, Matrix.one_mul, qCoiso]
  have rootCol (a : Atom) : U a root = if a = root then 1 else 0 := by
    by_cases eq : a = root
    · subst a
      simpa only [ite_true] using fixed
    · exact (diag a root eq).trans (ite_eq_right eq).symm
  have mark : Q * cornerRegisterEmbedding (targetVacuum (X := D) root) =
      cornerRegisterEmbedding (targetVacuum (X := D) root) := by
    ext ⟨a,d⟩ x
    change (∑ p : Atom × D, Q (a,d) p * (if p = (root,x) then 1 else 0)) =
      (if (a,d) = (root,x) then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change U a root * (Id) d x = _
    rw [rootCol, Matrix.one_apply]
    by_cases eq : a = root <;> simp [eq]
  let inputVacuum : Matrix (D × Atom) D ℂ := cornerRegisterEmbedding (sourceVacuum (X := D) root)
  let outputVacuum : Matrix (Atom × D) D ℂ := cornerRegisterEmbedding (targetVacuum (X := D) root)
  have vacuum : β * inputVacuum = outputVacuum := by
    have through : T.transport * inputVacuum = outputVacuum := T.vacuum
    calc
      β * inputVacuum = Q * (T.transport * inputVacuum) := Matrix.mul_assoc Q T.transport inputVacuum
      _ = Q * outputVacuum := congrArg (Q * ·) through
      _ = outputVacuum := mark
  have decLift : (((δ)ᴴ * K) ⊗ₖ Id) * Q = ((δ)ᴴ * prior) ⊗ₖ Id := by
    rw [show Q = U ⊗ₖ Id from rfl, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, chart, Matrix.mul_one]
  have decoder : old.passage * (Id ⊗ₖ ((δ)ᴴ * J)) = (((δ)ᴴ * K) ⊗ₖ Id) * β := by
    rw [show β = Q * T.transport from rfl, ← Matrix.mul_assoc, decLift]
    exact T.decoder
  let pNew := C.physicalCarriedAtomChart target.representative root
  let pOld := C.physicalCarriedAtomChart T.output.representative root
  have pRead : pNew * U = pOld := by
    change (physicalPinChart (physicalChannelNumbering colour) * K) * U =
      physicalPinChart (physicalChannelNumbering colour) * prior
    rw [Matrix.mul_assoc, chart]
  have fullChart : orderedProductChart pNew old.chart * Q = orderedProductChart pOld old.chart := by
    unfold orderedProductChart
    change (pNew ⊗ₖ old.chart).submatrix (Fin.appendEquiv 2 b).symm (Equiv.refl (Atom × D)) *
      (U ⊗ₖ Id).submatrix (Equiv.refl (Atom × D)) id = _
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, pRead, Matrix.mul_one]
  let A := orderedProductChart old.chart (C.physicalCarriedAtomChart input.representative root)
  let B := orderedProductChart pNew old.chart
  have original : T.placed.table.map embed = embed (T.scale : P.field.K) • (B * β * Aᴴ) := by
    rw [show β = Q * T.transport from rfl, ← Matrix.mul_assoc B, fullChart]
    exact T.read
  have inverse : (T.placed.adjoint control.mirror).table.map embed =
      embed (control.conjugate (T.scale : P.field.K)) • (A * βᴴ * Bᴴ) := by
    rw [T.placed.table_map_adjoint control.mirror embed control.edge control.left control.right,
      original, Matrix.conjTranspose_smul, ← control.compatible]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨fun a => (atoms a).symm.trans (T.atoms a), projections.symm,
    projectionsRead,diag,fixed,slide,bIso,bCoiso,vacuum,decoder,original,inverse⟩

end NativeWholeCurrentTransport
end SymPlGH.TwoSorted
