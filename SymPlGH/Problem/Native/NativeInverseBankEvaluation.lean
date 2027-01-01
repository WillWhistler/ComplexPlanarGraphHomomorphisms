module

public import SymPlGH.Problem.Native.NativeInverseBankTrace
public import SymPlGH.Problem.Native.NativeSaturatedReader

/-!
# Genuine marked evaluation of the inverse current

Project the two input currents, multiply on the original
matrix strand, and close it with the cap of the neutral
identity. This places the trace pairing and its adjoint on
the original four ports with their exact field scales.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Atom" => Fin C.split.blockCount
local notation "H" => I × I
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "bothPins" => physicalMatrixProductPins colour
local notation "μ" => (matrixHostProductMatrix : Matrix H (H × H) ℂ)

def NativeInverseBankEvaluation.emptyNumbering : Unit ↪ (Fin 0 → Colour) :=
  ⟨fun _ => Fin.elim0, fun _ _ _ => Subsingleton.elim _ _⟩
open NativeInverseBankEvaluation

private def traceRow : Matrix Unit H ℂ :=
  fun _ p => if p.1 = p.2 then 1 else 0

local notation "τ" => (traceRow (I := I) : Matrix Unit H ℂ)

/-- The first ordered current is evaluated against the second
by the ordinary trace, with its exact numbered input order. -/
def inverseEvaluationRow (x inverse : D.Label) : Matrix Unit (Atom × Atom) ℂ :=
  fun _ p => D.inverseTracePairing x inverse p.1 p.2

private theorem traceRow_product (x inverse : D.Label) :
    let J := C.carriedAtomProbeChart x.selected.representative D.root
    let K := C.carriedAtomProbeChart inverse.selected.representative D.root
    (τ * μ : Matrix Unit (H × H) ℂ) * (K ⊗ₖ J) = D.inverseEvaluationRow x inverse := by
  intro J K
  rw [Matrix.mul_assoc]
  ext ⟨⟩ ⟨g,h⟩
  let Y : Matrix I I ℂ := Matrix.of fun i j => K (i,j) g
  let X : Matrix I I ℂ := Matrix.of fun i j => J (i,j) h
  have col : (K ⊗ₖ J).col (g,h) = matrixHostPairEntries Y X := rfl
  have combined : (μ * (K ⊗ₖ J)).col (g,h) = entries (Y * X) := by
    rw [Matrix.col_mul_eq_mulVec_col, col, matrixHostProductMatrix_mulVec]
  change (∑ p : H, τ () p * (μ * (K ⊗ₖ J)).col (g,h) p) =
    D.inverseTracePairing x inverse g h
  rw [combined, D.inverseTracePairing_entry]
  simp only [traceRow, entries, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  simp [Matrix.trace, Matrix.diag, Y, X]
  rfl

/-- Place the trace cap and its genuine adjoint on the
two occupied cuts in their specified order. -/
theorem exists_markedTraceEvaluation (x inverse : D.Label) :
    let J := C.physicalCarriedAtomChart x.selected.representative D.root
    let K := C.physicalCarriedAtomChart inverse.selected.representative D.root
    ∃ G : MarkedRectangularOperator R (Fin.append host host) Fin.elim0 0 0, ∃ s : P.field.Kˣ,
      G.table.map embed = embed (s : P.field.K) •
        (physicalPinChart emptyNumbering * D.inverseEvaluationRow x inverse *
          (orderedProductChart K J)ᴴ) ∧
      (G.adjoint D.control.mirror).table.map embed =
        embed (D.control.conjugate (s : P.field.K)) •
          (orderedProductChart K J * (D.inverseEvaluationRow x inverse)ᴴ *
            (physicalPinChart emptyNumbering)ᴴ) := by
  intro Jfull Kfull
  let M := x.selected
  let N := inverse.selected
  let J := C.carriedAtomProbeChart M.representative D.root
  let K := C.carriedAtomProbeChart N.representative D.root
  let control := D.control
  let w := control.wireScale
  let cup := control.wire.nativeMatrixHostCup
  let cap : MarkedRectangularOperator R host Fin.elim0 0 0 :=
    (cup.adjoint control.mirror).castWordsAndCurrents
      (by funext i; fin_cases i <;> rfl) (Subsingleton.elim _ _) rfl rfl
  let combine := control.wire.nativeMatrixHostProduct
  let project := parallelNeutralMatrixHosts N.projector M.projector
  let G := project.series (combine.series cap)
  let t : P.field.Kˣ := Units.map control.conjugate.toMonoidHom w
  let s := (t * w^3) * (N.projectorScale * M.projectorScale)
  have cupRow : (cup.table.submatrix pins emptyNumbering).map embed =
      embed (w : P.field.K) • τᴴ := by
    ext ⟨i,j⟩ ⟨⟩
    change embed (cup.table ![colour i,colour j] Fin.elim0) = _
    rw [control.wire.nativeMatrixHostCup_table]
    change embed (control.wire.table (singleHostNumbering colour i) (singleHostNumbering colour j)) = _
    rw [control.readWire]
    by_cases same : i = j <;> simp [traceRow, w, same, Matrix.conjTranspose_apply, Matrix.smul_apply]
  have capRow : (cap.table.submatrix emptyNumbering pins).map embed = embed (t : P.field.K) • τ := by
    rw [show cap.table = (cup.adjoint control.mirror).table from table_castWordsAndCurrents _ _ _ _ _]
    rw [← Matrix.submatrix_map, cup.table_map_adjoint control.mirror embed control.edge control.left control.right,
      ← Matrix.conjTranspose_submatrix, Matrix.submatrix_map, cupRow, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose]
    exact congrArg (· • τ) (control.compatible (w : P.field.K)).symm
  have mult : (combine.table.submatrix pins bothPins).map embed = embed ((w : P.field.K)^3) • μ := by
    ext ⟨i,j⟩ ⟨⟨u,v⟩,⟨y,z⟩⟩
    change embed (control.wire.nativeMatrixHostProduct.table (pins (i,j)) (bothPins ((u,v),(y,z)))) = _
    rw [control.wire.nativeMatrixHostProduct_table colour _ control.readWire]
    by_cases same : i = u ∧ v = y ∧ j = z <;>
      simp [same, matrixHostProductMatrix, Matrix.smul_apply, w]
  have pair : (project.table.submatrix bothPins bothPins).map embed =
      embed ((N.projectorScale : P.field.K) * M.projectorScale) • ((K*Kᴴ) ⊗ₖ (J*Jᴴ)) := by
    ext p q
    change embed ((parallelNeutralMatrixHosts N.projector M.projector).table (bothPins p) (bothPins q)) = _
    rw [table_parallelNeutralMatrixHosts _ _ colour, map_mul]
    have n := congrArg (fun V : Matrix H H ℂ => V p.1 q.1) N.projectorRead_numbered
    have m := congrArg (fun V : Matrix H H ℂ => V p.2 q.2) M.projectorRead_numbered
    change embed (N.projector.table (pins p.1) (pins q.1)) = embed (N.projectorScale : P.field.K) * (K*Kᴴ) p.1 q.1 at n
    change embed (M.projector.table (pins p.2) (pins q.2)) = embed (M.projectorScale : P.field.K) * (J*Jᴴ) p.2 q.2 at m
    rw [n,m, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, map_mul]
    ring
  have numbered :
      (G.table.submatrix emptyNumbering bothPins).map embed =
        embed (s : P.field.K) • ((τ * μ : Matrix Unit (H × H) ℂ) * ((K*Kᴴ) ⊗ₖ (J*Jᴴ))) := by
    change ((project.series (combine.series cap)).table.submatrix emptyNumbering bothPins).map embed = _
    rw [table_series_submatrix _ _ _ _ _ (physicalMatrixProductPins_complete colour control.complete),
      table_series_submatrix _ _ _ _ _ (physicalChannelNumbering_complete colour control.complete),
      Matrix.map_mul, Matrix.map_mul, capRow, mult, pair]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul, Units.val_mul,
      Units.val_pow_eq_pow_val, s, mul_assoc, mul_left_comm, mul_comm]
  let row := D.inverseEvaluationRow x inverse
  have restricted : (G.table.submatrix emptyNumbering bothPins).map embed =
      embed (s : P.field.K) • ((1 : Matrix Unit Unit ℂ) * row * (K ⊗ₖ J)ᴴ) := by
    rw [Matrix.one_mul, numbered, Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker,
      ← Matrix.mul_assoc, show (τ * μ : Matrix Unit (H × H) ℂ) * (K ⊗ₖ J) = row from D.traceRow_product x inverse]
  have closed (p : Fin 0 → Colour) (_ : ∀ j, shoreSide (p j) = (Fin.elim0 : Fin 0 → Bool) j) :
      p ∈ Set.range emptyNumbering := ⟨(), funext fun j => j.elim0⟩
  have full := G.table_map_numberedCode bothPins emptyNumbering
    (physicalMatrixProductPins_complete colour control.complete) closed embed
    (K ⊗ₖ J) (1 : Matrix Unit Unit ℂ) row s restricted
  have charts : physicalPinChart bothPins * (K ⊗ₖ J) = orderedProductChart Kfull Jfull :=
    (orderedProductChart_numbered pins pins K J).symm
  rw [Matrix.mul_one, charts] at full
  refine ⟨G,s,full,?_⟩
  rw [G.table_map_adjoint control.mirror embed control.edge control.left control.right, full,
    Matrix.conjTranspose_smul, ← control.compatible]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rfl

end SymPlGH.TwoSorted.NativeBankShoreData
