module

public import SymPlGH.Problem.Native.NativeBasedCurrentProduct
public import SymPlGH.Problem.Native.NativeSaturatedReader
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage
public import SymPlGH.Problem.Native.NativeCarriedProduct

/-!
# The bank product on the original marked cuts

In the unnormalized atom columns the full product and adjoint
tables use the common atom rank. Their multipliers are in
the original coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "pairPins" => physicalMatrixProductPins colour
local notation "H" => I × I
local notation "μ" => (matrixHostProductMatrix : Matrix H (H × H) ℂ)
local notation "η" => (1 : I → ℂ)

omit [Nonempty I] in
/-- Include the original, unnormalized carried columns on the
physical cut, without adjoining their common square root. -/
def unnormalizedPhysicalAtomChart (V : Matrix I I ℂ) (root : Atom) :
    Matrix (Fin 2 → Fin l ⊕ Fin r) Atom ℂ :=
  physicalPinChart pins * (C.codeAtomLength root • C.carriedAtomProbeChart V root)

variable {root : Fin C.split.blockCount} {classes : Setoid I}

omit [Nonempty I] in
/-- The literal product with the two input projections and the
chosen actual output projection. -/
def markedBankCurrentProduct
    (control : CheckerboardEncoderControl R side colour embed)
    (M N T : NativeBasedCurrentPlacement C root classes) :
    MarkedRectangularOperator R (Fin.append host host) host 0 0 :=
  (parallelNeutralMatrixHosts M.projector N.projector).series
    (control.wire.nativeMatrixHostProduct.series T.projector)

/-- The actual product and its marked adjoint read the
normalized coisometry and isometry in the bank's unnormalized
physical columns. All field scales use the common atom rank. -/
theorem table_map_markedBankCurrentProduct
    (control : CheckerboardEncoderControl R side colour embed)
    (line : C.split.codeAtom root *ᵥ η = η)
    (M N Product T : NativeBasedCurrentPlacement C root classes)
    (product : Product.representative = M.representative * N.representative)
    (same : Product.occupiedRange = T.occupiedRange)
    (perm : Equiv.Perm Atom)
    (permutes : ∀ a, N.representative * C.split.codeAtom a * N.representativeᴴ =
      C.split.codeAtom (perm a)) :
    let J := C.carriedAtomProbeChart Product.representative root
    let K := C.carriedAtomProbeChart T.representative root
    let U := Kᴴ * J
    let R₁₂ := U * permutedAtomProduct perm
    let G := C.markedBankCurrentProduct control M N T
    let A := orderedProductChart (C.unnormalizedPhysicalAtomChart M.representative root)
      (C.unnormalizedPhysicalAtomChart N.representative root)
    let B := C.unnormalizedPhysicalAtomChart T.representative root
    let rank : P.field.K := (C.split.size root : ℕ)
    let rawScale := (T.projectorScale : P.field.K) * (control.wireScale : P.field.K)^3 *
      ((M.projectorScale : P.field.K) * (N.projectorScale : P.field.K))
    let scale := rawScale / rank^2
    scale ≠ 0 ∧
    G.table.map embed = embed scale • (B * R₁₂ * Aᴴ) ∧
    (G.adjoint control.mirror).table.map embed =
      embed (control.conjugate scale) • (A * R₁₂ᴴ * Bᴴ) := by
  intro J K U R₁₂ G A B rank rawScale scale
  let L := C.carriedAtomProbeChart M.representative root
  let E := C.carriedAtomProbeChart N.representative root
  let α := C.codeAtomLength root
  have αLive := C.atomChartLength_live root
  have real : star α = α := Complex.conj_ofReal _
  let _ : CharZero P.field.K := P.field.charZero
  have rankLive : rank ≠ 0 := Nat.cast_ne_zero.mpr (C.split.size_pos root).ne'
  have scaleLive : scale ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero T.projectorScale.ne_zero (pow_ne_zero _ control.wireScale.ne_zero))
      (mul_ne_zero M.projectorScale.ne_zero N.projectorScale.ne_zero)) (pow_ne_zero _ rankLive)
  have αsq : α * α = embed rank := by
    change (Real.sqrt (C.split.size root : ℝ) : ℂ) * (Real.sqrt (C.split.size root : ℝ) : ℂ) =
      embed (C.split.size root : ℕ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, map_natCast]
  have scaleRead : embed scale * (α * (α * α)) = embed rawScale * α⁻¹ := by
    change embed (rawScale / rank^2) * _ = _
    rw [map_div₀,map_pow,← αsq]
    field_simp [αLive]
  obtain ⟨chart,_,_,projection,_,_,_⟩ := Product.chartChange_sameRange T line same
  change K * U = J at chart
  change J * Jᴴ = K * Kᴴ at projection
  let raw := (J * Jᴴ) * μ * ((L * Lᴴ) ⊗ₖ (E * Eᴴ))
  let normalized := K * R₁₂ * (L ⊗ₖ E)ᴴ
  have normalize : α • raw = normalized := by
    have mult := C.carriedCurrentProduct_sandwich root M.representative N.representative perm
      M.iso M.coiso N.iso N.coiso permutes
    dsimp only at mult
    rw [← product, Matrix.mul_smul, Matrix.smul_mul] at mult
    change α • raw = J * permutedAtomProduct perm * (L ⊗ₖ E)ᴴ at mult
    rw [mult, ← chart, Matrix.mul_assoc K U]
  have rawRead : raw = α⁻¹ • normalized := by
    rw [← normalize, smul_smul, inv_mul_cancel₀ αLive, one_smul]
  have unnormalize : (α • K) * R₁₂ * (((α • L) ⊗ₖ (α • E)))ᴴ = (α*(α*α)) • normalized := by
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, star_mul, real, mul_assoc, normalized]
  have native := projectedNativeMatrixProduct_table colour embed control.wire M.projector N.projector
    control.complete control.wireScale M.projectorScale N.projectorScale
    (L*Lᴴ) (E*Eᴴ) control.readWire M.projectorRead_numbered N.projectorRead_numbered
    T.projector T.projectorScale (K*Kᴴ) T.projectorRead_numbered
  change (G.table.submatrix pins pairPins).map embed = embed rawScale •
    ((K*Kᴴ) * μ * ((L*Lᴴ) ⊗ₖ (E*Eᴴ))) at native
  have numbered : (G.table.submatrix pins pairPins).map embed =
      embed scale • ((α • K) * R₁₂ * (((α • L) ⊗ₖ (α • E)))ᴴ) := by
    rw [native, ← projection, show (J*Jᴴ) * μ * ((L*Lᴴ) ⊗ₖ (E*Eᴴ)) = raw from rfl,
      rawRead, unnormalize, smul_smul, smul_smul, scaleRead]
  have full := G.table_map_numberedCode pairPins pins (physicalMatrixProductPins_complete colour control.complete)
    (physicalChannelNumbering_complete colour control.complete) embed
    ((α • L) ⊗ₖ (α • E)) (α • K) R₁₂ scale numbered
  have inputChart : physicalPinChart pairPins * ((α • L) ⊗ₖ (α • E)) = A :=
    (orderedProductChart_numbered pins pins (α • L) (α • E)).symm
  have forward : G.table.map embed = embed scale • (B * R₁₂ * Aᴴ) := by
    rw [inputChart] at full
    exact full
  refine ⟨scaleLive,forward,?_⟩
  rw [G.table_map_adjoint control.mirror embed control.edge control.left control.right, forward,
    Matrix.conjTranspose_smul, ← control.compatible]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end SymPlGH.TwoSorted.NativeUniformCodeModel
