module

public import SymPlGH.Core.ChargedCarrierDiagonalSupport
public import SymPlGH.Core.CyclicCarrierPowers
public import SymPlGH.Problem.Marked.MarkedAnchoredChargedRange
public import SymPlGH.Problem.Marked.MarkedRepeatedCarrier
public import SymPlGH.Problem.Marked.MarkedSameGradeDiagonal
public import SymPlGH.Problem.Marked.MarkedThreePortPartialTrace
public import SymPlGH.Problem.Masked.MaskedAnchorCap
public import SymPlGH.Problem.Placed.PlacedClassSourceTransport

/-!
# Magic coefficient supports at the original charged shore

Two same-grade equality wires give the placed diagonal projection.
The traced conjugation keeps the two charged ports on their original
shore. A basis point of the original mask provides the fixed vector
for the resulting range comparison.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.PlacedMaskedHadamardForm

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding controlEmbedding_complete)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b => read (P.block a b))
local notation "Colour" => (Fin q ⊕ Fin q)
local notation "site" => (fun _ : Fin 1 => true)
local notation "word" => (Fin.append site site)
local notation "Code" => Fin (Fintype.card (Fin q) / S.card)
local notation "K" => physicalPinChart (controlEmbedding q q)

/-- The charged passage at its original shore has normal coefficients
whose support projections form a magic array. -/
theorem chargedCarrierSupport_of_finiteRays (A : PlacedMaskedHadamardForm R read S)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period - 1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    let c := carrierCodePassageBlock A.numbering.chargedPassage
    (∀ a b, (c a b)ᴴ * c a b = c a b * (c a b)ᴴ) ∧
      CheckerboardBlockProjections (carrierSupportPassage c) := by
  let C := A.numbering
  let T := C.chargedPassage
  let J := K * C.classInclusion
  let Δ := coordinateCopy (C := Fin q)
  let Q := pairProjection (C := Fin q)
  let a := C.anchor.val
  let anchor : (Fin q × Fin q) → ℂ := Pi.single (a,a) 1
  let _ : Nonempty Code := ⟨C.referenceClass⟩
  have aLive : anchor ≠ 0 := fun zero => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [anchor] using congrFun zero (a,a))
  have qSelf : Q.IsHermitian := by
    change Qᴴ = Q
    rw [show Q = Δ * Δᴴ from coordinateCopy_mul_adjoint.symm,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have qIdem : IsIdempotentElem Q := by
    have iso : Δᴴ * Δ = 1 := coordinateCopy_isometry
    change Q * Q = Q
    rw [show Q = Δ * Δᴴ from coordinateCopy_mul_adjoint.symm,
      Matrix.mul_assoc,← Matrix.mul_assoc Δᴴ,iso,Matrix.one_mul]
  have qAnchor : Q *ᵥ anchor = anchor := by
    rw [show anchor = Pi.single (a,a) (1 : ℂ) from rfl,Matrix.mulVec_single_one]
    funext x
    by_cases same : x = (a,a)
    · subst x
      simp [Q,pairProjection]
    · simp [Q,pairProjection,same]
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have jIso : Jᴴ * J = 1 := by
    rw [show J = K * C.classInclusion from rfl,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ,kIso,Matrix.one_mul,C.classInclusion_isometry]
  let n := R.leftOrder - 1
  let wire := classCarrierWire (R := R) common n (-1) (classCarrierWire_minusOneGrade common)
  let w := cyclicFineWireScale (P := P) R.leftOrder 1 n
  have wLive : w ≠ 0 :=
    cyclicFineWireScale_ne_zero (P := P) R.leftOrder 1 (Fin.pos a) one_ne_zero n
  have atPins (x y : Fin q) : wire.table (controlEmbedding q q x) (controlEmbedding q q y) =
      if x = y then w else 0 := by
    have paid := classCarrierWire_table (R := R) common periodic hadamard n (-1)
      (classCarrierWire_minusOneGrade common) (.inr x) (.inr y)
    have typed : shoreSide (.inr y : Colour) = true := rfl
    simp only [typed,Sum.inr.injEq,and_true] at paid
    exact paid
  have wireRead : wire.table.map read = read w • (K * Kᴴ) := by
    have chart := wire.table_map_numberedSupport (controlEmbedding q q) (controlEmbedding q q)
      controlEmbedding_complete controlEmbedding_complete read (1 : Matrix (Fin q) (Fin q) ℂ) w
    have raw : (wire.table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map read =
        read w • (1 : Matrix (Fin q) (Fin q) ℂ) := by
      ext x y
      by_cases same : x = y <;> simp [Matrix.submatrix_apply,atPins,same]
    simpa only [Matrix.mul_one] using chart raw
  let E := A.classMean.rectangular
  let e := A.classMean.scalar⁻¹
  have eLive : e ≠ 0 := inv_ne_zero A.classMean.scalarLive
  have eRead : E.table.map read = read e • (J * Jᴴ) := by
    rw [PlacedClassMean.rectangular_table C A.classMean,show J = K * C.classInclusion from rfl,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  let G := A.charged.orderedPassage
  let p := (A.charged.scalar * (S.card : P.field.K)⁻¹)⁻¹
  have cardLive : (S.card : P.field.K) ≠ 0 := (map_ne_zero read).mp (by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a,C.anchor.property⟩).ne')
  have pLive : p ≠ 0 := inv_ne_zero (mul_ne_zero A.charged.scalarLive (inv_ne_zero cardLive))
  have gRead := A.charged.orderedPassage_table C A.form hadamard
  let W := successiveCarrierPassage T T
  have tUnit := C.chargedPassage_unitary A.form hadamard
  have wUnit := successiveCarrierPassage_unitary T T tUnit.1 tUnit.2 tUnit.1 tUnit.2
  have point (j i : Code) (x : Fin q) : T (x,j) (i,a) = if j = i ∧ x = a then 1 else 0 := by
    have value := C.chargedPassage_at_mask A.form hadamard i j x a C.anchor.property
    change T (x,j) (i,a) = _ at value
    by_cases same : j = i <;> simpa [same,Matrix.one_apply] using value
  have flips := successiveCarrierPassage_copiedPoint T T a a point point
  have unit := successiveCarrierPassage_inputSum T T (C.chargedPassage_inputSum A.form hadamard)
    (C.chargedPassage_inputSum A.form hadamard)
  have qRead := wire.table_map_placedSameGradeDiagonal M read edge left right (controlEmbedding q q)
    controlEmbedding_complete w atPins
  have pairRead := table_map_placedRepeatedCarrier E wire G read J K jIso kIso T e w p eRead wireRead gRead
  have close (U : MarkedRectangularOperator R (Fin.append word site) (Fin.append word site)
      (Fin.append (Fin.append (fun _ : Fin 1 => (0,-1)) (fun _ : Fin 1 => (0,-1))) (fun _ : Fin 1 => 0))
      (Fin.append (Fin.append (fun _ : Fin 1 => (0,-1)) (fun _ : Fin 1 => (0,-1))) (fun _ : Fin 1 => 0))) :
      ∃ V : MarkedRectangularOperator R word word
        (Fin.append (fun _ : Fin 1 => (0,-1)) (fun _ : Fin 1 => (0,-1)))
        (Fin.append (fun _ : Fin 1 => (0,-1)) (fun _ : Fin 1 => (0,-1))),
        ∀ y x, V.table y x = ∑ z : Fin 1 → Colour, U.table (Fin.append y z) (Fin.append x z) := by
    refine ⟨U.traceLastOfThree,fun y x => ?_⟩
    rw [U.table_traceLastOfThree]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Colour).symm _ _ (fun _ => rfl)
  have wReadLive : read (w^2) ≠ 0 := (map_ne_zero read).mpr (pow_ne_zero _ wLive)
  have gLive : read ((e*(w*w))*((w*p)*(p*w))) ≠ 0 :=
    (map_ne_zero read).mpr (mul_ne_zero (mul_ne_zero eLive (mul_ne_zero wLive wLive))
      (mul_ne_zero (mul_ne_zero wLive pLive) (mul_ne_zero pLive wLive)))
  have preserved := commute_of_placedAnchoredRange (orderedProductChart K K) J
    (orderedProductChart_isometry K K kIso kIso) jIso Q qSelf qIdem W wUnit.1 anchor aLive qAnchor flips unit
    (wire.placedSameGradeDiagonal M) E (placedRepeatedCarrier E wire G) M read edge left right
    (star (read (w^2)) * read (w^2)) (read e) (read ((e*(w*w))*((w*p)*(p*w))))
    (mul_ne_zero (star_ne_zero.mpr wReadLive) wReadLive) ((map_ne_zero read).mpr eLive) gLive
    qRead eRead pairRead close finite
  exact carrierSupport_of_diagonalCommute T tUnit.1 tUnit.2 preserved

/-- The original interaction transports all powers of the charged
passages. Its common period fixes the support of every coefficient
on both shores. -/
theorem chargedCycle_source_and_period (A : PlacedMaskedHadamardForm R read S)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period - 1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    let T := A.numbering.chargedPassage
    let L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H) T
    (∀ n : ℕ, let Hn := Matrix.map H (· ^ n)
      carrierPowerPassage L n * ((1 : Matrix Code Code ℂ) ⊗ₖ Hn) =
        (Hn ⊗ₖ (1 : Matrix Code Code ℂ)) * carrierPowerPassage T n) ∧
      carrierPowerPassage T R.leftOrder = carrierPowerPassage T 0 ∧
      carrierPowerPassage L R.leftOrder = carrierPowerPassage L 0 := by
  let C := A.numbering
  let T := C.chargedPassage
  let U := MaskedDoubleHadamardForm.normalizedSource H
  let L := transportCodePassage U T
  let a := C.anchor.val
  let _ : Nonempty (Fin q) := ⟨a⟩
  have own := A.chargedCarrierSupport_of_finiteRays common periodic hadamard M edge left right finite
  have opposite := A.form.chargedSourceTransport_support hadamard
  have iso : Uᴴ * U = 1 := (normalizedHadamard_unitary H hadamard).1
  have square := (transportCodePassage_unitary_natural U iso T).1
  let δ := hadamardClassScale (Fin q)
  have card : (Fintype.card (Fin q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have δLive : δ ≠ 0 := by
    intro zero
    have scale : δ * δ = (Fintype.card (Fin q) : ℂ)⁻¹ := hadamardClassScale_mul_self
    rw [zero,zero_mul] at scale
    exact inv_ne_zero card scale.symm
  have source : L * ((1 : Matrix Code Code ℂ) ⊗ₖ H) = (H ⊗ₖ (1 : Matrix Code Code ℂ)) * T := by
    change L * ((1 : Matrix Code Code ℂ) ⊗ₖ (δ • H)) =
      ((δ • H) ⊗ₖ (1 : Matrix Code Code ℂ)) * T at square
    rw [Matrix.kronecker_smul,Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul] at square
    have scaled := congrArg (fun M => δ⁻¹ • M) square
    simpa only [smul_smul,inv_mul_cancel₀ δLive,one_smul] using scaled
  have atPeriod (x y : Fin q) : H x y ^ R.leftOrder = 1 := by
    change read (P.block x y) ^ R.leftOrder = 1
    rw [← map_pow,periodic,map_one]
  have fixed (x : Fin q) : carrierCodePassageBlock T x a =
      if x = a then (1 : Matrix Code Code ℂ) else 0 := by
    ext j i
    have value := C.chargedPassage_at_mask A.form hadamard i j x a C.anchor.property
    change T (x,j) (i,a) = _ at value
    change T (x,j) (i,a) = _
    by_cases same : x = a <;> by_cases code : j = i <;>
      simpa [same,code,Matrix.one_apply] using value
  exact ⟨carrierPowerPassage_source T L H own.1 own.2 opposite.1 opposite.2 source,
    carrierPowerPassage_periodSeam T L H own.1 own.2 opposite.1 opposite.2 source R.leftOrder atPeriod a a fixed⟩

end SymPlGH.TwoSorted.PlacedMaskedHadamardForm
