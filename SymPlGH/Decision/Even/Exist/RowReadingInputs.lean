module

public import SymPlGH.Even.Direct.RowFieldInstance
public import SymPlGH.Even.Direct.RowReaderGadget
public import SymPlGH.Even.Direct.EntranceControl
public import SymPlGH.Problem.FramedTranspose
public import SymPlGH.Problem.Cyclic.CyclicFieldConditions

/-!
# The inputs of the field reading of a row vertex from the entrance carriers

Section 14, mirrored, and Lemma 14.20. A left field
of the datum is read as a right field of the transposed datum (the exchange of the two shores). The field reading of a row
vertex (`EvenTableLetters.exists_rowFieldReading`) asks for the encoder controls, the placed sources, a mirror and the
finiteness of rays of the transposed datum, and for the charge of the field at the units of the row decoder. All of them
come from the controls of the two strands of the datum and from the entrance carriers: the controls of the transposed
datum are the controls of Theorem 14.1 built from the exchanged mirror (`transverseMirror`), its
sources are the native source
units on its left control, its rays are the rays of the datum on the negated words (`finite_rays_transpose`), and the
row decoder of grade `g` ends at the unit `1 - 2g`, where a field of grade `2g` has the charge `-2g`.

* `transposedLeftControl`, `transposedRightControl`, `transposedSources`: the controls and sources of the transposed
  datum.
* `rowVertexCharge`, `rowVertexCharge_difference`, `rowVertexCharge_mark`: the charge of a row vertex at its units
  (`EvenTableLetters.rowFinalUnit_modEq`).
* `transposed_finiteL`, `transposed_finiteR`, `transposed_finiteHost`: the rays of the transposed datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Envelope
  SymPlGH.TwoSorted.FieldReaderCycle MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "PT" => D.transpose.presentation
local notation "RT" => D.transpose.residuePalette

variable (DR) in
/-- The mirror of the transposed datum: the mirror of the right control with its shores exchanged. -/
def transposedMirror : MarkedMirrorPlacement RT :=
  D.transverseMirror DR.control.mirror

variable (DR) in
/-- The edges of the transposed datum read the edge law of the right control at the exchanged colours. -/
theorem transposed_edge (x y : Fin q) :
    embed ((PT).block x y ^ ((transposedMirror DR).period - 1)) = star (embed ((PT).block x y)) := by
  rw [D.transpose_block]
  exact DR.control.edge y x

variable (DR) in
/-- The edges of the transposed datum in the field. -/
theorem transposed_edge_field (x y : Fin q) :
    (PT).block x y ^ ((transposedMirror DR).period - 1) = DR.control.conjugate ((PT).block x y) :=
  (embed).injective ((transposed_edge DR x y).trans (DR.control.compatible _).symm)

variable (DR) in
/-- The left fields of the transposed datum are the right fields of the datum. -/
theorem transposed_left (m : Fin (PT).leftFields.length) (x : Fin q) :
    embed ((PT).leftFields.get ((transposedMirror DR).leftLabel m) x) = star (embed ((PT).leftFields.get m x)) :=
  DR.control.right m x

variable (DR) in
/-- The right fields of the transposed datum are the left fields of the datum. -/
theorem transposed_right (m : Fin (PT).rightFields.length) (y : Fin q) :
    embed ((PT).rightFields.get ((transposedMirror DR).rightLabel m) y) = star (embed ((PT).rightFields.get m y)) :=
  DR.control.left m y

/-- The transposed table is Hadamard. -/
theorem transposed_hadamard (hadamard : D.presentation.complexMatrix.IsHadamard) :
    (PT).complexMatrix.IsHadamard := by
  have tr : (PT).complexMatrix = D.presentation.complexMatrixᵀ := by
    ext i j
    exact congrArg embed (D.transpose_block i j)
  rw [tr]
  exact hadamard.transpose

variable (DR) in
/-- **The encoder control of the left strand of the transposed datum** (Theorem 14.1). -/
def transposedLeftControl (positive : 0 < q) (hadamard : D.presentation.complexMatrix.IsHadamard) :
    CheckerboardEncoderControl RT false (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      embed :=
  leftControl positive (transposedMirror DR) (transposed_edge DR) (transposed_left DR) (transposed_right DR)
    (transposed_hadamard hadamard) DR.control.conjugate DR.control.compatible

variable (DR) in
/-- **The encoder control of the right strand of the transposed datum** (Theorem 14.1). -/
def transposedRightControl (positive : 0 < q) (hadamard : D.presentation.complexMatrix.IsHadamard) :
    CheckerboardEncoderControl RT true (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
      embed :=
  rightControl positive (transposedMirror DR) (transposed_edge DR) (transposed_left DR) (transposed_right DR)
    (transposed_hadamard hadamard) DR.control.conjugate DR.control.compatible

variable (C) in
/-- **The source crossings of the transposed datum** (Theorem 14.1): the native source units on its left control. -/
def transposedSources (u : NativeSourceUnit period phasePeriod) :
    PlacedCheckerboardSource RT false true (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q) embed :=
  placedNativeSourceUnit (transposedLeftControl DR C.positive C.hadamard) C.positive C.phasePositive C.rightDivides
    C.leftDivides (fun i j => by rw [D.transpose_block]; exact C.torsion j i)
    (fun i j => by rw [D.transpose_block]; exact C.phaseTorsion j i)
    (by
      have h := transposed_hadamard (D := D) C.hadamard
      exact h) u

section Charge

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

/-- **The charge of a row vertex of grade `g`**: `-2g` modulo the period. -/
def rowVertexCharge (period g : ℕ) : ℕ := (period - 1) * (2 * g)

/-- The charge of a row vertex is `-2g` modulo every divisor of the period. -/
theorem rowVertexCharge_cast {o : ℕ} (hpos : 1 ≤ period) (ho : o ∣ period) (g : ℕ) :
    ((rowVertexCharge period g : ℕ) : ZMod o) = -(2 * g : ZMod o) := by
  have hz : ((period : ℕ) : ZMod o) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ho
  unfold rowVertexCharge
  rw [Nat.cast_mul, Nat.cast_sub hpos, hz]
  push_cast
  ring

/-- **The charge closes the units of a row vertex** (Section 14, mirrored): from the negated final
unit of the row decoder
of grade `g` to the negated source one. -/
theorem rowVertexCharge_difference (large : 1 < period) (g : ℕ) :
    ((EvenTableLetters.rowFinalUnit divides twoPower g (nativeSourceOne (phasePeriod := phasePeriod) large)).negate divides).val.val +
        rowVertexCharge period g ≡
      ((nativeSourceOne (phasePeriod := phasePeriod) large).negate divides).val.val [MOD period] := by
  have hu := EvenTableLetters.rowFinalUnit_modEq divides twoPower g (nativeSourceOne (phasePeriod := phasePeriod) large)
  have nu := (EvenTableLetters.rowFinalUnit divides twoPower g (nativeSourceOne (phasePeriod := phasePeriod) large)).negate_modEq
    divides
  have n1 := (nativeSourceOne (phasePeriod := phasePeriod) large).negate_modEq divides
  have hone : (nativeSourceOne (phasePeriod := phasePeriod) large).val.val = 1 := rfl
  rw [hone] at hu n1
  rw [← ZMod.natCast_eq_natCast_iff] at hu nu n1 ⊢
  rw [Nat.cast_add, rowVertexCharge_cast (by omega) (dvd_refl period)]
  push_cast at hu nu n1 ⊢
  linear_combination nu - n1 - hu

/-- **The charge of a row vertex cancels the grade of its field** (Section 14, mirrored): a field of grade `2g` has the
charge `-2g`, modulo the order of the left shore. -/
theorem rowVertexCharge_mark (large : 1 < period) (leftDivides : D.residuePalette.leftOrder ∣ period) (g : ℕ)
    (mark : Fin D.presentation.leftFields.length)
    (hgrade : D.residuePalette.left_grade mark ≡ 2 * g [MOD D.residuePalette.leftOrder]) :
    (RT).right_grade mark + rowVertexCharge period g ≡ 0 [MOD (RT).rightOrder] := by
  change D.residuePalette.left_grade mark + rowVertexCharge period g ≡ 0 [MOD D.residuePalette.leftOrder]
  rw [← ZMod.natCast_eq_natCast_iff] at hgrade ⊢
  rw [Nat.cast_add, rowVertexCharge_cast (by omega) leftDivides, hgrade]
  push_cast
  ring

end Charge

/-- The rays of the transposed datum on the left channel are the rays of the datum on the right channel. -/
theorem transposed_finiteL (finiteR : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => true)).Finite) :
    (ResidueBoundaryGadget.rays (RT) (fun _ : Fin 2 => false)).Finite :=
  (D.finite_transposedFramedRays _).mpr
    (ResidueBoundaryGadget.finite_rays_transpose D.residuePalette (fun _ : Fin 2 => true) _ (fun _ => rfl) finiteR)

/-- The rays of the transposed datum on the right control contour are the rays of the datum on the left channel. -/
theorem transposed_finiteR (finiteL : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => false)).Finite) :
    (ResidueBoundaryGadget.rays (RT) (operatorContour rightControl rightControl)).Finite :=
  (D.finite_transposedFramedRays _).mpr
    (ResidueBoundaryGadget.finite_rays_transpose D.residuePalette (fun _ : Fin 2 => false) _
      (by intro i; fin_cases i <;> rfl) finiteL)

/-- The rays of the transposed datum on the left host contour are the rays of the datum on the right host contour. -/
theorem transposed_finiteHost (finiteHost : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (neutralChannelWord true) (neutralChannelWord true))).Finite) :
    (ResidueBoundaryGadget.rays (RT) (operatorContour (neutralChannelWord false) (neutralChannelWord false))).Finite :=
  (D.finite_transposedFramedRays _).mpr
    (ResidueBoundaryGadget.finite_rays_transpose D.residuePalette
      (operatorContour (neutralChannelWord true) (neutralChannelWord true)) _ (by intro i; fin_cases i <;> rfl)
      finiteHost)

/-- **The nonzero values of a left field have modulus one** (Section 14). -/
theorem leftField_unit (mark : Fin D.presentation.leftFields.length) (y : Fin q)
    (nonzero : D.presentation.leftFields.get mark y ≠ 0) : ‖embed (D.presentation.leftFields.get mark y)‖ = 1 := by
  obtain ⟨n, wide, _, _, _, known, _⟩ := D.exists_commonFramedFieldPeriod
  have root := (known mark y).resolve_left nonzero
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, root, map_one]) (by omega)

end SymPlGH.Decision.Even.Exist
