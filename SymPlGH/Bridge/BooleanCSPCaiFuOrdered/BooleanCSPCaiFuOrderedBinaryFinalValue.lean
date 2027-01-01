module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryFinalTypedSource
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedFixedBoundedSource

/-!
# Exact parity semantics of recovered actual binary replacement

For any bounded parity palette, a valid left row carries the unique
parity signature at its degree. This identifies the recovered raw
physical query with the unrestricted raw EQc value, independently of
the bound used to certify its original left rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical BigOperators

variable {F : Type} [Field F]

private theorem caiFuBoundedEQc_valid_left_label_eq_arity
    (right : List (Statement.Signature F 2))
    (bound arity index : ℕ)
    (hvalid : PaletteLabelValid
      (caiFuBoundedEQcPalette right bound) arity (false, index)) :
    index = arity := by
  obtain ⟨i, hi, hari⟩ := hvalid
  have higet :
      ((paletteSide (caiFuBoundedEQcPalette right bound) false).get i).arity =
        i.val := by
    change ((caiFuBoundedEQcPalette right bound).left.get i).arity = i.val
    rcases i with ⟨value, hvalue⟩
    simp [paletteSide, caiFuBoundedEQcPalette,
      List.get_eq_getElem, List.getElem_map, List.getElem_range,
      caiFuEvenParitySignature]
  change
    ((paletteSide (caiFuBoundedEQcPalette right bound) false).get i).arity =
      arity at hari
  omega

private theorem boundedParityRowValue_ofGet
    {edgeCount : ℕ}
    (side : List (Statement.Signature F 2))
    (assignment : Fin edgeCount → Fin 2)
    (row : Row edgeCount)
    (hlabel : row.ports.length < side.length)
    (sig : Statement.Signature F 2)
    (hget : side.get ⟨row.ports.length, hlabel⟩ = sig)
    (harity : sig.arity = row.ports.length)
    (htable : ∀ bits : Fin sig.arity → Fin 2,
      sig.table bits =
        if booleanHammingWeight bits % 2 = 0 then 1 else 0) :
    rowValue side assignment
      (row.mapLabel (fun _ => row.ports.length)) =
        caiFuEvenParityRowValue assignment row := by
  cases hget
  simp only [List.get_eq_getElem] at harity htable
  simp [rowValue, Row.mapLabel, hlabel, harity,
    htable, caiFuEvenParityRowValue]
  have hweight := caiFuHammingWeight_cast harity
    (fun port : Fin row.ports.length =>
      assignment (row.ports.get port))
  exact congrArg
    (fun weight : ℕ => if weight % 2 = 0 then (1 : F) else 0)
    (by simpa [Function.comp_def] using hweight)

/-- A valid left row in any finite EQc truncation is interpreted by
its physical parity, even if a preceding insertion increased the
number of edges beyond the original truncation bound. -/
theorem caiFuBoundedEQc_leftRowValue_eq_evenParity
    (right : List (Statement.Signature F 2))
    (bound : ℕ) {edgeCount : ℕ}
    (assignment : Fin edgeCount → Fin 2)
    (row : Row edgeCount)
    (hvalid : row.Valid (caiFuBoundedEQcPalette right bound).left) :
    rowValue (caiFuBoundedEQcPalette right bound).left assignment row =
      caiFuEvenParityRowValue assignment row := by
  obtain ⟨hlabel, harity⟩ := hvalid
  have hget :
      ((caiFuBoundedEQcPalette right bound).left.get
        ⟨row.label, hlabel⟩) = caiFuEvenParitySignature row.label := by
    apply caiFuBoundedEQc_get
    simpa [caiFuBoundedEQcPalette] using hlabel
  have hlabelEq : row.label = row.ports.length := by
    exact caiFuBoundedEQc_valid_left_label_eq_arity right bound
      row.ports.length row.label ⟨⟨row.label, hlabel⟩, rfl, harity.symm⟩
  have hlabelArity : row.ports.length <
      (caiFuBoundedEQcPalette right bound).left.length := by
    omega
  have hgetArity :
      (caiFuBoundedEQcPalette right bound).left.get
        ⟨row.ports.length, hlabelArity⟩ =
        caiFuEvenParitySignature row.ports.length := by
    simpa [hlabelEq] using hget
  have hmain := boundedParityRowValue_ofGet
    (caiFuBoundedEQcPalette right bound).left assignment row
    hlabelArity (caiFuEvenParitySignature row.ports.length)
    hgetArity rfl (by intro bits; rfl)
  have hrow : row.mapLabel (fun _ => row.ports.length) = row := by
    cases row
    simpa [Row.mapLabel] using hlabelEq.symm
  simpa only [hrow] using hmain

/-- Forget the finite proof-only parity bound while retaining the
complete ordered physical raw code. -/
def caiFuBoundedEQcPlaneToRawSource
    (P : Presentation 2) (bound : ℕ)
    (input : PlaneInput (caiFuBoundedEQcPresentation P bound)) :
    CaiFuEQcRawSource P.palette.right :=
  ⟨input.val, ⟨input.property.1.2.1,
    input.property.1.2.2.1,
    input.property.1.2.2.2,
    input.property.2⟩⟩

/-- Every valid finite parity truncation has exactly the unrestricted
raw EQc value, even if its edge count exceeds the bound that certified
its vertex labels. -/
theorem caiFuBoundedEQcPlane_value_eq_raw
    (P : Presentation 2) (bound : ℕ)
    (input : PlaneInput (caiFuBoundedEQcPresentation P bound)) :
    planarHolantTarget (caiFuBoundedEQcPresentation P bound) input =
      caiFuEQcRawValue P.palette.right
        (caiFuBoundedEQcPlaneToRawSource P bound input) := by
  classical
  change holant (caiFuBoundedEQcPalette P.palette.right bound)
      input.val = _
  unfold holant caiFuEQcRawValue
  apply Finset.sum_congr rfl
  intro assignment _
  change (input.val.left.map
      (rowValue (caiFuBoundedEQcPalette P.palette.right bound).left
        assignment)).prod *
      (input.val.right.map (rowValue P.palette.right assignment)).prod =
    (input.val.left.map (caiFuEvenParityRowValue assignment)).prod *
      (input.val.right.map (rowValue P.palette.right assignment)).prod
  congr 1
  congr 1
  apply List.map_congr_left
  intro row hrow
  exact caiFuBoundedEQc_leftRowValue_eq_evenParity
    P.palette.right bound assignment row
    (input.property.1.1 row hrow)

/-- The unrestricted named-binary source and the paid typed target
satisfy the exact physical elimination law. The correction is the
product of the fixed actual gadget scalars; the free-circle factor is
retained separately. -/
theorem caiFuEQcBinaryFinalTypedSource_value
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    let large := caiFuEQcBinarySharedBound P table small input
    let Q := caiFuBoundedEQcPresentation P large
    let source := caiFuEQcBinaryInitialPlaneInput P table small input
    let hle := caiFuEQcBinarySharedBound_gadget_le P table small input
    let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 2 => false) := actual.widenCaiFuEQcBound hle
    let htableWide : ∀ ports : Fin 2 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports := by
      intro ports
      change (actual.widenCaiFuEQcBound hle).sourceValue ports = _
      rw [PaletteFormalBoundary.widenCaiFuEQcBound_sourceValue]
      exact htable ports
    let result := eliminateForeignLabels Q []
      [caiFuBinaryCoreSignature table]
      (caiFuBinaryCoreSubstitutionFamily Q table actualWide
        scalar hscalar htableWide)
      (canonicalExtendedHost Q []
        [caiFuBinaryCoreSignature table] source)
    caiFuEQcRawValue
      (P.palette.right ++ [caiFuBinaryCoreSignature table]) input =
      result.correction * ((2 : Q.K) ^ result.final.code.shape.circles *
        (show Q.K from caiFuEQcRawValue P.palette.right
          ((caiFuEQcBinaryFinalTypedSourceProgram P table actual scalar
            hscalar htable).run input))) := by
  dsimp only
  let large := caiFuEQcBinarySharedBound P table small input
  let Q := caiFuBoundedEQcPresentation P large
  let source := caiFuEQcBinaryInitialPlaneInput P table small input
  let hle := caiFuEQcBinarySharedBound_gadget_le P table small input
  let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 2 => false) := actual.widenCaiFuEQcBound hle
  let htableWide : ∀ ports : Fin 2 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports := by
    intro ports
    change (actual.widenCaiFuEQcBound hle).sourceValue ports = _
    rw [PaletteFormalBoundary.widenCaiFuEQcBound_sourceValue]
    exact htable ports
  let host := canonicalExtendedHost Q []
    [caiFuBinaryCoreSignature table] source
  let result := eliminateForeignLabels Q []
    [caiFuBinaryCoreSignature table]
    (caiFuBinaryCoreSubstitutionFamily Q table actualWide
      scalar hscalar htableWide) host
  let target := (caiFuEQcBinaryFinalTypedSourceProgram P table actual
    scalar hscalar htable).run input
  have htarget : target.val =
      (result.final.recoveredInput Q).val := by
    change (caiFuEQcBinaryFinalRawSourceProgram P table actual scalar
      hscalar htable).run input = _
    exact caiFuEQcBinaryFinalRawSourceProgram_exact
      P table actual scalar hscalar htable input
  have hvalue :
      caiFuEQcRawValue P.palette.right target =
        caiFuEQcRawValue P.palette.right
          (caiFuBoundedEQcPlaneToRawSource P large
            (result.final.recoveredInput Q)) := by
    have heq : target = caiFuBoundedEQcPlaneToRawSource P large
        (result.final.recoveredInput Q) := Subtype.ext htarget
    rw [heq]
  calc
    (show Q.K from caiFuEQcRawValue
        (P.palette.right ++ [caiFuBinaryCoreSignature table]) input) =
      host.diagramValue :=
        (caiFuEQcBinaryInitialHost_diagramValue
          P table small input).symm
    _ = result.correction * result.final.diagramValue :=
      result.value_eq
    _ = result.correction *
          ((2 : Q.K) ^ result.final.code.shape.circles *
            planarHolantTarget Q (result.final.recoveredInput Q)) := by
      rw [result.final.diagramValue_eq_recoveredInput Q]
      rfl
    _ = result.correction * ((2 : Q.K) ^
          result.final.code.shape.circles *
          (show Q.K from caiFuEQcRawValue P.palette.right target)) := by
      rw [caiFuBoundedEQcPlane_value_eq_raw P large
        (result.final.recoveredInput Q), ← hvalue]
      rfl

end SymPlGH.Bridge
