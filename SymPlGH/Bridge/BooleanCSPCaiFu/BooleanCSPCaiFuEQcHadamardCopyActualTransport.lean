module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightUnaryExactPayment
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRawHolant
public import SymPlGH.Bridge.Palette.PaletteFormalBoundary
public import SymPlGH.Bridge.Palette.PaletteOrdinaryConjugateReflection

/-!
# Fixed-bound parity and transformed-copy actual gadgets

At every fixed arity bound, the unit `EQᶜ` palette and the Hadamard
image of the copy palette have identical indexed arities and right
tables. Each transformed left copy table is twice its unit parity
table. This permits physical reinterpretation of any fixed actual
parity gadget in the transformed-copy palette, with its exact
vertex-scalar factor retained.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.Diagram

variable {F : Type} [Field F]

private theorem fixedScaledParityRowValue_ofGet {edgeCount : ℕ}
    (side : List (Statement.Signature F 2))
    (assignment : Fin edgeCount → Fin 2)
    (row : Row edgeCount)
    (hlabel : row.ports.length < side.length)
    (sig : Statement.Signature F 2)
    (hget : side.get ⟨row.ports.length, hlabel⟩ = sig)
    (harity : sig.arity = row.ports.length)
    (htable : ∀ bits : Fin sig.arity → Fin 2,
      sig.table bits =
        2 * (if booleanHammingWeight bits % 2 = 0 then 1 else 0)) :
    rowValue side assignment
        (row.mapLabel (fun _ => row.ports.length)) =
      2 * caiFuEvenParityRowValue assignment row := by
  cases hget
  simp only [List.get_eq_getElem] at harity htable
  simp [rowValue, Row.mapLabel, hlabel, harity,
    htable, caiFuEvenParityRowValue]
  have hweight := caiFuHammingWeight_cast harity
    (fun port : Fin row.ports.length =>
      assignment (row.ports.get port))
  exact congrArg
    (fun weight : ℕ =>
      if weight % 2 = 0 then (2 : F) else 0)
    (by simpa [Function.comp_def] using hweight)

private alias fixedParityRowValue_ofGet := SymPlGH.Bridge.caiFuParityRowValue_ofGet

/-- The two fixed-bound palettes have the same indexed arity list on
both shores, including the nullary left row. -/
theorem caiFuEQc_hadamardCopy_sameArityProfile
    (right : List (Statement.Signature F 2)) (bound : ℕ) :
    SamePaletteArityProfile
      (caiFuBoundedEQcPalette
        (right.map (Holographic.rightSignature
          (caiFuHadamardMatrix (F := F)))) bound)
      (Holographic.palette (caiFuHadamardMatrix (F := F))
        (caiFuBoundedCopyPalette right bound)) := by
  intro side
  cases side <;>
    simp [paletteSide, caiFuBoundedEQcPalette,
      caiFuBoundedCopyPalette, Holographic.palette,
      caiFuEvenParitySignature, caiFuCopySignature,
      Holographic.leftSignature]

/-- Each fixed-bound transformed copy row contributes exactly twice
the unit even-parity weight, in its physical port order. -/
theorem caiFuEQc_hadamardCopy_rowValue
    (right : List (Statement.Signature F 2)) (bound : ℕ)
    (code : RawCode) (assignment : Fin code.edgeCount → Fin 2)
    (row : Row code.edgeCount)
    (hdegree : row.ports.length < bound + 2) :
    rowValue
        ((Holographic.palette (caiFuHadamardMatrix (F := F))
          (caiFuBoundedCopyPalette right bound)).left)
        assignment
        (row.mapLabel (fun _ => row.ports.length)) =
      2 * caiFuEvenParityRowValue assignment row := by
  let side := (Holographic.palette (caiFuHadamardMatrix (F := F))
    (caiFuBoundedCopyPalette right bound)).left
  have hlabel : row.ports.length < side.length := by
    simpa [side, Holographic.palette, caiFuBoundedCopyPalette] using hdegree
  have hget : side.get ⟨row.ports.length, hlabel⟩ =
      Holographic.leftSignature (caiFuHadamardMatrix (F := F))
        (caiFuCopySignature row.ports.length) := by
    simp [side, Holographic.palette, caiFuBoundedCopyPalette,
      List.get_eq_getElem, List.getElem_map, List.getElem_range]
  exact fixedScaledParityRowValue_ofGet side assignment row hlabel
    (Holographic.leftSignature (caiFuHadamardMatrix (F := F))
      (caiFuCopySignature row.ports.length))
    hget rfl (by
      intro bits
      exact caiFuHadamard_copy_eq_two_evenParity row.ports.length bits)

/-- The matching unit parity row reads the same physical incidence
weight without any normalization. -/
theorem caiFuEQc_fixed_rowValue {edgeCount : ℕ}
    (right : List (Statement.Signature F 2)) (bound : ℕ)
    (assignment : Fin edgeCount → Fin 2) (row : Row edgeCount)
    (hdegree : row.ports.length < bound + 2) :
    rowValue (caiFuBoundedEQcPalette right bound).left
      assignment (row.mapLabel (fun _ => row.ports.length)) =
        caiFuEvenParityRowValue assignment row := by
  have hlabel : row.ports.length <
      (caiFuBoundedEQcPalette right bound).left.length := by
    simpa [caiFuBoundedEQcPalette] using hdegree
  have hget : (caiFuBoundedEQcPalette right bound).left.get
      ⟨row.ports.length, hlabel⟩ =
        caiFuEvenParitySignature row.ports.length := by
    simp [caiFuBoundedEQcPalette, List.get_eq_getElem,
      List.getElem_map, List.getElem_range]
  exact fixedParityRowValue_ofGet
    (caiFuBoundedEQcPalette right bound).left assignment row
    hlabel (caiFuEvenParitySignature row.ports.length)
    hget rfl (by intro bits; rfl)

/-- The exact scalar law on the same certified numeric code. This
form can be used before attaching any right-only actual resource,
with arbitrary ordered original or appended right rows. -/
theorem caiFuHadamard_boundedCopy_holant_sameCode
    (right : List (Statement.Signature F 2)) (bound : ℕ)
    (code : RawCode)
    (hwell : code.WellFormed
      (Holographic.palette (caiFuHadamardMatrix (F := F))
        (caiFuBoundedCopyPalette right bound))) :
    holant
      (Holographic.palette (caiFuHadamardMatrix (F := F))
        (caiFuBoundedCopyPalette right bound)) code =
      (2 : F) ^ code.left.length *
        holant
          (caiFuBoundedEQcPalette
            (right.map (Holographic.rightSignature
              (caiFuHadamardMatrix (F := F)))) bound) code := by
  let source := Holographic.palette (caiFuHadamardMatrix (F := F))
    (caiFuBoundedCopyPalette right bound)
  let target := caiFuBoundedEQcPalette
    (right.map (Holographic.rightSignature
      (caiFuHadamardMatrix (F := F)))) bound
  have hrow (assignment : Fin code.edgeCount → Fin 2)
      (row : Row code.edgeCount) (hmem : row ∈ code.left) :
      rowValue source.left assignment row =
        2 * rowValue target.left assignment row := by
    obtain ⟨hlabel, harity⟩ := hwell.1 row hmem
    have hindex : (source.left.get ⟨row.label, hlabel⟩).arity =
        row.label := by
      simp [source, Holographic.palette, caiFuBoundedCopyPalette,
        List.get_eq_getElem, List.getElem_map, List.getElem_range,
        Holographic.leftSignature, caiFuCopySignature]
    have hdegreeEq : row.ports.length = row.label := harity.trans hindex
    have hdegree : row.ports.length < bound + 2 := by
      simpa [source, Holographic.palette,
        caiFuBoundedCopyPalette, hdegreeEq] using hlabel
    have hrowSelf : row.mapLabel (fun _ => row.ports.length) = row := by
      cases row
      simp [Row.mapLabel, hdegreeEq]
    rw [← hrowSelf]
    exact (caiFuEQc_hadamardCopy_rowValue right bound code assignment
      row hdegree).trans (congrArg (fun x : F => 2 * x)
        (caiFuEQc_fixed_rowValue
          (right.map (Holographic.rightSignature
            (caiFuHadamardMatrix (F := F)))) bound assignment row
          hdegree)).symm
  unfold holant
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  have hleft :
      (code.left.map (rowValue source.left assignment)).prod =
        (2 : F) ^ code.left.length *
          (code.left.map (rowValue target.left assignment)).prod := by
    calc
      _ = (code.left.map (fun row =>
          (2 : F) * rowValue target.left assignment row)).prod := by
        congr 1
        apply List.map_congr_left
        intro row hmem
        exact hrow assignment row hmem
      _ = _ := by
        rw [List.prod_map_mul]
        simp
  have hright : source.right = target.right := by
    rfl
  change (code.left.map (rowValue source.left assignment)).prod *
      (code.right.map (rowValue source.right assignment)).prod =
    (2 : F) ^ code.left.length *
      ((code.left.map (rowValue target.left assignment)).prod *
        (code.right.map (rowValue target.right assignment)).prod)
  rw [hleft, hright]
  ring

end SymPlGH.Bridge
