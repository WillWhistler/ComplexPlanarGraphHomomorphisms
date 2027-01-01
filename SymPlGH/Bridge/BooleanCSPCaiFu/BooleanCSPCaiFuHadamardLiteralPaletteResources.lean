module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCrossingTables
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46PaidDiagonal
public import SymPlGH.Bridge.Palette.PaletteExtension

/-!
# Literal resources in a Hadamard transformed finite palette

The original named binary parity row is an actual scaled binary
equality after the basis change. A crossing row appended before the
basis change becomes a literal scaled crossing row afterward.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Problem.Holographic

variable {F : Type} [Field F]

/-- A source named left `EQᶜ₂` gives an actual left binary equality
corolla in the transformed palette, at the same numeric label. -/
noncomputable def caiFuHadamardNamedBinaryEquality
    {palette : Palette F 2}
    (gate : CaiFuEvenParityGateResource palette 1) :
    PaletteFormalBoundary
      (Holographic.palette (caiFuHadamardMatrix (F := F)) palette)
      (fun _ : Fin 2 => true) := by
  let transformed := Holographic.palette
    (caiFuHadamardMatrix (F := F)) palette
  let index : Fin transformed.left.length :=
    ⟨gate.label.val, by simp [transformed, Holographic.palette]⟩
  have harity : (transformed.left.get index).arity = 2 := by
    simpa [transformed, Holographic.palette, index] using gate.arityEq
  exact PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    transformed false index 2 harity

/-- The named binary equality built from an even parity gate has value `2` on equal bits and `0`
    otherwise. -/
theorem caiFuHadamardNamedBinaryEquality_value
    {palette : Palette F 2}
    (gate : CaiFuEvenParityGateResource palette 1)
    (bits : Fin 2 → Fin 2) :
    (caiFuHadamardNamedBinaryEquality gate).sourceValue bits =
      if bits 0 = bits 1 then (2 : F) else 0 := by
  let transformed := Holographic.palette
    (caiFuHadamardMatrix (F := F)) palette
  let index : Fin transformed.left.length :=
    ⟨gate.label.val, by simp [transformed, Holographic.palette]⟩
  have harity : (transformed.left.get index).arity = 2 := by
    simpa [transformed, Holographic.palette, index] using gate.arityEq
  have hget : transformed.left.get index =
      Holographic.leftSignature
        (caiFuHadamardMatrix (F := F))
        (palette.left.get gate.label) := by
    let sourceIndex : Fin palette.left.length :=
      ⟨index.val, by simpa [transformed, Holographic.palette]
        using index.isLt⟩
    have hsourceIndex : sourceIndex = gate.label := Fin.ext rfl
    have hmap :
        (palette.left.map (Holographic.leftSignature
          (caiFuHadamardMatrix (F := F)))).get index =
        Holographic.leftSignature (caiFuHadamardMatrix (F := F))
          (palette.left.get sourceIndex) := by
      calc
        _ = (palette.left.map (Holographic.leftSignature
              (caiFuHadamardMatrix (F := F))))[index.val] :=
          List.get_eq_getElem
        _ = Holographic.leftSignature
              (caiFuHadamardMatrix (F := F))
              palette.left[sourceIndex.val] := by
          exact List.getElem_map _
        _ = _ := by rw [List.get_eq_getElem]
    simpa [transformed, Holographic.palette, hsourceIndex] using hmap
  have htable := Holographic.signatureTable_cast_congr
    (transformed.left.get index)
    (Holographic.leftSignature (caiFuHadamardMatrix (F := F))
      (palette.left.get gate.label)) hget harity.symm
      gate.arityEq.symm bits
  calc
    (caiFuHadamardNamedBinaryEquality gate).sourceValue bits =
        (transformed.left.get index).table
          (bits ∘ Fin.cast harity) := by
      exact congrFun
        (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
          transformed false index 2 harity) bits
    _ = (Holographic.leftSignature
          (caiFuHadamardMatrix (F := F))
          (palette.left.get gate.label)).table
            (bits ∘ Fin.cast gate.arityEq) := htable
    _ = 2 * (caiFuCopySignature (F := F) 2).table bits :=
      caiFuHadamard_namedParityTwo_transformedTable gate bits
    _ = _ := by
      have hbits : bits = ![bits 0,bits 1] := by
        funext port
        fin_cases port <;> rfl
      rw [hbits]
      generalize h0 : bits 0 = a
      generalize h1 : bits 1 = b
      fin_cases a <;> fin_cases b <;>
        simp [caiFuCopySignature, funext_iff, Fin.forall_fin_succ]

theorem caiFuHadamardAppendedCrossing_get
    (palette : Palette F 2) :
    ((Holographic.palette (caiFuHadamardMatrix (F := F))
      (palette.extend [] [caiFuSparseCrossingSignature (K := F)])).right.get
      ⟨palette.right.length, by
        simp [Holographic.palette, Palette.extend]⟩) =
      Holographic.rightSignature (caiFuHadamardMatrix (F := F))
        (caiFuSparseCrossingSignature (K := F)) := by
  simp [Holographic.palette, Palette.extend,
    List.get_eq_getElem,
    List.getElem_append_right]

variable [CharZero F]

/-- A literal right crossing appended before the basis change is an
actual four-right corolla afterward. It uses its appended numeric
label, so no open-boundary holographic functor is assumed. -/
noncomputable def caiFuHadamardAppendedCrossing
    (palette : Palette F 2) :
    PaletteFormalBoundary
      (Holographic.palette (caiFuHadamardMatrix (F := F))
        (palette.extend [] [caiFuSparseCrossingSignature (K := F)]))
      (fun _ : Fin 4 => false) := by
  let transformed := Holographic.palette
    (caiFuHadamardMatrix (F := F))
    (palette.extend [] [caiFuSparseCrossingSignature (K := F)])
  let index : Fin transformed.right.length :=
    ⟨palette.right.length, by
      simp [transformed, Holographic.palette, Palette.extend]⟩
  have hget : transformed.right.get index =
      Holographic.rightSignature (caiFuHadamardMatrix (F := F))
        (caiFuSparseCrossingSignature (K := F)) := by
    simpa [transformed, index] using
      caiFuHadamardAppendedCrossing_get palette
  have harity : (transformed.right.get index).arity = 4 := by
    rw [hget]
    rfl
  exact PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    transformed true index 4 harity

/-- The appended crossing has value `4⁻¹` when `bits 0 = bits 2` and `bits 1 = bits 3`, and `0`
    otherwise. -/
theorem caiFuHadamardAppendedCrossing_value
    (palette : Palette F 2)
    (bits : Fin 4 → Fin 2) :
    (caiFuHadamardAppendedCrossing palette).sourceValue bits =
      if bits 0 = bits 2 ∧ bits 1 = bits 3 then
        (4 : F)⁻¹ else 0 := by
  let transformed := Holographic.palette
    (caiFuHadamardMatrix (F := F))
    (palette.extend [] [caiFuSparseCrossingSignature (K := F)])
  let index : Fin transformed.right.length :=
    ⟨palette.right.length, by
      simp [transformed, Holographic.palette, Palette.extend]⟩
  have hget : transformed.right.get index =
      Holographic.rightSignature (caiFuHadamardMatrix (F := F))
        (caiFuSparseCrossingSignature (K := F)) := by
    simpa [transformed, index] using
      caiFuHadamardAppendedCrossing_get palette
  have harity : (transformed.right.get index).arity = 4 := by
    rw [hget]
    rfl
  have htable := Holographic.signatureTable_cast_congr
    (transformed.right.get index)
    (Holographic.rightSignature (caiFuHadamardMatrix (F := F))
      (caiFuSparseCrossingSignature (K := F)))
    hget harity.symm (show 4 =
      (Holographic.rightSignature (caiFuHadamardMatrix (F := F))
        (caiFuSparseCrossingSignature (K := F))).arity from rfl)
    bits
  calc
    (caiFuHadamardAppendedCrossing palette).sourceValue bits =
        (transformed.right.get index).table
          (bits ∘ Fin.cast harity) := by
      exact congrFun
        (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
          transformed true index 4 harity) bits
    _ = (Holographic.rightSignature
          (caiFuHadamardMatrix (F := F))
          (caiFuSparseCrossingSignature (K := F))).table bits := by
      convert htable using 1 <;> rfl
    _ = (4 : F)⁻¹ *
          (caiFuSparseCrossingSignature (K := F)).table bits :=
      caiFuHadamard_rightCrossing_eq_quarter bits
    _ = _ := by
      change (4 : F)⁻¹ * caiFuSparseCrossTopTable 1 bits = _
      rw [caiFuSparseCrossTopTable_one_crossing]
      split_ifs <;> simp

/-- The two old named parity rows and one appended literal crossing
give an actual projective copy in the transformed extended palette.
The crossing, binary collar, and ternary row have exact respective
scales `1/4`, `2`, and `4`. -/
noncomputable def caiFuHadamardAppendedCrossingCopy
    (palette : Palette F 2)
    (eqTwo : CaiFuEvenParityGateResource palette 1)
    (parityThree : CaiFuEvenParityGateResource palette 2) :
    ActualOneStrandCopy
      (Holographic.palette (caiFuHadamardMatrix (F := F))
        (palette.extend [] [caiFuSparseCrossingSignature (K := F)])) := by
  let extra := [caiFuSparseCrossingSignature (K := F)]
  let extended := palette.extend [] extra
  let eqTwo' : CaiFuEvenParityGateResource extended 1 :=
    eqTwo.extendRight extra
  let parityThree' : CaiFuEvenParityGateResource extended 2 :=
    parityThree.extendRight extra
  let crossing := caiFuHadamardAppendedCrossing palette
  let leftEq := caiFuHadamardNamedBinaryEquality eqTwo'
  let crossScale : Fˣ := Units.mk0 (4 : F)⁻¹ (by norm_num)
  let eqScale : Fˣ := Units.mk0 (2 : F) (by norm_num)
  have hcross (bits : Fin 4 → Fin 2) :
      crossing.sourceValue bits =
        if bits 0 = bits 2 ∧ bits 1 = bits 3 then
          (crossScale : F) else 0 := by
    simpa [crossing, crossScale] using
      caiFuHadamardAppendedCrossing_value palette bits
  have heq (bits : Fin 2 → Fin 2) :
      leftEq.sourceValue bits =
        if bits 0 = bits 1 then (eqScale : F) else 0 := by
    simpa [leftEq, eqScale] using
      caiFuHadamardNamedBinaryEquality_value eqTwo' bits
  exact caiFuHadamardActualOneStrandCopyOfCrossing
    parityThree' crossing leftEq crossScale eqScale hcross heq

end SymPlGH.Bridge
