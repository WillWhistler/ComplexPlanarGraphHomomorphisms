module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualZeroSuffix
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorLastCollar
public import SymPlGH.Bridge.Palette.PaletteVisibleRotation

/-!
# The actual sign cap in Cai–Fu §5.1

An even actual right boundary with opposite values at the empty and
two-occupied words yields the left binary `[1,0,-1]`, up to its
nonzero vacuum coefficient. We physically pin every other port to
zero and turn each surviving wire with the same actual left `EQᶜ₂`
cap. Both turns preserve the ordered table exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {F : Type} [Field F]

/-- The normalized even binary sign table in port order `0,1`. -/
def caiFuBinarySignTable (bits : Fin 2 → Fin 2) : F :=
  if bits 0 = bits 1 then
    if bits 0 = 0 then 1 else -1
  else 0

/-- An actual opposite-shore unit `EQᶜ₂` cap suffices to flip both
right boundary wires without changing their numeric table. The cap
is used twice, once at each ordered terminal. -/
noncomputable def caiFuActualMirrorRightBinary
    (palette : Palette F 2)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => true) := by
  let first : PaletteFormalBoundary palette
      (fun i : Fin 2 => i = 0) :=
    ((right.turnLastByCap cap).rotate).relabelColour (by
      funext i
      fin_cases i <;> decide)
  exact ((first.turnLastByCap cap).rotate).relabelColour (by
    funext i
    fin_cases i <;> decide)

/-- The two physical turns preserve every Boolean table entry. -/
theorem caiFuActualMirrorRightBinary_value
    (palette : Palette F 2)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (hcap : cap.sourceValue =
      fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then (1 : F) else 0) :
    (caiFuActualMirrorRightBinary palette right cap).sourceValue =
      right.sourceValue := by
  let first : PaletteFormalBoundary palette
      (fun i : Fin 2 => i = 0) :=
    ((right.turnLastByCap cap).rotate).relabelColour (by
      funext i
      fin_cases i <;> decide)
  have hfirst : first.sourceValue =
      (rotateBoundaryTensorLinear (F := F) (d := 2) 2)
        right.sourceValue := by
    simp only [first, PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotate]
    rw [PaletteFormalBoundary.sourceValue_turnLastByEqualityCap]
    exact hcap
  change (((first.turnLastByCap cap).rotate).relabelColour _).sourceValue = _
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate,
    PaletteFormalBoundary.sourceValue_turnLastByEqualityCap]
  · rw [hfirst]
    exact rotateBoundaryTensor_iterate_width (F := F) (d := 2) 2
      right.sourceValue
  · exact hcap

/-- Pinning all suffix ports preserves the two selected even entries
and kills both odd entries. The vacuum itself supplies the nonzero
scalar; no numerical normalization is claimed to be an actual gadget. -/
theorem caiFuActualZeroSuffix_signTable
    (palette : Palette F 2) (zeros : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (2 + zeros) => false))
    (pin : CaiFuZeroPinResource palette)
    (scalar : F)
    (hzero : right.sourceValue
      (Fin.append ![(0 : Fin 2), 0]
        (fun _ : Fin zeros => (0 : Fin 2))) = scalar)
    (htwo : right.sourceValue
      (Fin.append ![(1 : Fin 2), 1]
        (fun _ : Fin zeros => (0 : Fin 2))) = -scalar)
    (heven : ∀ bits : Fin (2 + zeros) → Fin 2,
      booleanHammingWeight bits % 2 = 1 →
        right.sourceValue bits = 0) :
    (caiFuActualZeroCapsSuffix palette 1 zeros right pin).sourceValue =
      fun bits => scalar * caiFuBinarySignTable bits := by
  funext bits
  rw [caiFuActualZeroCapsSuffix_value]
  have hbits : bits = ![bits 0, bits 1] := by
    funext i
    fin_cases i <;> rfl
  have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro x
    fin_cases x <;> simp
  have hval0 := hfin (bits 0)
  have hval1 := hfin (bits 1)
  rcases hval0 with h0 | h0 <;> rcases hval1 with h1 | h1
  · have hb : bits = ![(0 : Fin 2), 0] := by
      simpa only [h0, h1] using hbits
    rw [hb]
    simpa [caiFuBinarySignTable] using hzero
  · have hb : bits = ![(0 : Fin 2), 1] := by
      simpa only [h0, h1] using hbits
    rw [hb]
    have hw : booleanHammingWeight
        (Fin.append ![(0 : Fin 2), 1]
          (fun _ : Fin zeros => (0 : Fin 2))) % 2 = 1 := by
      rw [booleanHammingWeight_append_zeros]
      decide
    simpa [caiFuBinarySignTable] using heven _ hw
  · have hb : bits = ![(1 : Fin 2), 0] := by
      simpa only [h0, h1] using hbits
    rw [hb]
    have hw : booleanHammingWeight
        (Fin.append ![(1 : Fin 2), 0]
          (fun _ : Fin zeros => (0 : Fin 2))) % 2 = 1 := by
      rw [booleanHammingWeight_append_zeros]
      decide
    simpa [caiFuBinarySignTable] using heven _ hw
  · have hb : bits = ![(1 : Fin 2), 1] := by
      simpa only [h0, h1] using hbits
    rw [hb]
    simpa [caiFuBinarySignTable] using htwo

/-- The physical sign-cap result used after Cai–Fu's §5.1
arity-reduction step. The source right boundary, zero pin, and left
binary equality collar are all actual palette diagrams. -/
theorem caiFuActualRightEven_signCap_leftBinary
    (palette : Palette F 2) (zeros : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (2 + zeros) => false))
    (pin : CaiFuZeroPinResource palette)
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (hcap : cap.sourceValue =
      fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then (1 : F) else 0)
    (scalar : F) (hscalar : scalar ≠ 0)
    (hzero : right.sourceValue
      (Fin.append ![(0 : Fin 2), 0]
        (fun _ : Fin zeros => (0 : Fin 2))) = scalar)
    (htwo : right.sourceValue
      (Fin.append ![(1 : Fin 2), 1]
        (fun _ : Fin zeros => (0 : Fin 2))) = -scalar)
    (heven : ∀ bits : Fin (2 + zeros) → Fin 2,
      booleanHammingWeight bits % 2 = 1 →
        right.sourceValue bits = 0) :
    ∃ left : PaletteFormalBoundary palette
        (fun _ : Fin 2 => true),
      left.sourceValue =
        (fun bits => scalar * caiFuBinarySignTable bits) ∧ scalar ≠ 0 := by
  refine ⟨caiFuActualMirrorRightBinary palette
      (caiFuActualZeroCapsSuffix palette 1 zeros right pin) cap, ?_, hscalar⟩
  rw [caiFuActualMirrorRightBinary_value palette _ cap hcap]
  exact caiFuActualZeroSuffix_signTable palette zeros right pin
    scalar hzero htwo heven

/-- A named left `EQᶜ₂` parity gate is exactly the unit equality cap
needed by the two physical shore turns. -/
theorem CaiFuEvenParityGateResource.binary_cap_table
    (palette : Palette F 2)
    (gate : CaiFuEvenParityGateResource palette 1) :
    gate.boundary.sourceValue =
      fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then (1 : F) else 0 := by
  funext bits
  have hword :
      Fin.append ![bits 0] (![bits 1] ∘ Fin.revPerm) = bits := by
    funext i
    fin_cases i <;> rfl
  have htable := gate.boundary_table (bits 0) ![bits 1]
  rw [hword] at htable
  have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro x
    fin_cases x <;> simp
  rcases hfin (bits 0) with h0 | h0 <;>
    rcases hfin (bits 1) with h1 | h1
  all_goals simpa [booleanHammingWeight, h0, h1] using htable

/-- Cai–Fu §5.1's sign cap with the named finite-palette `EQᶜ₂`
resource. The conclusion is an actual planar left binary, with the
nonzero source vacuum as its exact scalar. -/
theorem caiFuActualRightEven_signCap_of_EQcTwo
    (palette : Palette F 2) (zeros : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (2 + zeros) => false))
    (pin : CaiFuZeroPinResource palette)
    (gate : CaiFuEvenParityGateResource palette 1)
    (scalar : F) (hscalar : scalar ≠ 0)
    (hzero : right.sourceValue
      (Fin.append ![(0 : Fin 2), 0]
        (fun _ : Fin zeros => (0 : Fin 2))) = scalar)
    (htwo : right.sourceValue
      (Fin.append ![(1 : Fin 2), 1]
        (fun _ : Fin zeros => (0 : Fin 2))) = -scalar)
    (heven : ∀ bits : Fin (2 + zeros) → Fin 2,
      booleanHammingWeight bits % 2 = 1 →
        right.sourceValue bits = 0) :
    ∃ left : PaletteFormalBoundary palette
        (fun _ : Fin 2 => true),
      left.sourceValue =
        (fun bits => scalar * caiFuBinarySignTable bits) ∧ scalar ≠ 0 := by
  exact caiFuActualRightEven_signCap_leftBinary palette zeros right pin
    gate.boundary (gate.binary_cap_table palette)
    scalar hscalar hzero htwo heven

end SymPlGH.Bridge
