module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardTransformedCopyResource
public import SymPlGH.Bridge.Palette.PaletteUniformMiddleCap

/-!
# A scaled crossing capped by scaled equality

Two adjacent right crossing ports can be joined through a left
binary equality. The two remaining ordered right ports carry a
binary equality with the exact product of the source scalars.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Problem
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {palette : Palette F 2}

/-- A scaled crossing capped on the right by scaled equality. -/
noncomputable def caiFuScaledCrossingRightCap
    (crossing : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftEq : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  PaletteFormalBoundary.attachOppositeBinaryCapLast
    2 false crossing leftEq

/-- The scaled crossing cap is diagonal with value the product of the crossing and equality scales. -/
theorem caiFuScaledCrossingRightCap_value
    (crossing : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftEq : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (crossScale eqScale : F)
    (hcross : ∀ bits : Fin 4 → Fin 2,
      crossing.sourceValue bits =
        if bits 0 = bits 2 ∧ bits 1 = bits 3 then crossScale else 0)
    (heq : ∀ bits : Fin 2 → Fin 2,
      leftEq.sourceValue bits =
        if bits 0 = bits 1 then eqScale else 0)
    (u v : Fin 2) :
    (caiFuScaledCrossingRightCap crossing leftEq).sourceValue ![u,v] =
      if u = v then crossScale * eqScale else 0 := by
  rw [caiFuScaledCrossingRightCap,
    PaletteFormalBoundary.sourceValue_attachOppositeBinaryCapLast]
  let term (middle : Fin 2 → Fin 2) :=
    crossing.sourceValue
      (rectangularOperatorAssignment 2 2 middle ![u,v]) *
      leftEq.sourceValue
        (rectangularOperatorAssignment 2 0 Fin.elim0 middle)
  change (∑ middle : Fin 2 → Fin 2, term middle) = _
  have hsum : (∑ middle : Fin 2 → Fin 2, term middle) =
      ∑ a : Fin 2, ∑ b : Fin 2, term ![a,b] := by
    calc
      _ = ∑ pair : Fin 2 × Fin 2,
          term ![pair.1,pair.2] := by
        apply Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
        intro middle
        change term middle = term ![middle 0,middle 1]
        congr 1
        funext port
        fin_cases port <;> rfl
      _ = _ := by rw [Fintype.sum_prod_type]
  rw [hsum]
  have hcrossOrder (a b : Fin 2) :
      rectangularOperatorAssignment 2 2 ![a,b] ![u,v] =
        (![u,v,b,a] : Fin 4 → Fin 2) := by
    funext port
    fin_cases port <;> rfl
  have hcapOrder (a b : Fin 2) :
      rectangularOperatorAssignment 2 0 Fin.elim0 ![a,b] =
        (![a,b] : Fin 2 → Fin 2) := by
    funext port
    fin_cases port <;> rfl
  simp_rw [term, hcrossOrder, hcapOrder, hcross, heq]
  fin_cases u <;> fin_cases v <;>
    simp [Fin.sum_univ_two]

/-- In a Hadamard palette, an actual scaled crossing and an actual
scaled left binary equality provide the right equality cap needed
by the named transformed ternary copy row. The resulting copy scalar
contains all three physical factors. -/
noncomputable def caiFuHadamardActualOneStrandCopyOfCrossing
    [CharZero F]
    {original : Palette F 2}
    (parityThree : CaiFuEvenParityGateResource original 2)
    (crossing : PaletteFormalBoundary
      (Holographic.palette (caiFuHadamardMatrix (F := F)) original)
      (fun _ : Fin 4 => false))
    (leftEq : PaletteFormalBoundary
      (Holographic.palette (caiFuHadamardMatrix (F := F)) original)
      (fun _ : Fin 2 => true))
    (crossScale eqScale : Fˣ)
    (hcross : ∀ bits : Fin 4 → Fin 2,
      crossing.sourceValue bits =
        if bits 0 = bits 2 ∧ bits 1 = bits 3 then
          (crossScale : F) else 0)
    (heq : ∀ bits : Fin 2 → Fin 2,
      leftEq.sourceValue bits =
        if bits 0 = bits 1 then (eqScale : F) else 0) :
    ActualOneStrandCopy
      (Holographic.palette (caiFuHadamardMatrix (F := F)) original) := by
  let rightCap := caiFuScaledCrossingRightCap crossing leftEq
  have hcap : rightCap.sourceValue =
      fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then ((crossScale * eqScale : Fˣ) : F)
        else 0 := by
    funext bits
    have hbits : bits = ![bits 0,bits 1] := by
      funext port
      fin_cases port <;> rfl
    rw [hbits, caiFuScaledCrossingRightCap_value crossing leftEq
      (crossScale : F) (eqScale : F) hcross heq]
    simp
  exact caiFuHadamardActualOneStrandCopyOfRightCap parityThree
    rightCap (crossScale * eqScale) hcap

end SymPlGH.Bridge
