module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneUnaryHighArityDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeActualMenuBase
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeFixedCopyMenu
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerActualBinary

/-!
# One-unary high-arity binary consequence

The five-power branch uses five physical positive unary probes; the
remaining non-fourth-root case is the cube-root branch and uses
physical positive unary probes and weighted equality wires. Both
hold at arity three. This module feeds them the
one-unary high-arity descent, yielding a costed actual non-product
binary without adding three named right unaries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A non-product actual right table of arity at least three and one
original projective unary outside the fourth roots give a physically
realized non-product binary and its exact costed substitution query. -/
theorem caiFuBoundedCopy_oneUnary_highArityBinaryQuery
    (P : Presentation 2) (k : ℕ) (omega : P.K)
    (right : CaiFuNamedRightProjectiveUnary
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      omega)
    (homega : omega ≠ 0) (hfour : omega ^ 4 ≠ 1)
    (table : (Fin (3 + k) → Fin 2) → P.K)
    (hsource : table ∈ actualBoundaryValues
      (caiFuBoundedCopyPalette P.palette.right 4)
      (3 + k) (fun _ => false))
    (hnot : ¬ FixedLanguageProductType
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      (caiFuOneTableLanguage table)) :
    CaiFuActualNonproductBinaryQuery
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4)) := by
  let Q := P.withPalette
    (caiFuBoundedCopyPalette P.palette.right 4)
  obtain ⟨ternary, hternary, hternaryNot⟩ :=
    caiFuBoundedCopy_oneUnary_highArityTernary
      P k omega right homega hfour table hsource hnot
  rcases caiFuFivePowers_or_smallRoot omega homega with
    hfive | hone | hminus | hcube | hfourth
  · exact caiFuFivePowerActual_binaryQuery Q ternary omega
      (fun index => right.scalar ^ index.val)
      (fun index => pow_ne_zero _ right.scalar_ne_zero)
      hfive hternary
      (caiFuBoundedCopyFive_actualPowers
        P right.boundary right.scalar omega
        right.boundary_table)
      hternaryNot
  · exact False.elim (hfour (by simp [hone]))
  · have heq : omega ^ 4 = 1 := by rw [hminus]; ring
    exact False.elim (hfour heq)
  · exact caiFuCubeTernaryBase_of_actualMenu
      Q ternary omega hcube hternary hternaryNot
      (caiFuBoundedCopy_cubeProbes
        P right.boundary right.scalar omega
        right.scalar_ne_zero right.boundary_table)
      (caiFuBoundedCopy_cubeWires
        P right.boundary right.scalar omega
        right.scalar_ne_zero right.boundary_table)
  · exfalso
    apply hfour
    calc
      omega ^ 4 = (omega ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hfourth]; ring

/-- A literal named non-product right row supplies the starting
actual boundary. All subsequent probes use the one named unary. -/
theorem caiFuBoundedCopy_namedOneUnary_highArityBinaryQuery
    (P : Presentation 2) (k : ℕ)
    (index : Fin P.palette.right.length)
    (harity : (P.palette.right.get index).arity = 3 + k)
    (omega : P.K)
    (right : CaiFuNamedRightProjectiveUnary
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      omega)
    (homega : omega ≠ 0) (hfour : omega ^ 4 ≠ 1)
    (hnot : ¬ FixedLanguageProductType
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      (caiFuOneTableLanguage
        (fun bits : Fin (3 + k) → Fin 2 =>
          (P.palette.right.get index).table
            (bits ∘ Fin.cast harity)))) :
    CaiFuActualNonproductBinaryQuery
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4)) := by
  exact caiFuBoundedCopy_oneUnary_highArityBinaryQuery P k
    omega right homega hfour
    (fun bits : Fin (3 + k) → Fin 2 =>
      (P.palette.right.get index).table
        (bits ∘ Fin.cast harity))
    (caiFuNamedRightSource_actualBoundaryValues
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      (3 + k) ⟨index.val, index.isLt⟩ (by exact harity))
    hnot

end SymPlGH.Bridge
