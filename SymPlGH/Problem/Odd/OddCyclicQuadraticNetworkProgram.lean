module

public import SymPlGH.Problem.Odd.OddCyclicQuadraticEdgePackets
public import SymPlGH.Bridge.Presented.PresentedQuadraticHomogeneousFourierEdgeSource
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Paid fixed-cyclic quadratic graph network

One original edge occurrence contributes one full-support scoped
quadratic packet. The declared vertex count is retained separately,
including isolated vertices. No odd-order simplification is used by
the general fixed-group backend.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- The exact field with an unused fixed-size colour palette, for
computing source graph sums with the general packet evaluator. -/
def ExactFieldPresentation.cyclicNetworkCodecPresentation
    (field : ExactFieldPresentation) (colours : ℕ) :
    SymPlGH.Statement.Presentation colours where
  K := field.K
  field := field.field
  algebra := field.algebra
  dimension := field.dimension
  coordinates := field.coordinates
  intoQbar := field.intoQbar
  palette := ⟨[], []⟩

end PlanarCounting.Statement

namespace SymPlGH.Medial

open PlanarCounting.Statement
open SymPlGH SymPlGH.Statement SymPlGH.Bridge
open SymPlGH.Core SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

/-- The fixed cyclic colour basis in one product coordinate. -/
def oddCyclicOneFactorBasis (modulus : ℕ)
    (hmod : 0 < modulus) :
    Fin modulus ≃ (Fin 1 → ZMod modulus) := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hmod⟩
  exact (ZMod.finEquiv modulus).toEquiv.trans
    (Equiv.funUnique (Fin 1) (ZMod modulus)).symm

/-- The one-factor basis reads the colour as a residue. -/
@[simp] theorem oddCyclicOneFactorBasis_apply_zero
    (modulus : ℕ) [NeZero modulus]
    (hmod : 0 < modulus)
    (colour : Fin modulus) :
    oddCyclicOneFactorBasis modulus hmod colour (0 : Fin 1) =
      (ZMod.finEquiv modulus) colour := by
  unfold oddCyclicOneFactorBasis
  rfl

/-- Print the original ordered edge packets with one cyclic
coordinate per declared graph vertex. -/
noncomputable def oddCyclicQuadraticNetworkProgram
    (modulus : ℕ) {d : ℕ}
    (Q : SymPlGH.Statement.Presentation d)
    (scalar : Q.K)
    (theta : ZMod modulus × ZMod modulus → Q.K) :
    Program GraphCode (FixedProductLocalQuadraticNetworkWord Q)
      isingGraphNumericEncoding
      (fixedProductLocalQuadraticNetworkEncoding Q) := by
  let count : Program GraphCode ℕ
      isingGraphNumericEncoding unaryNatBitEncoding :=
    numericIsingGraphVertexCountProgram
  let packets := oddCyclicGraphLocalPacketsProgram
    Q modulus scalar theta
  exact count.fanout (count.fanout packets)

/-- The network program returns the vertex count, the width and the local packets. -/
@[simp] theorem oddCyclicQuadraticNetworkProgram_run
    (modulus : ℕ) {d : ℕ}
    (Q : SymPlGH.Statement.Presentation d)
    (scalar : Q.K)
    (theta : ZMod modulus × ZMod modulus → Q.K)
    (graph : GraphCode) :
    (oddCyclicQuadraticNetworkProgram
      modulus Q scalar theta).run graph =
        (graph.vertices, (graph.vertices,
          (oddCyclicGraphLocalPacketsProgram
            Q modulus scalar theta).run graph)) := by
  rfl

end SymPlGH.Medial
