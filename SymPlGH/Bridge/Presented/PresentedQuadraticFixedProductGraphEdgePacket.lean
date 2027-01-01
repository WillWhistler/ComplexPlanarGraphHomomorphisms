module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkFixedProductGraphEdgeScope
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductScopedLocalPacket

/-!
# Paid arbitrary fixed-product graph edge packet

The full-support edge source supplies one fixed q/B table on the
`2 * factorCount` ordered local coordinates. The program prints the
physical endpoint-factor scope and substitutes that table into the
global common-modulus word, including a loop's repeated block.

The source must separately prove that its fixed local q/B table
extends the edge phase from the encoded subgroup of the common
modulus. This is a genuine fixed-field issue for mixed cyclic orders;
the program makes no extension or root-existence assertion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_presentedQuadraticFixedProductGraphEdgePacket := natBitEncoding
abbrev U_presentedQuadraticFixedProductGraphEdgePacket := unaryNatBitEncoding
abbrev LN_presentedQuadraticFixedProductGraphEdgePacket := listBitEncoding N_presentedQuadraticFixedProductGraphEdgePacket
abbrev Pair_presentedQuadraticFixedProductGraphEdgePacket := prodBitEncoding N_presentedQuadraticFixedProductGraphEdgePacket N_presentedQuadraticFixedProductGraphEdgePacket
abbrev Row_presentedQuadraticFixedProductGraphEdgePacket := prodBitEncoding (listBitEncoding Pair_presentedQuadraticFixedProductGraphEdgePacket) N_presentedQuadraticFixedProductGraphEdgePacket
abbrev Rows_presentedQuadraticFixedProductGraphEdgePacket := listBitEncoding Row_presentedQuadraticFixedProductGraphEdgePacket
noncomputable abbrev E_presentedQuadraticFixedProductGraphEdgePacket {d : ℕ}
    (P : Presentation d) := P.bitEncoding
noncomputable abbrev EL_presentedQuadraticFixedProductGraphEdgePacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (E_presentedQuadraticFixedProductGraphEdgePacket P)
noncomputable abbrev ELL_presentedQuadraticFixedProductGraphEdgePacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (EL_presentedQuadraticFixedProductGraphEdgePacket P)
noncomputable abbrev PresentedQuadraticFixedProductGraphEdgePacket.Meta {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (E_presentedQuadraticFixedProductGraphEdgePacket P) (prodBitEncoding (EL_presentedQuadraticFixedProductGraphEdgePacket P) (ELL_presentedQuadraticFixedProductGraphEdgePacket P))
open PresentedQuadraticFixedProductGraphEdgePacket

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- The semantic source word for one full-support graph edge. -/
noncomputable def graphEdgeScopedSource
    {d : ℕ} (P : Presentation d)
    (scalar : P.K) (phases : List P.K)
    (polarRows : List (List P.K))
    (width first second : ℕ) :
    FixedProductScopedLocalSource P :=
  (width, (C.graphEdgeFactorScope first second,
    ([], (scalar, (phases, polarRows)))))

/-- A standard-TM2 prints the full-support fixed q/B edge packet
from the unary-paid global width and two physical endpoint indices. -/
noncomputable def graphEdgeScopedPacketProgram
    {d : ℕ} (P : Presentation d)
    (scalar : P.K) (phases : List P.K)
    (polarRows : List (List P.K)) :
    Program (ℕ × (ℕ × ℕ))
      (FixedProductLocalQuadraticPacket P)
      (prodBitEncoding U_presentedQuadraticFixedProductGraphEdgePacket Pair_presentedQuadraticFixedProductGraphEdgePacket)
      (fixedProductLocalQuadraticPacketEncoding P) := by
  let Input := prodBitEncoding U_presentedQuadraticFixedProductGraphEdgePacket Pair_presentedQuadraticFixedProductGraphEdgePacket
  let width : Program _ ℕ Input U_presentedQuadraticFixedProductGraphEdgePacket :=
    projectFirst U_presentedQuadraticFixedProductGraphEdgePacket Pair_presentedQuadraticFixedProductGraphEdgePacket
  let endpoints : Program _ (ℕ × ℕ) Input Pair_presentedQuadraticFixedProductGraphEdgePacket :=
    projectSecond U_presentedQuadraticFixedProductGraphEdgePacket Pair_presentedQuadraticFixedProductGraphEdgePacket
  let scope : Program _ (List ℕ) Input LN_presentedQuadraticFixedProductGraphEdgePacket :=
    C.graphEdgeFactorScopeProgram.comp endpoints
  let rows : Program _
      (List FiniteNetworkCyclicSmith.NumericRow)
      Input Rows_presentedQuadraticFixedProductGraphEdgePacket :=
    constant Input Rows_presentedQuadraticFixedProductGraphEdgePacket []
  let metadata : Program _
      (P.K × (List P.K × List (List P.K)))
      Input (Meta P) :=
    constant Input (Meta P)
      (scalar, (phases, polarRows))
  exact (fixedProductScopedLocalPacketProgram P).comp
    (width.fanout (scope.fanout (rows.fanout metadata)))

/-- The graph edge packet program writes the scoped packet of a graph edge. -/
@[simp] theorem graphEdgeScopedPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (scalar : P.K) (phases : List P.K)
    (polarRows : List (List P.K))
    (width first second : ℕ) :
    (C.graphEdgeScopedPacketProgram
      P scalar phases polarRows).run
        (width, (first, second)) =
      fixedProductScopedLocalPacket P
        (C.graphEdgeScopedSource P scalar phases polarRows
          width first second) := by
  simp [graphEdgeScopedPacketProgram,
    graphEdgeScopedSource]

end FixedAffineProductPresentation

end SymPlGH.Bridge
