module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductScopedLocalPacket
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# One odd cyclic quadratic edge as a scoped local packet

The construction evaluates an edge factor `c * θ(x_u,x_v)` for a
homogeneous quadratic phase on a fixed odd-order abelian group. This
file gives the fixed cyclic source case. The two physical ports are
kept in their original order, including a loop `u = v`. The local
support is full; the q/B table is extracted from the fixed field
values of `θ` at the two basis generators.

The source supplies quadraticity of the field phase after embedding.
No group classification or global evaluator is asserted here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical

abbrev N_presentedQuadraticOddCyclicEdgeLocalPacket := natBitEncoding
abbrev U_presentedQuadraticOddCyclicEdgeLocalPacket := unaryNatBitEncoding
abbrev LN_presentedQuadraticOddCyclicEdgeLocalPacket := listBitEncoding N_presentedQuadraticOddCyclicEdgeLocalPacket
abbrev Pair_presentedQuadraticOddCyclicEdgeLocalPacket := prodBitEncoding N_presentedQuadraticOddCyclicEdgeLocalPacket N_presentedQuadraticOddCyclicEdgeLocalPacket
abbrev Row_presentedQuadraticOddCyclicEdgeLocalPacket := prodBitEncoding (listBitEncoding Pair_presentedQuadraticOddCyclicEdgeLocalPacket) N_presentedQuadraticOddCyclicEdgeLocalPacket
abbrev Rows_presentedQuadraticOddCyclicEdgeLocalPacket := listBitEncoding Row_presentedQuadraticOddCyclicEdgeLocalPacket
noncomputable abbrev E_presentedQuadraticOddCyclicEdgeLocalPacket {d : ℕ}
    (P : Presentation d) := P.bitEncoding
noncomputable abbrev EL_presentedQuadraticOddCyclicEdgeLocalPacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (E_presentedQuadraticOddCyclicEdgeLocalPacket P)
noncomputable abbrev ELL_presentedQuadraticOddCyclicEdgeLocalPacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (EL_presentedQuadraticOddCyclicEdgeLocalPacket P)
noncomputable abbrev PresentedQuadraticOddCyclicEdgeLocalPacket.Table {d : ℕ}
    (P : Presentation d) := prodBitEncoding (EL_presentedQuadraticOddCyclicEdgeLocalPacket P) (ELL_presentedQuadraticOddCyclicEdgeLocalPacket P)
open PresentedQuadraticOddCyclicEdgeLocalPacket
noncomputable abbrev PresentedQuadraticOddCyclicEdgeLocalPacket.Meta {d : ℕ}
    (P : Presentation d) := prodBitEncoding (E_presentedQuadraticOddCyclicEdgeLocalPacket P) (Table P)

/-- The two ordered local coordinate generators for a cyclic edge. -/
def oddCyclicEdgeUnit (modulus : ℕ)
    (index : Fin 2) : ZMod modulus × ZMod modulus :=
  if index.val = 0 then (1, 0) else (0, 1)

/-- Fixed unary q values of the two edge-port basis generators. -/
def oddCyclicEdgeLocalPhases
    {d : ℕ} (P : Presentation d) (modulus : ℕ)
    (theta : ZMod modulus × ZMod modulus → P.K) :
    List P.K :=
  List.ofFn fun index : Fin 2 =>
    theta (oddCyclicEdgeUnit modulus index)

/-- Exact fixed-field polarization of the two edge-port generators.
The diagonal entries are included, since even-order phases cannot be
recovered from the off-diagonal cells alone. -/
def oddCyclicEdgeLocalPolarRows
    {d : ℕ} (P : Presentation d) (modulus : ℕ)
    (theta : ZMod modulus × ZMod modulus → P.K) :
    List (List P.K) :=
  List.ofFn fun first : Fin 2 =>
    List.ofFn fun second : Fin 2 =>
      theta (oddCyclicEdgeUnit modulus first +
          oddCyclicEdgeUnit modulus second) /
        (theta (oddCyclicEdgeUnit modulus first) *
          theta (oddCyclicEdgeUnit modulus second))

/-- The source-local packet word for one edge. `width` pays for the
global coordinate table, and both endpoints remain separately in the
ordered scope list even when equal. -/
noncomputable def oddCyclicEdgeScopedSource
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (scalar : P.K)
    (theta : ZMod modulus × ZMod modulus → P.K)
    (width first second : ℕ) :
    FixedProductScopedLocalSource P :=
  (width, ([first, second],
    ([], (scalar,
      (oddCyclicEdgeLocalPhases P modulus theta,
        oddCyclicEdgeLocalPolarRows P modulus theta)))))

/-- Source-paid two-port scope and fixed q/B table, followed by the
checked general scoped packet compiler. The coefficients of `theta`
are construction-time constants of the fixed palette. -/
noncomputable def oddCyclicEdgeLocalPacketProgram
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (scalar : P.K)
    (theta : ZMod modulus × ZMod modulus → P.K) :
    Program (ℕ × (ℕ × ℕ))
      (FixedProductLocalQuadraticPacket P)
      (prodBitEncoding U_presentedQuadraticOddCyclicEdgeLocalPacket Pair_presentedQuadraticOddCyclicEdgeLocalPacket)
      (fixedProductLocalQuadraticPacketEncoding P) := by
  let Input := prodBitEncoding U_presentedQuadraticOddCyclicEdgeLocalPacket Pair_presentedQuadraticOddCyclicEdgeLocalPacket
  let width : Program _ ℕ Input U_presentedQuadraticOddCyclicEdgeLocalPacket :=
    projectFirst U_presentedQuadraticOddCyclicEdgeLocalPacket Pair_presentedQuadraticOddCyclicEdgeLocalPacket
  let endpoints : Program _ (ℕ × ℕ) Input Pair_presentedQuadraticOddCyclicEdgeLocalPacket :=
    projectSecond U_presentedQuadraticOddCyclicEdgeLocalPacket Pair_presentedQuadraticOddCyclicEdgeLocalPacket
  let first : Program _ ℕ Input N_presentedQuadraticOddCyclicEdgeLocalPacket :=
    (projectFirst N_presentedQuadraticOddCyclicEdgeLocalPacket N_presentedQuadraticOddCyclicEdgeLocalPacket).comp endpoints
  let second : Program _ ℕ Input N_presentedQuadraticOddCyclicEdgeLocalPacket :=
    (projectSecond N_presentedQuadraticOddCyclicEdgeLocalPacket N_presentedQuadraticOddCyclicEdgeLocalPacket).comp endpoints
  let scope : Program _ (List ℕ) Input LN_presentedQuadraticOddCyclicEdgeLocalPacket :=
    (consFramedList N_presentedQuadraticOddCyclicEdgeLocalPacket).comp
      (first.fanout
        ((singletonFramedList N_presentedQuadraticOddCyclicEdgeLocalPacket).comp second))
  let rows : Program _
      (List FiniteNetworkCyclicSmith.NumericRow)
      Input Rows_presentedQuadraticOddCyclicEdgeLocalPacket := constant Input Rows_presentedQuadraticOddCyclicEdgeLocalPacket []
  let metadata : Program _
      (P.K × (List P.K × List (List P.K)))
      Input (Meta P) :=
    constant Input (Meta P)
      (scalar,
        (oddCyclicEdgeLocalPhases P modulus theta,
          oddCyclicEdgeLocalPolarRows P modulus theta))
  exact (fixedProductScopedLocalPacketProgram P).comp
    (width.fanout (scope.fanout (rows.fanout metadata)))

/-- The edge packet program computes the local packet of an edge. -/
@[simp] theorem oddCyclicEdgeLocalPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (scalar : P.K)
    (theta : ZMod modulus × ZMod modulus → P.K)
    (width first second : ℕ) :
    (oddCyclicEdgeLocalPacketProgram
        P modulus scalar theta).run
        (width, (first, second)) =
      fixedProductScopedLocalPacket P
        (oddCyclicEdgeScopedSource P modulus scalar
          theta width first second) := by
  simp [oddCyclicEdgeLocalPacketProgram,
    oddCyclicEdgeScopedSource,
    fixedProductScopedLocalPacketProgram_run]

/-- One paid packet per edge in the source's original ordered edge
word. Repeated and loop endpoints are never deduplicated. -/
noncomputable def oddCyclicEdgePacketsProgram
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (scalar : P.K)
    (theta : ZMod modulus × ZMod modulus → P.K) :
    Program (ℕ × List (ℕ × ℕ))
      (List (FixedProductLocalQuadraticPacket P))
      (prodBitEncoding U_presentedQuadraticOddCyclicEdgeLocalPacket (listBitEncoding Pair_presentedQuadraticOddCyclicEdgeLocalPacket))
      (listBitEncoding
        (fixedProductLocalQuadraticPacketEncoding P)) :=
  retainedWordRow
    (oddCyclicEdgeLocalPacketProgram
      P modulus scalar theta)

/-- The edge packets program computes the local packet of each edge. -/
@[simp] theorem oddCyclicEdgePacketsProgram_run
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (scalar : P.K)
    (theta : ZMod modulus × ZMod modulus → P.K)
    (width : ℕ) (edges : List (ℕ × ℕ)) :
    (oddCyclicEdgePacketsProgram
      P modulus scalar theta).run
        (width, edges) =
      edges.map fun edge =>
        (oddCyclicEdgeLocalPacketProgram
          P modulus scalar theta).run
          (width, edge) :=
  rfl

end SymPlGH.Bridge
