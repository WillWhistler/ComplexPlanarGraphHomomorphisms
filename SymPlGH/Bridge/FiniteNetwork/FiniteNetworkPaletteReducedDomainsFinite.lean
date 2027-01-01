module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPaletteReducedDomainsProgram

/-!
# Exact palette interpretation of physical reduced-domain tables

The machine reads literal finite tables. A separate extensional certificate
states that those tables enumerate precisely the locally reduced nonzero
palette tuples. This permits an arbitrary mathematically supplied reduction
predicate without treating it as an executable oracle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Physical port-order tuple support of a signature from the fixed
presentation. The typed assignment witnesses every label bound; the
closed signature reverses the statement's local port order. -/
def FiniteNetworkPaletteTupleSupported
    {d : ℕ} (P : Presentation d)
    (sideLabel : Bool × ℕ) (labels : List ℕ) : Prop :=
  ∃ assignment : Fin labels.length → Fin d,
    labels = List.ofFn (fun port => (assignment port).val) ∧
      closedPaletteSignature P.palette labels.length sideLabel
        assignment ≠ 0

/-- A physical table may represent a supplied reduction predicate only
when its side/label frames and every tuple block are extensionally exact.
Duplicate tuples are excluded because the cup solver treats table rows as
separate variables. -/
structure FiniteNetworkPaletteDomainsExact
    {d : ℕ} (P : Presentation d)
    (Reduced : (Bool × ℕ) → List ℕ → Prop)
    (tables : FiniteNetworkPaletteDomains) : Prop where
  leftCount : tables.1.length = P.palette.left.length
  rightCount : tables.2.length = P.palette.right.length
  noDuplicates : ∀ sideLabel : Bool × ℕ,
    (finiteNetworkPaletteDomainAt tables sideLabel).Nodup
  tableIff : ∀ sideLabel : Bool × ℕ, ∀ labels : List ℕ,
    labels ∈ finiteNetworkPaletteDomainAt tables sideLabel ↔
      FiniteNetworkPaletteTupleSupported P sideLabel labels ∧
        Reduced sideLabel labels

/-- When the finite palette table is fixed outside the input, the same
source-paid writer is polynomial in the official planar-input word alone. -/
noncomputable def finiteNetworkFixedPaletteDomainsProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :
    Program (PlaneInput P) FiniteNetworkReducedDomainsInput
      (planeInputBitEncoding P)
      finiteNetworkReducedDomainsInputEncoding :=
  (finiteNetworkOfficialPaletteDomainsProgram P).comp
    ((Program.identity (planeInputBitEncoding P)).fanout
      (constant (planeInputBitEncoding P)
        finiteNetworkPaletteDomainsEncoding tables))

/-- The fixed palette domains program computes the occurrence domains of the input from the fixed
    tables. -/
@[simp] theorem finiteNetworkFixedPaletteDomainsProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (input : PlaneInput P) :
    (finiteNetworkFixedPaletteDomainsProgram P tables).run input =
      (finiteNetworkOfficialPaletteDomainsProgram P).run
        (input, tables) := by
  simp [finiteNetworkFixedPaletteDomainsProgram]

end SymPlGH.Bridge
