module

public import SymPlGH.Hardness.Sorted.PumpCube
public import SymPlGH.Problem.AdjacentPairGraph
public import SymPlGH.Problem.TypedBoundaryPadding
public import SymPlGH.Statement.Defs
public import SymPlGH.Core.GraphInsertionCharge

/-!
# The native value of a plane network over drawn atoms

The class-level value of a drawing is a typed graph sum over the native
class tables with a unary weight at every private vertex. A physical
vertex of class `c` whose edges carry net charge `n` contributes the
phase moment of its fibre, `Σ_{x ∈ c} phase x ^ n` (Section 28). So the
private weights are the phase moments `phaseMoment (side v) (charge v)`, where
`side v` is the physical tag of the vertex (rows and columns share the
class type, so the side is not read from the class), and a
vertex whose charge is a multiple of the period contributes the fibre
width.

A signature of the atom palette is drawn when, at every block `l`, its
value at the cube colours `x` is the sum over the terminal coordinates
`u` of the weighted typed value, with the ports pinned at the native
colours `lab.symm ((l, x p), u p)`, and the ports are balanced modulo the
period. The atoms `threadedAtomCross H (outerW R O) (outerLo R O l)
(outerCl R O) l` and `threadedAtomPar` of the Pump palette are drawn in
this sense: their row weights are the phase moments of the old rows.

The palette takes values in `Fin k → ℂ`, one coordinate per block.

`CompileIdentity` is the value identity of the planar compiler (Theorem 28.6):
every plane code with at least one edge has a plane typed graph over the
native tables with one exposed vertex, the free root, whose weighted value
with the root at a native colour `c` is a power of the width times the
Holant value at the block of `c`. Each Holant edge becomes an edge with
the label tie `labelTie lab` between the two port vertices; every
component is joined to the root by an edge with the block tie
`blockTie lab`, so all port vertices share the root block. Every private
vertex carries the phase moment of its charge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Pump

open SymPlGH PlanarHom Channel
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The label tie `I_k ⊗ I ⊗ J_a`: equal block and equal cube colour. -/
def labelTie (lab : ι ≃ Lab k e × Fin a) : Matrix ι ι ℂ :=
  fun i j => if (lab i).1 = (lab j).1 then 1 else 0

/-- The block tie `I_k ⊗ J ⊗ J_a`: equal block. -/
def blockTie (lab : ι ≃ Lab k e × Fin a) : Matrix ι ι ℂ :=
  fun i j => if (lab i).1.1 = (lab j).1.1 then 1 else 0

/-- The typed graph sum with pinned exposed vertices and a unary weight
at every private vertex. -/
def typedWeightedValue {I V E C S : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype C]
    (G : MultiGraph (I ⊕ V) E) (W : E → Matrix C C ℂ) (tag : C → S) (sort : I ⊕ V → S)
    (weight : V → C → ℂ) (x : I → C) : ℂ :=
  ∑ f : I ⊕ V → C,
    (if ∀ v, tag (f v) = sort v then 1 else 0) *
      (∏ i, if f (.inl i) = x i then 1 else 0) *
        (∏ v, weight v (f (.inr v))) * ∏ ε, W ε (f (G.src ε)) (f (G.dst ε))

/-- **A drawn signature**: an ordered boundary drawing over the native
tables, with the phase moments of the charges at the private vertices,
whose weighted value, summed over the terminal coordinates, is the
signature at every block. The ports are balanced modulo the period. -/
structure SignatureDrawing (lab : ι ≃ Lab k e × Fin a) {b d : ℕ} {S : Type} (tag : ι → S)
    (tables : Fin b → Matrix ι ι ℂ) (charge : Fin b → ℤ) (period : ℕ)
    (phaseMoment : Fin 2 → ℤ → ι → ℂ) (cube : Fin d ≃ Cube e)
    (σ : SymPlGH.Statement.Signature (Fin k → ℂ) d) where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  graph : MultiGraph (Fin σ.arity ⊕ V) E
  drawing : OrderedBoundaryDrawing graph
  kind : E → Fin b
  sort : Fin σ.arity ⊕ V → S
  side : Fin σ.arity ⊕ V → Fin 2
  portBalanced : ∀ p, (period : ℤ) ∣
    MultiGraph.chargeDivergence graph (fun ε => charge (kind ε)) (.inl p)
  value : ∀ (l : Fin k) (x : Fin σ.arity → Fin d),
    σ.table x l = ∑ u : Fin σ.arity → Fin a,
      typedWeightedValue graph (fun ε => tables (kind ε)) tag sort
        (fun v => phaseMoment (side (.inr v)) (MultiGraph.chargeDivergence graph (fun ε => charge (kind ε)) (.inr v)))
        (fun p => lab.symm ((l, cube (x p)), u p))

attribute [instance] SignatureDrawing.fintypeV SignatureDrawing.fintypeE

end SymPlGH.Hardness.Sorted.Pump
