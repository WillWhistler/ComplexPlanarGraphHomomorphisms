module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartite
public import Mathlib.Data.Fintype.BigOperators

/-!
# Count directed shore assignments

The directed doubled matrix has one extra shore choice for every
declared isolated vertex. The exact graph-value theorem in the
predecessor module reduces this to counting valid Boolean shore maps.
This module states that count in terms of the source/target incidence
of the public ordered edge list.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- A vertex occurs as the source of a directed edge. -/
def SourceVertex {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) : Prop :=
  ∃ edge ∈ edges, edge.1 = v

/-- Whether `SourceVertex edges v` holds is decidable. -/
instance sourceVertexDecidable {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) :
    Decidable (SourceVertex edges v) := by
  unfold SourceVertex
  infer_instance

/-- A vertex occurs as the target of a directed edge. -/
def TargetVertex {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) : Prop :=
  ∃ edge ∈ edges, edge.2 = v

/-- Whether `TargetVertex edges v` holds is decidable. -/
instance targetVertexDecidable {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) :
    Decidable (TargetVertex edges v) := by
  unfold TargetVertex
  infer_instance

/-- An isolated vertex occurs in neither endpoint column. -/
def IsolatedVertex {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) : Prop :=
  ¬ SourceVertex edges v ∧ ¬ TargetVertex edges v

/-- Whether `IsolatedVertex edges v` holds is decidable. -/
instance isolatedVertexDecidable {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) :
    Decidable (IsolatedVertex edges v) := by
  unfold IsolatedVertex
  infer_instance

/-- Pointwise choices satisfying every edge-incidence constraint. -/
def AllowedSide {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) : Type :=
  {bit : Bool //
    (SourceVertex edges v → bit = false) ∧
    (TargetVertex edges v → bit = true)}

/-- `AllowedSide edges v` is finite. -/
noncomputable instance allowedSideFintype {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) :
    Fintype (AllowedSide edges v) := by
  classical
  unfold AllowedSide
  infer_instance

end SymPlGH.Problem.GraphMatrix
