module

public import SymPlGH.Source.Map.MapCanonicalEdgeDarts
public import SymPlGH.Source.NamedEdgeForest

/-!
# Original edge names and the orbit classes they join

The least original dart of a pair names its physical edge. The
canonical edge type distinguishes different edges at the same pair
of vertices or faces. One orbit permutation specifies which of the
two original endpoint systems is being read.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation

variable (code : MapCode)

/-- The edge name of either original dart of a well-formed pair. -/
def checkerboardEdgeName (well : code.WellFormed) (d : Fin code.dartCount) : code.CanonicalEdgeDart :=
  ⟨min d (code.pairing d),by
    by_cases order : d < code.pairing d
    · rw [min_eq_left order.le]
      exact order
    · rw [min_eq_right (le_of_not_gt order),well.2.1 d]
      exact lt_of_le_of_ne (le_of_not_gt order) (well.2.2 d)⟩

/-- The edge name of a dart is the smaller of its number and its mate's. -/
@[simp] theorem checkerboardEdgeName_val (well : code.WellFormed) (d : Fin code.dartCount) :
    (code.checkerboardEdgeName well d).val.val = min d.val (code.pairing d).val := by
  change (min d (code.pairing d)).val = min d.val (code.pairing d).val
  by_cases order : d < code.pairing d
  · rw [min_eq_left order.le,min_eq_left (show d.val ≤ (code.pairing d).val from order.le)]
  · rw [min_eq_right (le_of_not_gt order),min_eq_right
      (show (code.pairing d).val ≤ d.val from le_of_not_gt order)]

/-- A dart and its mate have the same edge name. -/
theorem checkerboardEdgeName_mate (well : code.WellFormed) (d : Fin code.dartCount) :
    code.checkerboardEdgeName well (code.pairing d) = code.checkerboardEdgeName well d := by
  apply Subtype.ext
  apply Fin.ext
  rw [checkerboardEdgeName_val,checkerboardEdgeName_val,well.2.1 d,min_comm]

variable (p : Perm (Fin code.dartCount))

/-- First original orbit incident with the named edge. -/
def checkerboardEdgeSource (edge : code.CanonicalEdgeDart) : OrbitQuotient p := ⟦edge.val⟧

/-- Second original orbit incident with the named edge. -/
def checkerboardEdgeTarget (edge : code.CanonicalEdgeDart) : OrbitQuotient p := ⟦code.pairing edge.val⟧

/-- The two supplied flags give the edge's endpoints in either order. -/
def CheckerboardEdgeEnds (edge : code.CanonicalEdgeDart) (a b : Fin code.dartCount) : Prop :=
  (code.checkerboardEdgeSource p edge = ⟦a⟧ ∧ code.checkerboardEdgeTarget p edge = ⟦b⟧) ∨
    (code.checkerboardEdgeSource p edge = ⟦b⟧ ∧ code.checkerboardEdgeTarget p edge = ⟦a⟧)

/-- The edge named by a dart has the dart and its mate as its ends. -/
theorem checkerboardEdgeName_ends (well : code.WellFormed) (d : Fin code.dartCount) :
    code.CheckerboardEdgeEnds p (code.checkerboardEdgeName well d) d (code.pairing d) := by
  have name : (code.checkerboardEdgeName well d).val = min d (code.pairing d) := rfl
  unfold CheckerboardEdgeEnds checkerboardEdgeSource checkerboardEdgeTarget
  rw [name]
  by_cases order : d < code.pairing d
  · rw [min_eq_left order.le]
    exact Or.inl ⟨rfl,rfl⟩
  · rw [min_eq_right (le_of_not_gt order),well.2.1 d]
    exact Or.inr ⟨rfl,rfl⟩

/-- If the origin map sends pairing to pairing, the edge named by a dart's origin has the origin of
    its mate and the origin as its ends. -/
theorem checkerboardEdgeEnds_mate_first {D : Type*} {S : PermutationSystem D}
    (well : code.WellFormed) (origin : D → Fin code.dartCount)
    (mate : ∀ d, origin (S.right d) = code.pairing (origin d)) (d : D) :
    code.CheckerboardEdgeEnds p (code.checkerboardEdgeName well (origin d)) (origin (S.right d)) (origin d) := by
  rw [mate d]
  exact Or.comm.mp (code.checkerboardEdgeName_ends p well (origin d))

/-- A forest on one set of original orbit classes and its exact
relation to the active classes. -/
structure CheckerboardOrbitForest {D : Type*} (q : Perm D)
    (origin : D → Fin code.dartCount) (selected : Set code.CanonicalEdgeDart) : Prop where
  forest : NamedEdgeForest (code.checkerboardEdgeSource p) (code.checkerboardEdgeTarget p) selected
  reads : ∀ x y, q.SameCycle x y ↔
    NamedEdgeConnected (code.checkerboardEdgeSource p) (code.checkerboardEdgeTarget p) selected
      ⟦origin x⟧ ⟦origin y⟧

/-- The empty selection is an orbit forest for the identity origin. -/
theorem checkerboardOrbitForest_initial : code.CheckerboardOrbitForest p p id ∅ where
  forest := fun _ listed => False.elim listed
  reads x y := by
    have trivial : ∀ u v : OrbitQuotient p,
        NamedEdgeConnected (code.checkerboardEdgeSource p) (code.checkerboardEdgeTarget p) ∅ u v ↔ u = v := by
      intro u v
      constructor
      · apply Relation.eqvGen_le
        rintro _ _ ⟨_,false,_⟩
        exact False.elim false
      · rintro rfl
        exact EqvGen.refl _
    rw [trivial]
    exact ⟨fun same => Quotient.sound same,fun equal => Quotient.exact equal⟩

namespace CheckerboardOrbitForest

variable {code p} {D E : Type*} {q : Perm D} {q' : Perm E}
variable {origin : D → Fin code.dartCount} {selected : Set code.CanonicalEdgeDart}

/-- Renumbering active darts preserves the orbit interpretation. -/
theorem relabel (old : code.CheckerboardOrbitForest p q origin selected) (e : D ≃ E)
    (step : ∀ d, e (q d) = q' (e d)) :
    code.CheckerboardOrbitForest p q' (origin ∘ e.symm) selected where
  forest := old.forest
  reads x y := by
    have same := sameCycle_congr e step (e.symm x) (e.symm y)
    rw [e.apply_symm_apply,e.apply_symm_apply] at same
    exact same.symm.trans (old.reads _ _)

end CheckerboardOrbitForest

/-- One displayed join after old active orbit equality corresponds
exactly to inserting its named original edge. -/
theorem checkerboardEdgeConnected_insert_read {D : Type*} (origin : D → Fin code.dartCount)
    (same : D → D → Prop) [IsEquiv D same] (selected : Set code.CanonicalEdgeDart)
    (reads : ∀ u v, same u v ↔ NamedEdgeConnected (code.checkerboardEdgeSource p)
      (code.checkerboardEdgeTarget p) selected ⟦origin u⟧ ⟦origin v⟧)
    (edge : code.CanonicalEdgeDart) (a b : D)
    (ends : code.CheckerboardEdgeEnds p edge (origin a) (origin b)) (x y : D) :
    EqvGen (fun u v => same u v ∨ u = a ∧ v = b) x y ↔
      NamedEdgeConnected (code.checkerboardEdgeSource p) (code.checkerboardEdgeTarget p)
        (insert edge selected) ⟦origin x⟧ ⟦origin y⟧ := by
  rw [eqvGen_join_iff,namedEdgeConnected_insert]
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · rw [first,second,← reads,← reads,← reads,← reads,← reads]
  · rw [first,second,← reads,← reads,← reads,← reads,← reads]
    tauto

/-- A move whose endpoints have different active orbit classes adds
an edge between different original forest components. -/
theorem checkerboardForest_insert {D : Type*} (origin : D → Fin code.dartCount)
    (same : D → D → Prop) (selected : Set code.CanonicalEdgeDart)
    (reads : ∀ u v, same u v ↔ NamedEdgeConnected (code.checkerboardEdgeSource p)
      (code.checkerboardEdgeTarget p) selected ⟦origin u⟧ ⟦origin v⟧)
    (forest : NamedEdgeForest (code.checkerboardEdgeSource p) (code.checkerboardEdgeTarget p) selected)
    (edge : code.CanonicalEdgeDart) {a b : D} (apart : ¬same a b)
    (ends : code.CheckerboardEdgeEnds p edge (origin a) (origin b)) :
    NamedEdgeForest (code.checkerboardEdgeSource p) (code.checkerboardEdgeTarget p) (insert edge selected) := by
  apply namedEdgeForest_insert _ _ forest
  intro path
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩ <;> rw [first,second] at path
  · exact apart ((reads a b).mpr path)
  · exact apart ((reads a b).mpr (EqvGen.symm _ _ path))

end SymPlGH.Source.MapCode
