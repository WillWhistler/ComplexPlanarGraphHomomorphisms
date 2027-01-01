module

public import SymPlGH.Problem.Native.NativeRailQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedIncidenceNumeric
public import Mathlib.Data.ZMod.Basic

/-!
# Net residue at each identified rail vertex

The legality test adds one local current from every old piece.
A current counts all retained edge incidences and subtracts the
complete mark grades at that physical address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPlacement

open scoped Classical

def atEdge (right : Bool) (address : ℕ) (entry : ℕ × ℕ) : Bool :=
  decide ((if right then entry.2 else entry.1) = address)

def NativeRailCurrent.atMark (right : Bool) (address : ℕ) (piece : NativeRailPiece) : List ℕ :=
  let placed := if right then NativeRailPiece.markAddresses piece.1.2 piece.2.2.2
    else NativeRailPiece.markAddresses piece.1.1 piece.2.2.1
  (placed.filter (fun row => row.1 == address)).flatMap Prod.snd
open NativeRailCurrent

/-- The local degree minus mark grade at a declared seam address.
A piece may contribute zero or several incidences at this address. -/
def localCurrent (order : ℕ) (grade : ℕ → ℕ) (right : Bool) (address : ℕ)
    (piece : NativeRailPiece) : ZMod order :=
  ((piece.edgeRows.filter (atEdge right address)).length : ZMod order) -
    (((atMark right address piece).map grade).sum : ZMod order)

private theorem totalDegree (layout : NativeRailPlacement) (right : Bool) (address : ℕ) :
    (layout.graph.edges.filter (atEdge right address)).length =
      (layout.2.map (fun piece => (piece.edgeRows.filter (atEdge right address)).length)).sum := by
  simp only [graph,List.filter_flatMap,List.length_flatMap]

private theorem totalGrade (layout : NativeRailPlacement) (grade : ℕ → ℕ) (right : Bool) (address : ℕ) :
    ((layout.marksAt right address).map grade).sum =
      (layout.2.map (fun piece => ((atMark right address piece).map grade).sum)).sum := by
  simp only [marksAt,markRows,List.filter_flatMap,List.flatMap_assoc,List.map_flatMap,atMark]
  induction layout.2 with
  | nil => rfl
  | cons head tail ih => simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem sum_sub (pieces : List NativeRailPiece) {A : Type} [AddCommGroup A]
    (first second : NativeRailPiece → A) :
    (pieces.map (fun piece => first piece - second piece)).sum =
      (pieces.map first).sum - (pieces.map second).sum := by
  induction pieces with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    abel

/-- The closed residue law at a rail address is exactly the vanishing
sum of its piece currents. -/
theorem grade_of_balanced (layout : NativeRailPlacement) (order : ℕ) (grade : ℕ → ℕ)
    (right : Bool) (address : ℕ)
    (balanced : (layout.2.map (localCurrent order grade right address)).sum = 0) :
    ((layout.marksAt right address).map grade).sum % order =
      (layout.graph.edges.filter (atEdge right address)).length % order := by
  unfold localCurrent at balanced
  rw [sum_sub] at balanced
  have joined :
      (↑((layout.2.map (fun piece => (piece.edgeRows.filter (atEdge right address)).length)).sum : ℕ) : ZMod order) -
      (↑((layout.2.map (fun piece => ((atMark right address piece).map grade).sum)).sum : ℕ) : ZMod order) = 0 := by
    simpa only [Nat.cast_list_sum,List.map_map,Function.comp_def] using balanced
  rw [← totalDegree,← totalGrade,sub_eq_zero] at joined
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp joined).symm

variable {l r : ℕ} {P : Presentation l r}

/-- Certify the legal query from the plane placement and cancellation
at its actual labelled rail vertices. -/
theorem legal_of_balanced (R : ResiduePalette P) (layout : NativeRailPlacement)
    (plane : ∃ h : layout.graph.Valid, (layout.graph.toGraph h).IsPlane)
    (leftBounds : ∀ row ∈ layout.markRows false, ∀ mark ∈ row.2, mark < P.leftFields.length)
    (rightBounds : ∀ row ∈ layout.markRows true, ∀ mark ∈ row.2, mark < P.rightFields.length)
    (left : ∀ v : Fin layout.graph.leftVertices,
      (layout.2.map (localCurrent R.leftOrder (encodedMarkGrade R.left_grade) false v.val)).sum = 0)
    (right : ∀ v : Fin layout.graph.rightVertices,
      (layout.2.map (localCurrent R.rightOrder (encodedMarkGrade R.right_grade) true v.val)).sum = 0) :
    Legal R layout := by
  refine ⟨plane,leftBounds,rightBounds,?_,?_⟩
  · intro v
    rw [GraphCode.leftDegree_eq_filterLength]
    exact grade_of_balanced layout R.leftOrder (encodedMarkGrade R.left_grade) false v.val (left v)
  · intro v
    rw [GraphCode.rightDegree_eq_filterLength]
    exact grade_of_balanced layout R.rightOrder (encodedMarkGrade R.right_grade) true v.val (right v)

end SymPlGH.TwoSorted.NativeRailPlacement
