module

public import SymPlGH.Problem.Native.NativeRailQueryValue
public import SymPlGH.Problem.Native.NativeRailPieceAddress

/-!
# Factor the rail query by its original pieces

The product of the mark factors at each shared vertex equals
the separate products of the literal words placed there.
Every repeated row and every repeated label contributes once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPlacement

open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r}

def NativeRailPieceFactor.marksOf (piece : NativeRailPiece) (right : Bool) :=
  if right then NativeRailPiece.markAddresses piece.1.2 piece.2.2.2
  else NativeRailPiece.markAddresses piece.1.1 piece.2.2.1
open NativeRailPieceFactor

/-- One complete marked word at its own addressed colour. -/
def addressedWordWeight {C : Type} {n : ℕ} (fields : List (C → P.field.K)) (assign : Fin n → C)
    (word : ℕ × List ℕ) : P.field.K :=
  if inside : word.1 < n then (word.2.map (markFactor fields (assign ⟨word.1,inside⟩))).prod else 1

private theorem mark_head_factor {C : Type} {n : ℕ} (fields : List (C → P.field.K)) (assign : Fin n → C)
    (word : ℕ × List ℕ) :
    (∏ v : Fin n, if word.1 = v.val then (word.2.map (markFactor fields (assign v))).prod else 1) =
      addressedWordWeight fields assign word := by
  unfold addressedWordWeight
  by_cases inside : word.1 < n
  · rw [dite_eq_left inside]
    refine (Finset.prod_eq_single (⟨word.1,inside⟩ : Fin n) ?_ ?_).trans ?_
    · intro v _ diff
      exact ite_eq_right (fun same => diff (Fin.ext same.symm))
    · simp only [Finset.mem_univ,not_true_eq_false,forall_false]
    · exact ite_eq_left rfl
  · rw [dite_eq_right inside]
    apply Finset.prod_eq_one
    intro v _
    have notSame : word.1 ≠ v.val := fun same => inside (by rw [same]; exact v.isLt)
    exact ite_eq_right notSame

private theorem wordProduct {C : Type} {n : ℕ} (fields : List (C → P.field.K)) (assign : Fin n → C)
    (rows : List (ℕ × List ℕ)) :
    (∏ v : Fin n,
      ((((rows.filter (fun row => row.1 == v.val)).flatMap Prod.snd).map
        (markFactor fields (assign v))).prod)) = (rows.map (addressedWordWeight fields assign)).prod := by
  induction rows with
  | nil => simp
  | cons head tail previous =>
    let one (v : Fin n) := if head.1 = v.val then (head.2.map (markFactor fields (assign v))).prod else 1
    let rest (v : Fin n) := (((tail.filter (fun row => row.1 == v.val)).flatMap Prod.snd).map
      (markFactor fields (assign v))).prod
    calc
      _ = ∏ v, one v * rest v := by
        apply Finset.prod_congr rfl
        intro v _
        by_cases fits : head.1 = v.val <;>
          simp [one,rest,fits,List.flatMap_cons,List.map_append,List.prod_append]
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        change (∏ v, one v) * (∏ v, rest v) = addressedWordWeight fields assign head * _
        rw [mark_head_factor fields assign head,previous]
        rfl

private theorem list_flat_product {A B K : Type} [Monoid K] (items : List A) (read : A → List B) (f : B → K) :
    ((items.flatMap read).map f).prod = (items.map (fun a => ((read a).map f).prod)).prod := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]

/-- A local contribution including every original edge and marked row.
The address fields refer to the whole physical assignment. -/
def pieceWeight (layout : NativeRailPlacement)
    (left : Fin layout.graph.leftVertices → Fin l) (right : Fin layout.graph.rightVertices → Fin r)
    (piece : NativeRailPiece) : P.field.K :=
  (piece.edgeRows.map (edgeFactor (P := P) left right)).prod *
    ((marksOf piece false).map (addressedWordWeight P.leftFields left)).prod *
    ((marksOf piece true).map (addressedWordWeight P.rightFields right)).prod

/-- Regroup the exact public query weight by physical coupon.
This also covers coincident boundary addresses within one piece. -/
theorem assignmentWeight_eq_pieceWeights (layout : NativeRailPlacement)
    (left : Fin layout.graph.leftVertices → Fin l) (right : Fin layout.graph.rightVertices → Fin r) :
    assignmentWeight (P := P) layout left right = (layout.2.map (pieceWeight layout left right)).prod := by
  have onLeft :
      (∏ v : Fin layout.graph.leftVertices, ((layout.marksAt false v.val).map (markFactor P.leftFields (left v))).prod) =
        (layout.2.map fun p => ((marksOf p false).map (addressedWordWeight P.leftFields left)).prod).prod :=
    (wordProduct P.leftFields left (layout.markRows false)).trans (list_flat_product _ _ _)
  have onRight :
      (∏ v : Fin layout.graph.rightVertices, ((layout.marksAt true v.val).map (markFactor P.rightFields (right v))).prod) =
        (layout.2.map fun p => ((marksOf p true).map (addressedWordWeight P.rightFields right)).prod).prod :=
    (wordProduct P.rightFields right (layout.markRows true)).trans (list_flat_product _ _ _)
  unfold assignmentWeight pieceWeight
  rw [onLeft,onRight,List.prod_map_mul,List.prod_map_mul]

end SymPlGH.TwoSorted.NativeRailPlacement
