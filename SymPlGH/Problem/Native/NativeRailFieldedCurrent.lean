module

public import SymPlGH.Problem.Native.NativeRailPlacedPiece
public import SymPlGH.Problem.Native.NativeRailCurrent
public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent

/-!
# Read a numeric piece current at its original marked vertex

An address selecting one local vertex takes precisely its original
mark word and every incident edge occurrence. An address absent on
that shore contributes zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPlacement

open scoped Classical

private theorem filter_selected_finRange {n : ℕ} (selected : Option (Fin n)) :
    (List.finRange n).filter (fun j => decide (some j = selected)) = selected.toList := by
  cases selected with
  | none => simp
  | some i =>
    have distinct := (List.nodup_finRange n).filter (fun j => decide (some j = some i))
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup distinct (List.nodup_singleton i)).mpr
    intro j
    simp [List.mem_filter,List.mem_finRange]

private theorem addressed_marks {n : ℕ} (address : Fin n → ℕ) (words : Fin n → List ℕ)
    (key : ℕ) (selected : Option (Fin n))
    (locates : ∀ i, address i = key ↔ some i = selected) :
    ((List.ofFn (fun i => (address i,words i))).filter (fun row => row.1 == key)).flatMap Prod.snd =
      selected.elim [] words := by
  rw [List.ofFn_eq_map,List.filter_map]
  have test : ((fun row : ℕ × List ℕ => row.1 == key) ∘ fun i => (address i,words i)) =
      fun i => decide (some i = selected) := by
    funext i
    by_cases here : address i = key
    · simp [here,(locates i).mp here]
    · simp [here,mt (locates i).mpr here]
  rw [test,filter_selected_finRange]
  cases selected <;> simp

private theorem selected_edge_length {B : Type} {n : ℕ} (edges : List B) (endpoint : B → ℕ)
    (index : Fin edges.length → Fin n) (reads : ∀ i, (index i).val = endpoint (edges.get i))
    (address : Fin n → ℕ) (key : ℕ) (selected : Option (Fin n))
    (locates : ∀ i, address i = key ↔ some i = selected) :
    ((List.ofFn (fun i => address (index i))).filter (fun addr => decide (addr = key))).length =
      selected.elim 0 (fun i => (edges.filter (fun e => decide (endpoint e = i.val))).length) := by
  let chosen := fun e : B => decide (some (endpoint e) = selected.map Fin.val)
  have same (i : Fin edges.length) : address (index i) = key ↔ some (endpoint (edges.get i)) = selected.map Fin.val := by
    refine (locates (index i)).trans ?_
    rw [← reads i]
    cases selected with
    | none => simp
    | some wanted =>
      simp only [Option.map_some,Option.some_inj]
      exact ⟨congrArg Fin.val,Fin.ext⟩
  have compared : ((List.ofFn (fun i => address (index i))).filter (fun addr => decide (addr = key))).length =
      ((List.ofFn edges.get).filter chosen).length := by
    simp only [List.ofFn_eq_map,List.filter_map,List.length_map]
    congr 1
    apply List.filter_congr
    intro i _
    change decide (address (index i) = key) = decide (some (endpoint (edges.get i)) = selected.map Fin.val)
    by_cases here : address (index i) = key
    · rw [decide_eq_true here,decide_eq_true ((same i).mp here)]
    · rw [decide_eq_false_iff_not.mpr here,decide_eq_false_iff_not.mpr (mt (same i).mpr here)]
  rw [compared,List.ofFn_get]
  cases selected <;> simp [chosen]

private theorem encoded_marks {n : ℕ} (grade : Fin n → ℕ) (word : List (Fin n)) :
    (word.map Fin.val).map (encodedMarkGrade grade) = word.map grade := by
  rw [List.map_map]
  apply List.map_congr_left
  intro label _
  exact dite_eq_left label.isLt

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (input : FieldedInput P)
    (left : Fin input.graph.val.leftVertices → ℕ) (right : Fin input.graph.val.rightVertices → ℕ)

abbrev NativeRailFieldedCurrent.placed := NativeRailPiece.ofFielded P ((List.ofFn left,List.ofFn right),input)
open NativeRailFieldedCurrent

/-- The numeric left current is the actual current of the unique
addressed old left vertex, or zero when there is no such vertex. -/
theorem localCurrent_ofFielded_left (address : ℕ) (selected : Option (Fin input.graph.val.leftVertices))
    (locates : ∀ i, left i = address ↔ some i = selected) :
    localCurrent R.leftOrder (encodedMarkGrade R.left_grade) false address (placed input left right) =
      selected.elim 0 (fun i => (R.vertexCurrent input (.inl i)).1) := by
  let old := input.graph.val
  let valid := Classical.choose input.graph.property
  let localIndex (e : Fin old.edges.length) : Fin old.leftVertices := ⟨(old.edges.get e).1,(valid e).1⟩
  let mappedPair (e : Fin old.edges.length) := (left (localIndex e),right ⟨(old.edges.get e).2,(valid e).2⟩)
  have copyEdges : (placed input left right).edgeRows = List.ofFn mappedPair :=
    NativeRailPiece.edgeRows_ofFielded P input left right
  have count : (((placed input left right).edgeRows).filter (fun row => decide (row.1 = address))).length =
      selected.elim 0 old.leftDegree := by
    rw [copyEdges]
    have reads := selected_edge_length old.edges Prod.fst localIndex (fun _ => rfl) left address selected locates
    have select : ((List.ofFn mappedPair).filter (fun row => decide (row.1 = address))).length =
        ((List.ofFn (fun i => left (localIndex i))).filter (fun addr => decide (addr = address))).length := by
      simp only [List.ofFn_eq_map,List.filter_map,List.length_map]
      rfl
    rw [select,reads]
    cases selected with
    | none => rfl
    | some i => exact (GraphCode.leftDegree_eq_filterLength old i).symm
  have words :
      ((NativeRailPiece.markAddresses (placed input left right).1.1 (placed input left right).2.2.1).filter
        (fun row => row.1 == address)).flatMap Prod.snd = selected.elim [] (fun j => (input.leftMarks j).map Fin.val) := by
    rw [NativeRailPiece.markAddresses_left_ofFielded]
    exact addressed_marks left (fun j => (input.leftMarks j).map Fin.val) address selected locates
  unfold localCurrent
  change ((↑(((placed input left right).edgeRows).filter (fun row => decide (row.1 = address))).length : ZMod R.leftOrder) -
    ↑((((NativeRailPiece.markAddresses (placed input left right).1.1 (placed input left right).2.2.1).filter
      (fun row => row.1 == address)).flatMap Prod.snd).map (encodedMarkGrade R.left_grade)).sum) = _
  rw [count,words]
  cases selected with
  | none => simp
  | some i => simp only [Option.elim,encoded_marks]; rfl

/-- The identical exact read on the right shore. -/
theorem localCurrent_ofFielded_right (address : ℕ) (selected : Option (Fin input.graph.val.rightVertices))
    (locates : ∀ i, right i = address ↔ some i = selected) :
    localCurrent R.rightOrder (encodedMarkGrade R.right_grade) true address (placed input left right) =
      selected.elim 0 (fun i => (R.vertexCurrent input (.inr i)).2) := by
  let old := input.graph.val
  let valid := Classical.choose input.graph.property
  let localIndex (e : Fin old.edges.length) : Fin old.rightVertices := ⟨(old.edges.get e).2,(valid e).2⟩
  let mappedPair (e : Fin old.edges.length) := (left ⟨(old.edges.get e).1,(valid e).1⟩,right (localIndex e))
  have copyEdges : (placed input left right).edgeRows = List.ofFn mappedPair :=
    NativeRailPiece.edgeRows_ofFielded P input left right
  have count : (((placed input left right).edgeRows).filter (fun row => decide (row.2 = address))).length =
      selected.elim 0 old.rightDegree := by
    rw [copyEdges]
    have reads := selected_edge_length old.edges Prod.snd localIndex (fun _ => rfl) right address selected locates
    have select : ((List.ofFn mappedPair).filter (fun row => decide (row.2 = address))).length =
        ((List.ofFn (fun i => right (localIndex i))).filter (fun addr => decide (addr = address))).length := by
      simp only [List.ofFn_eq_map,List.filter_map,List.length_map]
      rfl
    rw [select,reads]
    cases selected with
    | none => rfl
    | some i => exact (GraphCode.rightDegree_eq_filterLength old i).symm
  have words :
      ((NativeRailPiece.markAddresses (placed input left right).1.2 (placed input left right).2.2.2).filter
        (fun row => row.1 == address)).flatMap Prod.snd = selected.elim [] (fun j => (input.rightMarks j).map Fin.val) := by
    rw [NativeRailPiece.markAddresses_right_ofFielded]
    exact addressed_marks right (fun j => (input.rightMarks j).map Fin.val) address selected locates
  unfold localCurrent
  change ((↑(((placed input left right).edgeRows).filter (fun row => decide (row.2 = address))).length : ZMod R.rightOrder) -
    ↑((((NativeRailPiece.markAddresses (placed input left right).1.2 (placed input left right).2.2.2).filter
      (fun row => row.1 == address)).flatMap Prod.snd).map (encodedMarkGrade R.right_grade)).sum) = _
  rw [count,words]
  cases selected with
  | none => simp
  | some i => simp only [Option.elim,encoded_marks]; rfl

end SymPlGH.TwoSorted.NativeRailPlacement
