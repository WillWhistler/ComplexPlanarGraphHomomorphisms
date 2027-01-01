module

public import SymPlGH.Problem.Native.NativeMarkedFourCycle

/-!
# The marked four-cycle of a weight of the left side (Section 14.6, Lemma 14.18, the mirror)

Two paths in disjoint lanes join two right terminals through a left inner vertex each; the inner vertices carry
mark words of left fields. The two terminals have neutral degree on the right shore.

* `leftMarkedFourCycle` : the gadget, a neutral return of the right side.
* `leftMarkedFourCycle_table` : its value, the product of the two marked two-path reads.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsWeightCycleLeft

open SymPlGH SymPlGH.TwoSorted PlanarHom TwoTerminal
open scoped BigOperators Classical Matrix

abbrev LeftCentre := (PUnit : Type) ⊕ (Empty ⊕ Empty)

abbrev leftPath (a b : ℕ) : TwoTerminal LeftCentre (Fin a ⊕ Fin b) :=
  (TwoTerminal.parallelEdges a).series (TwoTerminal.parallelEdges b)

abbrev leftTypedPath (a b : ℕ) : ShoreTyped (leftPath a b) false false :=
  (ShoreTyped.parallelEdges a false).series (ShoreTyped.parallelEdges b true)

theorem leftPath_terminal_degree (a b : ℕ) (endAt : Bool) :
    (leftPath a b).degree (.inl endAt) = if endAt then b else a := by
  cases endAt
  · simpa [seriesLeft] using degree_seriesLeft (TwoTerminal.parallelEdges a)
      (TwoTerminal.parallelEdges b) (.inl false)
  · simpa [seriesRight] using degree_seriesRight (TwoTerminal.parallelEdges a)
      (TwoTerminal.parallelEdges b) (.inl true)

theorem leftPath_centre_degree (a b : ℕ) :
    (leftPath a b).degree (.inr (.inl PUnit.unit)) = a + b := by
  simpa [seriesLeft] using degree_seriesLeft (TwoTerminal.parallelEdges a)
    (TwoTerminal.parallelEdges b) (.inl true)

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev leftOppositeTable (P : Presentation l r) : Matrix (Fin r) (Fin l) P.field.K :=
  fun j i => P.block i j

/-- **The four-cycle of a left weight**: two mark words of left fields at the two inner (left) vertices of an
outer-cofacial four-cycle with two right terminals. -/
def leftMarkedFourCycle (a b c d : ℕ)
    (first second : List (Fin P.leftFields.length))
    (firstGrade : ((first.map R.left_grade).sum) ≡ a+b [MOD R.leftOrder])
    (secondGrade : ((second.map R.left_grade).sum) ≡ c+d [MOD R.leftOrder])
    (startNeutral : R.rightOrder ∣ a+c) (endNeutral : R.rightOrder ∣ b+d) :
    NativeNeutralReturn P R false where
  Private := LeftCentre ⊕ LeftCentre
  Edges := (Fin a ⊕ Fin b) ⊕ (Fin c ⊕ Fin d)
  privateFinite := inferInstance
  edgeFinite := inferInstance
  graph := (leftPath a b).parallel (leftPath c d)
  typed := (leftTypedPath a b).parallel (leftTypedPath c d)
  planar := (((StripDrawing.parallelEdges a).series (StripDrawing.parallelEdges b)).parallel
    ((StripDrawing.parallelEdges c).series (StripDrawing.parallelEdges d))).planarEdgeGadget
  left := Sum.elim (fun _ => first) (fun _ => second)
  right := fun _ => []
  neutral endAt := by
    rw [degree_parallel_terminal, leftPath_terminal_degree, leftPath_terminal_degree]
    cases endAt
    · exact startNeutral
    · exact endNeutral
  legal := by
    rintro ((p | (empty | empty)) | (p | (empty | empty)))
    · cases p
      change (first.map R.left_grade).sum % R.leftOrder = _
      rw [degree_parallel_left, leftPath_centre_degree]
      exact firstGrade
    · exact empty.elim
    · exact empty.elim
    · cases p
      change (second.map R.left_grade).sum % R.leftOrder = _
      rw [degree_parallel_right, leftPath_centre_degree]
      exact secondGrade
    · exact empty.elim
    · exact empty.elim

theorem leftParallelValue (n : ℕ) (s : Bool) (x y : Fin r ⊕ Fin l) :
    (ShoreTyped.parallelEdges n s).privateMarkedPhysicalSum (leftOppositeTable P) (fun _ _ => 1) x y =
      symmetricShoreTable (leftOppositeTable P) x y ^ n := by
  simp [ShoreTyped.privateMarkedPhysicalSum, TwoTerminal.parallelEdges, TwoTerminal.extend]

theorem leftMarkedPathValue (a b : ℕ) (marks : List (Fin P.leftFields.length)) (x y : Fin r) :
    (leftTypedPath a b).privateMarkedPhysicalSum (leftOppositeTable P)
      (ShoreTyped.privateMarkWeight P (fun _ => marks) (fun _ => [])) (.inl x) (.inl y) =
    ∑ i : Fin l, P.block i x ^ a * gradedProductTable P.leftFields marks i * P.block i y ^ b := by
  let atCentre := ShoreTyped.privateMarkWeight P (fun _ : PUnit => marks) (fun _ => []) PUnit.unit
  have weights : ShoreTyped.privateMarkWeight P (fun _ : LeftCentre => marks) (fun _ => []) =
      Sum.elim (fun _ : PUnit => atCentre) (Sum.elim (fun _ : Empty => fun _ => 1) (fun _ : Empty => fun _ => 1)) := by
    funext i z
    rcases i with (⟨⟩ | (i | i))
    · rfl
    · exact i.elim
    · exact i.elim
  rw [weights]
  unfold leftTypedPath
  rw [ShoreTyped.privateMarkedPhysicalSum_series, Fintype.sum_sum_type]
  simp [leftParallelValue, atCentre, ShoreTyped.privateMarkWeight, gradedProductTable_apply,
    sumColourShore, symmetricShoreTable, forwardShoreTable]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z => P.block i x ^ a * ((marks.map (fun m => P.leftFields.get m i)).prod) * z)
  simpa [leftOppositeTable, symmetricShoreTable, forwardShoreTable] using
    leftParallelValue (P := P) b true (.inr i) (.inl y)

/-- **The value of the four-cycle of a left weight**: the product of the two marked two-path reads. -/
theorem leftMarkedFourCycle_table (a b c d : ℕ)
    (first second : List (Fin P.leftFields.length))
    (firstGrade : ((first.map R.left_grade).sum) ≡ a+b [MOD R.leftOrder])
    (secondGrade : ((second.map R.left_grade).sum) ≡ c+d [MOD R.leftOrder])
    (startNeutral : R.rightOrder ∣ a+c) (endNeutral : R.rightOrder ∣ b+d)
    (x y : Fin r) :
    (leftMarkedFourCycle R a b c d first second firstGrade secondGrade startNeutral endNeutral).table x y =
      (∑ i : Fin l, P.block i x ^ a * gradedProductTable P.leftFields first i * P.block i y ^ b) *
      (∑ i : Fin l, P.block i x ^ c * gradedProductTable P.leftFields second i * P.block i y ^ d) := by
  change ((leftTypedPath a b).parallel (leftTypedPath c d)).privateMarkedPhysicalSum (leftOppositeTable P)
    (ShoreTyped.privateMarkWeight P (Sum.elim (fun _ => first) (fun _ => second)) (fun _ => [])) (.inl x) (.inl y) = _
  have marks : ShoreTyped.privateMarkWeight P (Sum.elim (fun _ : LeftCentre => first) (fun _ : LeftCentre => second))
      (fun _ => []) =
      Sum.elim (ShoreTyped.privateMarkWeight P (fun _ : LeftCentre => first) (fun _ => []))
        (ShoreTyped.privateMarkWeight P (fun _ : LeftCentre => second) (fun _ => [])) := by
    funext i z
    cases i <;> rfl
  rw [marks, ShoreTyped.privateMarkedPhysicalSum_parallel, leftMarkedPathValue, leftMarkedPathValue]

end SymPlGH.Paper.StepsWeightCycleLeft
