module

public import SymPlGH.Problem.PoweredColumnCycle
public import SymPlGH.Problem.Native.NativeNeutralSeries
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductWordWitness

/-!
# The marked four-cycle with independent bundle sizes

Two paths occupy disjoint lanes. Each path retains its original
mark word at the private vertex. The two terminals have neutral
degree on their common shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom TwoTerminal
open scoped BigOperators Classical Matrix

abbrev PathCentre := (PUnit : Type) ⊕ (Empty ⊕ Empty)

abbrev NativeMarkedFourCycle.path (a b : ℕ) : TwoTerminal PathCentre (Fin a ⊕ Fin b) :=
  (TwoTerminal.parallelEdges a).series (TwoTerminal.parallelEdges b)
open NativeMarkedFourCycle

abbrev typedPath (a b : ℕ) : ShoreTyped (path a b) true true :=
  (ShoreTyped.parallelEdges a true).series (ShoreTyped.parallelEdges b false)

theorem path_terminal_degree (a b : ℕ) (endAt : Bool) :
    (path a b).degree (.inl endAt) = if endAt then b else a := by
  cases endAt
  · simpa [seriesLeft] using degree_seriesLeft (TwoTerminal.parallelEdges a)
      (TwoTerminal.parallelEdges b) (.inl false)
  · simpa [seriesRight] using degree_seriesRight (TwoTerminal.parallelEdges a)
      (TwoTerminal.parallelEdges b) (.inl true)

theorem path_centre_degree (a b : ℕ) :
    (path a b).degree (.inr (.inl PUnit.unit)) = a + b := by
  simpa [seriesLeft] using degree_seriesLeft (TwoTerminal.parallelEdges a)
    (TwoTerminal.parallelEdges b) (.inl true)

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev oppositeTable (P : Presentation l r) : Matrix (Fin r) (Fin l) P.field.K :=
  fun j i => P.block i j

/-- Install two mark words on the opposite shore of an outer-cofacial
four-cycle. The only grade conditions are the two junction residues
and the two total terminal degrees. -/
def nativeMarkedFourCycle (a b c d : ℕ)
    (first second : List (Fin P.rightFields.length))
    (firstGrade : ((first.map R.right_grade).sum) ≡ a+b [MOD R.rightOrder])
    (secondGrade : ((second.map R.right_grade).sum) ≡ c+d [MOD R.rightOrder])
    (startNeutral : R.leftOrder ∣ a+c) (endNeutral : R.leftOrder ∣ b+d) :
    NativeNeutralReturn P R true where
  Private := PathCentre ⊕ PathCentre
  Edges := (Fin a ⊕ Fin b) ⊕ (Fin c ⊕ Fin d)
  privateFinite := inferInstance
  edgeFinite := inferInstance
  graph := (path a b).parallel (path c d)
  typed := (typedPath a b).parallel (typedPath c d)
  planar := (((StripDrawing.parallelEdges a).series (StripDrawing.parallelEdges b)).parallel
    ((StripDrawing.parallelEdges c).series (StripDrawing.parallelEdges d))).planarEdgeGadget
  left := fun _ => []
  right := Sum.elim (fun _ => first) (fun _ => second)
  neutral endAt := by
    rw [degree_parallel_terminal, path_terminal_degree, path_terminal_degree]
    cases endAt
    · exact startNeutral
    · exact endNeutral
  legal := by
    rintro ((p | (empty | empty)) | (p | (empty | empty)))
    · cases p
      change (first.map R.right_grade).sum % R.rightOrder = _
      rw [degree_parallel_left, path_centre_degree]
      exact firstGrade
    · exact empty.elim
    · exact empty.elim
    · cases p
      change (second.map R.right_grade).sum % R.rightOrder = _
      rw [degree_parallel_right, path_centre_degree]
      exact secondGrade
    · exact empty.elim
    · exact empty.elim

private theorem parallel_value (n : ℕ) (s : Bool) (x y : Fin r ⊕ Fin l) :
    (ShoreTyped.parallelEdges n s).privateMarkedPhysicalSum (oppositeTable P) (fun _ _ => 1) x y =
      symmetricShoreTable (oppositeTable P) x y ^ n := by
  simp [ShoreTyped.privateMarkedPhysicalSum, TwoTerminal.parallelEdges, TwoTerminal.extend]

private theorem marked_path_value (a b : ℕ) (marks : List (Fin P.rightFields.length)) (x y : Fin l) :
    (typedPath a b).privateMarkedPhysicalSum (oppositeTable P)
      (ShoreTyped.privateMarkWeight P (fun _ => []) (fun _ => marks)) (.inr x) (.inr y) =
    ∑ j : Fin r, P.block x j ^ a * gradedProductTable P.rightFields marks j * P.block y j ^ b := by
  let atCentre := ShoreTyped.privateMarkWeight P (fun _ : PUnit => []) (fun _ => marks) PUnit.unit
  have weights : ShoreTyped.privateMarkWeight P (fun _ : PathCentre => []) (fun _ => marks) =
      Sum.elim (fun _ : PUnit => atCentre) (Sum.elim (fun _ : Empty => fun _ => 1) (fun _ : Empty => fun _ => 1)) := by
    funext i z
    rcases i with (⟨⟩ | (i | i))
    · rfl
    · exact i.elim
    · exact i.elim
  rw [weights]
  unfold typedPath
  first | rw [ShoreTyped.privateMarkedPhysicalSum_series, Fintype.sum_sum_type] | (dsimp only; rw [ShoreTyped.privateMarkedPhysicalSum_series, Fintype.sum_sum_type])
  simp [parallel_value, atCentre, ShoreTyped.privateMarkWeight, gradedProductTable_apply,
    sumColourShore, symmetricShoreTable, forwardShoreTable]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z => P.block x j ^ a * ((marks.map (fun m => P.rightFields.get m j)).prod) * z)
  simpa [oppositeTable, symmetricShoreTable, forwardShoreTable] using
    parallel_value (P := P) b false (.inl j) (.inr y)

/-- The value is the product of the two independently marked
two-path reads, in the original exact coefficient field. -/
theorem nativeMarkedFourCycle_table (a b c d : ℕ)
    (first second : List (Fin P.rightFields.length))
    (firstGrade : ((first.map R.right_grade).sum) ≡ a+b [MOD R.rightOrder])
    (secondGrade : ((second.map R.right_grade).sum) ≡ c+d [MOD R.rightOrder])
    (startNeutral : R.leftOrder ∣ a+c) (endNeutral : R.leftOrder ∣ b+d)
    (x y : Fin l) :
    (nativeMarkedFourCycle R a b c d first second firstGrade secondGrade startNeutral endNeutral).table x y =
      (∑ j : Fin r, P.block x j ^ a * gradedProductTable P.rightFields first j * P.block y j ^ b) *
      (∑ j : Fin r, P.block x j ^ c * gradedProductTable P.rightFields second j * P.block y j ^ d) := by
  change ((typedPath a b).parallel (typedPath c d)).privateMarkedPhysicalSum (oppositeTable P)
    (ShoreTyped.privateMarkWeight P (fun _ => []) (Sum.elim (fun _ => first) (fun _ => second))) (.inr x) (.inr y) = _
  have marks : ShoreTyped.privateMarkWeight P (fun _ : PathCentre ⊕ PathCentre => [])
      (Sum.elim (fun _ => first) (fun _ => second)) =
      Sum.elim (ShoreTyped.privateMarkWeight P (fun _ : PathCentre => []) (fun _ => first))
        (ShoreTyped.privateMarkWeight P (fun _ : PathCentre => []) (fun _ => second)) := by
    funext i z
    cases i <;> rfl
  rw [marks, ShoreTyped.privateMarkedPhysicalSum_parallel, marked_path_value, marked_path_value]

end SymPlGH.TwoSorted
