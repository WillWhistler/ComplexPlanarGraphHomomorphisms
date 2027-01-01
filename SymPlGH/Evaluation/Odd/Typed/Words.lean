module

public import SymPlGH.Evaluation.Odd.Typed.ThetaWire
public import SymPlGH.Decision.Spaces.Diagram
public import SymPlGH.Problem.Marked.MarkedRectangularParallel
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Typed words of a residue palette and the matrices of its marked operators

Lemma 15.6 (the charge objects `V_(s,u)` of the cyclic palette, one for each shore `s` and current `u`; actual
tensors; the actual class: gadgets with their adjoints, composed and placed side by side).

A letter is a shore with a port current. A bracketed word of letters is read as its flat
sequence of letters (`flat`), whose shores and currents are the boundary words of marked
operators. The coordinates of a word are its colour tuples (`tuple`), each colour read on the
shore of its letter (`colours`). The complex matrix of a marked operator between two words
(`readTable`) is its table at typed colours, read by a ring map into `ℂ`.

The matrix facts: the matrix of a serial composite is the product of the matrices (`readTable_series`),
the matrix of a parallel product is their Kronecker product (`readTable_parallel`), and the
matrix of the placed adjoint is the conjugate transpose (`readTable_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word
open scoped BigOperators Kronecker Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- A letter: a shore and a port current. -/
abbrev Letter := Bool × R.PortCurrent

variable {R}

/-- The number of letters of a word. -/
def len : Word (Letter R) → ℕ
  | .empty => 0
  | .letter _ => 1
  | .tensor X Y => len X + len Y

/-- The flat sequence of letters of a word. -/
def flat : (W : Word (Letter R)) → Fin (len W) → Letter R
  | .empty => Fin.elim0
  | .letter a => fun _ => a
  | .tensor X Y => Fin.append (flat X) (flat Y)

/-- The shore word of a word. -/
def shores (W : Word (Letter R)) : Fin (len W) → Bool := fun j => (flat W j).1

/-- The current word of a word. -/
def currents (W : Word (Letter R)) : Fin (len W) → R.PortCurrent := fun j => (flat W j).2

variable (q) in
/-- The coordinates of a word as colour tuples. -/
def tuple : (W : Word (Letter R)) → Index (fun _ => q) W ≃ (Fin (len W) → Fin q)
  | .empty => @Equiv.ofUnique _ (Fin 0 → Fin q) _ (Pi.uniqueOfIsEmpty _)
  | .letter _ => (Equiv.funUnique (Fin 1) (Fin q)).symm
  | .tensor X Y => ((tuple X).prodCongr (tuple Y)).trans (Fin.appendEquiv _ _)

/-- The typed colours of a coordinate of a word. -/
def colours (W : Word (Letter R)) (i : Index (fun _ => q) W) : Fin (len W) → Fin q ⊕ Fin q :=
  fun j => shoreColour (shores W j) (tuple q W i j)

/-- The shore of a shore colour is the shore. -/
theorem shoreSide_shoreColour (s : Bool) (x : Fin q) : shoreSide (shoreColour s x) = s := by
  cases s <;> rfl

/-- The colour inside a typed colour. -/
def unshore : Fin q ⊕ Fin q → Fin q := Sum.elim id id

/-- Forgetting the shore of a shore colour recovers the colour. -/
theorem unshore_shoreColour (s : Bool) (x : Fin q) : unshore (shoreColour s x) = x := by
  cases s <;> rfl

/-- A shore colour is determined by its shore and its underlying colour. -/
theorem shoreColour_unshore (c : Fin q ⊕ Fin q) : shoreColour (shoreSide c) (unshore c) = c := by
  cases c <;> rfl

/-- The colours of a typed word have the shores of its letters. -/
theorem colours_typed (W : Word (Letter R)) (i : Index (fun _ => q) W) (j : Fin (len W)) :
    shoreSide (colours W i j) = shores W j := shoreSide_shoreColour _ _

/-- The colour map of a typed word is injective. -/
theorem colours_injective (W : Word (Letter R)) : Function.Injective (colours (q := q) W) := by
  intro i i' h
  apply (tuple q W).injective
  funext j
  have := congrArg unshore (congrFun h j)
  simpa only [colours, unshore_shoreColour] using this

/-- Every typed colour tuple is the colour tuple of a coordinate. -/
theorem exists_colours (W : Word (Letter R)) (z : Fin (len W) → Fin q ⊕ Fin q)
    (typed : ∀ j, shoreSide (z j) = shores W j) : ∃ i, colours W i = z := by
  refine ⟨(tuple q W).symm (fun j => unshore (z j)), ?_⟩
  funext j
  simp only [colours, Equiv.apply_symm_apply]
  rw [← typed j, shoreColour_unshore]

/-- A marked operator between two words. -/
abbrev Op (X Y : Word (Letter R)) :=
  MarkedRectangularOperator R (shores X) (shores Y) (currents X) (currents Y)

/-- The complex matrix of a marked operator at typed colours. -/
def readTable (emb : P.field.K →+* ℂ) {X Y : Word (Letter R)} (G : Op X Y) : Mat (fun _ => q) X Y :=
  fun y x => emb (G.table (colours Y y) (colours X x))

/-- A sum over all colour tuples of a word of a function vanishing off the typed tuples is the
sum over the coordinates. -/
theorem sum_typed {M : Type*} [AddCommMonoid M] (W : Word (Letter R))
    (f : (Fin (len W) → Fin q ⊕ Fin q) → M)
    (zero : ∀ z, ¬ (∀ j, shoreSide (z j) = shores W j) → f z = 0) :
    ∑ z, f z = ∑ i : Index (fun _ => q) W, f (colours W i) := by
  classical
  rw [← Finset.sum_image (fun i _ j _ h => colours_injective W h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ notIn
  apply zero
  intro typed
  obtain ⟨i, rfl⟩ := exists_colours W z typed
  exact notIn (Finset.mem_image_of_mem _ (Finset.mem_univ i))

variable (emb : P.field.K →+* ℂ)

/-- **Serial composition** is the product of the matrices. -/
theorem readTable_series {X Y Z : Word (Letter R)} (G : Op X Y) (H : Op Y Z) :
    readTable emb (G.series H) = readTable emb H * readTable emb G := by
  funext z x
  simp only [readTable, MarkedRectangularOperator.table_series, Matrix.mul_apply, map_sum, map_mul]
  apply sum_typed Y (fun c => emb (H.table (colours Z z) c) * emb (G.table c (colours X x)))
  intro c wrong
  rw [table_eq_zero_of_untyped R G _ c (fun hh => wrong hh.2), map_zero, mul_zero]

/-- The letters of a tensor word are appended. -/
theorem flat_tensor (X Y : Word (Letter R)) : flat (.tensor X Y) = Fin.append (flat X) (flat Y) := rfl

/-- The shores of a tensor word are appended. -/
theorem shores_tensor (X Y : Word (Letter R)) :
    shores (.tensor X Y) = Fin.append (shores X) (shores Y) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;>
    simp [shores, flat_tensor, Fin.append_left, Fin.append_right]

/-- The currents of a tensor word are appended. -/
theorem currents_tensor (X Y : Word (Letter R)) :
    currents (.tensor X Y) = Fin.append (currents X) (currents Y) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;>
    simp [currents, flat_tensor, Fin.append_left, Fin.append_right]

/-- The colours of a tensor index are appended. -/
theorem colours_tensor (X Y : Word (Letter R)) (i : Index (fun _ => q) X) (i' : Index (fun _ => q) Y) :
    colours (.tensor X Y) ((i, i') : Index (fun _ => q) (.tensor X Y)) =
      Fin.append (colours X i) (colours Y i') := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · change shoreColour (Fin.append (flat X) (flat Y) (Fin.castAdd _ a)).1
      (Fin.append (tuple q X i) (tuple q Y i') (Fin.castAdd _ a)) = _
    rw [Fin.append_left, Fin.append_left, Fin.append_left]
    rfl
  · change shoreColour (Fin.append (flat X) (flat Y) (Fin.natAdd _ b)).1
      (Fin.append (tuple q X i) (tuple q Y i') (Fin.natAdd _ b)) = _
    rw [Fin.append_right, Fin.append_right, Fin.append_right]
    rfl

/-- The parallel product of two marked operators between words. -/
def tensorOp {X Y X' Y' : Word (Letter R)} (G : Op X Y) (H : Op X' Y') : Op (.tensor X X') (.tensor Y Y') :=
  (G.parallel H).castWordsAndCurrents (shores_tensor X X').symm (shores_tensor Y Y').symm
    (currents_tensor X X').symm (currents_tensor Y Y').symm

/-- **Parallel placement** is the Kronecker product of the matrices. -/
theorem readTable_tensorOp {X Y X' Y' : Word (Letter R)} (G : Op X Y) (H : Op X' Y') :
    readTable emb (tensorOp G H) = readTable emb G ⊗ₖ readTable emb H := by
  funext y x
  obtain ⟨y, y'⟩ := y
  obtain ⟨x, x'⟩ := x
  have key : (tensorOp G H).table = (G.parallel H).table :=
    MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _
  show emb ((tensorOp G H).table (colours (.tensor Y Y') (y, y')) (colours (.tensor X X') (x, x'))) =
    emb (G.table (colours Y y) (colours X x)) * emb (H.table (colours Y' y') (colours X' x'))
  rw [key, colours_tensor, colours_tensor, MarkedRectangularOperator.table_parallel, map_mul]

/-- **The placed adjoint** is the conjugate transpose, when the mirror placement reads the
conjugate edge and field weights. -/
theorem readTable_adjoint {X Y : Word (Letter R)} (G : Op X Y) (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, emb (P.block x y ^ (M.period - 1)) = star (emb (P.block x y)))
    (left : ∀ m x, emb (P.leftFields.get (M.leftLabel m) x) = star (emb (P.leftFields.get m x)))
    (right : ∀ m y, emb (P.rightFields.get (M.rightLabel m) y) = star (emb (P.rightFields.get m y))) :
    readTable emb (G.adjoint M) = (readTable emb G)ᴴ := by
  funext x y
  have := congrFun (congrFun (G.table_map_adjoint M emb edge left right) (colours X x)) (colours Y y)
  simpa only [readTable, Matrix.map_apply, Matrix.conjTranspose_apply] using this

end SymPlGH.Evaluation.Odd.Typed
