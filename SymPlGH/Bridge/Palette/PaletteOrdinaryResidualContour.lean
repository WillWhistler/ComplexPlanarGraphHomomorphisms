module

public import SymPlGH.Bridge.Palette.PaletteOrdinaryContractionAdjacentValue
public import PlanarHom.NoncrossingBouquetFaceCount

/-!
# Scalar evaluation of an ordered residual contour

A residual contour uses both endpoints of every remaining physical
wire in their exposed order. Inserting the same colour at both ends
implements exactly the closed sum over residual wire assignments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open PlanarHom PlanarHom.MultiGraph.Kasteleyn PlanarHom.NoncrossingBouquet
open scoped BigOperators

universe u

variable {F : Type} [Field F] {d : ℕ} {palette : Palette F d}

/-- Read a word in its list order, assigning a value to each entry. -/
def contourAssignment {A B : Type*} (ports : List A) (value : A → B) :
    Fin ports.length → B := fun i => value (ports.get i)

/-- Splitting the ordered positions of a concatenated contour splits its assignment. -/
theorem contourAssignment_append {A B : Type*}
    (front back : List A) (value : A → B) :
    contourAssignment (front ++ back) value ∘ Fin.cast (List.length_append).symm =
      Fin.append (contourAssignment front value) (contourAssignment back value) := by
  funext index
  refine Fin.addCases (fun i => ?_) (fun i => ?_) index
  · rw [Fin.append_left]
    simp only [contourAssignment, Function.comp_apply, List.get_eq_getElem, Fin.val_cast,
      Fin.val_castAdd]
    exact congrArg value (List.getElem_append_left i.isLt)
  · rw [Fin.append_right]
    simp only [contourAssignment, Function.comp_apply, List.get_eq_getElem, Fin.val_cast,
      Fin.val_natAdd]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp

private theorem contourAssignment_map {A B C : Type*}
    (ports : List A) (f : A → B) (value : B → C) :
    contourAssignment (ports.map f) value =
      contourAssignment ports (value ∘ f) ∘ Fin.cast (List.length_map f) := by
  funext i
  simp [contourAssignment, List.get_eq_getElem]

/-- The typed boundary of a residual contour is its colour at each
exposed position, in the declared order. -/
abbrev contourBoundary {E : Type u}
    (ports : List (Dart E)) (shore : Dart E → Bool) : Fin ports.length → Bool :=
  contourAssignment ports shore

/-- The contraction of all wires exposed on one residual contour. -/
def contourContraction {E : Type u} [Fintype E] [DecidableEq E]
    (ports : List (Dart E)) {shore : Dart E → Bool}
    (diagram : PaletteFormalBoundary palette (contourBoundary ports shore)) : F :=
  ∑ assignment : E → Domain d,
    diagram.sourceValue (contourAssignment ports (assignment ∘ Prod.fst))

/-- A contour split at a selected dart and its reverse has length `front.length + (2 +
    back.length)`. -/
theorem split_contour_pair_count {E : Type u}
    (front back : List (Dart E)) (selected : Dart E) :
    (front ++ selected :: (selected.1, !selected.2) :: back).length =
      front.length + (2 + back.length) := by
  simp
  omega

/-- Splitting a contour at a selected dart and its reverse splits the contour assignment into the
    front assignment, the two selected values, and the back assignment. -/
theorem contourAssignment_splitPair {E : Type u} {B : Type*}
    (front back : List (Dart E)) (selected : Dart E) (value : Dart E → B) :
    contourAssignment (front ++ selected :: (selected.1, !selected.2) :: back) value ∘
      Fin.cast (split_contour_pair_count front back selected).symm =
      Fin.append (contourAssignment front value)
        (Fin.append (![value selected, value (selected.1, !selected.2)] : Fin 2 → B)
          (contourAssignment back value)) := by
  have htail : ((selected :: (selected.1, !selected.2) :: back).length) = 2 + back.length := by
    simp
    omega
  have hlegs : contourAssignment ([selected, (selected.1, !selected.2)] : List (Dart E)) value =
      (![value selected, value (selected.1, !selected.2)] : Fin 2 → B) := by
    funext i
    fin_cases i <;> rfl
  have htailAssign :
      contourAssignment (selected :: (selected.1, !selected.2) :: back) value ∘
          Fin.cast htail.symm =
        Fin.append (![value selected, value (selected.1, !selected.2)] : Fin 2 → B)
          (contourAssignment back value) := by
    exact (contourAssignment_append [selected, (selected.1, !selected.2)] back value).trans
      (congrArg (fun a => Fin.append a (contourAssignment back value)) hlegs)
  funext index
  refine Fin.addCases (fun i => ?_) (fun i => ?_) index
  · simp only [Function.comp_apply, Fin.append_left, contourAssignment, List.get_eq_getElem, Fin.val_cast,
      Fin.val_castAdd]
    exact congrArg value (List.getElem_append_left i.isLt)
  · rw [Fin.append_right, ← htailAssign]
    simp only [Function.comp_apply, contourAssignment, List.get_eq_getElem, Fin.val_cast, Fin.val_natAdd]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp

private theorem contourAssignment_relabel_word {A B : Type*}
    {first second : List A} (h : first = second) (value : A → B) :
    contourAssignment first value =
      contourAssignment second value ∘ Fin.cast (congrArg List.length h) := by
  subst second
  rfl

/-- If the lifted ports are `front ++ back`, the contour assignment of `value ∘ lift` is the
    contour assignment of `front` followed by that of `back`. -/
theorem contourAssignment_survivors {A B C : Type*}
    (ports : List A) (lift : A → B) (front back : List B)
    (hports : ports.map lift = front ++ back)
    (hcount : ports.length = front.length + back.length) (value : B → C) :
    contourAssignment ports (value ∘ lift) ∘ Fin.cast hcount.symm =
      Fin.append (contourAssignment front value) (contourAssignment back value) := by
  have h := (contourAssignment_map ports lift value).symm.trans
    (contourAssignment_relabel_word hports value)
  have h₀ := contourAssignment_append front back value
  funext index
  have hh := congrFun h (Fin.cast (List.length_map lift).symm (Fin.cast hcount.symm index))
  simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using
    hh.trans (congrFun h₀ index)

/-- The tree-join presentation consumed by the cap theorem. Its
residual occurrence word is complete and noncrossing, and the
contracted disk has the specified closed scalar. -/
structure OrdinaryClosedResidualContour (palette : Palette F d)
    (conjugate : F →+* F) (primitiveNorms : Set F) (closedValue : F) where
  Wire : Type
  wireFintype : Fintype Wire
  wireDecidableEq : DecidableEq Wire
  ports : List (Dart Wire)
  nodup : ports.Nodup
  full : ∀ a, a ∈ ports
  noncrossing :
    let _ : DecidableEq Wire := wireDecidableEq
    ∀ e f : Wire, e ≠ f → PortNoncrossing
      (ports.idxOf (e, true)) (ports.idxOf (e, false))
      (ports.idxOf (f, true)) (ports.idxOf (f, false))
  shore : Dart Wire → Bool
  opposite : ∀ e, shore (e, false) ≠ shore (e, true)
  disk : PaletteFormalBoundary palette (contourBoundary ports shore)
  assembled : CertifiedOrdinaryContractionAssembly palette conjugate primitiveNorms disk
  value_eq : @contourContraction F _ d palette Wire wireFintype wireDecidableEq ports shore disk =
    closedValue

end SymPlGH.Bridge
