module

public import PlanarHom.PlanarityLRRealizationGermPieces
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite sums over internal wire colours

Both ends of an internal edge receive a common variable. Exterior
darts retain their own assignments until a later contraction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom.MultiGraph.Kasteleyn
open scoped BigOperators

variable {E C K : Type} [DecidableEq E]

/-- The pin colouring with both darts of an edge set to a colour. -/
def setWireColour (pins : Dart E → C) (edge : E) (colour : C) : Dart E → C :=
  fun a => if a.1 = edge then colour else pins a

/-- Setting the colour of a wire gives both its darts that colour. -/
@[simp] theorem setWireColour_at (pins : Dart E → C) (edge : E) (colour : C) (flag : Bool) :
    setWireColour pins edge colour (edge,flag) = colour := by
  simp [setWireColour]

/-- Setting the colour of one wire keeps the other wires. -/
theorem setWireColour_away (pins : Dart E → C) {edge : E} (colour : C)
    {a : Dart E} (away : a.1 ≠ edge) : setWireColour pins edge colour a = pins a := by
  simp [setWireColour,away]

/-- Setting colours on two wires commutes. -/
theorem setWireColour_comm (pins : Dart E → C) {e f : E} (distinct : e ≠ f) (c d : C) :
    setWireColour (setWireColour pins e c) f d = setWireColour (setWireColour pins f d) e c := by
  funext a
  by_cases he : a.1 = e
  · simp [setWireColour,he,distinct]
  · simp [setWireColour,he]

variable [Fintype C] [CommSemiring K]

/-- Integrate one wire colour for each occurrence in the list. -/
def sumWireColours (edges : List E) (value : (Dart E → C) → K) (pins : Dart E → C) : K :=
  match edges with
  | [] => value pins
  | e :: rest => ∑ c : C, sumWireColours rest value (setWireColour pins e c)

/-- Summing over the colours of no wires gives the value. -/
@[simp] theorem sumWireColours_nil (value : (Dart E → C) → K) (pins : Dart E → C) :
    sumWireColours [] value pins = value pins := rfl

/-- Summing over the colours of a list of wires sums over the first wire's colour and then over the
    rest. -/
@[simp] theorem sumWireColours_cons (e : E) (rest : List E) (value : (Dart E → C) → K)
    (pins : Dart E → C) :
    sumWireColours (e :: rest) value pins =
      ∑ c : C, sumWireColours rest value (setWireColour pins e c) := rfl

/-- Summing over a concatenation of wires is iterated summing. -/
theorem sumWireColours_append (first last : List E) (value : (Dart E → C) → K)
    (pins : Dart E → C) :
    sumWireColours (first ++ last) value pins =
      sumWireColours first (sumWireColours last value) pins := by
  induction first generalizing pins with
  | nil => rfl
  | cons e first ih => simp only [List.cons_append,sumWireColours_cons,ih]

/-- Wire colour sums of pointwise equal functions are equal. -/
theorem sumWireColours_congr (edges : List E) {f g : (Dart E → C) → K}
    (compare : ∀ p, f p = g p) (pins : Dart E → C) :
    sumWireColours edges f pins = sumWireColours edges g pins := by
  rw [funext compare]

/-- Reordering the internal edge list does not change the sum. -/
theorem sumWireColours_perm {first last : List E} (perm : first.Perm last)
    (value : (Dart E → C) → K) (pins : Dart E → C) :
    sumWireColours first value pins = sumWireColours last value pins := by
  induction perm generalizing pins with
  | nil => rfl
  | cons e perm ih => simp only [sumWireColours_cons,ih]
  | swap e f rest =>
    by_cases same : e = f
    · subst f
      rfl
    simp only [sumWireColours_cons]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    exact setWireColour_comm pins (Ne.symm same) d c
  | trans first second ihFirst ihSecond =>
    exact (ihFirst pins).trans (ihSecond pins)

/-- Updating an exterior wire can be done before or after all
internal summations. -/
theorem sumWireColours_update (edges : List E) {e : E} (exterior : e ∉ edges)
    (value : (Dart E → C) → K) (pins : Dart E → C) (c : C) :
    sumWireColours edges (fun p => value (setWireColour p e c)) pins =
      sumWireColours edges value (setWireColour pins e c) := by
  induction edges generalizing pins with
  | nil => rfl
  | cons f edges ih =>
    simp only [List.mem_cons,not_or] at exterior
    simp only [sumWireColours_cons]
    apply Finset.sum_congr rfl
    intro d _
    rw [ih exterior.2,setWireColour_comm _ (Ne.symm exterior.1)]

/-- A factor not depending on the wires comes out of the wire sum on the right. -/
theorem sumWireColours_mul_right (edges : List E) (f g : (Dart E → C) → K)
    (independent : ∀ e ∈ edges, ∀ p c, g (setWireColour p e c) = g p)
    (pins : Dart E → C) :
    sumWireColours edges (fun p => f p * g p) pins = sumWireColours edges f pins * g pins := by
  induction edges generalizing pins with
  | nil => rfl
  | cons e edges ih =>
    simp only [sumWireColours_cons,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih (fun f h => independent f (List.mem_cons_of_mem _ h)),
      independent e List.mem_cons_self]

/-- A factor not depending on the wires comes out of the wire sum on the left. -/
theorem sumWireColours_mul_left (edges : List E) (f g : (Dart E → C) → K)
    (independent : ∀ e ∈ edges, ∀ p c, f (setWireColour p e c) = f p)
    (pins : Dart E → C) :
    sumWireColours edges (fun p => f p * g p) pins = f pins * sumWireColours edges g pins := by
  simpa only [mul_comm] using sumWireColours_mul_right edges g f independent pins

/-- The parts of an ordered tree cut have disjoint internal
variables. Integration over the new join is precisely one sum. -/
theorem sumWireColours_join (first last : List E) (join : E)
    (disjoint : first.Disjoint last) (f g : (Dart E → C) → K)
    (firstIndependent : ∀ e ∈ last, ∀ p c, f (setWireColour p e c) = f p)
    (lastIndependent : ∀ e ∈ first, ∀ p c, g (setWireColour p e c) = g p)
    (pins : Dart E → C) :
    sumWireColours (join :: first ++ last) (fun p => f p * g p) pins =
      ∑ c : C, sumWireColours first f (setWireColour pins join c) *
        sumWireColours last g (setWireColour pins join c) := by
  simp only [sumWireColours_cons,sumWireColours_append]
  apply Finset.sum_congr rfl
  intro c _
  have separate : sumWireColours last (fun p => f p * g p) =
      fun p => f p * sumWireColours last g p :=
    funext (sumWireColours_mul_left last f g firstIndependent)
  rw [separate, sumWireColours_mul_right]
  intro e he p d
  rw [← sumWireColours_update last (fun h => disjoint he h)]
  exact sumWireColours_congr last (fun x => lastIndependent e he x d) p

end SymPlGH
