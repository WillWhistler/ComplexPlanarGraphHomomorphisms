module

public import SymPlGH.Problem.TreeWireSums
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.Nodup

/-!
# Enumeration of wire colourings

An occurrence list orders the contraction sums. A complete list
without repetitions enumerates all original edge colourings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom.MultiGraph.Kasteleyn
open scoped BigOperators

variable {E C K : Type} [DecidableEq E]

/-- The pin colouring with the wires of a list of edges set to the given colours. -/
def setWireColours (pins : Dart E → C) : (edges : List E) → (Fin edges.length → C) →
    (Dart E → C)
  | [], _ => pins
  | e :: rest, colors => setWireColours (setWireColour pins e (colors 0)) rest (colors ∘ Fin.succ)

/-- Setting wire colours keeps pins off the wires. -/
theorem setWireColours_away (pins : Dart E → C) (edges : List E)
    (colors : Fin edges.length → C) (a : Dart E) (away : a.1 ∉ edges) :
    setWireColours pins edges colors a = pins a := by
  induction edges generalizing pins with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.mem_cons,not_or] at away
    rw [setWireColours,ih _ _ away.2,setWireColour_away _ _ away.1]

/-- Setting wire colours gives each wire end its colour. -/
theorem setWireColours_at (pins : Dart E → C) (edges : List E) (nodup : edges.Nodup)
    (colors : Fin edges.length → C) (i : Fin edges.length) (flag : Bool) :
    setWireColours pins edges colors (edges.get i,flag) = colors i := by
  induction edges generalizing pins with
  | nil => exact i.elim0
  | cons e rest ih =>
    have clean := List.nodup_cons.mp nodup
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [setWireColours]
      exact (setWireColours_away _ _ _ _ clean.1).trans (setWireColour_at pins e (colors 0) flag)
    · exact ih (setWireColour pins e (colors 0)) clean.2 (colors ∘ Fin.succ) j

variable [Fintype C] [CommSemiring K]

/-- The iterated contraction sums cover each assignment to the
listed positions. -/
theorem sumWireColours_eq_sum_positions (edges : List E) (value : (Dart E → C) → K)
    (pins : Dart E → C) :
    sumWireColours edges value pins =
      ∑ colors : Fin edges.length → C, value (setWireColours pins edges colors) := by
  induction edges generalizing pins with
  | nil =>
    let _ : Unique (Fin 0 → C) := ⟨⟨Fin.elim0⟩,fun x => funext fun i => i.elim0⟩
    change value pins = ∑ _ : Fin 0 → C, value pins
    exact (Fintype.sum_unique (fun _ : Fin 0 → C => value pins)).symm
  | cons e rest ih =>
    simp only [sumWireColours_cons,ih]
    let pieces := Fin.consEquiv (fun _ : Fin (rest.length + 1) => C)
    calc
      _ = ∑ p : C × (Fin rest.length → C),
          value (setWireColours (setWireColour pins e p.1) rest p.2) :=
        (Fintype.sum_prod_type _).symm
      _ = _ := by
        apply Fintype.sum_equiv pieces
        rintro ⟨c,cs⟩
        simp only [pieces,Fin.consEquiv_apply,setWireColours,Fin.cons_zero]
        rfl

private def edgePositionEquiv (edges : List E) (nodup : edges.Nodup) (full : ∀ e, e ∈ edges) :
    Fin edges.length ≃ E :=
  Equiv.ofBijective edges.get
    ⟨fun _ _ eq => Fin.ext (nodup.getElem_inj_iff.mp eq),fun e => List.mem_iff_get.mp (full e)⟩

/-- Extend an assignment on the complementary wires to all darts.
The temporary colour on internal wires will be summed out. -/
def residualWirePins (internal : List E) (padding : C)
    (outside : {e : E // e ∉ internal} → C) (a : Dart E) : C :=
  if h : a.1 ∈ internal then padding else outside ⟨a.1,h⟩

/-- Integrating the tree wires and then their complement enumerates
exactly the colourings of the original occurrence set. -/
theorem sumWireColours_split_edges [Fintype E] (internal : List E) (nodup : internal.Nodup)
    (padding : C) (value : (Dart E → C) → K) :
    (∑ σ : {e : E // e ∉ internal} → C, sumWireColours internal value (residualWirePins internal padding σ)) =
      ∑ colours : E → C, value (colours ∘ Prod.fst) := by
  let I := {e : E // e ∈ internal}
  let R := {e : E // e ∉ internal}
  let split := Equiv.piEquivPiSubtypeProd (fun e : E => e ∈ internal) (fun _ => C)
  let indexed : Fin internal.length ≃ I :=
    Equiv.ofBijective (fun i => ⟨internal.get i,List.get_mem _ _⟩)
      ⟨(fun _ _ eq => Fin.ext (nodup.getElem_inj_iff.mp (congrArg Subtype.val eq))),
        (fun e => by
          obtain ⟨i,hi⟩ := List.mem_iff_get.mp e.property
          exact ⟨i,Subtype.ext hi⟩)⟩
  let index := indexed.arrowCongr (Equiv.refl C)
  have combined (σ : R → C) (colours : Fin internal.length → C) :
      setWireColours (residualWirePins internal padding σ) internal colours =
        split.symm (index colours,σ) ∘ Prod.fst := by
    funext a
    rcases a with ⟨e,flag⟩
    by_cases live : e ∈ internal
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp live
      rw [setWireColours_at _ _ nodup]
      simp only [Function.comp_apply,split,Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_left live]
      change colours i = colours (indexed.symm (indexed i))
      rw [Equiv.symm_apply_apply]
    · rw [setWireColours_away _ _ _ _ live]
      simp [residualWirePins,split,Equiv.piEquivPiSubtypeProd,live]
  calc
    _ = ∑ σ : R → C, ∑ τ : I → C, value (split.symm (τ,σ) ∘ Prod.fst) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [sumWireColours_eq_sum_positions]
      exact Fintype.sum_equiv index _ _ (fun colours => congrArg value (combined σ colours))
    _ = ∑ τ : I → C, ∑ σ : R → C, value (split.symm (τ,σ) ∘ Prod.fst) := Finset.sum_comm
    _ = ∑ p : (I → C) × (R → C), value (split.symm p ∘ Prod.fst) :=
      (Fintype.sum_prod_type (fun p : (I → C) × (R → C) => value (split.symm p ∘ Prod.fst))).symm
    _ = _ := split.symm.sum_comp (fun colours => value (colours ∘ Prod.fst))

end SymPlGH
