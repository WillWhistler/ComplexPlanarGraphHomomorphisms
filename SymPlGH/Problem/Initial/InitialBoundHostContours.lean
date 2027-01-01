module

public import SymPlGH.Problem.Chronological.ChronologicalHostArchive
public import SymPlGH.Problem.Initial.InitialHostOwner
public import SymPlGH.Source.Map.MapOrbitPortListLast

/-!
# Based original host contours at clock zero

The entrance's printed host rows already use the original cyclic
face orientation. Opening at any black incidence reads the positive
tail of its orbit and introduces no repeated slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted SymPlGH.Record.BoundHostSlot

/-- If `site :: first` and `site :: second` are rotations with `site` once, the tails are equal. -/
theorem rotated_cons_tail_eq {A : Type*} [DecidableEq A]
    (site : A) (first second : List A) (once : (site :: first).Nodup)
    (order : (site :: first) ~r (site :: second)) : first = second := by
  obtain ⟨n,within,moved⟩ := List.isRotated_iff_mod.mp order
  by_cases equal : n = (site :: first).length
  · rw [equal,List.rotate_length] at moved
    exact List.cons.inj moved |>.2
  have valid : n < (site :: first).length := Nat.lt_of_le_of_ne within equal
  have header := congrArg List.head? moved
  rw [List.head?_rotate valid,List.getElem?_eq_getElem valid,List.head?_cons] at header
  have atSite := congrArg ((site :: first).idxOf) (Option.some.inj header)
  rw [once.idxOf_getElem n valid,List.idxOf_cons_self] at atSite
  rw [atSite,List.rotate_zero] at moved
  exact List.cons.inj moved |>.2

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev source (x : Input D) := publicBlockFaceMap (graph D x)
private abbrev negative (x : Input D) := (publicNegativeRoster (graph D x)).length
private abbrev socket (x : Input D) (d : Fin (source D x).dartCount) :=
  checkerboardBlackSocketPair (negative D x) d.val

attribute [local irreducible] fieldedCheckerboardInitialRosterProgram

attribute [local irreducible] publicBoundaryDiscMap framedInitialBoundHostStateProgram

end SymPlGH.Record
