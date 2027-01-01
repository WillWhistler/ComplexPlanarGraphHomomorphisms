module

public import SymPlGH.Problem.BlackFace.BlackFaceRawCouponRows

/-!
# Cyclic rotation of the raw black contour

The exposed centre word follows the geometric rotation one
flag at a time, including the last-to-first step. The same
word occurs as an internal row for an unopened centre.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFaceRawContourRotation.map := publicBlockFaceMap input
open BlackFaceRawContourRotation
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)

theorem BlackFaceRawContourRotation.oldPlane : (map input).IsPlanar :=
  let graph := input.toOrdinaryInput
  graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)

abbrev BlackFaceRawContourRotation.well := (oldPlane input).1
abbrev BlackFaceRawContourRotation.face := (map input).facePermutation (well input)
abbrev tour := MapCode.orbitPortList (face input) seed.val
abbrev BlackFaceRawContourRotation.word := (publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)).boundaryFlag

attribute [local irreducible] MapCode.orbitPortList

abbrev BlackFaceRawContourRotation.rotation := (publicCheckerboardRotation input success).symm
abbrev BlackFaceRawContourRotation.centre := publicCheckerboardCentreFlag input success seed

private theorem full_turn :
    ((rotation input success)^[(tour input seed).length]) (centre input success seed) = centre input success seed := by
  let n := (tour input seed).length
  let moved := ((rotation input success)^[n]) (centre input success seed)
  have available : ∃ d : PublicBlackDart input, moved = publicCheckerboardCentreFlag input success d :=
    ⟨_,publicCheckerboardCentreFlag_tour input success seed n⟩
  obtain ⟨d,read⟩ := available
  have orig : publicCheckerboardDartOrigin input success moved = seed.val := by
    have earlier := congrArg (publicCheckerboardDartOrigin input success)
      (publicCheckerboard_centreTour input success seed n)
    refine earlier.trans ((publicRetainedSpokeTour_origin input success seed n).trans ?_)
    exact MapCode.orbitPortList_iterate_length (face input) seed.val
  have theDart : d.val = seed.val :=
    (congrArg (publicCheckerboardDartOrigin input success) read).symm.trans orig
  exact read.trans (congrArg (publicCheckerboardCentreFlag input success) (Subtype.ext theDart))

private theorem contourLength : (word input seed).length = (tour input seed).length := by
  have row := publicExteriorRaw_contourFlagRow input seed.val
  exact (congrArg List.length row).trans (List.length_map _)

include success in
private theorem contour_nodup : (word input seed).Nodup := by
  have row := publicExteriorRaw_contourFlagRow input seed.val
  apply (congrArg List.Nodup row).mpr
  apply List.Nodup.map_on _ (MapCode.orbitPortList_nodup (face input) seed.val)
  intro d hd e he equal
  have colour (x : Fin (map input).dartCount) (member : x ∈ tour input seed) :
      computedCheckerboardBit (map input) x = true := by
    have same := (MapCode.mem_orbitPortList_iff_sameCycle (face input) seed.val x).mp member
    exact (computedCheckerboardBit_of_sameFace (map input) (well input) success same).symm.trans seed.property
  let dBlack : PublicBlackDart input := ⟨d,colour d hd⟩
  let eBlack : PublicBlackDart input := ⟨e,colour e he⟩
  have atEdge : publicBlackDartEquiv input success dBlack = publicBlackDartEquiv input success eBlack := by
    apply Fin.ext
    change d.val/2 = e.val/2
    change 2*(2*(publicNegativeRoster input).length+d.val/2)+1 =
      2*(2*(publicNegativeRoster input).length+e.val/2)+1 at equal
    omega
  exact congrArg Subtype.val ((publicBlackDartEquiv input success).injective atEdge)

attribute [local irreducible] publicExteriorRawShapeProgram

/-- Following the literal raw boundary row gives the geometric
successor at every centre flag, including wraparound. -/
theorem publicExteriorRaw_boundaryRotation_at (i : Fin (tour input seed).length) :
    let rot := rotation input success
    let start := centre input success seed
    let number := publicCheckerboardRawFlag input success seed
    (word input seed).formPerm (number ((rot^[i.val]) start)).val =
      (number (rot ((rot^[i.val]) start))).val := by
  intro rot start number
  let w := word input seed
  let n := (tour input seed).length
  have len : w.length = n := contourLength input seed
  have before : i.val < w.length := len.symm ▸ i.isLt
  have wPos : 0 < w.length := Nat.zero_le i.val |>.trans_lt before
  let next : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩
  have nextInWord : next.val < w.length := len.symm ▸ next.isLt
  have atPosition (k : Fin n) (present : k.val < w.length) :
      w[k.val]'present = (number ((rot^[k.val]) start)).val := by
    have rawRead := publicExteriorRaw_boundaryFlag_at input success seed k
    have readK : w[k.val]? = some (number ((rot^[k.val]) start)).val := rawRead
    rw [List.getElem?_eq_getElem present] at readK
    exact Option.some.inj readK
  have step := List.formPerm_apply_getElem w (contour_nodup input success seed) i.val before
  have nextAddress : (i.val+1)%w.length = next.val := by
    change (i.val+1)%w.length = (i.val+1)%n
    rw [len]
  have readNext := atPosition next nextInWord
  have wordStep : w.formPerm (w[i.val]'before) = (number ((rot^[next.val]) start)).val := by
    refine step.trans ?_
    exact (congrArg (fun k : Fin w.length => w.get k) (Fin.ext nextAddress)).trans readNext
  refine (congrArg w.formPerm (atPosition i before).symm).trans (wordStep.trans ?_)
  apply congrArg (fun d => (number d).val)
  change (rot^[(i.val+1)%n]) start = rot ((rot^[i.val]) start)
  rw [← Function.iterate_succ_apply' rot i.val start]
  by_cases wraps : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt wraps]
  · have equality : i.val + 1 = n := by have bound := i.isLt; omega
    rw [equality,Nat.mod_self]
    change (rot^[0]) start = (rot^[i.val+1]) start
    rw [equality]
    exact (full_turn input success seed).symm

abbrev BlackFaceRawContourRotation.other := otherBlackFaceRoots (map input) (well input) seed.val
abbrev BlackFaceRawContourRotation.tracePrefix := input.toOrdinaryInput.val.vertices + (publicNegativeRoster input).length

/-- An unopened contour uses its original representative as
the start of the same centre word. -/
def publicCheckerboardUnopenedSeed (i : Fin (other input seed).length) : PublicBlackDart input :=
  ⟨(other input seed).get i, by
    have listed := List.get_mem (other input seed) i
    have both := (List.mem_filter.mp listed).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at both
    exact both.1⟩

/-- The unopened trace row is the word obtained if that original
contour is selected instead. -/
theorem publicExteriorRaw_unopenedPortRow (row : Fin (other input seed).length) :
    let raw := publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)
    raw.portFlag[tracePrefix input + row.val]? =
      some (word input (publicCheckerboardUnopenedSeed input seed row)) := by
  intro raw
  have bands := publicExteriorRaw_unopenedRows input seed.val
  have read := congrArg (fun l : List (List ℕ) => l[row.val]?) bands
  rw [List.getElem?_drop,List.getElem?_map,List.getElem?_eq_getElem row.isLt,Option.map_some] at read
  exact read

end SymPlGH.Record
