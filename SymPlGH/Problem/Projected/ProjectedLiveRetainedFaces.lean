module

public import SymPlGH.Problem.Projected.ProjectedLiveHostRetirement
public import SymPlGH.Problem.BoundHostFaceInvariant

/-!
# Keep the inverse face roster when a black face retires

A surviving black face keeps its full old forward turn.
The inverse rows therefore retain their original labels and
their bases at the compressed live indices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode Equiv.Perm

/-- Transport all untouched black faces through one physical
retirement, in the order emitted by the paired erase. -/
theorem ProjectedLiveFaceRoster.erase
    {source : MapCode} {well : source.WellFormed} {step nextStep : FieldedCheckerboardStep}
    {C : FieldedCheckerboardCutRead source well step}
    {N : FieldedCheckerboardCutRead source well nextStep}
    {count : ℕ} {trees : ℕ → ProjectedHostTree} {bases : Fin count → Fin C.current.dartCount}
    (old : ProjectedLiveFaceRoster C count trees bases)
    (retired : Fin count) (keep : Fin N.current.dartCount ↪ Fin C.current.dartCount)
    (names : ∀ d, N.origin d = C.origin (keep d))
    (removed : ∀ d, keep d ≠ bases retired)
    (survives : ∀ i ≠ retired, ∃ d, keep d = bases i)
    (turns : ∀ d, N.colour.faceColour d = true →
      ∀ t ∈ orbitPortList (N.current.facePermutation N.plane.1) d,
        keep (N.current.faceRotation t) = C.current.faceRotation (keep t)) :
    ∃ base : Fin (count-1) → Fin N.current.dartCount,
      ProjectedLiveFaceRoster N (count-1) (projectedLiveTreeAfterErase retired trees) base := by
  let before := C.current.facePermutation C.plane.1
  let after := N.current.facePermutation N.plane.1
  let compress := Encoding.FinRemoval.removeOneEquivOfIndex retired
  let slot (i : Fin (count-1)) := (compress.symm i).val
  choose base atBase using fun i : Fin (count-1) => survives (slot i) (compress.symm i).property
  have colours (d : Fin N.current.dartCount) : N.colour.faceColour d = C.colour.faceColour (keep d) :=
    (N.faceRead d).trans ((congrArg (computedCheckerboardBit source) (names d)).trans (C.faceRead (keep d)).symm)
  have black (i : Fin (count-1)) : N.colour.faceColour (base i) = true := by
    rw [colours,atBase]
    exact old.black (slot i)
  have tour (d : Fin N.current.dartCount) (painted : N.colour.faceColour d = true) :
      (orbitPortList after d).map keep = orbitPortList before (keep d) :=
    orbitPortList_map_of_successor before after keep d (turns d painted)
  have reverse (d : Fin N.current.dartCount) (painted : N.colour.faceColour d = true) :
      (orbitPortList after.symm d).map keep = orbitPortList before.symm (keep d) := by
    rw [orbitPortList_symm_eq_reverseTail after d,orbitPortList_symm_eq_reverseTail before (keep d),
      List.map_cons,List.map_reverse,List.map_drop,tour d painted]
  have cycles (d e : Fin N.current.dartCount) (painted : N.colour.faceColour d = true) :
      after.SameCycle d e ↔ before.SameCycle (keep d) (keep e) := by
    rw [← mem_orbitPortList_iff_sameCycle,← mem_orbitPortList_iff_sameCycle,
      ← tour d painted,List.mem_map_of_injective keep.injective]
  refine ⟨base,⟨?_,black,?_,?_⟩⟩
  · intro i
    have treeAt : projectedLiveTreeAfterErase retired trees i.val = trees (slot i).val := dite_eq_left i.isLt
    rw [treeAt]
    have image := congrArg
      (List.map (originalProjectedHostMark ∘ Fin.val ∘ C.origin)) (reverse (base i) (black i))
    rw [List.map_map,atBase] at image
    have address : (originalProjectedHostMark ∘ Fin.val ∘ C.origin) ∘ keep =
        originalProjectedHostMark ∘ Fin.val ∘ N.origin :=
      funext fun _ => congrArg (originalProjectedHostMark ∘ Fin.val) (names _).symm
    rw [address] at image
    exact (old.reads (slot i)).trans image.symm
  · intro i j on
    have same := (cycles (base i) (base j) (black i)).mp on
    rw [atBase,atBase] at same
    exact compress.symm.injective (Subtype.ext (old.unique _ _ same))
  · intro d painted
    obtain ⟨i,on⟩ := old.covers (keep d) ((colours d).symm.trans painted)
    have survives : i ≠ retired := by
      intro same
      have seen : bases retired ∈ (orbitPortList after d).map keep := by
        rw [tour d painted]
        exact (mem_orbitPortList_iff_sameCycle _ _ _).mpr (same ▸ on.symm)
      obtain ⟨_,_,coincides⟩ := List.mem_map.mp seen
      exact removed _ coincides
    let j := compress ⟨i,survives⟩
    have original : slot j = i := congrArg Subtype.val (compress.symm_apply_apply _)
    exact ⟨j,(cycles (base j) d (black j)).mpr (by rwa [atBase,original])⟩

end SymPlGH.Record
