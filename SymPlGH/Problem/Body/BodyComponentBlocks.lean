module

public import SymPlGH.Problem.Body.BodyComponentInterval
public import Mathlib.Data.List.Nodup

/-!
# Remove and restore one whole ordered component block

The innermost component occupies a contiguous subword. Deleting
that subword preserves the exact order and component partition of
the other names. Restoring the block needs insertion at one gap.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.RimComponentsNoncrossing

variable {P J : Type*} {word : List P} {component : P → J}

/-- A contiguous factor carries exactly one component, and all
ports of that component are in this factor. -/
theorem exists_block (planar : RimComponentsNoncrossing word component) (live : word ≠ []) :
    ∃ (front block back : List P) (label : J), word = front ++ block ++ back ∧ block ≠ [] ∧
      (∀ p ∈ block, component p = label) ∧ (∀ p ∈ front ++ back, component p ≠ label) := by
  obtain ⟨a,b,label,bounds,atRank⟩ := planar.exists_interval live
  let width := b.val + 1 - a.val
  let front := word.take a.val
  let block := (word.drop a.val).take width
  let back := word.drop (b.val+1)
  have across : a.val + width = b.val + 1 := by
    have order : a.val ≤ b.val := bounds
    omega
  have widthFits : width ≤ (word.drop a.val).length := by
    rw [List.length_drop]
    have bBound := b.isLt
    omega
  have ahead : front.length = a.val := by
    exact List.length_take_of_le a.isLt.le
  have size : block.length = width := List.length_take_of_le widthFits
  have nonempty : block ≠ [] := by
    intro nil
    have zero : block.length = 0 := nil ▸ rfl
    omega
  refine ⟨front,block,back,label,?_,nonempty,?_,?_⟩
  · have cut : (word.drop a.val).drop width = back := by
      unfold back
      rw [List.drop_drop,across]
    calc
      word = front ++ word.drop a.val := (List.take_append_drop _ _).symm
      _ = front ++ (block ++ (word.drop a.val).drop width) :=
        congrArg (front ++ ·) (List.take_append_drop width _).symm
      _ = front ++ block ++ back := by rw [cut,List.append_assoc]
  · intro p inBlock
    obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp inBlock
    have portal : a.val + i < word.length := by
      have bBound := b.isLt
      omega
    have at_name : word[a.val+i] = p := by simpa only [block,List.getElem_take,List.getElem_drop] using read
    have inside : a ≤ (⟨a.val+i,portal⟩ : Fin word.length) ∧ (⟨a.val+i,portal⟩ : Fin word.length) ≤ b := by
      simp only [Fin.le_def]
      omega
    have inClass := (atRank ⟨a.val+i,portal⟩).mpr inside
    simpa only [List.get_eq_getElem,at_name] using inClass
  · intro p member labelRead
    rcases List.mem_append.mp member with early | late
    · obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp early
      have portal : i < word.length := by have aBound := a.isLt; omega
      have at_name : word[i] = p := by simpa only [front,List.getElem_take] using read
      have classAt : component (word.get ⟨i,portal⟩) = label := by
        simpa only [List.get_eq_getElem,at_name] using labelRead
      have lower := ((atRank ⟨i,portal⟩).mp classAt).1
      change a.val ≤ i at lower
      omega
    · obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp late
      have count : back.length = word.length - (b.val+1) := List.length_drop ..
      have portal : b.val + 1 + i < word.length := by omega
      have at_name : word[b.val+1+i] = p := by simpa only [back,List.getElem_drop] using read
      have classAt : component (word.get ⟨b.val+1+i,portal⟩) = label := by
        simpa only [List.get_eq_getElem,at_name] using labelRead
      have upper := ((atRank ⟨b.val+1+i,portal⟩).mp classAt).2
      change b.val + 1 + i ≤ b.val at upper
      omega

/-- Restrict a realized contour to a subword without introducing
an alternating pair of labels. -/
theorem sublist (planar : RimComponentsNoncrossing word component) (nodup : word.Nodup)
    {remaining : List P} (keeps : remaining.Sublist word) :
    RimComponentsNoncrossing remaining component := by
  classical
  have increasing : word.Pairwise (fun a b => word.idxOf a < word.idxOf b) := by
    rw [List.pairwise_iff_getElem]
    intro i j iFits jFits order
    simpa only [List.Nodup.idxOf_getElem nodup] using order
  have kept := increasing.sublist keeps
  let lift (i : Fin remaining.length) : Fin word.length :=
    ⟨word.idxOf (remaining.get i),List.idxOf_lt_length_iff.mpr (keeps.subset (List.get_mem _ _))⟩
  have strict : StrictMono lift := by
    intro i j before
    exact List.pairwise_iff_getElem.mp kept _ _ i.isLt j.isLt before
  have read (i : Fin remaining.length) : word.get (lift i) = remaining.get i := by
    exact List.getElem_idxOf ((lift i).isLt)
  intro a b c d ab bc cd ac bd
  have into := planar (lift a) (lift b) (lift c) (lift d) (strict ab) (strict bc) (strict cd)
  simpa only [read] using into (by simpa only [read] using ac) (by simpa only [read] using bd)

end PlanarHom.MultiGraph.RimComponentsNoncrossing
