module

public import SymPlGH.Source.Map.MapFaceSpokeRetainedLayout

/-!
# Insert the site-side spoke into an ordered row

Each listed old corner contributes its old flag and, when black,
the new site-side flag. Rotating the original row to a given
corner also rotates the expanded row to that corner's block.
-/

@[expose] public section

namespace SymPlGH.Source

variable {A : Type} [DecidableEq A] (bit : A → Bool)

/-- Printed order of the uncompressed site flags
contributed by a single original corner. -/
def faceSpokeSiteBlock (d : A) : List (FaceSpokeDart bit) :=
  .inl d :: if black : bit d = true then [.inr (⟨d,black⟩,false)] else []

private def sourceCorner : FaceSpokeDart bit → A
  | .inl d => d
  | .inr (d,_) => d.val

omit [DecidableEq A] in
private theorem sourceCorner_of_siteBlock {d : A} {flag : FaceSpokeDart bit}
    (member : flag ∈ faceSpokeSiteBlock bit d) : sourceCorner bit flag = d := by
  unfold faceSpokeSiteBlock at member
  rcases List.mem_cons.mp member with rfl | extra
  · rfl
  · split at extra
    · obtain rfl := List.mem_singleton.mp extra
      rfl
    · cases extra

omit [DecidableEq A] in
/-- Expanding a distinct site row preserves uniqueness of its
flags, including for repeated visits by different darts. -/
theorem faceSpokeSiteWord_nodup (row : List A) (distinct : row.Nodup) :
    (row.flatMap (faceSpokeSiteBlock bit)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun d _ => ?_,?_⟩
  · unfold faceSpokeSiteBlock
    split <;> simp
  · apply distinct.imp
    intro d e different
    change List.Disjoint (faceSpokeSiteBlock bit d) (faceSpokeSiteBlock bit e)
    rw [List.disjoint_left]
    intro f hd he
    exact different ((sourceCorner_of_siteBlock bit hd).symm.trans (sourceCorner_of_siteBlock bit he))

def lastOfSiteBlock (d : A) : FaceSpokeDart bit :=
  if black : bit d = true then .inr (⟨d,black⟩,false) else .inl d

private theorem successor_old_head {B : Type} [DecidableEq B] (d : B) (rest : List B)
    (distinct : (d :: rest).Nodup) : (d :: rest).formPerm d = rest.headD d := by
  cases rest with
  | nil => simp
  | cons next tail => exact List.formPerm_apply_head d next tail distinct

omit [DecidableEq A] in
private theorem nextOrigin_head (row : List A) (fallback : A) :
    (row.flatMap (faceSpokeSiteBlock bit)).headD (.inl fallback) =
      .inl (row.headD fallback) := by
  cases row <;> rfl

private theorem successor_last_of_block (d : A) (rest : List A)
    (distinct : (d :: rest).Nodup) :
    ((d :: rest).flatMap (faceSpokeSiteBlock bit)).formPerm (lastOfSiteBlock bit d) =
      .inl ((d :: rest).formPerm d) := by
  have nd := faceSpokeSiteWord_nodup bit (d :: rest) distinct
  have rawStep := successor_old_head d rest distinct
  let tail := rest.flatMap (faceSpokeSiteBlock bit)
  by_cases dark : bit d = true
  · let spoke : FaceSpokeDart bit := .inr (⟨d,dark⟩,false)
    have word : (d :: rest).flatMap (faceSpokeSiteBlock bit) = .inl d :: spoke :: tail := by
      simp only [List.flatMap_cons,faceSpokeSiteBlock,dite_eq_left dark,tail,spoke,List.cons_append,List.nil_append]
    rw [word] at nd ⊢
    rw [lastOfSiteBlock,dite_eq_left dark,rawStep,← nextOrigin_head bit rest d]
    change (Sum.inl d :: spoke :: tail).formPerm spoke = tail.headD (.inl d)
    cases restShape : tail with
    | nil => exact List.formPerm_apply_getLast _ _
    | cons first next =>
      have entries : (Sum.inl d :: spoke :: first :: next).Nodup := by
        simpa only [restShape] using nd
      exact List.formPerm_apply_lt_getElem _ entries 1 (by simp)
  · have word : (d :: rest).flatMap (faceSpokeSiteBlock bit) = .inl d :: tail := by
      simp only [List.flatMap_cons,faceSpokeSiteBlock,dite_eq_right dark,tail,List.cons_append,List.nil_append]
    rw [word] at nd ⊢
    rw [lastOfSiteBlock,dite_eq_right dark,rawStep,← nextOrigin_head bit rest d]
    exact successor_old_head _ _ nd

/-- The successor after the final flag of a corner block is the
old flag at the next original corner. -/
theorem faceSpokeSiteWord_afterBlock (row : List A) (distinct : row.Nodup)
    (d : A) (member : d ∈ row) :
    (row.flatMap (faceSpokeSiteBlock bit)).formPerm (lastOfSiteBlock bit d) =
      .inl (row.formPerm d) := by
  obtain ⟨first,last,rfl⟩ := List.append_of_mem member
  have expanded := faceSpokeSiteWord_nodup bit (first ++ d :: last) distinct
  simp only [List.flatMap_append] at expanded ⊢
  have rd : (d :: last ++ first).Nodup := by
    exact (List.perm_append_comm (l₁ := first) (l₂ := d :: last)).nodup_iff.mp distinct
  have oldRotate : (first ++ d :: last).formPerm = (d :: last ++ first).formPerm :=
    List.formPerm_eq_of_isRotated distinct List.isRotated_append
  have expandedRotate :
      ((first.flatMap (faceSpokeSiteBlock bit)) ++ ((d :: last).flatMap (faceSpokeSiteBlock bit))).formPerm =
        ((d :: last ++ first).flatMap (faceSpokeSiteBlock bit)).formPerm := by
    rw [show (d :: last ++ first).flatMap (faceSpokeSiteBlock bit) =
      ((d :: last).flatMap (faceSpokeSiteBlock bit)) ++ (first.flatMap (faceSpokeSiteBlock bit)) from
        List.flatMap_append]
    exact List.formPerm_eq_of_isRotated expanded List.isRotated_append
  rw [expandedRotate,oldRotate]
  exact successor_last_of_block bit d (last ++ first) rd

/-- At a black corner, the old flag is followed by the new
site-side flag at that same original corner. -/
theorem faceSpokeSiteWord_beforeSpoke (row : List A) (distinct : row.Nodup)
    (d : A) (member : d ∈ row) (black : bit d = true) :
    (row.flatMap (faceSpokeSiteBlock bit)).formPerm (.inl d) =
      .inr (⟨d,black⟩,false) := by
  obtain ⟨first,last,rfl⟩ := List.append_of_mem member
  have expanded := faceSpokeSiteWord_nodup bit (first ++ d :: last) distinct
  rw [List.flatMap_append] at expanded ⊢
  rw [List.formPerm_eq_of_isRotated expanded List.isRotated_append]
  have shape :
    (d :: last).flatMap (faceSpokeSiteBlock bit) ++ first.flatMap (faceSpokeSiteBlock bit) =
      .inl d :: .inr (⟨d,black⟩,false) :: (last ++ first).flatMap (faceSpokeSiteBlock bit) := by
    simp only [List.flatMap_cons,faceSpokeSiteBlock,dite_eq_left black,List.cons_append,List.nil_append,
      List.flatMap_append]
  rw [shape]
  apply List.formPerm_apply_head
  rw [← shape]
  exact List.perm_append_comm.nodup_iff.mp expanded

variable (face : Equiv.Perm A) (constant : ∀ d, bit (face d) = bit d)
variable (pair rotate : Equiv.Perm A) (involutive : Function.Involutive pair)
variable (oldFace : face = pair.trans rotate)

include involutive oldFace in
/-- The expanded site has the same cyclic sequence with a
single extra flag after each black old corner. -/
theorem faceSpokeSiteWord_symm (row : List A) (distinct : row.Nodup)
    (ordered : ∀ d ∈ row, rotate.symm d = row.formPerm d)
    (flag : FaceSpokeDart bit) (listed : flag ∈ row.flatMap (faceSpokeSiteBlock bit)) :
    (faceSpokeRotation bit face constant pair).symm flag =
      (row.flatMap (faceSpokeSiteBlock bit)).formPerm flag := by
  let next := faceSpokeRotation bit face constant pair
  obtain ⟨d,old,block⟩ := List.mem_flatMap.mp listed
  unfold faceSpokeSiteBlock at block
  have entering := faceSpokeRotation_atOld bit face constant pair rotate involutive oldFace (rotate.symm d)
  rw [rotate.apply_symm_apply] at entering
  rcases List.mem_cons.mp block with rfl | inserted
  · by_cases black : bit d = true
    · rw [faceSpokeSiteWord_beforeSpoke bit row distinct d old black]
      exact (Equiv.symm_apply_eq next).mpr (faceSpokeRotation_afterSite bit face constant pair ⟨d,black⟩).symm
    · have after := faceSpokeSiteWord_afterBlock bit row distinct d old
      rw [lastOfSiteBlock,dite_eq_right black,← ordered d old] at after
      rw [after]
      rw [dite_eq_right black] at entering
      exact (Equiv.symm_apply_eq next).mpr entering.symm
  · by_cases black : bit d = true
    · rw [dite_eq_left black] at inserted entering
      obtain rfl := List.mem_singleton.mp inserted
      have after := faceSpokeSiteWord_afterBlock bit row distinct d old
      rw [lastOfSiteBlock,dite_eq_left black,← ordered d old] at after
      rw [after]
      exact (Equiv.symm_apply_eq next).mpr entering.symm
    · rw [dite_eq_right black] at inserted
      cases inserted

end SymPlGH.Source
