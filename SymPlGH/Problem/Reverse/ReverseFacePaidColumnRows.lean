module

public import SymPlGH.Problem.Reverse.ReverseFaceEmitter
public import SymPlGH.Problem.Reverse.ReverseFacePaidGraph

/-!
# Exact numbered columns of the locally paid face

The filtered side slots and the subsequent triangle slots are the
literal subtype of paid physical columns. Repeated corner indices
remain distinct arm occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open scoped Classical

variable {k : ℕ} (sign : Fin (k+1) → Bool)

def ReverseFacePaidColumnRows.keepColumn (c : ReverseFanColumn k) : Option (ReverseFacePaidColumn sign) :=
  if h : ReverseFaceKeepsColumn sign c then some ⟨c,h⟩ else none
open ReverseFacePaidColumnRows

/-- The paid columns in the emitter's order, retaining each original
side or triangle slot. -/
def reverseFacePaidColumnWord : List (ReverseFacePaidColumn sign) :=
  ((List.ofFn (Sum.inl : Fin k → ReverseFanColumn k)) ++
    List.ofFn (Sum.inr : Fin (k-1) → ReverseFanColumn k)).filterMap (keepColumn sign)

/-- The paid column word has no repeated entries. -/
theorem reverseFacePaidColumnWord_nodup : (reverseFacePaidColumnWord sign).Nodup := by
  unfold reverseFacePaidColumnWord
  apply List.Nodup.filterMap
  · intro c d kept atC atD
    have valEq (x : ReverseFanColumn k) (hx : kept ∈ keepColumn sign x) : kept.val = x := by
      by_cases valid : ReverseFaceKeepsColumn sign x
      · have same : (⟨x,valid⟩ : ReverseFacePaidColumn sign) = kept := by simpa [keepColumn,valid] using hx
        exact (congrArg Subtype.val same).symm
      · simp [keepColumn,valid] at hx
    exact (valEq c atC).symm.trans (valEq d atD)
  · rw [List.nodup_append']
    refine ⟨List.nodup_ofFn.mpr Sum.inl_injective,List.nodup_ofFn.mpr Sum.inr_injective,?_⟩
    simp [List.disjoint_left]

/-- Every paid column occurs in the paid column word. -/
@[simp] theorem mem_reverseFacePaidColumnWord (c : ReverseFacePaidColumn sign) :
    c ∈ reverseFacePaidColumnWord sign := by
  refine List.mem_filterMap.mpr ⟨c.val,?_ ,?_⟩
  · rcases c with ⟨(i | i),kept⟩ <;> simp
  · simp [keepColumn,c.property]

/-- Entry of the issued column, with the identical physical star on
that column and the original names of all three arm ends. -/
def reverseFacePaidColumnRow (visit : Fin (k+1) → ℕ) (c : ReverseFacePaidColumn sign) : ReverseFaceColumnRow :=
  let star := reverseFaceColumnStar sign c.val
  (visit (star.corner 0),visit (star.corner 1),visit (star.corner 2),star.flipped)

private theorem zip_of_fn {A : Type} (row : Fin (k+1) → A) :
    (List.ofFn row).zip (List.ofFn row).tail =
      List.ofFn (fun i : Fin k => (row i.castSucc,row i.succ)) := by
  apply List.ext_getElem
  · simp [List.length_zip]
  · intro i hi hj
    simp only [List.getElem_zip,List.getElem_ofFn,List.getElem_tail]
    rfl

private def earlyTriangle (i : Fin (k-1)) : Fin (k+1) := ⟨i.val+1,by have := i.isLt; omega⟩
private def lateTriangle (i : Fin (k-1)) : Fin (k+1) := ⟨i.val+2,by have := i.isLt; omega⟩

private theorem tail_zip_of_fn {A : Type} (row : Fin (k+1) → A) :
    (List.ofFn row).tail.zip (List.ofFn row).tail.tail =
      List.ofFn (fun i : Fin (k-1) => (row (earlyTriangle i),row (lateTriangle i))) := by
  apply List.ext_getElem
  · simp [List.length_zip]
  · intro i hi hj
    simp only [List.getElem_zip,List.getElem_ofFn,List.getElem_tail]
    rfl

private theorem map_filter_as_filterMap {A B : Type} (row : List A) (p : A → Bool) (f : A → B) :
    (row.filter p).map f = row.filterMap (fun a => if p a then some (f a) else none) := by
  rw [← List.filterMap_eq_map',List.filterMap_filter]

private theorem filterMap_ofFn_congr {A B C : Type} {n : ℕ} (a : Fin n → A) (b : Fin n → B)
    (f : A → Option C) (g : B → Option C) (same : ∀ i, f (a i) = g (b i)) :
    (List.ofFn a).filterMap f = (List.ofFn b).filterMap g := by
  have Arow : List.ofFn a = (List.ofFn id).map a := by simp [List.map_ofFn]
  have Brow : List.ofFn b = (List.ofFn id).map b := by simp [List.map_ofFn]
  rw [Arow,Brow,List.filterMap_map,List.filterMap_map]
  apply congrArg (fun h : Fin n → Option C => (List.ofFn id).filterMap h)
  exact funext same

private theorem bool_kept (a b : Bool) : (a ≠ !b) ↔ (a == b) = true := by cases a <;> cases b <;> decide

/-- The actual finite column writer is the ordinal list of exactly the
kept measured columns, with each arm at its original copied visit. -/
theorem reverseFaceColumnsOfRow_atPaid (visit arrive : Fin (k+1) → ℕ) :
    reverseFaceColumnsOfRow (List.ofFn (fun i => (visit i,arrive i,sign i))) =
      (reverseFacePaidColumnWord sign).map (reverseFacePaidColumnRow sign visit) := by
  let row (i : Fin (k+1)) : ReverseFaceVisitRow := (visit i,arrive i,sign i)
  let old := List.ofFn row
  change (((old.zip old.tail).filter (fun p => p.1.2.2 == p.2.2.2)).map
    (fun p => ((old.headD (0,0,false)).1,p.2.1,p.2.1,!p.1.2.2))) ++
    ((old.tail.zip old.tail.tail).map
      (fun p => ((old.headD (0,0,false)).1,p.1.1,p.2.1,p.1.2.2))) = _
  have first : old.headD (0,0,false) = row 0 := by simp [old,List.ofFn_succ]
  rw [first,show old.zip old.tail = _ from zip_of_fn row,
    show old.tail.zip old.tail.tail = _ from tail_zip_of_fn row,map_filter_as_filterMap]
  simp only [reverseFacePaidColumnWord,List.filterMap_append,List.map_append,List.map_filterMap]
  congr 1
  · apply filterMap_ofFn_congr
    intro i
    change (if (sign i.castSucc == sign i.succ) = true then
        some (visit 0,visit i.succ,visit i.succ,!sign i.castSucc) else none) = _
    by_cases h : sign i.castSucc ≠ !sign i.succ
    · rw [ite_eq_left ((bool_kept ..).mp h)]
      unfold keepColumn
      split
      · rfl
      · rename_i no
        exact (no h).elim
    · rw [ite_eq_right (fun eq => h ((bool_kept ..).mpr eq))]
      unfold keepColumn
      split
      · rename_i yes
        exact (h yes).elim
      · rfl
  · rw [← List.filterMap_eq_map']
    apply filterMap_ofFn_congr
    intro i
    unfold keepColumn
    split
    · rfl
    · rename_i no
      exact (no True.intro).elim

end SymPlGH.ProjectingSpider
