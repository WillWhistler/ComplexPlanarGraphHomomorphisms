module

public import SymPlGH.Problem.Numbered.NumberedRimCapSplit
public import SymPlGH.Problem.FirstRetainedCap
public import SymPlGH.Problem.Ordered.OrderedRedexDiskGluing

/-!
# Read the head after its one consumed original cap

The positively traversed complement has exactly the tail of the
original head row recut at the incoming cap. The times locate
the same literal old points on that arc.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.NumberedRimCapMeasure

open Set unitInterval RibbonDrawing PlaneDrawing

variable {J : Type*} {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}
variable (row : NumberedRimCapMeasure H cap) (first : Fin (Nat.card J))

private theorem rest_clock (s t : I) :
    Icc.convexComb s (1 : I) t = middleParameter s 1 le_top t := by
  apply Subtype.ext
  rw [Icc.coe_convexComb]
  change (1-(t : ℝ))*(s : ℝ)+(t : ℝ)*1 = (s : ℝ)+(1-(s : ℝ))*(t : ℝ)
  ring

/-- The exact order on the head complement, when its incoming cap
is first in the recut row. -/
theorem exists_orderedRestAtFirst (atStart : first.val = 0)
    (point : J → Plane) (common : Set Plane)
    (reads : ∀ a, cap a PlaneDrawing.half = point a)
    (live : frontier (homeomorphicClosedDisk H) ∩ common = range point)
    (simple : Function.Injective (cap (row.label first))) :
    ∃ (other : List J)
      (arc : OrderedRedexBoundaryArc common (point ∘ other.get)
        (cap (row.label first) (orientedTime (row.reverseCap (row.label first)) 1))
        (cap (row.label first) (orientedTime (row.reverseCap (row.label first)) 0))),
      List.ofFn row.label = row.label first :: other ∧ arc.path = (row.splitAtCap first).rest := by
  let S := row.splitAtCap first
  let word := List.ofFn row.label
  let other := word.tail
  have started : word = row.label first :: other := by
    have head : word.head? = some (row.label first) := by
      have positive : 0 < Nat.card J := Nat.zero_lt_of_lt first.isLt
      simp only [word,List.head?_eq_getElem?,List.getElem?_ofFn,dite_eq_left positive]
      exact congrArg (some ∘ row.label) (Fin.ext atStart.symm)
    change (List.ofFn row.label) = row.label first :: (List.ofFn row.label).tail
    change (List.ofFn row.label).head? = _ at head
    generalize same : List.ofFn row.label = contents at head ⊢
    cases contents with
    | nil => simp at head
    | cons a l =>
      change some a = some (row.label first) at head
      exact congrArg (· :: l) (Option.some.inj head)
  let lift (i : Fin other.length) : Fin (Nat.card J) :=
    ⟨i.val+1,by
      have sizes := congrArg List.length started
      have inside := i.isLt
      simp only [word,List.length_ofFn,List.length_cons] at sizes
      omega⟩
  have readName (i : Fin other.length) : row.label (lift i) = other.get i := by
    have read := congrArg (·[i.val+1]?) started
    have old : i.val+1 < word.length := by
      change i.val+1 < (List.ofFn row.label).length
      rw [List.length_ofFn]
      exact (lift i).isLt
    rw [List.getElem?_eq_getElem old,List.getElem?_cons_succ,List.getElem?_eq_getElem i.isLt] at read
    simp only [word,List.getElem_ofFn] at read
    exact Option.some.inj read
  have later (i : Fin other.length) : first < lift i := by
    change first.val < i.val+1
    omega
  let clock := (row.first first)
  let seen (i : Fin other.length) := recutRimTime clock (row.centre (lift i))
  have pastCap (i : Fin other.length) : row.last first < row.centre (lift i) :=
    (row.separated (later i)).trans (row.centreBetween (lift i)).1
  have clockBeforeEnd (i : Fin other.length) : seen i < (1 : I) :=
    (recutRimTime_inside (row.centre_inside (lift i))
      ((row.centreBetween first).1.trans ((row.centreBetween first).2.trans (pastCap i))).ne').2
  have loHi : clock ≤ row.last first :=
    ((row.centreBetween first).1.trans (row.centreBetween first).2).le
  have readTime (i : Fin other.length) : S.time < seen i := by
    change (recutRimTime clock (row.last first) : ℝ) < (recutRimTime clock (row.centre (lift i)) : ℝ)
    rw [recut_time_of_le _ _ loHi,recut_time_of_le _ _ (loHi.trans (pastCap i).le)]
    exact sub_lt_sub_right (show (row.last first : ℝ) < (row.centre (lift i) : ℝ) from pastCap i) _
  have timeOrder : StrictMono seen := by
    intro i j before
    change (recutRimTime clock (row.centre (lift i)) : ℝ) < (recutRimTime clock (row.centre (lift j)) : ℝ)
    rw [recut_time_of_le _ _ (loHi.trans (pastCap i).le),recut_time_of_le _ _ (loHi.trans (pastCap j).le)]
    have rank : lift i < lift j := Nat.succ_lt_succ before
    exact sub_lt_sub_right (show (row.centre (lift i) : ℝ) < (row.centre (lift j) : ℝ) from row.centres_ordered rank) _
  let param := middleParameter S.time 1 le_top
  have onto (i : Fin other.length) : ∃ t, param t = seen i :=
    middleParameter_surjective_Icc _ _ S.proper.2 (readTime i).le (clockBeforeEnd i).le
  let time (i : Fin other.length) := (onto i).choose
  have atTime (i : Fin other.length) : param (time i) = seen i := (onto i).choose_spec
  have tracking (i : Fin other.length) : S.rest (time i) = point (other.get i) := by
    rw [ChartRimSplit.rest_apply,rest_clock]
    change roundRimTraversal H S.base (param (time i)) = _
    rw [atTime]
    change roundRimTraversal H (recutRimBase row.base clock) (recutRimTime clock (row.centre (lift i))) = _
    rw [roundRimTraversal_recut,← row.centreRead,reads,readName]
  have exactNames : range S.rest ∩ common = range (point ∘ other.get) := by
    apply Subset.antisymm
    · intro z hz
      have onRim : z ∈ frontier (homeomorphicClosedDisk H) := S.rim.symm.subset (Or.inl hz.1)
      obtain ⟨a,read⟩ := live ▸ (show z ∈ frontier (homeomorphicClosedDisk H) ∩ common from ⟨onRim,hz.2⟩)
      have offFirst : a ≠ row.label first := by
        intro same
        subst a
        have onCap : z ∈ range S.first := (row.splitAtCap_first_range first simple).symm.subset ⟨PlaneDrawing.half,(reads _).trans read⟩
        rcases mem_insert_iff.mp (S.meets ⟨hz.1,onCap⟩) with left | right
        · have impossible : PlaneDrawing.half = orientedTime (row.reverseCap (row.label first)) 0 :=
            simple ((reads _).trans (read.trans left))
          cases h : row.reverseCap (row.label first) <;> rw [h] at impossible <;>
            have bad := congrArg Subtype.val impossible <;> norm_num [orientedTime,reverseTime,PlaneDrawing.half] at bad
        · have impossible : PlaneDrawing.half = orientedTime (row.reverseCap (row.label first)) 1 :=
            simple ((reads _).trans (read.trans (mem_singleton_iff.mp right)))
          cases h : row.reverseCap (row.label first) <;> rw [h] at impossible <;>
            have bad := congrArg Subtype.val impossible <;> norm_num [orientedTime,reverseTime,PlaneDrawing.half] at bad
      have present : a ∈ word := List.mem_ofFn.mpr ⟨row.label.symm a,row.label.apply_symm_apply a⟩
      rw [started,List.mem_cons] at present
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (present.resolve_left offFirst)
      exact ⟨j,read⟩
    · rintro z ⟨i,rfl⟩
      have onRest : point (other.get i) ∈ range S.rest := ⟨time i,tracking i⟩
      exact ⟨onRest,(live.symm.subset (mem_range_self (other.get i))).2⟩
  refine ⟨other,⟨S.rest,S.rest_simple,time,?_,?_,tracking,exactNames⟩,started,rfl⟩
  · intro i
    change (0 : I) < time i ∧ time i < (1 : I)
    constructor
    · apply (middleParameter_strictMono S.time (1 : I) (show S.time < (1 : I) from S.proper.2)).lt_iff_lt.mp
      change param 0 < param (time i)
      rw [middleParameter_zero,atTime]
      exact readTime i
    · apply (middleParameter_strictMono S.time (1 : I) (show S.time < (1 : I) from S.proper.2)).lt_iff_lt.mp
      change param (time i) < param 1
      rw [middleParameter_one,atTime]
      exact clockBeforeEnd i
  · intro i j prior
    apply (middleParameter_strictMono S.time (1 : I) (show S.time < (1 : I) from S.proper.2)).lt_iff_lt.mp
    change param (time i) < param (time j)
    rw [atTime,atTime]
    exact timeOrder prior

end PlanarHom.MultiGraph.NumberedRimCapMeasure
