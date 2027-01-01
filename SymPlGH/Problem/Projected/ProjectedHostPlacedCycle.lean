module

public import SymPlGH.Problem.Projected.ProjectedHostPlacedLinks
public import SymPlGH.Problem.NativeSeam.NativeSeamRegionReplacement
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoOpenedHost
public import Mathlib.Data.List.Rotate
public import SymPlGH.Problem.HolantNetworkHost

/-!
# The measured interval of the issued two-ended host opening
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire)

/-- The whole contour retains the join at its old base as well as the
joins between consecutive factors of its printed row. -/
structure PlacedHostFactorCycle (factors : List ProjectedHostTree) where
  sockets : Fin factors.length → (Wire × Bool) × (Wire × Bool)
  link : ∀ i : Fin factors.length,
    A.HostSocketLink (sockets i).2 (sockets (finRotate factors.length i)).1

namespace PlacedHostFactorCycle

/-- The factor row together with its placement and directed wire
types. Equality here carries every dependent row index. -/
structure Packed (R : ResiduePalette P) where
  Site : Type
  Wire : Type
  Port : Site → Type
  placement : NativeSeamPlacement R Port Wire
  factors : List ProjectedHostTree
  cycle : PlacedHostFactorCycle placement factors

variable {A} {factors changed : List ProjectedHostTree}

/-- Read the complete data of this literal host cycle. -/
def pack (cycle : PlacedHostFactorCycle A factors) : Packed R :=
  ⟨C,Wire,Port,A,factors,cycle⟩

end PlacedHostFactorCycle

namespace PlacedHostFactorRow

variable {A} {first last : List ProjectedHostTree}

/-- Join two ordered factor rows through their actual seam. Vacant
rows use no seam, and the other row keeps its original ranks. -/
def append (left : PlacedHostFactorRow A first) (right : PlacedHostFactorRow A last)
    (seam : ∀ (i : Fin first.length) (j : Fin last.length), i.val+1 = first.length → j.val = 0 →
      A.HostSocketLink (left.sockets i).2 (right.sockets j).1) :
    PlacedHostFactorRow A (first ++ last) := by
  let sockets (i : Fin (first ++ last).length) := if h : i.val < first.length then left.sockets ⟨i.val,h⟩
    else right.sockets ⟨i.val-first.length,by have fit := i.isLt; simp only [List.length_append] at fit; omega⟩
  refine ⟨sockets,?_⟩
  intro i next
  dsimp only [sockets]
  by_cases inLeft : i.val < first.length
  · rw [dite_eq_left inLeft]
    by_cases nextLeft : i.val+1 < first.length
    · rw [dite_eq_left (show (⟨i.val+1,next⟩ : Fin (first ++ last).length).val < first.length from nextLeft)]
      exact left.link ⟨i.val,inLeft⟩ nextLeft
    · rw [dite_eq_right (show ¬ (⟨i.val+1,next⟩ : Fin (first ++ last).length).val < first.length from nextLeft)]
      exact seam _ _ (by change i.val+1 = first.length; omega) (by change i.val+1-first.length = 0; omega)
  · have after : ¬ (⟨i.val+1,next⟩ : Fin (first ++ last).length).val < first.length := by
      change ¬ i.val+1 < first.length
      omega
    rw [dite_eq_right inLeft,dite_eq_right after]
    have fit : i.val-first.length+1 < last.length := by simp only [List.length_append] at next; omega
    have nextRank : (⟨i.val-first.length+1,fit⟩ : Fin last.length) =
        ⟨i.val+1-first.length,by omega⟩ := Fin.ext (by
        change i.val-first.length+1 = i.val+1-first.length
        omega)
    exact nextRank ▸ right.link ⟨i.val-first.length,by omega⟩ fit

end PlacedHostFactorRow

namespace PlacedHostFactorCycle

variable {A} {factors : List ProjectedHostTree}

/-- Open at the printed base without changing any position's socket. -/
def toRow (contour : PlacedHostFactorCycle A factors) : PlacedHostFactorRow A factors where
  sockets := contour.sockets
  link i next := by
    have step : finRotate factors.length i = ⟨i.val+1,next⟩ := by
      apply Fin.ext
      rw [finRotate_apply,Fin.val_add_one_of_lt' next]
    simpa only [step] using contour.link i

/-- The entire factor cycle lies outside the local replacement. -/
structure Avoids (row : PlacedHostFactorCycle A factors) (selected : Set C) : Prop where
  ports : ∀ i (b : Bool), (A.ends.symm (if b then (row.sockets i).2 else (row.sockets i).1)).1 ∉ selected
  joins : ∀ i, (row.link i).Avoids selected

def rank_projectedHostPlacedCycle (factors : List ProjectedHostTree) (offset : ℕ) (i : Fin (factors.rotate offset).length) :
    Fin factors.length :=
  ⟨(i.val+offset) % factors.length,Nat.mod_lt _ (List.length_rotate _ _ ▸ i.pos)⟩

/-- The value of a rotated index is the successor modulo the length. -/
theorem placedCycle_rotateValue {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val+1) % n := by
  have : NeZero n := ⟨i.pos.ne'⟩
  rw [finRotate_apply]
  change (i.val + 1 % n) % n = _
  exact Nat.add_mod_mod _ _ _

/-- Close an open factor row through its actual final seam. -/
def ofRow (row : PlacedHostFactorRow A factors)
    (close : ∀ (i j : Fin factors.length), i.val+1 = factors.length → j.val = 0 →
      A.HostSocketLink (row.sockets i).2 (row.sockets j).1) : PlacedHostFactorCycle A factors where
  sockets := row.sockets
  link i := by
    by_cases advance : i.val+1 < factors.length
    · have next : finRotate factors.length i = ⟨i.val+1,advance⟩ :=
        Fin.ext ((placedCycle_rotateValue i).trans (Nat.mod_eq_of_lt advance))
      rw [next]
      exact row.link i advance
    · have endOfRow : i.val+1 = factors.length := by have fit := i.isLt; omega
      exact close i _ endOfRow (by rw [placedCycle_rotateValue,endOfRow,Nat.mod_self])

theorem ProjectedHostPlacedCycle.nextRank (factors : List ProjectedHostTree) (offset : ℕ) (i : Fin (factors.rotate offset).length) :
    rank_projectedHostPlacedCycle factors offset (finRotate _ i) = finRotate _ (rank_projectedHostPlacedCycle factors offset i) := by
  apply Fin.ext
  rw [placedCycle_rotateValue]
  change ((finRotate _ i).val+offset) % factors.length =
    (((i.val+offset) % factors.length)+1) % factors.length
  have size := congrArg (fun n => (i.val+1) % n) (List.length_rotate factors offset)
  rw [placedCycle_rotateValue,size,Nat.mod_add_mod,Nat.mod_add_mod]
  exact congrArg (· % factors.length) (Nat.add_right_comm _ _ _)
open ProjectedHostPlacedCycle

/-- Rebase at the actual old rank. This keeps whole factors and
their same joining tiles or connectors. -/
def rotate (contour : PlacedHostFactorCycle A factors) (offset : ℕ) :
    PlacedHostFactorCycle A (factors.rotate offset) where
  sockets := contour.sockets ∘ rank_projectedHostPlacedCycle factors offset
  link i := by
    change A.HostSocketLink _ (contour.sockets (rank_projectedHostPlacedCycle factors offset (finRotate _ i))).1
    rw [nextRank]
    exact contour.link (rank_projectedHostPlacedCycle factors offset i)

section Cut

variable {front rear : List ProjectedHostTree}
  (cycle : PlacedHostFactorCycle A (front ++ rear))

def ProjectedHostPlacedCycle.frontIndex (i : Fin front.length) : Fin (front ++ rear).length :=
  (Fin.castAdd rear.length i).cast List.length_append.symm

def rearIndex (i : Fin rear.length) : Fin (front ++ rear).length :=
  (Fin.natAdd front.length i).cast List.length_append.symm

def linkAt (i j : Fin (front ++ rear).length)
    (consecutive : (i.val+1) % (front ++ rear).length = j.val) :
    A.HostSocketLink (cycle.sockets i).2 (cycle.sockets j).1 :=
  (Fin.ext ((placedCycle_rotateValue i).trans consecutive) : finRotate _ i = j) ▸ cycle.link i

/-- The first row of the cut uses the original factor positions. -/
def frontRow : PlacedHostFactorRow A front where
  sockets i := cycle.sockets (frontIndex i)
  link i next := cycle.linkAt (frontIndex i) (frontIndex ⟨i.val+1,next⟩) (by
    change (i.val+1) % (front ++ rear).length = i.val+1
    rw [List.length_append,Nat.mod_eq_of_lt (by omega)])

/-- The second row of the cut keeps the shifted original positions. -/
def rearRow : PlacedHostFactorRow A rear where
  sockets i := cycle.sockets (rearIndex i)
  link i next := cycle.linkAt (rearIndex i) (rearIndex ⟨i.val+1,next⟩) (by
    change (front.length+i.val+1) % (front ++ rear).length = front.length+(i.val+1)
    rw [List.length_append,Nat.mod_eq_of_lt (by omega),Nat.add_assoc])

/-- The original forward path across the seam of the two rows. -/
def frontToRear (i : Fin front.length) (j : Fin rear.length)
    (last : i.val+1 = front.length) (first : j.val = 0) :
    A.HostSocketLink (cycle.frontRow.sockets i).2 (cycle.rearRow.sockets j).1 :=
  cycle.linkAt (frontIndex i) (rearIndex j) (by
    change (i.val+1) % (front ++ rear).length = front.length+j.val
    rw [List.length_append,last,first,Nat.add_zero,Nat.mod_eq_of_lt (by have fit := j.isLt; omega)])

/-- The other seam uses the original cyclic closing path. -/
def rearToFront (i : Fin rear.length) (j : Fin front.length)
    (last : i.val+1 = rear.length) (first : j.val = 0) :
    A.HostSocketLink (cycle.rearRow.sockets i).2 (cycle.frontRow.sockets j).1 :=
  cycle.linkAt (rearIndex i) (frontIndex j) (by
    change (front.length+i.val+1) % (front ++ rear).length = j.val
    rw [List.length_append,Nat.add_assoc,last,Nat.mod_self,first])

/-- When the rear row is empty, one retained path connects the two
outer sockets of the front. -/
def aroundFront (empty : rear = []) (i j : Fin front.length)
    (last : i.val+1 = front.length) (first : j.val = 0) :
    A.HostSocketLink (cycle.frontRow.sockets i).2 (cycle.frontRow.sockets j).1 :=
  cycle.linkAt (frontIndex i) (frontIndex j) (by
    change (i.val+1) % (front ++ rear).length = j.val
    rw [empty,List.append_nil,last,Nat.mod_self,first])

end Cut

end PlacedHostFactorCycle

namespace BlackBigonProjectedFactorCut

variable {A} {host : ProjectedHostTree} {marks : LiveHostProjectorMark × LiveHostProjectorMark}
  (cut : BlackBigonProjectedFactorCut host marks)

end BlackBigonProjectedFactorCut

namespace CheckerboardDegreeTwoOpenedHost

variable {A} {step : FieldedCheckerboardStep} {registry : List ℕ} {host : ProjectedHostTree}
  {arc : DegreeTwoWrappedArcsOutput}
  (opening : CheckerboardDegreeTwoOpenedHost step registry host arc)

end CheckerboardDegreeTwoOpenedHost
end SymPlGH.Record

namespace SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement

open SymPlGH.Record Set

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire Y E : Type} {Port : C → Type} {NewPort : Y → Type}
  {A : NativeSeamPlacement R Port Wire} {selected : Set C} {clip : Option (A.ExteriorClip selected)}
  (patch : A.RegionReplacement selected NewPort E clip)

variable {factors : List ProjectedHostTree} (row : PlacedHostFactorCycle A factors)
  (outside : row.Avoids selected)

end SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement
