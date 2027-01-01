module

public import SymPlGH.Paper.Section14RecordMoveM2Op
public import SymPlGH.Paper.Section14RecordDenotes

/-!
# The legs of the record after the contraction (Lemma 14.8)

After the contraction at `z` (`m2Op`) the legs of the record are named as follows (`Record.m2Naming`):

* the new crossing with key `K₀ = 2B` by the string `Y` of the moved interval has the strip legs `ys` reversed as its
  near side and the old legs of the interval (in the order of its contour) as its far side;
* the moved interval keeps its keys, and its legs are renamed to `yf`, in order;
* the crossings on the paths of the re-rooted trees are named by `rerootNaming` (the keys `B + key` name the exchanged
  sides of `key`), every other key as before;
* the steps of the normal form of the merged tree then name the merged crossings and readout leaves (`normNaming`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The naming after the contraction, before the normal form**: the key `K₀ = 2B` of the new crossing names on its
near side the strip legs `ys` reversed and on its far side the old legs `oldLegs` of the interval; a key of the moved
interval (`IK`) names its old leg renamed to `yf`; every other key is named through the re-rooting below `B`. -/
def m2BaseNaming (nm : Naming) (B : ℕ) (IK oldLegs yf ys : List ℕ) : Naming := fun κ s i =>
  if κ = 2 * B then
    (if s = nearSide then ys.reverse.getD i 0 else if s = farSide then oldLegs.getD i 0 else rerootNaming nm B κ s i)
  else if κ ∈ IK then renameTo oldLegs yf (nm κ s i)
  else rerootNaming nm B κ s i

namespace Record

variable (r : Record)

/-- The keys of the moved interval of the contraction at `d`. -/
def m2IK (d : ℕ) : List ℕ := intervalKeys (r.m2Interval (r.m2z d))

/-- The old legs of the moved interval, in the order of its contour. -/
def m2OldLegs (nm : Naming) (d : ℕ) : List ℕ := readingLegs r.program nm (intervalItems (r.m2Interval (r.m2z d)))

/-- **The naming of the legs after the contraction at `d`**, with the renamed legs `yf` of the moved interval and
the strip legs `ys`. -/
def m2Naming (nm : Naming) (d : ℕ) (yf ys : List ℕ) : Naming :=
  normNaming ((m2Merge (intervalPieces (r.m2Interval (r.m2z d))) (2 * r.keyBound)
    (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).2
    (r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d))) (r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d))))).norm
      ((m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1, 2 * r.keyBound + 1)).2.2
    (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys)

end Record

theorem m2BaseNaming_near (nm : Naming) (B : ℕ) (IK oldLegs yf ys : List ℕ) (i : ℕ) :
    m2BaseNaming nm B IK oldLegs yf ys (2 * B) nearSide i = ys.reverse.getD i 0 := by
  simp [m2BaseNaming]

theorem m2BaseNaming_far (nm : Naming) (B : ℕ) (IK oldLegs yf ys : List ℕ) (i : ℕ) :
    m2BaseNaming nm B IK oldLegs yf ys (2 * B) farSide i = oldLegs.getD i 0 := by
  simp [m2BaseNaming, nearSide, farSide]

theorem m2BaseNaming_interval (nm : Naming) (B : ℕ) (IK oldLegs yf ys : List ℕ) {κ : ℕ} (hκ : κ ≠ 2 * B)
    (hI : κ ∈ IK) (s i : ℕ) : m2BaseNaming nm B IK oldLegs yf ys κ s i = renameTo oldLegs yf (nm κ s i) := by
  simp [m2BaseNaming, hκ, hI]

theorem m2BaseNaming_other (nm : Naming) (B : ℕ) (IK oldLegs yf ys : List ℕ) {κ : ℕ} (hκ : κ ≠ 2 * B)
    (hI : κ ∉ IK) (s i : ℕ) : m2BaseNaming nm B IK oldLegs yf ys κ s i = rerootNaming nm B κ s i := by
  simp [m2BaseNaming, hκ, hI]

/-- The names of the near side of the new crossing are the strip legs reversed. -/
theorem names_m2BaseNaming_near (nm : Naming) (B : ℕ) (IK oldLegs yf ys : List ℕ) :
    names (m2BaseNaming nm B IK oldLegs yf ys) (2 * B) nearSide 0 ys.length = ys.reverse := by
  apply List.ext_getElem (by simp [length_names])
  intro i h₁ h₂
  simp only [names, List.getElem_map, List.getElem_range, Nat.zero_add, m2BaseNaming_near]
  rw [List.getD_eq_getElem _ _ h₂]

/-- The names of the far side of the new crossing are the old legs of the interval. -/
theorem names_m2BaseNaming_far (nm : Naming) (B : ℕ) (IK oldLegs yf ys : List ℕ) :
    names (m2BaseNaming nm B IK oldLegs yf ys) (2 * B) farSide 0 oldLegs.length = oldLegs := by
  apply List.ext_getElem (by simp [length_names])
  intro i h₁ h₂
  simp only [names, List.getElem_map, List.getElem_range, Nat.zero_add, m2BaseNaming_far]
  rw [List.getD_eq_getElem _ _ h₂]

/-- A key below `B` other than those of the moved interval keeps its names. -/
theorem m2BaseNaming_lt (nm : Naming) {B : ℕ} (IK oldLegs yf ys : List ℕ) {κ : ℕ} (hκ : κ < B) (hI : κ ∉ IK) :
    m2BaseNaming nm B IK oldLegs yf ys κ = nm κ := by
  funext s i
  rw [m2BaseNaming_other nm B IK oldLegs yf ys (by omega) hI, rerootNaming_lt nm hκ]

end SymPlGH.Paper.Section14Record
