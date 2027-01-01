module

public import SymPlGH.Diagram.CodeClosedEdgeCutWellFormed
public import SymPlGH.Diagram.CodeGlue

/-!
# Old flags through cut and canonical re-gluing

The two fresh boundary flags are appended last. Canonical two-position
survivor compression therefore maps every old flag to the original
numeric index. This is the first finite identification needed to show
that re-gluing a cut edge recovers the original map.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

open SymPlGH.Encoding.IndexRemoval

/-- The first fresh boundary position created by cutting an edge. -/
def cutFreshZero (code : ShapeCode)
    (selected : Fin code.flag_count) :
    Fin (code.cutEdge selected).boundaryCount :=
  Fin.natAdd code.boundaryCount (0 : Fin 2)

/-- The second fresh boundary position created by cutting an edge. -/
def cutFreshOne (code : ShapeCode)
    (selected : Fin code.flag_count) :
    Fin (code.cutEdge selected).boundaryCount :=
  Fin.natAdd code.boundaryCount (1 : Fin 2)

/-- The two fresh boundary flags created by cutting an edge are distinct. -/
theorem cutFreshZero_ne_one
    (code : ShapeCode) (selected : Fin code.flag_count) :
    cutFreshZero code selected ≠ cutFreshOne code selected := by
  intro h
  have := Fin.natAdd_injective _ _ h
  exact (by decide : (0 : Fin 2) ≠ 1) this

/-- Cut an edge and glue its two fresh boundary positions back together. -/
def cutReglue (code : ShapeCode) (hwell : code.WellFormed)
    (selected : Fin code.flag_count) : ShapeCode :=
  (code.cutEdge selected).gluePair
    (code.cutEdge_wellFormed hwell selected)
    (cutFreshZero code selected) (cutFreshOne code selected)
    (cutFreshZero_ne_one code selected)

/-- Cutting and regluing keeps the number of flags. -/
@[simp] theorem cutReglue_flagCount
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected : Fin code.flag_count) :
    (cutReglue code hwell selected).flag_count = code.flag_count := by
  simp [cutReglue, cutFreshZero, cutFreshOne]

theorem old_ne_fresh
    {n : ℕ} (old : Fin n) (fresh : Fin 2) :
    Fin.castAdd 2 old ≠ Fin.natAdd n fresh := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Each old flag is a survivor of re-gluing the two new boundary
positions. -/
def cutOldSurvivor
    (code : ShapeCode) (selected : Fin code.flag_count)
    (flag : Fin code.flag_count) :
    {old : Fin (code.cutEdge selected).flag_count //
      old ≠ (code.cutEdge selected).boundaryFlag
        (cutFreshZero code selected) ∧
      old ≠ (code.cutEdge selected).boundaryFlag
        (cutFreshOne code selected)} :=
  ⟨Fin.castAdd 2 flag,
    by simpa [cutFreshZero] using old_ne_fresh flag (0 : Fin 2),
    by simpa [cutFreshOne] using old_ne_fresh flag (1 : Fin 2)⟩

/-- Order-preserving survivor compression does not renumber any old
flag when the two deleted boundary flags were appended last. -/
theorem cutOldSurvivor_val
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected flag : Fin code.flag_count) :
    ((code.cutEdge selected).survivingFlagEquiv
      (code.cutEdge_wellFormed hwell selected)
      (cutFreshZero code selected) (cutFreshOne code selected)
      (cutFreshZero_ne_one code selected)
      (cutOldSurvivor code selected flag)).val = flag.val := by
  rw [survivingFlagEquiv_val]
  have hfirst : ¬ code.flag_count < flag.val := by omega
  have hsecond : ¬ code.flag_count + 1 < flag.val := by omega
  simp [cutOldSurvivor, cutFreshZero, cutFreshOne,
    compressTwo, removedBelow, hfirst, hsecond]

/-- The original flag set and the re-glued flag set have the same
canonical numbering. -/
def cutReglueFlagEquiv
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected : Fin code.flag_count) :
    Fin code.flag_count ≃ Fin (cutReglue code hwell selected).flag_count :=
  Equiv.cast (congrArg Fin (cutReglue_flagCount code hwell selected).symm)

/-- The flag equivalence of cut and reglue agrees with the surviving flag equivalence of the cut on
    surviving flags. -/
theorem cutReglueFlagEquiv_eq_survivor
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected flag : Fin code.flag_count) :
    cutReglueFlagEquiv code hwell selected flag =
      (code.cutEdge selected).survivingFlagEquiv
        (code.cutEdge_wellFormed hwell selected)
        (cutFreshZero code selected) (cutFreshOne code selected)
        (cutFreshZero_ne_one code selected)
        (cutOldSurvivor code selected flag) := by
  apply Fin.ext
  rw [cutOldSurvivor_val code hwell selected flag]
  rfl

/-- Expanding a re-glued old flag through the canonical survivor
equivalence returns its original flag in the cut code. -/
theorem cutReglueFlagEquiv_symm_survivor
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected flag : Fin code.flag_count) :
    ((code.cutEdge selected).survivingFlagEquiv
      (code.cutEdge_wellFormed hwell selected)
      (cutFreshZero code selected) (cutFreshOne code selected)
      (cutFreshZero_ne_one code selected)).symm
        (cutReglueFlagEquiv code hwell selected flag) =
      cutOldSurvivor code selected flag := by
  rw [cutReglueFlagEquiv_eq_survivor]
  exact Equiv.symm_apply_apply _ _

end SymPlGH.Diagram.ShapeCode
