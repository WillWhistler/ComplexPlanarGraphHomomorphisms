module

public import SymPlGH.Problem.BlackFace.BlackFaceOriginalMarkedSite

/-!
# Number the three physical ports at an actual checkerboard site

Each printed arm contributes its signed class port and the two
matrix rails of its paired black corner. The indices are assigned
in the order of the actual site circuit, including the adjacency
across the initial printed cut on the left shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

/-- The native site circuit prints one consecutive triple for
each signed arm. -/
def checkerboardSiteTripleIndex (n : ℕ) :
    (Fin (n+1) × Fin 3) ≃ Fin (checkerboardSiteArity n) where
  toFun p := ⟨3*p.1.val+p.2.val,by
    rw [checkerboardSiteArity_eq]
    have i := p.1.isLt
    have j := p.2.isLt
    omega⟩
  invFun i := (⟨i.val/3,by
    have range : i.val < 3*(n+1) := i.isLt.trans_eq (checkerboardSiteArity_eq n)
    omega⟩,⟨i.val%3,Nat.mod_lt _ (by decide)⟩)
  left_inv := by
    rintro ⟨i,j⟩
    apply Prod.ext <;> apply Fin.ext
    · change (3*i.val+j.val)/3 = i.val
      have bound := j.isLt
      omega
    · change (3*i.val+j.val)%3 = j.val
      have bound := j.isLt
      omega
  right_inv i := Fin.ext (by
    change 3*(i.val/3)+i.val%3 = i.val
    omega)

/-- The index of rail `r` of arm `a` is `3a + r`. -/
@[simp] theorem checkerboardSiteTripleIndex_val (n : ℕ) (arm : Fin (n+1)) (rail : Fin 3) :
    (checkerboardSiteTripleIndex n (arm,rail)).val = 3*arm.val+rail.val := rfl

/-- At this exact starting position the circuit reads the
arm and the two leaf rails in the given order. -/
theorem checkerboardSitePins_at_triple {C : Type} (n : ℕ) (pins : Fin (n+1) → Fin 3 → C)
    (arm : Fin (n+1)) (rail : Fin 3) :
    checkerboardSitePins n pins (checkerboardSiteTripleIndex n (arm,rail)) = pins arm rail := by
  induction n with
  | zero =>
    have first := Fin.eq_zero arm
    subst arm
    have index : checkerboardSiteTripleIndex 0 (0,rail) = rail := Fin.ext (by simp)
    rw [index]
    rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun arm => ?_) arm
    · have index : checkerboardSiteTripleIndex (n+1) (0,rail) = Fin.castAdd (checkerboardSiteArity n) rail :=
        Fin.ext (by simp)
      rw [index]
      exact Fin.append_left _ _ _
    · have index : checkerboardSiteTripleIndex (n+1) (arm.succ,rail) =
          Fin.natAdd 3 (checkerboardSiteTripleIndex n (arm,rail)) := by
        apply Fin.ext
        simp only [checkerboardSiteTripleIndex_val,Fin.val_natAdd,Fin.val_succ]
        omega
      rw [index]
      change (Fin.append (pins 0) (checkerboardSitePins n (pins ∘ Fin.succ))) _ = _
      rw [Fin.append_right,ih]
      rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFaceSiteRailSlots.map := publicBlockFaceMap input
open BlackFaceSiteRailSlots
variable (well : (map input).WellFormed)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (v : PublicExteriorSite input)

/-- The rail slots of a site: printed arms and leaves. -/
abbrev CheckerboardSiteRailSlot :=
  CheckerboardPrintedArms input v ⊕ (CheckerboardPrintedLeaves input v × Fin 2)

variable (n : ℕ) (count : (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length = n+1)

def BlackFaceSiteRailSlots.armOrder : Fin (n+1) ≃ CheckerboardPrintedArms input v :=
  (finCongr count.symm).trans (checkerboardPrintedArmOrder input success v)
abbrev BlackFaceSiteRailSlots.leafOf := checkerboardPrintedArmLeafPair input well success v

/-- Assign the single signed arm and both host rails to their
literal old addressed occurrences. -/
def checkerboardSiteTripleSlot : (Fin (n+1) × Fin 3) ≃ CheckerboardSiteRailSlot input v where
  toFun p := Fin.cases (.inl (armOrder input success v n count p.1))
    (fun rail => .inr (leafOf input well success v (armOrder input success v n count p.1),rail)) p.2
  invFun
    | .inl arm => ((armOrder input success v n count).symm arm,0)
    | .inr (leaf,rail) => ((armOrder input success v n count).symm ((leafOf input well success v).symm leaf),rail.succ)
  left_inv := by
    rintro ⟨arm,rail⟩
    refine Fin.cases ?_ (fun j => ?_) rail
    · simp only [Fin.cases_zero,Equiv.symm_apply_apply]
    · simp only [Fin.cases_succ,Equiv.symm_apply_apply]
  right_inv := by
    rintro (arm | ⟨leaf,rail⟩)
    · simp only [Fin.cases_zero,Equiv.apply_symm_apply]
    · simp only [Fin.cases_succ,Equiv.apply_symm_apply]

/-- The native output word is exactly the indexed occurrence
set, with two independent positions at every old black visit. -/
def checkerboardSiteRailSlot : Fin (checkerboardSiteArity n) ≃ CheckerboardSiteRailSlot input v :=
  (checkerboardSiteTripleIndex n).symm.trans (checkerboardSiteTripleSlot input well success v n count)

/-- The rail slot at triple index `(arm, 0)` is the arm in arm order. -/
theorem checkerboardSiteRailSlot_arm (arm : Fin (n+1)) :
    checkerboardSiteRailSlot input well success v n count (checkerboardSiteTripleIndex n (arm,0)) =
      .inl (armOrder input success v n count arm) := by
  unfold checkerboardSiteRailSlot
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

/-- The rail slot at triple index `(arm, rail + 1)` is the leaf of that arm together with `rail`. -/
theorem checkerboardSiteRailSlot_leaf (arm : Fin (n+1)) (rail : Fin 2) :
    checkerboardSiteRailSlot input well success v n count (checkerboardSiteTripleIndex n (arm,rail.succ)) =
      .inr (leafOf input well success v (armOrder input success v n count arm),rail) := by
  unfold checkerboardSiteRailSlot
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

end SymPlGH.Record
