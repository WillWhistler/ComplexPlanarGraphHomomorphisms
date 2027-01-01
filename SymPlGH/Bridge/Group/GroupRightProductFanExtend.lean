module

public import SymPlGH.Bridge.Palette.PaletteRightFanExtend
public import SymPlGH.Bridge.Group.GroupRightProductFanIdentityPinLast
public import SymPlGH.Core.Finite.FiniteGroupProductFanExtend

/-!
# Physical extension of a clockwise group-product fan

The planar two-join construction extends an actual product fan by one
port using a physical inversion cup and an actual ternary product fan.
The internal labels are unique, so the extension has coefficient one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {G F : Type} [Group G] [Field F] {d : ℕ}

private theorem groupRightProductFanTable_snoc
    (basis : G ≃ Domain d) (a : ℕ)
    (left : Fin a → Domain d) (x : Domain d) :
    groupRightProductFanTable (F := F) basis (a+1)
        (Fin.snoc left x) =
      if (List.ofFn (fun i => basis.symm (left i))).prod *
          basis.symm x = 1 then 1 else 0 := by
  let word : Fin (a+1) → Domain d := Fin.snoc left x
  have hword :
      (fun i : Fin (a+1) => basis.symm (word i)) =
        Fin.append (fun i => basis.symm (left i))
          (fun _ : Fin 1 => basis.symm x) := by
    funext i
    cases i using Fin.lastCases with
    | last =>
        have hlast : Fin.last a = Fin.natAdd a (0 : Fin 1) :=
          Fin.ext rfl
        rw [hlast, Fin.append_right]
        change basis.symm (word (Fin.natAdd a 0)) = basis.symm x
        rw [← hlast]
        simp [word]
    | cast j =>
        have hcast : j.castSucc = Fin.castAdd 1 j := Fin.ext rfl
        rw [hcast, Fin.append_left]
        change basis.symm (word (Fin.castAdd 1 j)) =
          basis.symm (left j)
        rw [← hcast]
        simp [word]
  change (if (List.ofFn (fun i => basis.symm (word i))).prod = 1
      then (1 : F) else 0) = _
  simp only [hword,
    List.ofFn_fin_append, List.prod_append]
  simp

private theorem groupRightProductFanTable_cons_two
    (basis : G ≃ Domain d)
    (y : Domain d) (right : Fin 2 → Domain d) :
    groupRightProductFanTable (F := F) basis 3
        (Fin.cons y right) =
      if basis.symm y * basis.symm (right 0) *
          basis.symm (right 1) = 1 then 1 else 0 := by
  rw [groupRightProductFanTable_three]
  rfl

private theorem groupRightProductFanTable_append_two
    (basis : G ≃ Domain d) (a : ℕ)
    (left : Fin a → Domain d) (right : Fin 2 → Domain d) :
    groupRightProductFanTable (F := F) basis (a+2)
        (Fin.append left right) =
      if (List.ofFn (fun i => basis.symm (left i))).prod *
          basis.symm (right 0) * basis.symm (right 1) = 1
      then 1 else 0 := by
  have hword :
      (fun i : Fin (a+2) => basis.symm (Fin.append left right i)) =
        Fin.append (fun i => basis.symm (left i))
          (fun i => basis.symm (right i)) := by
    funext i
    cases i using Fin.addCases with
    | left j => simp
    | right j => simp
  simp only [groupRightProductFanTable, hword,
    List.ofFn_fin_append, List.prod_append]
  simp [List.ofFn_succ, List.ofFn_zero, mul_assoc]

/-- Extending a unit-weight ordered product fan gives the product fan
on its two surviving blocks, without commuting any group factors. -/
theorem rightFanExtend_groupProductTable
    [Fintype G]
    (palette : Palette F d) (basis : G ≃ Domain d)
    (a : ℕ) (ha : 0 < a)
    (fan : PaletteFormalBoundary palette
      (fun _ : Fin (a+1) => false))
    (cup : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (ternary : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (hfan : ∀ assignment,
      fan.sourceValue assignment =
        groupRightProductFanTable basis (a+1) assignment)
    (hcup : ∀ assignment,
      cup.sourceValue assignment =
        if basis.symm (assignment 0) *
            basis.symm (assignment 1) = 1 then 1 else 0)
    (hternary : ∀ assignment,
      ternary.sourceValue assignment =
        groupRightProductFanTable basis 3 assignment)
    (assignment : Fin (a+2) → Domain d) :
    (rightFanExtend a ha palette fan cup ternary).sourceValue
        assignment =
      groupRightProductFanTable basis (a+2) assignment := by
  let left : Fin a → Domain d := assignment ∘ Fin.castAdd 2
  let right : Fin 2 → Domain d := assignment ∘ Fin.natAdd a
  have hsplit : Fin.append left right = assignment :=
    Fin.append_castAdd_natAdd
  rw [← hsplit, rightFanExtend_value,
    groupRightProductFanTable_append_two]
  simp_rw [hfan, hcup, hternary,
    groupRightProductFanTable_snoc,
    groupRightProductFanTable_cons_two]
  let p : G := (List.ofFn (fun i => basis.symm (left i))).prod
  change
    (∑ y : Domain d, (∑ x : Domain d,
        (if p * basis.symm x = 1 then (1 : F) else 0) *
          (if basis.symm x * basis.symm y = 1 then (1 : F) else 0)) *
        (if basis.symm y * basis.symm (right 0) *
            basis.symm (right 1) = 1 then (1 : F) else 0)) =
      if p * basis.symm (right 0) * basis.symm (right 1) = 1
      then 1 else 0
  calc
    _ = ∑ y : G, (∑ x : G,
        (if p * x = 1 then (1 : F) else 0) *
          (if x * y = 1 then (1 : F) else 0)) *
        (if y * basis.symm (right 0) *
            basis.symm (right 1) = 1 then (1 : F) else 0) := by
      symm
      apply Fintype.sum_equiv basis
      intro y
      simp only [Equiv.symm_apply_apply]
      congr 1
      exact Fintype.sum_equiv basis _ _ (by intro x; simp)
    _ = _ := SymPlGH.Core.group_product_fan_extend_weight
      p (basis.symm (right 0)) (basis.symm (right 1))

end SymPlGH.Bridge
