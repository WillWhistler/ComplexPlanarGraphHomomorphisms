module

public import SymPlGH.Bridge.Palette.PaletteRightFanIdentityPinLast
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity

/-!
# One physical arity reduction of a charged product fan

A named right product fan and the named left identity pin are actual
palette corollas. Capping their adjacent final ports substitutes the
group identity into the fan's last clockwise slot, preserving the
ordered product condition and the exact unit coefficient.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement
open scoped Classical

variable {G : Type} [Group G]
variable {F : Type} [Field F] {d : ℕ}

/-- Clockwise negative product-fan table in a specified group basis. -/
noncomputable def groupRightProductFanTable
    (basis : G ≃ Domain d) (arity : ℕ)
    (assignment : Fin arity → Domain d) : F :=
  if (List.ofFn (fun slot => basis.symm (assignment slot))).prod = 1
  then 1 else 0

/-- The ternary instance reads its three group labels clockwise with
their original noncommutative order. -/
theorem groupRightProductFanTable_three
    (basis : G ≃ Domain d)
    (assignment : Fin 3 → Domain d) :
    groupRightProductFanTable (F := F) basis 3 assignment =
      if basis.symm (assignment 0) *
          basis.symm (assignment 1) *
          basis.symm (assignment 2) = 1 then 1 else 0 := by
  simp [groupRightProductFanTable, List.ofFn_succ, List.ofFn_zero,
    mul_assoc]

/-- A final identity coordinate does not change the ordered group
product. The statement uses the same port order as physical capping. -/
theorem groupRightProductFanTable_append_one
    (basis : G ≃ Domain d) (k : ℕ)
    (assignment : Fin (k + 1) → Domain d) :
    groupRightProductFanTable (F := F) basis (k + 2)
        (Fin.append (m := k + 1) (n := 1)
          assignment ![basis 1]) =
      groupRightProductFanTable basis (k + 1) assignment := by
  have hword :
      (fun slot : Fin (k + 2) =>
        basis.symm ((Fin.append (m := k + 1) (n := 1)
          assignment ![basis 1]) slot)) =
      Fin.append (fun slot : Fin (k + 1) =>
        basis.symm (assignment slot)) ![(1 : G)] := by
    funext slot
    refine Fin.addCases (m := k + 1) (n := 1)
      (fun old => ?_) (fun old => ?_) slot
    · simp
    · fin_cases old
      simp
  simp only [groupRightProductFanTable, hword,
    List.ofFn_fin_append, List.prod_append]
  simp

/-- Exact table of the physically capped product fan, assuming only
the two stated source tables. -/
theorem rightFanPinLast_groupProductTable
    (palette : Palette F d) (basis : G ≃ Domain d) (k : ℕ)
    (fan : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (hfan : ∀ assignment,
      fan.sourceValue assignment =
        groupRightProductFanTable basis (k + 2) assignment)
    (hpin : ∀ assignment : Fin 1 → Domain d,
      pin.sourceValue assignment =
        if assignment = (fun _ => basis 1) then 1 else 0)
    (assignment : Fin (k + 1) → Domain d) :
    (rightFanPinLast palette k fan pin).sourceValue assignment =
      groupRightProductFanTable basis (k + 1) assignment := by
  have hpinState (state : Domain d) :
      pin.sourceValue (fun _ : Fin 1 => state) =
        if state = basis 1 then 1 else 0 := by
    rw [hpin]
    have heq : ((fun _ : Fin 1 => state) =
        (fun _ => basis 1)) ↔ state = basis 1 := by
      constructor
      · intro h
        exact congrFun h 0
      · intro h
        rw [h]
    simp only [heq]
  rw [rightFanPinLast_sourceValue_of_delta
    palette k fan pin (basis 1) hpinState assignment,
    hfan, groupRightProductFanTable_append_one]

end SymPlGH.Bridge
