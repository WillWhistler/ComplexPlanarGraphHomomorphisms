module

public import SymPlGH.Problem.DrawnGadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# The square gadget with four spokes

Four ports `p₀ p₁ p₂ p₃` in this order, each joined by a spoke to a corner of a
four-cycle `c₀ c₁ c₂ c₃` (`squareGadget`). The cycle edges carry `A₀₁, A₂₁,
A₂₃, A₀₃` (from the corners `c₀, c₂` to the corners `c₁, c₃`), the spokes
`S₀, …, S₃`. The value is the sum over the corners
(`squareGadget_value`). With the base/outer square of a Hadamard matrix this is
the crossing of a base tie and an outer tie (Section 32).
-/

noncomputable section
set_option linter.unusedSimpArgs false

namespace SymPlGH.Drawn

open PlanarHom PlanarHom.MultiGraph PlanarHom.Fisher
open scoped BigOperators

variable {b : ℕ}

/-- A spoke from a new port to the first port, which is then summed; the new
port goes last. -/
abbrev spokeStep (k : Fin b) (g : Gadget b 4) : Gadget b 4 :=
  sum0 (rot (rot (rot (rot (adj (bare g) ⟨0, by omega⟩ k)))))

/-- The four-cycle on the corners. -/
abbrev squareCore (a01 a21 a23 a03 : Fin b) : Gadget b 4 :=
  adj (rot (adj (bare (adj (bare (rot (edge a03))) ⟨0, by omega⟩ a23)) ⟨0, by omega⟩ a21)) ⟨0, by omega⟩ a01

/-- **The square gadget**: spokes `s i` from the ports to the corners, cycle
edges `a01, a21, a23, a03`. -/
def squareGadget (a01 a21 a23 a03 : Fin b) (s : Fin 4 → Fin b) : Gadget b 4 :=
  spokeStep (s 3) (spokeStep (s 2) (spokeStep (s 1) (spokeStep (s 0) (squareCore a01 a21 a23 a03))))

variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

/-- `Fin.cons` agrees with `Matrix.vecCons`. -/
theorem cons_eq_vecCons {n : ℕ} {α : Type} (a : α) (v : Fin n → α) : Fin.cons a v = Matrix.vecCons a v := rfl

/-- The value of the square gadget is the sum over the internal states of the four edge weights. -/
theorem squareGadget_value (a01 a21 a23 a03 : Fin b) (s : Fin 4 → Fin b) (x : Fin 4 → C) :
    (squareGadget a01 a21 a23 a03 s).value M x =
      ∑ c₃ : C, (∑ c₂ : C, (∑ c₁ : C, (∑ c₀ : C,
        M a03 c₀ c₃ * M a23 c₂ c₃ * M a21 c₁ c₂ * M a01 c₀ c₁ * M (s 0) (x 0) c₀) *
          M (s 1) (x 1) c₁) * M (s 2) (x 2) c₂) * M (s 3) (x 3) c₃ := by
  simp only [squareGadget, sum0_value, rot_value, adj_value, bare_value, edge_value]
  simp only [Function.comp_apply, finRotate_apply, cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd,
    Fin.isValue, Matrix.cons_val, pathSource, pathTarget, Fin.mk_zero, Fin.mk_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]

/-- The square gadget is linked. -/
theorem squareGadget_linked (a01 a21 a23 a03 : Fin b) (s : Fin 4 → Fin b) :
    Linked (squareGadget a01 a21 a23 a03 s) := by
  have step : ∀ (k : Fin b) (g : Gadget b 4), Linked g →
      Linked (sum0 (rot (rot (rot (rot (adj (bare g) ⟨0, by omega⟩ k)))))) := fun k g h =>
    sum0_linked _ (rot_linked _ (rot_linked _ (rot_linked _ (rot_linked _ (bare_adj_linked g k h)))))
  have h1 := edge_linked a03
  have h2 : Linked (adj (bare (rot (edge a03))) ⟨0, by omega⟩ a23) := bare_adj_linked _ a23 (rot_linked _ h1)
  have h3 := adj_linked _ ⟨0, by omega⟩ a01 (rot_linked _ (bare_adj_linked _ a21 h2))
  exact step _ _ (step _ _ (step _ _ (step _ _ h3)))

/-- A spoke step on a tallied four-port gadget, with the first tally cancelled by the spoke charge,
    gives a tallied gadget with the tallies rotated. -/
theorem spokeStep_tallied (charge : Fin b → ℤ) (k : Fin b) (g : Gadget b 4) {t : Fin 4 → ℤ}
    (h : Tallied g charge t) (h0 : t 0 + charge k = 0) :
    Tallied (spokeStep k g) charge ![t 1, t 2, t 3, charge k] := by
  have a := (adj_tallied charge _ ⟨0, by omega⟩ k (bare_tallied charge g h)).congr charge
    (t' := ![charge k, t 0 + charge k, t 1, t 2, t 3]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, finRotate_apply, cons_eq_vecCons, Matrix.cons_val, Fin.isValue])
  have r1 := rot_tallied' charge _ a (t' := ![t 3, charge k, t 0 + charge k, t 1, t 2])
    (by intro j; fin_cases j <;> simp [pathSource, pathTarget, finRotate_apply, cons_eq_vecCons, Matrix.cons_val, Fin.isValue])
  have r2 := rot_tallied' charge _ r1 (t' := ![t 2, t 3, charge k, t 0 + charge k, t 1])
    (by intro j; fin_cases j <;> simp [pathSource, pathTarget, finRotate_apply, cons_eq_vecCons, Matrix.cons_val, Fin.isValue])
  have r3 := rot_tallied' charge _ r2 (t' := ![t 1, t 2, t 3, charge k, t 0 + charge k])
    (by intro j; fin_cases j <;> simp [pathSource, pathTarget, finRotate_apply, cons_eq_vecCons, Matrix.cons_val, Fin.isValue])
  have r4 := rot_tallied' charge _ r3 (t' := ![t 0 + charge k, t 1, t 2, t 3, charge k])
    (by intro j; fin_cases j <;> simp [pathSource, pathTarget, finRotate_apply, cons_eq_vecCons, Matrix.cons_val, Fin.isValue])
  refine (sum0_tallied charge _ r4 (by simpa using h0)).congr charge ?_
  funext p; fin_cases p <;> rfl

/-- The square core is tallied by the sums of the charges of the two edges at each corner. -/
theorem squareCore_tallied (charge : Fin b → ℤ) (a01 a21 a23 a03 : Fin b) :
    Tallied (squareCore a01 a21 a23 a03) charge
      ![charge a03 + charge a01, charge a21 + charge a01, charge a23 + charge a21, charge a03 + charge a23] := by
  have e1 := edge_tallied charge a03
  have r1 := rot_tallied' charge _ e1 (t' := ![charge a03, charge a03]) (by intro j; fin_cases j <;> rfl)
  have b2 := (adj_tallied charge _ ⟨0, by omega⟩ a23 (bare_tallied charge _ r1)).congr charge
    (t' := ![charge a23, charge a03 + charge a23, charge a03]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, finRotate_apply, cons_eq_vecCons, Matrix.cons_val, Fin.isValue])
  have b3 := (adj_tallied charge _ ⟨0, by omega⟩ a21 (bare_tallied charge _ b2)).congr charge
    (t' := ![charge a21, charge a23 + charge a21, charge a03 + charge a23, charge a03])
    (by funext p; fin_cases p <;> simp [pathSource, pathTarget, finRotate_apply, cons_eq_vecCons, Matrix.cons_val, Fin.isValue])
  have r3 := rot_tallied' charge _ b3
    (t' := ![charge a03, charge a21, charge a23 + charge a21, charge a03 + charge a23])
    (by intro j; fin_cases j <;> simp [pathSource, pathTarget, finRotate_apply, cons_eq_vecCons, Matrix.cons_val, Fin.isValue])
  refine (adj_tallied charge _ ⟨0, by omega⟩ a01 r3).congr charge ?_
  funext p; fin_cases p <;> simp [pathSource, pathTarget, finRotate_apply, cons_eq_vecCons, Matrix.cons_val, Fin.isValue]

/-- The square gadget is tallied when the charges at each corner balance. -/
theorem squareGadget_tallied (charge : Fin b → ℤ) (a01 a21 a23 a03 : Fin b) (s : Fin 4 → Fin b)
    (h0 : charge a01 + charge a03 + charge (s 0) = 0) (h1 : charge a01 + charge a21 + charge (s 1) = 0)
    (h2 : charge a21 + charge a23 + charge (s 2) = 0) (h3 : charge a23 + charge a03 + charge (s 3) = 0) :
    Tallied (squareGadget a01 a21 a23 a03 s) charge (fun p => charge (s p)) := by
  have c := squareCore_tallied charge a01 a21 a23 a03
  have g4 := spokeStep_tallied charge (s 0) _ c (by simp; omega)
  have g5 := spokeStep_tallied charge (s 1) _ g4 (by simp; omega)
  have g6 := spokeStep_tallied charge (s 2) _ g5 (by simp; omega)
  have g7 := spokeStep_tallied charge (s 3) _ g6 (by simp; omega)
  refine g7.congr charge ?_
  funext p
  fin_cases p <;> rfl

end SymPlGH.Drawn
