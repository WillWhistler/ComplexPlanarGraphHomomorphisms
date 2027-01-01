module

public import SymPlGH.Problem.GluedLinked

/-!
# Tallies of the glued gadget

With charge `1` on `hp`, `hpT`, `-1` on `hmT`, `hmc` and `0` on the spokes, the
glued gadget of a balanced core is balanced (`gluedGadget_tallied`), stage by
stage (`gluedS0_tallied` … `gluedB3_tallied`); a run of `r` rotations moves the
tallies by `r` ports at once (`rotN_tallied`). A lifted core of a balanced core
is balanced (`liftCore_tallied`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Drawn

open PlanarHom PlanarHom.MultiGraph PlanarHom.Fisher
open scoped BigOperators

variable {b : ℕ} (charge : Fin b → ℤ)

/-- **A run of `r` rotations** moves the tallies by `r` ports. -/
theorem rotN_tallied {n : ℕ} (r : ℕ) (g : Gadget b (n + 2)) {t t' : Fin (n + 2) → ℤ}
    (h : Tallied g charge t)
    (ht : ∀ j : Fin (n + 2), t' ⟨(j.val + r) % (n + 2), Nat.mod_lt _ (by omega)⟩ = t j) :
    Tallied (Nat.iterate rot r g) charge t' := by
  induction r generalizing t' with
  | zero =>
    refine h.congr charge ?_
    funext j
    have e : (⟨(j.val + 0) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)) = j :=
      Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
    rw [← ht j, e]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    refine rot_tallied' charge _ (ih (t' := fun j => t' (finRotate (n + 2) j)) fun j => ?_) fun j => rfl
    have e : finRotate (n + 2) ⟨(j.val + r) % (n + 2), Nat.mod_lt _ (by omega)⟩ =
        ⟨(j.val + (r + 1)) % (n + 2), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add, Fin.val_one]
      show ((j.val + r) % (n + 2) + 1) % (n + 2) = (j.val + (r + 1)) % (n + 2)
      rw [← Nat.add_assoc, Nat.add_mod (j.val + r) 1 (n + 2), Nat.one_mod_eq_one.mpr (by omega)]
    show t' (finRotate (n + 2) _) = t j
    rw [e]
    exact ht j

/-- The first square stage of a zero-tally core has zero tally. -/
theorem gluedS0_tallied (g : Gadget b 6) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (chp : charge hp = 1) (chpT : charge hpT = 1) (chmT : charge hmT = -1) (chmc : charge hmc = -1)
    (clx : charge lx = 0) (clxT : charge lxT = 0) (cle : charge le = 0) (cleT : charge leT = 0)
    (h : Tallied g charge ![0, 0, 0, 0, 0, 0]) :
    Tallied (gluedS0 g hp hpT hmT hmc lx lxT le leT) charge ![0, 0, 0, 0, 0, 0, 0, 0] := by
  unfold gluedS0
  have h0 := rotN_tallied charge 4 _ h (t' := ![0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h1 := (bare_tallied charge _ h0).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h2 := (adj_tallied charge _ ⟨0, by omega⟩ leT h1).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h3 := rotN_tallied charge 6 _ h2 (t' := ![0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h4 := (sum0_tallied charge _ h3 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h5 := (bare_tallied charge _ h4).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h6 := rotN_tallied charge 1 _ h5 (t' := ![0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h7 := (adj_tallied charge _ ⟨0, by omega⟩ hpT h6).congr charge (t' := ![1, 1, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h8 := (bare_tallied charge _ h7).congr charge (t' := ![0, 1, 1, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h9 := (adj_tallied charge _ ⟨0, by omega⟩ hmc h8).congr charge (t' := ![-1, 0, 1, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h10 := rotN_tallied charge 7 _ h9 (t' := ![0, 1, 0, 0, 0, 0, 0, -1]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h11 := (bare_tallied charge _ h10).congr charge (t' := ![0, 0, 1, 0, 0, 0, 0, 0, -1]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h12 := rotN_tallied charge 1 _ h11 (t' := ![-1, 0, 0, 1, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h13 := (adj_tallied charge _ ⟨0, by omega⟩ hp h12).congr charge (t' := ![0, 1, 0, 1, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h14 := rotN_tallied charge 7 _ h13 (t' := ![0, 1, 0, 0, 0, 0, 0, 0, 1]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h15 := (sum0_tallied charge _ h14 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![1, 0, 0, 0, 0, 0, 0, 1]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h16 := rotN_tallied charge 1 _ h15 (t' := ![1, 1, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h17 := (adj_tallied charge _ ⟨0, by omega⟩ hmT h16).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h18 := (bare_tallied charge _ h17).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h19 := (adj_tallied charge _ ⟨0, by omega⟩ le h18).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h20 := rotN_tallied charge 8 _ h19 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h21 := (sum0_tallied charge _ h20 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  exact h21

/-- The second square stage of a zero-tally gadget has zero tally. -/
theorem gluedS1_tallied (g : Gadget b 8) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (chp : charge hp = 1) (chpT : charge hpT = 1) (chmT : charge hmT = -1) (chmc : charge hmc = -1)
    (clx : charge lx = 0) (clxT : charge lxT = 0) (cle : charge le = 0) (cleT : charge leT = 0)
    (h : Tallied g charge ![0, 0, 0, 0, 0, 0, 0, 0]) :
    Tallied (gluedS1 g hp hpT hmT hmc lx lxT le leT) charge ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  unfold gluedS1
  have h0 := rotN_tallied charge 7 _ h (t' := ![0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h1 := (bare_tallied charge _ h0).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h2 := (adj_tallied charge _ ⟨0, by omega⟩ leT h1).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h3 := rotN_tallied charge 8 _ h2 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h4 := (sum0_tallied charge _ h3 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h5 := (bare_tallied charge _ h4).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h6 := rotN_tallied charge 1 _ h5 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h7 := (adj_tallied charge _ ⟨0, by omega⟩ hpT h6).congr charge (t' := ![1, 1, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h8 := (bare_tallied charge _ h7).congr charge (t' := ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h9 := (adj_tallied charge _ ⟨0, by omega⟩ hmc h8).congr charge (t' := ![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h10 := rotN_tallied charge 9 _ h9 (t' := ![0, 1, 0, 0, 0, 0, 0, 0, 0, -1]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h11 := (bare_tallied charge _ h10).congr charge (t' := ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h12 := rotN_tallied charge 1 _ h11 (t' := ![-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h13 := (adj_tallied charge _ ⟨0, by omega⟩ hp h12).congr charge (t' := ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h14 := rotN_tallied charge 9 _ h13 (t' := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h15 := (sum0_tallied charge _ h14 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h16 := rotN_tallied charge 1 _ h15 (t' := ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h17 := (adj_tallied charge _ ⟨0, by omega⟩ hmT h16).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h18 := (bare_tallied charge _ h17).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h19 := (adj_tallied charge _ ⟨0, by omega⟩ le h18).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h20 := rotN_tallied charge 10 _ h19 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h21 := (sum0_tallied charge _ h20 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  exact h21

/-- The third square stage of a zero-tally gadget has zero tally. -/
theorem gluedS2_tallied (g : Gadget b 10) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (chp : charge hp = 1) (chpT : charge hpT = 1) (chmT : charge hmT = -1) (chmc : charge hmc = -1)
    (clx : charge lx = 0) (clxT : charge lxT = 0) (cle : charge le = 0) (cleT : charge leT = 0)
    (h : Tallied g charge ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) :
    Tallied (gluedS2 g hp hpT hmT hmc lx lxT le leT) charge ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  unfold gluedS2
  have h0 := rotN_tallied charge 8 _ h (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h1 := (bare_tallied charge _ h0).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h2 := (adj_tallied charge _ ⟨0, by omega⟩ leT h1).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h3 := rotN_tallied charge 10 _ h2 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h4 := (sum0_tallied charge _ h3 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h5 := (bare_tallied charge _ h4).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h6 := rotN_tallied charge 1 _ h5 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h7 := (adj_tallied charge _ ⟨0, by omega⟩ hpT h6).congr charge (t' := ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h8 := (bare_tallied charge _ h7).congr charge (t' := ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h9 := (adj_tallied charge _ ⟨0, by omega⟩ hmc h8).congr charge (t' := ![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h10 := rotN_tallied charge 11 _ h9 (t' := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h11 := (bare_tallied charge _ h10).congr charge (t' := ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h12 := rotN_tallied charge 1 _ h11 (t' := ![-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h13 := (adj_tallied charge _ ⟨0, by omega⟩ hp h12).congr charge (t' := ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h14 := rotN_tallied charge 11 _ h13 (t' := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h15 := (sum0_tallied charge _ h14 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h16 := rotN_tallied charge 1 _ h15 (t' := ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h17 := (adj_tallied charge _ ⟨0, by omega⟩ hmT h16).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h18 := (bare_tallied charge _ h17).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h19 := (adj_tallied charge _ ⟨0, by omega⟩ le h18).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h20 := rotN_tallied charge 12 _ h19 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h21 := (sum0_tallied charge _ h20 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  exact h21

/-- The first base stage of a zero-tally gadget has zero tally. -/
theorem gluedB0_tallied (g : Gadget b 12) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (chp : charge hp = 1) (chpT : charge hpT = 1) (chmT : charge hmT = -1) (chmc : charge hmc = -1)
    (clx : charge lx = 0) (clxT : charge lxT = 0) (cle : charge le = 0) (cleT : charge leT = 0)
    (h : Tallied g charge ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) :
    Tallied (gluedB0 g hp hpT hmT hmc lx lxT le leT) charge ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  unfold gluedB0
  have h0 := rotN_tallied charge 10 _ h (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h1 := (adj_tallied charge _ ⟨0, by omega⟩ lx h0).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h2 := rotN_tallied charge 11 _ h1 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h3 := (sum0_tallied charge _ h2 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  exact h3

/-- The second base stage of a zero-tally gadget has zero tally. -/
theorem gluedB1_tallied (g : Gadget b 11) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (chp : charge hp = 1) (chpT : charge hpT = 1) (chmT : charge hmT = -1) (chmc : charge hmc = -1)
    (clx : charge lx = 0) (clxT : charge lxT = 0) (cle : charge le = 0) (cleT : charge leT = 0)
    (h : Tallied g charge ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) :
    Tallied (gluedB1 g hp hpT hmT hmc lx lxT le leT) charge ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  unfold gluedB1
  have h0 := rotN_tallied charge 9 _ h (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h1 := (bare_tallied charge _ h0).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h2 := (adj_tallied charge _ ⟨0, by omega⟩ lx h1).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h3 := rotN_tallied charge 1 _ h2 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h4 := (adj_tallied charge _ ⟨0, by omega⟩ lxT h3).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h5 := (sum0_tallied charge _ h4 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h6 := rotN_tallied charge 10 _ h5 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h7 := (sum0_tallied charge _ h6 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  exact h7

/-- The third base stage of a zero-tally gadget has zero tally. -/
theorem gluedB2_tallied (g : Gadget b 10) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (chp : charge hp = 1) (chpT : charge hpT = 1) (chmT : charge hmT = -1) (chmc : charge hmc = -1)
    (clx : charge lx = 0) (clxT : charge lxT = 0) (cle : charge le = 0) (cleT : charge leT = 0)
    (h : Tallied g charge ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) :
    Tallied (gluedB2 g hp hpT hmT hmc lx lxT le leT) charge ![0, 0, 0, 0, 0, 0, 0, 0] := by
  unfold gluedB2
  have h0 := rotN_tallied charge 9 _ h (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h1 := (adj_tallied charge _ ⟨0, by omega⟩ lxT h0).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h2 := (sum0_tallied charge _ h1 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h3 := (adj_tallied charge _ ⟨0, by omega⟩ lx h2).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h4 := rotN_tallied charge 8 _ h3 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h5 := (sum0_tallied charge _ h4 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  exact h5

/-- The fourth base stage of a zero-tally gadget has zero tally. -/
theorem gluedB3_tallied (g : Gadget b 8) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (chp : charge hp = 1) (chpT : charge hpT = 1) (chmT : charge hmT = -1) (chmc : charge hmc = -1)
    (clx : charge lx = 0) (clxT : charge lxT = 0) (cle : charge le = 0) (cleT : charge leT = 0)
    (h : Tallied g charge ![0, 0, 0, 0, 0, 0, 0, 0]) :
    Tallied (gluedB3 g hp hpT hmT hmc lx lxT le leT) charge ![0, 0, 0, 0, 0, 0, 0, 0] := by
  unfold gluedB3
  have h0 := rotN_tallied charge 6 _ h (t' := ![0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h1 := (bare_tallied charge _ h0).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h2 := rotN_tallied charge 1 _ h1 (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h3 := (adj_tallied charge _ ⟨0, by omega⟩ lxT h2).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h4 := (sum0_tallied charge _ h3 (by simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  have h5 := rotN_tallied charge 7 _ h4 (t' := ![0, 0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> simp [pathSource, pathTarget, Matrix.cons_val, cons_eq_vecCons, Fin.isValue, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, chp, chpT, chmT, chmc, clx, clxT, cle, cleT])
  exact h5


/-- **The glued gadget of a balanced core is balanced.** -/
theorem gluedGadget_tallied (g : Gadget b 6) (hp hpT hmT hmc lx lxT le leT : Fin b)
    (chp : charge hp = 1) (chpT : charge hpT = 1) (chmT : charge hmT = -1) (chmc : charge hmc = -1)
    (clx : charge lx = 0) (clxT : charge lxT = 0) (cle : charge le = 0) (cleT : charge leT = 0)
    (h : Tallied g charge fun _ => 0) :
    Tallied (gluedGadget g hp hpT hmT hmc lx lxT le leT) charge fun _ => 0 := by
  have h0 : Tallied g charge ![0, 0, 0, 0, 0, 0] := h.congr charge (by funext p; fin_cases p <;> rfl)
  have s0 := gluedS0_tallied charge g hp hpT hmT hmc lx lxT le leT chp chpT chmT chmc clx clxT cle cleT h0
  have s1 := gluedS1_tallied charge _ hp hpT hmT hmc lx lxT le leT chp chpT chmT chmc clx clxT cle cleT s0
  have s2 := gluedS2_tallied charge _ hp hpT hmT hmc lx lxT le leT chp chpT chmT chmc clx clxT cle cleT s1
  have b0 := gluedB0_tallied charge _ hp hpT hmT hmc lx lxT le leT chp chpT chmT chmc clx clxT cle cleT s2
  have b1 := gluedB1_tallied charge _ hp hpT hmT hmc lx lxT le leT chp chpT chmT chmc clx clxT cle cleT b0
  have b2 := gluedB2_tallied charge _ hp hpT hmT hmc lx lxT le leT chp chpT chmT chmc clx clxT cle cleT b1
  have b3 := gluedB3_tallied charge _ hp hpT hmT hmc lx lxT le leT chp chpT chmT chmc clx clxT cle cleT b2
  exact b3.congr charge (by funext p; fin_cases p <;> rfl)

/-- **A lifted core of a balanced core is balanced.** -/
theorem liftCore_tallied (q : Gadget b 4) (h : Tallied q charge fun _ => 0) :
    Tallied (liftCore q) charge fun _ => 0 := by
  unfold liftCore
  have h1 := (bare_tallied charge _ (rot_tallied' charge _ h (t' := fun _ => 0) fun _ => rfl)).congr charge
    (t' := fun _ => 0) (by funext p; fin_cases p <;> rfl)
  have h2 := (bare_tallied charge _ (rot_tallied' charge _ (rot_tallied' charge _ h1 (t' := fun _ => 0) fun _ => rfl)
    (t' := fun _ => 0) fun _ => rfl)).congr charge (t' := fun _ => 0) (by funext p; fin_cases p <;> rfl)
  exact rot_tallied' charge _ h2 fun _ => rfl

end SymPlGH.Drawn
