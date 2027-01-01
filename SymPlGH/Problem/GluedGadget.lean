module

public import SymPlGH.Problem.CableAtoms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The glued gadget: a core with three base/outer squares

A six-port core `g` (ports `k₀ k_b k₁ k₂ k_c k₃` in this order) with three
base/outer squares attached at `k₁, k₂, k₃` (`gluedGadget`), built in seven
stages. The ports come out `o₀ b₀ o₁ b₁ o₂ b₂ o₃ b₃`, with `o₀ = k₀`,
`b₀ = k_b` and `b₂ = k_c`. For `t < 3` the square on `x_t, y_t, x'_t, y'_t`
carries `hp (x → y)`, `hmT (y → x')`, `hpT (y' → x')` and `hmc (x → y')`, with the
spokes `leT (y' → k_{t+1})`, `le (o_{t+1} → y)`, `lx (b_t → x)` and
`lxT (x' → b_{t+1})`.
-/

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace SymPlGH.Drawn

open PlanarHom PlanarHom.MultiGraph PlanarHom.Fisher
open scoped BigOperators

variable {b : ℕ}

/-- A stage of the glued gadget. -/
def gluedS0 (g : Gadget b 6) (hp hpT hmT hmc lx lxT le leT : Fin b) : Gadget b 8 :=
  (sum0 (rot (rot (rot (rot (rot (rot (rot (rot (adj (bare (adj (rot (sum0 (rot (rot (rot (rot (rot (rot (rot (adj (rot (bare (rot (rot (rot (rot (rot (rot (rot (adj (bare (adj (rot (bare (sum0 (rot (rot (rot (rot (rot (rot (adj (bare (rot (rot (rot (rot g))))) ⟨0, by omega⟩ leT)))))))))) ⟨0, by omega⟩ hpT)) ⟨0, by omega⟩ hmc)))))))))) ⟨0, by omega⟩ hp)))))))))) ⟨0, by omega⟩ hmT)) ⟨0, by omega⟩ le))))))))))

/-- A stage of the glued gadget. -/
def gluedS1 (g : Gadget b 8) (hp hpT hmT hmc lx lxT le leT : Fin b) : Gadget b 10 :=
  (sum0 (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (adj (bare (adj (rot (sum0 (rot (rot (rot (rot (rot (rot (rot (rot (rot (adj (rot (bare (rot (rot (rot (rot (rot (rot (rot (rot (rot (adj (bare (adj (rot (bare (sum0 (rot (rot (rot (rot (rot (rot (rot (rot (adj (bare (rot (rot (rot (rot (rot (rot (rot g)))))))) ⟨0, by omega⟩ leT)))))))))))) ⟨0, by omega⟩ hpT)) ⟨0, by omega⟩ hmc)))))))))))) ⟨0, by omega⟩ hp)))))))))))) ⟨0, by omega⟩ hmT)) ⟨0, by omega⟩ le))))))))))))

/-- A stage of the glued gadget. -/
def gluedS2 (g : Gadget b 10) (hp hpT hmT hmc lx lxT le leT : Fin b) : Gadget b 12 :=
  (sum0 (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (adj (bare (adj (rot (sum0 (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (adj (rot (bare (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (adj (bare (adj (rot (bare (sum0 (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (adj (bare (rot (rot (rot (rot (rot (rot (rot (rot g))))))))) ⟨0, by omega⟩ leT)))))))))))))) ⟨0, by omega⟩ hpT)) ⟨0, by omega⟩ hmc)))))))))))))) ⟨0, by omega⟩ hp)))))))))))))) ⟨0, by omega⟩ hmT)) ⟨0, by omega⟩ le))))))))))))))

/-- A stage of the glued gadget. -/
def gluedB0 (g : Gadget b 12) (hp hpT hmT hmc lx lxT le leT : Fin b) : Gadget b 11 :=
  (sum0 (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (adj (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot g)))))))))) ⟨0, by omega⟩ lx)))))))))))))

/-- A stage of the glued gadget. -/
def gluedB1 (g : Gadget b 11) (hp hpT hmT hmc lx lxT le leT : Fin b) : Gadget b 10 :=
  (sum0 (rot (rot (rot (rot (rot (rot (rot (rot (rot (rot (sum0 (adj (rot (adj (bare (rot (rot (rot (rot (rot (rot (rot (rot (rot g)))))))))) ⟨0, by omega⟩ lx)) ⟨0, by omega⟩ lxT)))))))))))))

/-- A stage of the glued gadget. -/
def gluedB2 (g : Gadget b 10) (hp hpT hmT hmc lx lxT le leT : Fin b) : Gadget b 8 :=
  (sum0 (rot (rot (rot (rot (rot (rot (rot (rot (adj (sum0 (adj (rot (rot (rot (rot (rot (rot (rot (rot (rot g))))))))) ⟨0, by omega⟩ lxT)) ⟨0, by omega⟩ lx))))))))))

/-- A stage of the glued gadget. -/
def gluedB3 (g : Gadget b 8) (hp hpT hmT hmc lx lxT le leT : Fin b) : Gadget b 8 :=
  (rot (rot (rot (rot (rot (rot (rot (sum0 (adj (rot (bare (rot (rot (rot (rot (rot (rot g)))))))) ⟨0, by omega⟩ lxT)))))))))

/-- **The glued gadget.** -/
def gluedGadget (g : Gadget b 6) (hp hpT hmT hmc lx lxT le leT : Fin b) : Gadget b 8 :=
  gluedB3 (gluedB2 (gluedB1 (gluedB0 (gluedS2 (gluedS1 (gluedS0 g hp hpT hmT hmc lx lxT le leT) hp hpT hmT hmc lx lxT le leT) hp hpT hmT hmc lx lxT le leT) hp hpT hmT hmc lx lxT le leT) hp hpT hmT hmc lx lxT le leT) hp hpT hmT hmc lx lxT le leT) hp hpT hmT hmc lx lxT le leT

variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

/-- Evaluating a six-port gadget on a composed assignment reads its six entries. -/
theorem value_comp6 (g : Gadget b 6) {α : Type} (f : α → C) (h : Fin 6 → α) :
    g.value M (f ∘ h) = g.value M ![(f ∘ h) 0, (f ∘ h) 1, (f ∘ h) 2, (f ∘ h) 3, (f ∘ h) 4, (f ∘ h) 5] := by
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Evaluating an eight-port gadget on a composed assignment reads its eight entries. -/
theorem value_comp8 (g : Gadget b 8) {α : Type} (f : α → C) (h : Fin 8 → α) :
    g.value M (f ∘ h) = g.value M ![(f ∘ h) 0, (f ∘ h) 1, (f ∘ h) 2, (f ∘ h) 3, (f ∘ h) 4, (f ∘ h) 5, (f ∘ h) 6, (f ∘ h) 7] := by
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Evaluating a ten-port gadget on a composed assignment reads its ten entries. -/
theorem value_comp10 (g : Gadget b 10) {α : Type} (f : α → C) (h : Fin 10 → α) :
    g.value M (f ∘ h) = g.value M ![(f ∘ h) 0, (f ∘ h) 1, (f ∘ h) 2, (f ∘ h) 3, (f ∘ h) 4, (f ∘ h) 5, (f ∘ h) 6, (f ∘ h) 7, (f ∘ h) 8, (f ∘ h) 9] := by
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Evaluating an eleven-port gadget on a composed assignment reads its eleven entries. -/
theorem value_comp11 (g : Gadget b 11) {α : Type} (f : α → C) (h : Fin 11 → α) :
    g.value M (f ∘ h) = g.value M ![(f ∘ h) 0, (f ∘ h) 1, (f ∘ h) 2, (f ∘ h) 3, (f ∘ h) 4, (f ∘ h) 5, (f ∘ h) 6, (f ∘ h) 7, (f ∘ h) 8, (f ∘ h) 9, (f ∘ h) 10] := by
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Evaluating a twelve-port gadget on a composed assignment reads its twelve entries. -/
theorem value_comp12 (g : Gadget b 12) {α : Type} (f : α → C) (h : Fin 12 → α) :
    g.value M (f ∘ h) = g.value M ![(f ∘ h) 0, (f ∘ h) 1, (f ∘ h) 2, (f ∘ h) 3, (f ∘ h) 4, (f ∘ h) 5, (f ∘ h) 6, (f ∘ h) 7, (f ∘ h) 8, (f ∘ h) 9, (f ∘ h) 10, (f ∘ h) 11] := by
  congr 1
  funext i
  fin_cases i <;> rfl


/-- The value of the first square stage sums `g` over new colours `k1`, `yp0`, `y0` against the
    weights `M leT yp0 k1`, `M hpT yp0 (x 0)`, `M hmc (x 6) yp0`, `M hp (x 6) y0`, `M hmT y0 (x 0)`
    and `M le (x 7) y0`. -/
theorem gluedS0_value (g : Gadget b 6) (hp hpT hmT hmc lx lxT le leT : Fin b) (x : Fin 8 → C) :
    (gluedS0 g hp hpT hmT hmc lx lxT le leT).value M x =
      (∑ y0 : C, (((∑ yp0 : C, ((((∑ k1 : C, ((g.value M ![(x 4), (x 5), k1, (x 1), (x 2), (x 3)]) * M leT yp0 k1)) * M hpT yp0 (x 0)) * M hmc (x 6) yp0) * M hp (x 6) y0)) * M hmT y0 (x 0)) * M le (x 7) y0)) := by
  simp only [gluedS0, sum0_value, rot_value, adj_value, bare_value, value_comp6, value_comp8, value_comp10, value_comp11, value_comp12,
    Function.comp_apply, finRotate_apply, cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd, Fin.isValue, Matrix.cons_val, pathSource, pathTarget, Fin.mk_zero, Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.zero_eta, zero_add, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.zero_mod]

/-- The value of the second square stage sums `g` over new colours `k2`, `yp1`, `y1` against the
    weights `M leT yp1 k2`, `M hpT yp1 (x 0)`, `M hmc (x 8) yp1`, `M hp (x 8) y1`, `M hmT y1 (x 0)`
    and `M le (x 9) y1`. -/
theorem gluedS1_value (g : Gadget b 8) (hp hpT hmT hmc lx lxT le leT : Fin b) (x : Fin 10 → C) :
    (gluedS1 g hp hpT hmT hmc lx lxT le leT).value M x =
      (∑ y1 : C, (((∑ yp1 : C, ((((∑ k2 : C, ((g.value M ![(x 7), k2, (x 1), (x 2), (x 3), (x 4), (x 5), (x 6)]) * M leT yp1 k2)) * M hpT yp1 (x 0)) * M hmc (x 8) yp1) * M hp (x 8) y1)) * M hmT y1 (x 0)) * M le (x 9) y1)) := by
  simp only [gluedS1, sum0_value, rot_value, adj_value, bare_value, value_comp6, value_comp8, value_comp10, value_comp11, value_comp12,
    Function.comp_apply, finRotate_apply, cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd, Fin.isValue, Matrix.cons_val, pathSource, pathTarget, Fin.mk_zero, Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.zero_eta, zero_add, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.zero_mod]

/-- The value of the third square stage sums `g` over new colours `k3`, `yp2`, `y2` against the
    weights `M leT yp2 k3`, `M hpT yp2 (x 0)`, `M hmc (x 10) yp2`, `M hp (x 10) y2`, `M hmT y2 (x
    0)` and `M le (x 11) y2`. -/
theorem gluedS2_value (g : Gadget b 10) (hp hpT hmT hmc lx lxT le leT : Fin b) (x : Fin 12 → C) :
    (gluedS2 g hp hpT hmT hmc lx lxT le leT).value M x =
      (∑ y2 : C, (((∑ yp2 : C, ((((∑ k3 : C, ((g.value M ![(x 8), (x 9), k3, (x 1), (x 2), (x 3), (x 4), (x 5), (x 6), (x 7)]) * M leT yp2 k3)) * M hpT yp2 (x 0)) * M hmc (x 10) yp2) * M hp (x 10) y2)) * M hmT y2 (x 0)) * M le (x 11) y2)) := by
  simp only [gluedS2, sum0_value, rot_value, adj_value, bare_value, value_comp6, value_comp8, value_comp10, value_comp11, value_comp12,
    Function.comp_apply, finRotate_apply, cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd, Fin.isValue, Matrix.cons_val, pathSource, pathTarget, Fin.mk_zero, Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.zero_eta, zero_add, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.zero_mod]

/-- The value of the first base stage of the glued gadget at `x` sums `g` over a new colour `x0`,
    placed after `x 8`, `x 9`, `x 10`, against the weight `M lx (x 10) x0`. -/
theorem gluedB0_value (g : Gadget b 12) (hp hpT hmT hmc lx lxT le leT : Fin b) (x : Fin 11 → C) :
    (gluedB0 g hp hpT hmT hmc lx lxT le leT).value M x =
      (∑ x0 : C, ((g.value M ![(x 8), (x 9), (x 10), x0, (x 0), (x 1), (x 2), (x 3), (x 4), (x 5), (x 6), (x 7)]) * M lx (x 10) x0)) := by
  simp only [gluedB0, sum0_value, rot_value, adj_value, bare_value, value_comp6, value_comp8, value_comp10, value_comp11, value_comp12,
    Function.comp_apply, finRotate_apply, cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd, Fin.isValue, Matrix.cons_val, pathSource, pathTarget, Fin.mk_zero, Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.zero_eta, zero_add, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.zero_mod]

/-- The value of the second base stage sums `g` over two new colours `xp0` and `x1` against the
    weights `M lx (x 9) x1` and `M lxT xp0 (x 9)`. -/
theorem gluedB1_value (g : Gadget b 11) (hp hpT hmT hmc lx lxT le leT : Fin b) (x : Fin 10 → C) :
    (gluedB1 g hp hpT hmT hmc lx lxT le leT).value M x =
      (∑ x1 : C, (∑ xp0 : C, (((g.value M ![(x 8), xp0, x1, (x 0), (x 1), (x 2), (x 3), (x 4), (x 5), (x 6), (x 7)]) * M lx (x 9) x1) * M lxT xp0 (x 9)))) := by
  simp only [gluedB1, sum0_value, rot_value, adj_value, bare_value, value_comp6, value_comp8, value_comp10, value_comp11, value_comp12,
    Function.comp_apply, finRotate_apply, cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd, Fin.isValue, Matrix.cons_val, pathSource, pathTarget, Fin.mk_zero, Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.zero_eta, zero_add, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.zero_mod]

/-- The value of the third base stage sums `g` over two new colours `xp1` and `x2` against the
    weights `M lxT xp1 (x 7)` and `M lx (x 7) x2`. -/
theorem gluedB2_value (g : Gadget b 10) (hp hpT hmT hmc lx lxT le leT : Fin b) (x : Fin 8 → C) :
    (gluedB2 g hp hpT hmT hmc lx lxT le leT).value M x =
      (∑ x2 : C, ((∑ xp1 : C, ((g.value M ![(x 6), xp1, (x 7), x2, (x 0), (x 1), (x 2), (x 3), (x 4), (x 5)]) * M lxT xp1 (x 7))) * M lx (x 7) x2)) := by
  simp only [gluedB2, sum0_value, rot_value, adj_value, bare_value, value_comp6, value_comp8, value_comp10, value_comp11, value_comp12,
    Function.comp_apply, finRotate_apply, cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd, Fin.isValue, Matrix.cons_val, pathSource, pathTarget, Fin.mk_zero, Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.zero_eta, zero_add, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.zero_mod]

/-- The value of the fourth base stage sums `g` over one new colour `xp2` against the weight `M lxT
    xp2 (x 7)`. -/
theorem gluedB3_value (g : Gadget b 8) (hp hpT hmT hmc lx lxT le leT : Fin b) (x : Fin 8 → C) :
    (gluedB3 g hp hpT hmT hmc lx lxT le leT).value M x =
      (∑ xp2 : C, ((g.value M ![(x 6), xp2, (x 0), (x 1), (x 2), (x 3), (x 4), (x 5)]) * M lxT xp2 (x 7))) := by
  simp only [gluedB3, sum0_value, rot_value, adj_value, bare_value, value_comp6, value_comp8, value_comp10, value_comp11, value_comp12,
    Function.comp_apply, finRotate_apply, cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd, Fin.isValue, Matrix.cons_val, pathSource, pathTarget, Fin.mk_zero, Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.zero_eta, zero_add, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.zero_mod]

section Composite

variable (hp hpT hmT hmc lx lxT le leT : Fin b)

/-- The top half of a base/outer square: the vertices `y` and `y'` summed, with
open ends `x`, `x'`, the outer port `o` and the core port `k`. -/
def halfSquare (x x' o k : C) : K :=
  ∑ y, ∑ y', M hp x y * M hmT y x' * M le o y * (M hpT y' x' * M hmc x y' * M leT y' k)

/-- A base/outer square on the base ports `bp`, `bq`, the outer port `o` and the
core port `k`. -/
def squareM (bp o bq k : C) : K :=
  ∑ v, ∑ v', M lx bp v * M lxT v' bq * halfSquare M hp hpT hmT hmc le leT v v' o k

/-- Rearrangement of the nested sums of a square stage. -/
theorem stage_reshape (G : C → K) (A : C → C → K) (B Bc D E F : C → K) :
    (∑ y, (∑ y', (∑ k, G k * A y' k) * B y' * Bc y' * D y) * E y * F y) =
      ∑ k, G k * ∑ y, ∑ y', D y * E y * F y * (B y' * Bc y' * A y' k) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, y]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
    Finset.sum_congr rfl fun k _ => by ring

/-- The first square stage is the core contracted with a half square. -/
theorem gluedS0_value' (g : Gadget b 6) (x : Fin 8 → C) :
    (gluedS0 g hp hpT hmT hmc lx lxT le leT).value M x =
      ∑ k, g.value M ![x 4, x 5, k, x 1, x 2, x 3] * halfSquare M hp hpT hmT hmc le leT (x 6) (x 0) (x 7) k := by
  rw [gluedS0_value]
  exact stage_reshape (fun k => g.value M ![x 4, x 5, k, x 1, x 2, x 3]) (fun y' k => M leT y' k)
    (fun y' => M hpT y' (x 0)) (fun y' => M hmc (x 6) y') (fun y => M hp (x 6) y) (fun y => M hmT y (x 0))
    (fun y => M le (x 7) y)

/-- The second square stage is the previous stage contracted with a half square. -/
theorem gluedS1_value' (g : Gadget b 8) (x : Fin 10 → C) :
    (gluedS1 g hp hpT hmT hmc lx lxT le leT).value M x =
      ∑ k, g.value M ![x 7, k, x 1, x 2, x 3, x 4, x 5, x 6] *
        halfSquare M hp hpT hmT hmc le leT (x 8) (x 0) (x 9) k := by
  rw [gluedS1_value]
  exact stage_reshape (fun k => g.value M ![x 7, k, x 1, x 2, x 3, x 4, x 5, x 6]) (fun y' k => M leT y' k)
    (fun y' => M hpT y' (x 0)) (fun y' => M hmc (x 8) y') (fun y => M hp (x 8) y) (fun y => M hmT y (x 0))
    (fun y => M le (x 9) y)

/-- The third square stage is the previous stage contracted with a half square. -/
theorem gluedS2_value' (g : Gadget b 10) (x : Fin 12 → C) :
    (gluedS2 g hp hpT hmT hmc lx lxT le leT).value M x =
      ∑ k, g.value M ![x 8, x 9, k, x 1, x 2, x 3, x 4, x 5, x 6, x 7] *
        halfSquare M hp hpT hmT hmc le leT (x 10) (x 0) (x 11) k := by
  rw [gluedS2_value]
  exact stage_reshape (fun k => g.value M ![x 8, x 9, k, x 1, x 2, x 3, x 4, x 5, x 6, x 7])
    (fun y' k => M leT y' k) (fun y' => M hpT y' (x 0)) (fun y' => M hmc (x 10) y') (fun y => M hp (x 10) y)
    (fun y => M hmT y (x 0)) (fun y => M le (x 11) y)

/-- A sixfold sum of a product of three independent pair factors factors into three double sums. -/
theorem six_sum (G : K) (f₀ f₁ f₂ : C → C → K) :
    (∑ a, ∑ a', ∑ c, ∑ c', ∑ e, ∑ e', G * f₀ a a' * f₁ c c' * f₂ e e') =
      G * (∑ a, ∑ a', f₀ a a') * (∑ c, ∑ c', f₁ c c') * (∑ e, ∑ e', f₂ e e') := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => enter [2, e1, 2, e2, 2, c1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, e1, 2, e2]; rw [Finset.sum_comm]
  conv_rhs => enter [2, e1]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, a1, 2, e1, 2, e2, 2, c1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a1, 2, e1, 2, e2]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a1, 2, e1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a1, 2, a2, 2, e1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a1, 2, a2]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a1, 2, a2, 2, c1, 2, e1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a1, 2, a2, 2, c1]; rw [Finset.sum_comm]

/-- **The value of the glued gadget** over the labels: the core with three
base/outer squares. -/
theorem gluedGadget_value (g : Gadget b 6) (x : Fin 8 → C) :
    (gluedGadget g hp hpT hmT hmc lx lxT le leT).value M x =
      ∑ k₁, ∑ k₂, ∑ k₃, g.value M ![x 0, x 1, k₁, k₂, x 5, k₃] *
        squareM M hp hpT hmT hmc lx lxT le leT (x 1) (x 2) (x 3) k₁ *
        squareM M hp hpT hmT hmc lx lxT le leT (x 3) (x 4) (x 5) k₂ *
        squareM M hp hpT hmT hmc lx lxT le leT (x 5) (x 6) (x 7) k₃ := by
  simp only [gluedGadget, gluedB3_value, gluedB2_value, gluedB1_value, gluedB0_value, gluedS2_value',
    gluedS1_value', gluedS0_value', cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd, Fin.isValue,
    Matrix.cons_val, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, xp2, 2, u2, 2, xp1, 2, u1, 2, xp0, 2, u0, 2, k3]; rw [Finset.sum_comm]
  conv_lhs => enter [2, xp2, 2, u2, 2, xp1, 2, u1, 2, xp0, 2, u0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, xp2, 2, u2, 2, xp1, 2, u1, 2, xp0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, xp2, 2, u2, 2, xp1, 2, u1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, xp2, 2, u2, 2, xp1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, xp2, 2, u2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, xp2]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, xp2, 2, u2, 2, xp1, 2, u1, 2, xp0, 2, u0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, xp2, 2, u2, 2, xp1, 2, u1, 2, xp0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, xp2, 2, u2, 2, xp1, 2, u1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, xp2, 2, u2, 2, xp1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, xp2, 2, u2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, xp2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, xp2, 2, u2, 2, xp1, 2, u1, 2, xp0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, xp2, 2, u2, 2, xp1, 2, u1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, xp2, 2, u2, 2, xp1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, xp2, 2, u2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, xp2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, xp2, 2, u2, 2, xp1, 2, u1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, xp2, 2, u2, 2, xp1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, xp2, 2, u2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, xp2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, u0, 2, xp2, 2, u2, 2, xp1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, u0, 2, xp2, 2, u2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, u0, 2, xp2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, u0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, u0, 2, xp0, 2, xp2, 2, u2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, u0, 2, xp0, 2, xp2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, u0, 2, xp0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, u0, 2, xp0, 2, u1, 2, xp2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, u0, 2, xp0, 2, u1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k1, 2, k2, 2, k3, 2, u0, 2, xp0, 2, u1, 2, xp1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₃ _ => ?_
  refine Eq.trans ?_ (six_sum (g.value M ![x 0, x 1, k₁, k₂, x 5, k₃])
    (fun a a' => M lx (x 1) a * M lxT a' (x 3) * halfSquare M hp hpT hmT hmc le leT a a' (x 2) k₁)
    (fun a a' => M lx (x 3) a * M lxT a' (x 5) * halfSquare M hp hpT hmT hmc le leT a a' (x 4) k₂)
    (fun a a' => M lx (x 5) a * M lxT a' (x 7) * halfSquare M hp hpT hmT hmc le leT a a' (x 6) k₃))
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end Composite

section Map

open scoped ComplexConjugate

/-- The glued form in `ℂ`: a six-port core `Q` on `o₀ b₀ w₀ w₁ b₂ w₂` and three
base/outer squares. -/
def gluedB {C : Type} [Fintype C] (H : Matrix C C ℂ) (X E : Setoid C) [DecidableRel X.r] [DecidableRel E.r]
    (Q : C → C → C → C → C → C → ℂ) (o b : Fin 4 → C) : ℂ :=
  ∑ w₀, ∑ w₁, ∑ w₂, Q (o 0) (b 0) w₀ w₁ (b 2) w₂ *
    (SymPlGH.Hardness.Ordinary.Outer.baseOuterSquare H X E (b 0) (o 1) (b 1) w₀ *
      SymPlGH.Hardness.Ordinary.Outer.baseOuterSquare H X E (b 1) (o 2) (b 2) w₁ *
      SymPlGH.Hardness.Ordinary.Outer.baseOuterSquare H X E (b 2) (o 3) (b 3) w₂)

variable (ce : K →+* ℂ) (H : Matrix C C ℂ) (X E : Setoid C) [DecidableRel X.r] [DecidableRel E.r] (cX cE : ℂ)
variable {hp hpT hmT hmc lx lxT le leT : Fin b}

/-- **A base/outer square read in `ℂ`.** -/
theorem squareM_map (hhp : ∀ u v, ce (M hp u v) = H u v) (hhpT : ∀ u v, ce (M hpT u v) = H v u)
    (hhmT : ∀ u v, ce (M hmT u v) = conj (H v u)) (hhmc : ∀ u v, ce (M hmc u v) = conj (H u v))
    (hlx : ∀ u v, ce (M lx u v) = if X.r u v then cX else 0)
    (hlxT : ∀ u v, ce (M lxT u v) = if X.r v u then cX else 0)
    (hle : ∀ u v, ce (M le u v) = if E.r u v then cE else 0)
    (hleT : ∀ u v, ce (M leT u v) = if E.r v u then cE else 0) (bp o bq k : C) :
    ce (squareM M hp hpT hmT hmc lx lxT le leT bp o bq k) =
      cX ^ 2 * cE ^ 2 * SymPlGH.Hardness.Ordinary.Outer.baseOuterSquare H X E bp o bq k := by
  unfold squareM halfSquare SymPlGH.Hardness.Ordinary.Outer.baseOuterSquare
  simp only [map_mul, map_sum, hhp, hhpT, hhmT, hhmc, hlx, hlxT, hle, hleT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> simp_all
  all_goals ring

/-- **The value of the glued gadget read in `ℂ`**: with `hp ↦ H`, `hpT ↦ Hᵀ`,
`hmT ↦ H̄ᵀ`, `hmc ↦ H̄`, the spokes `cX [~X]`, `cE [~E]` (transposed for `lxT`,
`leT`) and a core read as `Q`, it is `cX⁶ cE⁶` times the glued form on the outer
ports `x 0, x 2, x 4, x 6` and the base ports `x 1, x 3, x 5, x 7`. -/
theorem gluedGadget_value_map (hhp : ∀ u v, ce (M hp u v) = H u v) (hhpT : ∀ u v, ce (M hpT u v) = H v u)
    (hhmT : ∀ u v, ce (M hmT u v) = conj (H v u)) (hhmc : ∀ u v, ce (M hmc u v) = conj (H u v))
    (hlx : ∀ u v, ce (M lx u v) = if X.r u v then cX else 0)
    (hlxT : ∀ u v, ce (M lxT u v) = if X.r v u then cX else 0)
    (hle : ∀ u v, ce (M le u v) = if E.r u v then cE else 0)
    (hleT : ∀ u v, ce (M leT u v) = if E.r v u then cE else 0)
    (g : Gadget b 6) (Q : C → C → C → C → C → C → ℂ)
    (hg : ∀ k : Fin 6 → C, ce (g.value M k) = Q (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)) (x : Fin 8 → C) :
    ce ((gluedGadget g hp hpT hmT hmc lx lxT le leT).value M x) =
      cX ^ 6 * cE ^ 6 * gluedB H X E Q ![x 0, x 2, x 4, x 6] ![x 1, x 3, x 5, x 7] := by
  rw [gluedGadget_value]
  simp only [map_sum, map_mul, hg, squareM_map M ce H X E cX cE hhp hhpT hhmT hhmc hlx hlxT hle hleT]
  unfold gluedB
  simp only [Finset.mul_sum, cons_eq_vecCons, Fin.isValue, Matrix.cons_val]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end Map

section Linked

open SymPlGH.HolantNetwork

/-- A bare port joined to the last port moved in front of it. -/
theorem adj_rot_bare_linked {n : ℕ} (g : Gadget b (n + 1)) (k : Fin b) (h : Linked g) :
    Linked (adj (rot (bare g)) ⟨0, by omega⟩ k) := by
  let vtx : Fin (n + 2) ⊕ g.V ≃ Fin (n + 2) ⊕ g.V := (finRotate (n + 2)).sumCongr (Equiv.refl _)
  have hb : ∀ y : Fin (n + 1) ⊕ g.V, Conn (bare g).graph (Sum.map Fin.succ id y) (.inl 1) := fun y =>
    Conn.map (H := (bare g).graph) (Sum.map Fin.succ id) (fun e => ⟨e, rfl, rfl⟩) (h y)
  have ha : ∀ y : Fin (n + 1) ⊕ g.V,
      Conn (adj (rot (bare g)) ⟨0, by omega⟩ k).graph (vtx (Sum.map Fin.succ id y)) (vtx (.inl 1)) :=
    fun y => conn_withEdge _ _ (Conn.reindex vtx (Equiv.refl _) (hb y))
  have new : Conn (adj (rot (bare g)) ⟨0, by omega⟩ k).graph (.inl 0) (.inl 1) :=
    Conn.edge (adj (rot (bare g)) ⟨0, by omega⟩ k).graph (.inr ())
  have last : vtx (Sum.map Fin.succ id (.inl (Fin.last n))) = .inl 0 := by simp [vtx]
  have first : vtx (.inl 0) = .inl 1 := by simp [vtx]
  have toZero : ∀ y : Fin (n + 1) ⊕ g.V,
      Conn (adj (rot (bare g)) ⟨0, by omega⟩ k).graph (vtx (Sum.map Fin.succ id y)) (.inl 0) := fun y => by
    have := (ha y).trans' (ha (.inl (Fin.last n))).symm'
    rwa [last] at this
  intro x
  obtain ⟨z, rfl⟩ := vtx.surjective x
  rcases z with i | v
  · refine Fin.cases ?_ (fun j => toZero (.inl j)) i
    rw [first]
    exact new.symm'
  · exact toZero (.inr v)

/-- **The glued gadget of a linked core is linked.** -/
theorem gluedGadget_linked (g : Gadget b 6) (hp hpT hmT hmc lx lxT le leT : Fin b) (h : Linked g) :
    Linked (gluedGadget g hp hpT hmT hmc lx lxT le leT) := by
  unfold gluedGadget gluedB3 gluedB2 gluedB1 gluedB0 gluedS2 gluedS1 gluedS0
  repeat (first | exact h | apply sum0_linked | apply adj_rot_bare_linked | apply bare_adj_linked |
    apply rot_linked | apply adj_linked)

end Linked

end SymPlGH.Drawn
