module

public import SymPlGH.Problem.GluedGadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# The core of the disc seed as a drawn gadget

Section 32 (the disc values `N_b` of the nested test):
a drawn gadget with six ordered ports `k₀ k_b k₁ k₂ k_c k₃` (`discCore`). Its
private vertices form the cycle `u – t₁ – y – t₂ – v – t₃ – y' – t₄ – u` with
the labels

* `hm` on `u t₁`, `y t₂`, `v t₃`, `y' t₄` and `hp` on `t₁ y`, `t₂ v`, `t₃ y'`,
  `t₄ u`;
* `T` in parallel on `t₁ y`, `y t₂`, `t₃ y'`, `y' t₄`;

with the spokes `lx` on `k_b y`, `k_c y'` and `le` on `k₀ u`, `k₃ u`, `k₁ v`,
`k₂ v`. It is built from the edge `u t₁` by walking along the cycle, adding
each spoke when its vertex is reached and closing the cycle at `u`
(`discCore_value`). Every vertex is joined to the first port
(`discCore_linked`); with `hp`, `hm` of opposite charges and the other labels
neutral, every vertex has tally zero (`discCore_tallied`).
-/

noncomputable section

namespace SymPlGH.Drawn

open PlanarHom
open scoped Classical BigOperators

variable {b : ℕ} (hm hp t lx le : Fin b)

/-- Ports `u t₁`. -/
def disc₁ : Gadget b 2 := edge hm
/-- Ports `t₁ y u`. -/
def disc₂ : Gadget b 3 := adj (adj (rot (bare (disc₁ hm))) ⟨0, by omega⟩ hp) ⟨0, by omega⟩ t
/-- Ports `u y`. -/
def disc₃ : Gadget b 2 := rot (sum0 (disc₂ hm hp t))
/-- Ports `u k_b y`. -/
def disc₄ : Gadget b 3 := rot (adj (bare (rot (disc₃ hm hp t))) ⟨0, by omega⟩ lx)
/-- Ports `u k_b t₂`. -/
def disc₅ : Gadget b 3 :=
  rot (rot (sum0 (adj (adj (rot (bare (disc₄ hm hp t lx))) ⟨0, by omega⟩ hm) ⟨0, by omega⟩ t)))
/-- Ports `u k_b v`. -/
def disc₆ : Gadget b 3 := rot (rot (sum0 (adj (rot (bare (disc₅ hm hp t lx))) ⟨0, by omega⟩ hp)))
/-- Ports `u k_b k₁ v`. -/
def disc₇ : Gadget b 4 := rot (rot (adj (bare (rot (disc₆ hm hp t lx))) ⟨0, by omega⟩ le))
/-- Ports `u k_b k₁ k₂ v`. -/
def disc₈ : Gadget b 5 := rot (rot (rot (adj (bare (rot (disc₇ hm hp t lx le))) ⟨0, by omega⟩ le)))
/-- Ports `u k_b k₁ k₂ t₃`. -/
def disc₉ : Gadget b 5 :=
  rot (rot (rot (rot (sum0 (adj (rot (bare (disc₈ hm hp t lx le))) ⟨0, by omega⟩ hm)))))
/-- Ports `u k_b k₁ k₂ y'`. -/
def disc₁₀ : Gadget b 5 :=
  rot (rot (rot (rot (sum0 (adj (adj (rot (bare (disc₉ hm hp t lx le))) ⟨0, by omega⟩ hp)
    ⟨0, by omega⟩ t)))))
/-- Ports `u k_b k₁ k₂ k_c y'`. -/
def disc₁₁ : Gadget b 6 :=
  rot (rot (rot (rot (adj (bare (rot (disc₁₀ hm hp t lx le))) ⟨0, by omega⟩ lx))))
/-- Ports `u k_b k₁ k₂ k_c t₄`. -/
def disc₁₂ : Gadget b 6 :=
  rot (rot (rot (rot (rot (sum0 (adj (adj (rot (bare (disc₁₁ hm hp t lx le))) ⟨0, by omega⟩ hm)
    ⟨0, by omega⟩ t))))))
/-- Ports `u k_b k₁ k₂ k_c`: the cycle closed at `u`. -/
def disc₁₃ : Gadget b 5 := sum0 (adj (rot (disc₁₂ hm hp t lx le)) ⟨0, by omega⟩ hp)
/-- Ports `k₃ u k_b k₁ k₂ k_c`. -/
def disc₁₄ : Gadget b 6 := adj (bare (disc₁₃ hm hp t lx le)) ⟨0, by omega⟩ le
/-- **The disc core**, ports `k₀ k_b k₁ k₂ k_c k₃`. -/
def discCore : Gadget b 6 :=
  sum0 (adj (rot (bare (rot (rot (rot (rot (disc₁₄ hm hp t lx le))))))) ⟨0, by omega⟩ le)

section Value

variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

/-- The first leg: `∑_{t₁} hm(u, t₁) hp(t₁, y) T(t₁, y)`. -/
def leg₁ (u y : C) : K := ∑ t₁, M hm u t₁ * M hp t₁ y * M t t₁ y

/-- The third disc stage has the value of the first leg. -/
theorem disc₃_value (x : Fin 2 → C) : (disc₃ hm hp t).value M x = leg₁ hm hp t M (x 0) (x 1) := by
  unfold disc₃ disc₂ disc₁ leg₁
  rw [rot_value, sum0_value]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [adj_value, adj_value, rot_value, bare_value, edge_value]
  rfl

/-- The fourth disc stage has the value of the first leg times the X-indicator. -/
theorem disc₄_value (x : Fin 3 → C) :
    (disc₄ hm hp t lx).value M x = leg₁ hm hp t M (x 0) (x 2) * M lx (x 1) (x 2) := by
  unfold disc₄
  rw [rot_value, adj_value, bare_value, rot_value, disc₃_value]
  rfl

/-- Up to `t₂`: `∑_y leg₁(u, y) lx(k_b, y) hm(y, t₂) T(y, t₂)`. -/
def leg₂ (u kb t₂ : C) : K := ∑ y, leg₁ hm hp t M u y * M lx kb y * (M hm y t₂ * M t y t₂)

/-- The fifth disc stage has the value of the second leg. -/
theorem disc₅_value (x : Fin 3 → C) :
    (disc₅ hm hp t lx).value M x = leg₂ hm hp t lx M (x 0) (x 1) (x 2) := by
  unfold disc₅ leg₂
  rw [rot_value, rot_value, sum0_value]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [adj_value, adj_value, rot_value, bare_value, disc₄_value]
  simp only [Function.comp_apply]
  rw [mul_assoc (_ * _)]
  rfl

/-- Up to `v`: `∑_{t₂} leg₂(u, k_b, t₂) hp(t₂, v)`. -/
def leg₃ (u kb v : C) : K := ∑ t₂, leg₂ hm hp t lx M u kb t₂ * M hp t₂ v

/-- The sixth disc stage has the value of the third leg. -/
theorem disc₆_value (x : Fin 3 → C) :
    (disc₆ hm hp t lx).value M x = leg₃ hm hp t lx M (x 0) (x 1) (x 2) := by
  unfold disc₆ leg₃
  rw [rot_value, rot_value, sum0_value]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [adj_value, rot_value, bare_value, disc₅_value]
  rfl

/-- The eighth disc stage has the value of the third leg times two E-indicators. -/
theorem disc₈_value (x : Fin 5 → C) :
    (disc₈ hm hp t lx le).value M x =
      leg₃ hm hp t lx M (x 0) (x 1) (x 4) * M le (x 2) (x 4) * M le (x 3) (x 4) := by
  unfold disc₈ disc₇
  simp only [rot_value, adj_value, bare_value, disc₆_value]
  rfl

/-- Up to `t₃`: `∑_v leg₃(u, k_b, v) le(k₁, v) le(k₂, v) hm(v, t₃)`. -/
def leg₄ (u kb k₁ k₂ t₃ : C) : K :=
  ∑ v, leg₃ hm hp t lx M u kb v * M le k₁ v * M le k₂ v * M hm v t₃

/-- The ninth disc stage has the value of the fourth leg. -/
theorem disc₉_value (x : Fin 5 → C) :
    (disc₉ hm hp t lx le).value M x = leg₄ hm hp t lx le M (x 0) (x 1) (x 2) (x 3) (x 4) := by
  unfold disc₉ leg₄
  simp only [rot_value]
  rw [sum0_value]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [adj_value, rot_value, bare_value, disc₈_value]
  rfl

/-- Up to `y'`: `∑_{t₃} leg₄(…, t₃) hp(t₃, y') T(t₃, y')`. -/
def leg₅ (u kb k₁ k₂ y' : C) : K :=
  ∑ t₃, leg₄ hm hp t lx le M u kb k₁ k₂ t₃ * (M hp t₃ y' * M t t₃ y')

/-- The tenth disc stage has the value of the fifth leg. -/
theorem disc₁₀_value (x : Fin 5 → C) :
    (disc₁₀ hm hp t lx le).value M x = leg₅ hm hp t lx le M (x 0) (x 1) (x 2) (x 3) (x 4) := by
  unfold disc₁₀ leg₅
  simp only [rot_value]
  rw [sum0_value]
  refine Finset.sum_congr rfl fun t₃ _ => ?_
  rw [adj_value, adj_value, rot_value, bare_value, disc₉_value]
  simp only [Function.comp_apply]
  rw [mul_assoc]
  rfl

/-- The eleventh disc stage has the value of the fifth leg times the X-indicator. -/
theorem disc₁₁_value (x : Fin 6 → C) :
    (disc₁₁ hm hp t lx le).value M x =
      leg₅ hm hp t lx le M (x 0) (x 1) (x 2) (x 3) (x 5) * M lx (x 4) (x 5) := by
  unfold disc₁₁
  simp only [rot_value, adj_value, bare_value, disc₁₀_value]
  rfl

/-- Up to `t₄`: `∑_{y'} leg₅(…, y') lx(k_c, y') hm(y', t₄) T(y', t₄)`. -/
def leg₆ (u kb k₁ k₂ kc t₄ : C) : K :=
  ∑ y', leg₅ hm hp t lx le M u kb k₁ k₂ y' * M lx kc y' * (M hm y' t₄ * M t y' t₄)

/-- The twelfth disc stage has the value of the sixth leg. -/
theorem disc₁₂_value (x : Fin 6 → C) :
    (disc₁₂ hm hp t lx le).value M x =
      leg₆ hm hp t lx le M (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  unfold disc₁₂ leg₆
  simp only [rot_value]
  rw [sum0_value]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [adj_value, adj_value, rot_value, bare_value, disc₁₁_value]
  simp only [Function.comp_apply]
  rw [mul_assoc (_ * _)]
  rfl

/-- The closed cycle at `u`: `∑_{t₄} leg₆(u, …, t₄) hp(t₄, u)`. -/
def cycle (u kb k₁ k₂ kc : C) : K := ∑ t₄, leg₆ hm hp t lx le M u kb k₁ k₂ kc t₄ * M hp t₄ u

/-- The thirteenth disc stage has the value of the cycle. -/
theorem disc₁₃_value (x : Fin 5 → C) :
    (disc₁₃ hm hp t lx le).value M x = cycle hm hp t lx le M (x 0) (x 1) (x 2) (x 3) (x 4) := by
  unfold disc₁₃ cycle
  rw [sum0_value]
  refine Finset.sum_congr rfl fun t₄ _ => ?_
  rw [adj_value, rot_value, disc₁₂_value]
  rfl

/-- The fourteenth disc stage has the value of the cycle times the E-indicator. -/
theorem disc₁₄_value (x : Fin 6 → C) :
    (disc₁₄ hm hp t lx le).value M x =
      cycle hm hp t lx le M (x 1) (x 2) (x 3) (x 4) (x 5) * M le (x 0) (x 1) := by
  unfold disc₁₄
  rw [adj_value, bare_value, disc₁₃_value]
  rfl

/-- **The value of the disc core**. -/
theorem discCore_value (x : Fin 6 → C) :
    (discCore hm hp t lx le).value M x =
      ∑ u, cycle hm hp t lx le M u (x 1) (x 2) (x 3) (x 4) * M le (x 5) u * M le u (x 0) := by
  unfold discCore
  rw [sum0_value]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [adj_value, rot_value, bare_value]
  simp only [rot_value, disc₁₄_value]
  rfl

end Value

/-- The disc core gadget is linked. -/
theorem discCore_linked : Linked (discCore hm hp t lx le) := by
  have L₂ : Linked (disc₂ hm hp t) := adj_linked _ _ _ (adj_rot_bare_linked _ _ (edge_linked hm))
  have L₃ : Linked (disc₃ hm hp t) := rot_linked _ (sum0_linked _ L₂)
  have L₄ : Linked (disc₄ hm hp t lx) := rot_linked _ (bare_adj_linked _ _ (rot_linked _ L₃))
  have L₅ : Linked (disc₅ hm hp t lx) := rot_linked _ (rot_linked _ (sum0_linked _
    (adj_linked _ _ _ (adj_rot_bare_linked _ _ L₄))))
  have L₆ : Linked (disc₆ hm hp t lx) :=
    rot_linked _ (rot_linked _ (sum0_linked _ (adj_rot_bare_linked _ _ L₅)))
  have L₇ : Linked (disc₇ hm hp t lx le) :=
    rot_linked _ (rot_linked _ (bare_adj_linked _ _ (rot_linked _ L₆)))
  have L₈ : Linked (disc₈ hm hp t lx le) :=
    rot_linked _ (rot_linked _ (rot_linked _ (bare_adj_linked _ _ (rot_linked _ L₇))))
  have L₉ : Linked (disc₉ hm hp t lx le) := rot_linked _ (rot_linked _ (rot_linked _ (rot_linked _
    (sum0_linked _ (adj_rot_bare_linked _ _ L₈)))))
  have L₁₀ : Linked (disc₁₀ hm hp t lx le) := rot_linked _ (rot_linked _ (rot_linked _ (rot_linked _
    (sum0_linked _ (adj_linked _ _ _ (adj_rot_bare_linked _ _ L₉))))))
  have L₁₁ : Linked (disc₁₁ hm hp t lx le) := rot_linked _ (rot_linked _ (rot_linked _ (rot_linked _
    (bare_adj_linked _ _ (rot_linked _ L₁₀)))))
  have L₁₂ : Linked (disc₁₂ hm hp t lx le) := rot_linked _ (rot_linked _ (rot_linked _ (rot_linked _
    (rot_linked _ (sum0_linked _ (adj_linked _ _ _ (adj_rot_bare_linked _ _ L₁₁)))))))
  have L₁₃ : Linked (disc₁₃ hm hp t lx le) := sum0_linked _ (adj_linked _ _ _ (rot_linked _ L₁₂))
  have L₁₄ : Linked (disc₁₄ hm hp t lx le) := bare_adj_linked _ _ L₁₃
  exact sum0_linked _ (adj_rot_bare_linked _ _ (rot_linked _ (rot_linked _ (rot_linked _
    (rot_linked _ L₁₄)))))

section Tallied

variable (charge : Fin b → ℤ)

local macro "tally_tac" : tactic => `(tactic| first | rfl | (simp [PlanarHom.Fisher.pathSource, PlanarHom.Fisher.pathTarget, finRotate_apply,
  Matrix.cons_val, Fin.isValue, Fin.cons_zero, Fin.cons_succ, *] <;> omega))

set_option maxHeartbeats 400000 in
/-- With the given charges of its labels, the disc core gadget has zero tally at every vertex. -/
theorem discCore_tallied (chm : charge hm = -1) (chp : charge hp = 1) (ct : charge t = 0)
    (clx : charge lx = 0) (cle : charge le = 0) :
    Tallied (discCore hm hp t lx le) charge (fun _ => 0) := by
  have r1 := (edge_tallied charge hm).congr charge (t' := ![-1, -1]) (by funext p; fin_cases p <;> tally_tac)
  -- disc₂
  have a1 := (bare_tallied charge _ r1).congr charge (t' := ![0, -1, -1]) (by funext p; fin_cases p <;> tally_tac)
  have a2 := rot_tallied' charge _ a1 (t' := ![-1, 0, -1]) (by intro j; fin_cases j <;> tally_tac)
  have a3 := (adj_tallied charge _ ⟨0, by omega⟩ hp a2).congr charge (t' := ![0, 1, -1]) (by funext p; fin_cases p <;> tally_tac)
  have a4 := (adj_tallied charge _ ⟨0, by omega⟩ t a3).congr charge (t' := ![0, 1, -1]) (by funext p; fin_cases p <;> tally_tac)
  -- disc₃
  have b1 := (sum0_tallied charge _ a4 (by tally_tac)).congr charge (t' := ![1, -1]) (by funext p; fin_cases p <;> tally_tac)
  have b2 := rot_tallied' charge _ b1 (t' := ![-1, 1]) (by intro j; fin_cases j <;> tally_tac)
  -- disc₄
  have c1 := rot_tallied' charge _ b2 (t' := ![1, -1]) (by intro j; fin_cases j <;> tally_tac)
  have c2 := (bare_tallied charge _ c1).congr charge (t' := ![0, 1, -1]) (by funext p; fin_cases p <;> tally_tac)
  have c3 := (adj_tallied charge _ ⟨0, by omega⟩ lx c2).congr charge (t' := ![0, 1, -1]) (by funext p; fin_cases p <;> tally_tac)
  have c4 := rot_tallied' charge _ c3 (t' := ![-1, 0, 1]) (by intro j; fin_cases j <;> tally_tac)
  -- disc₅
  have d1 := (bare_tallied charge _ c4).congr charge (t' := ![0, -1, 0, 1]) (by funext p; fin_cases p <;> tally_tac)
  have d2 := rot_tallied' charge _ d1 (t' := ![1, 0, -1, 0]) (by intro j; fin_cases j <;> tally_tac)
  have d3 := (adj_tallied charge _ ⟨0, by omega⟩ hm d2).congr charge (t' := ![0, -1, -1, 0]) (by funext p; fin_cases p <;> tally_tac)
  have d4 := (adj_tallied charge _ ⟨0, by omega⟩ t d3).congr charge (t' := ![0, -1, -1, 0]) (by funext p; fin_cases p <;> tally_tac)
  have d5 := (sum0_tallied charge _ d4 (by tally_tac)).congr charge (t' := ![-1, -1, 0]) (by funext p; fin_cases p <;> tally_tac)
  have d6 := rot_tallied' charge _ d5 (t' := ![0, -1, -1]) (by intro j; fin_cases j <;> tally_tac)
  have d7 := rot_tallied' charge _ d6 (t' := ![-1, 0, -1]) (by intro j; fin_cases j <;> tally_tac)
  -- disc₆
  have e1 := (bare_tallied charge _ d7).congr charge (t' := ![0, -1, 0, -1]) (by funext p; fin_cases p <;> tally_tac)
  have e2 := rot_tallied' charge _ e1 (t' := ![-1, 0, -1, 0]) (by intro j; fin_cases j <;> tally_tac)
  have e3 := (adj_tallied charge _ ⟨0, by omega⟩ hp e2).congr charge (t' := ![0, 1, -1, 0]) (by funext p; fin_cases p <;> tally_tac)
  have e4 := (sum0_tallied charge _ e3 (by tally_tac)).congr charge (t' := ![1, -1, 0]) (by funext p; fin_cases p <;> tally_tac)
  have e5 := rot_tallied' charge _ e4 (t' := ![0, 1, -1]) (by intro j; fin_cases j <;> tally_tac)
  have e6 := rot_tallied' charge _ e5 (t' := ![-1, 0, 1]) (by intro j; fin_cases j <;> tally_tac)
  -- disc₇
  have f1 := rot_tallied' charge _ e6 (t' := ![1, -1, 0]) (by intro j; fin_cases j <;> tally_tac)
  have f2 := (bare_tallied charge _ f1).congr charge (t' := ![0, 1, -1, 0]) (by funext p; fin_cases p <;> tally_tac)
  have f3 := (adj_tallied charge _ ⟨0, by omega⟩ le f2).congr charge (t' := ![0, 1, -1, 0]) (by funext p; fin_cases p <;> tally_tac)
  have f4 := rot_tallied' charge _ f3 (t' := ![0, 0, 1, -1]) (by intro j; fin_cases j <;> tally_tac)
  have f5 := rot_tallied' charge _ f4 (t' := ![-1, 0, 0, 1]) (by intro j; fin_cases j <;> tally_tac)
  -- disc₈
  have g1 := rot_tallied' charge _ f5 (t' := ![1, -1, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have g2 := (bare_tallied charge _ g1).congr charge (t' := ![0, 1, -1, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have g3 := (adj_tallied charge _ ⟨0, by omega⟩ le g2).congr charge (t' := ![0, 1, -1, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have g4 := rot_tallied' charge _ g3 (t' := ![0, 0, 1, -1, 0]) (by intro j; fin_cases j <;> tally_tac)
  have g5 := rot_tallied' charge _ g4 (t' := ![0, 0, 0, 1, -1]) (by intro j; fin_cases j <;> tally_tac)
  have g6 := rot_tallied' charge _ g5 (t' := ![-1, 0, 0, 0, 1]) (by intro j; fin_cases j <;> tally_tac)
  -- disc₉
  have h1 := (bare_tallied charge _ g6).congr charge (t' := ![0, -1, 0, 0, 0, 1]) (by funext p; fin_cases p <;> tally_tac)
  have h2 := rot_tallied' charge _ h1 (t' := ![1, 0, -1, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have h3 := (adj_tallied charge _ ⟨0, by omega⟩ hm h2).congr charge (t' := ![0, -1, -1, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have h4 := (sum0_tallied charge _ h3 (by tally_tac)).congr charge (t' := ![-1, -1, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have h5 := rot_tallied' charge _ h4 (t' := ![0, -1, -1, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have h6 := rot_tallied' charge _ h5 (t' := ![0, 0, -1, -1, 0]) (by intro j; fin_cases j <;> tally_tac)
  have h7 := rot_tallied' charge _ h6 (t' := ![0, 0, 0, -1, -1]) (by intro j; fin_cases j <;> tally_tac)
  have h8 := rot_tallied' charge _ h7 (t' := ![-1, 0, 0, 0, -1]) (by intro j; fin_cases j <;> tally_tac)
  -- disc₁₀
  have i1 := (bare_tallied charge _ h8).congr charge (t' := ![0, -1, 0, 0, 0, -1]) (by funext p; fin_cases p <;> tally_tac)
  have i2 := rot_tallied' charge _ i1 (t' := ![-1, 0, -1, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have i3 := (adj_tallied charge _ ⟨0, by omega⟩ hp i2).congr charge (t' := ![0, 1, -1, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have i4 := (adj_tallied charge _ ⟨0, by omega⟩ t i3).congr charge (t' := ![0, 1, -1, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have i5 := (sum0_tallied charge _ i4 (by tally_tac)).congr charge (t' := ![1, -1, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have i6 := rot_tallied' charge _ i5 (t' := ![0, 1, -1, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have i7 := rot_tallied' charge _ i6 (t' := ![0, 0, 1, -1, 0]) (by intro j; fin_cases j <;> tally_tac)
  have i8 := rot_tallied' charge _ i7 (t' := ![0, 0, 0, 1, -1]) (by intro j; fin_cases j <;> tally_tac)
  have i9 := rot_tallied' charge _ i8 (t' := ![-1, 0, 0, 0, 1]) (by intro j; fin_cases j <;> tally_tac)
  -- disc₁₁
  have j1 := rot_tallied' charge _ i9 (t' := ![1, -1, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have j2 := (bare_tallied charge _ j1).congr charge (t' := ![0, 1, -1, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have j3 := (adj_tallied charge _ ⟨0, by omega⟩ lx j2).congr charge (t' := ![0, 1, -1, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have j4 := rot_tallied' charge _ j3 (t' := ![0, 0, 1, -1, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have j5 := rot_tallied' charge _ j4 (t' := ![0, 0, 0, 1, -1, 0]) (by intro j; fin_cases j <;> tally_tac)
  have j6 := rot_tallied' charge _ j5 (t' := ![0, 0, 0, 0, 1, -1]) (by intro j; fin_cases j <;> tally_tac)
  have j7 := rot_tallied' charge _ j6 (t' := ![-1, 0, 0, 0, 0, 1]) (by intro j; fin_cases j <;> tally_tac)
  -- disc₁₂
  have k1 := (bare_tallied charge _ j7).congr charge (t' := ![0, -1, 0, 0, 0, 0, 1]) (by funext p; fin_cases p <;> tally_tac)
  have k2 := rot_tallied' charge _ k1 (t' := ![1, 0, -1, 0, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have k3 := (adj_tallied charge _ ⟨0, by omega⟩ hm k2).congr charge (t' := ![0, -1, -1, 0, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have k4 := (adj_tallied charge _ ⟨0, by omega⟩ t k3).congr charge (t' := ![0, -1, -1, 0, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have k5 := (sum0_tallied charge _ k4 (by tally_tac)).congr charge (t' := ![-1, -1, 0, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have k6 := rot_tallied' charge _ k5 (t' := ![0, -1, -1, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have k7 := rot_tallied' charge _ k6 (t' := ![0, 0, -1, -1, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have k8 := rot_tallied' charge _ k7 (t' := ![0, 0, 0, -1, -1, 0]) (by intro j; fin_cases j <;> tally_tac)
  have k9 := rot_tallied' charge _ k8 (t' := ![0, 0, 0, 0, -1, -1]) (by intro j; fin_cases j <;> tally_tac)
  have k10 := rot_tallied' charge _ k9 (t' := ![-1, 0, 0, 0, 0, -1]) (by intro j; fin_cases j <;> tally_tac)
  -- disc₁₃
  have l1 := rot_tallied' charge _ k10 (t' := ![-1, -1, 0, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have l2 := (adj_tallied charge _ ⟨0, by omega⟩ hp l1).congr charge (t' := ![0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have l3 := (sum0_tallied charge _ l2 (by tally_tac)).congr charge (t' := ![0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  -- disc₁₄
  have m1 := (bare_tallied charge _ l3).congr charge (t' := ![0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have m2 := (adj_tallied charge _ ⟨0, by omega⟩ le m1).congr charge (t' := ![0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  -- the core
  have n1 := rot_tallied' charge _ m2 (t' := ![0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have n2 := rot_tallied' charge _ n1 (t' := ![0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have n3 := rot_tallied' charge _ n2 (t' := ![0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have n4 := rot_tallied' charge _ n3 (t' := ![0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have n5 := (bare_tallied charge _ n4).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have n6 := rot_tallied' charge _ n5 (t' := ![0, 0, 0, 0, 0, 0, 0]) (by intro j; fin_cases j <;> tally_tac)
  have n7 := (adj_tallied charge _ ⟨0, by omega⟩ le n6).congr charge (t' := ![0, 0, 0, 0, 0, 0, 0]) (by funext p; fin_cases p <;> tally_tac)
  have n8 := (sum0_tallied charge _ n7 (by tally_tac)).congr charge (t' := fun _ => 0) (by funext p; fin_cases p <;> tally_tac)
  exact n8

end Tallied

end SymPlGH.Drawn
