module

public import SymPlGH.Problem.DrawnGadget
public import SymPlGH.Hardness.Ordinary.ResidualSeedGadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tree core of the seed atom as a drawn gadget

The core of the width-two seed atom (`Outer.seedCore`) as a drawn gadget
with four ordered ports `k₀ k₁ k₂ k₃`: two private vertices `u`, `v`, an edge
`u → v` with the label `y`, and edges `k₀ → u`, `k₃ → u`, `k₁ → v`, `k₂ → v`
with the label `po`.

* `treeCore`: the gadget, built from the edge `u → v` by adding the leaves of
  `v`, summing `v`, adding the leaves of `u` and summing `u`.
* `treeCore_value`: its value is
  `∑ u, ∑ v, M po k₀ u · M po k₃ u · (M po k₁ v · M po k₂ v) · M y u v`.
* `treeCore_value_map`: with `po` reading the indicator of an equivalence
  `E` and `y` reading `Y`, the value is `Outer.seedCore E Y`.
* `treeCore_linked`, `treeCore_tallied`: every vertex is joined to the first
  port, and with labels of charge zero every vertex has tally zero.
-/

noncomputable section

namespace SymPlGH.Drawn

open PlanarHom
open scoped Classical BigOperators

variable {b : ℕ}

/-- The edge `u → v` with the leaf `c → v` (ports `c v u`). -/
def treeStep₁ (y po : Fin b) : Gadget b 3 :=
  adj (bare (rot (edge y))) ⟨0, by omega⟩ po

/-- Both leaves of `v` (ports `a v u c`). -/
def treeStep₂ (y po : Fin b) : Gadget b 4 :=
  adj (bare (rot (rot (treeStep₁ y po)))) ⟨0, by omega⟩ po

/-- `v` summed and the first leaf of `u` (ports `d u c a`). -/
def treeStep₃ (y po : Fin b) : Gadget b 4 :=
  adj (bare (sum0 (rot (rot (rot (treeStep₂ y po)))))) ⟨0, by omega⟩ po

/-- Both leaves of `u` (ports `f u c a d`). -/
def treeStep₄ (y po : Fin b) : Gadget b 5 :=
  adj (bare (rot (rot (rot (treeStep₃ y po))))) ⟨0, by omega⟩ po

/-- **The tree core** (ports `f c a d`): `u` summed. -/
def treeCore (y po : Fin b) : Gadget b 4 :=
  rot (sum0 (rot (rot (rot (rot (treeStep₄ y po))))))

section Value

variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

/-- The value of the first tree step at `x` is `M y (x 2) (x 1) · M po (x 0) (x 1)`. -/
theorem treeStep₁_value (y po : Fin b) (x : Fin 3 → C) :
    (treeStep₁ y po).value M x = M y (x 2) (x 1) * M po (x 0) (x 1) := by
  unfold treeStep₁
  rw [adj_value, bare_value, rot_value, edge_value]
  rfl

/-- The value of the second tree step at `x` is `M y (x 2) (x 1) · M po (x 3) (x 1) · M po (x 0) (x
    1)`. -/
theorem treeStep₂_value (y po : Fin b) (x : Fin 4 → C) :
    (treeStep₂ y po).value M x = M y (x 2) (x 1) * M po (x 3) (x 1) * M po (x 0) (x 1) := by
  unfold treeStep₂
  rw [adj_value, bare_value, rot_value, rot_value, treeStep₁_value]
  rfl

/-- The value of the third tree step at `x` is `(∑ v, M y (x 1) v · M po (x 2) v · M po (x 3) v) ·
    M po (x 0) (x 1)`. -/
theorem treeStep₃_value (y po : Fin b) (x : Fin 4 → C) :
    (treeStep₃ y po).value M x =
      (∑ v, M y (x 1) v * M po (x 2) v * M po (x 3) v) * M po (x 0) (x 1) := by
  unfold treeStep₃
  rw [adj_value, bare_value, sum0_value]
  simp only [rot_value, treeStep₂_value]
  rfl

/-- The value of the fourth tree step at `x` is `(∑ v, M y (x 1) v · M po (x 2) v · M po (x 3) v) ·
    M po (x 4) (x 1) · M po (x 0) (x 1)`. -/
theorem treeStep₄_value (y po : Fin b) (x : Fin 5 → C) :
    (treeStep₄ y po).value M x =
      (∑ v, M y (x 1) v * M po (x 2) v * M po (x 3) v) * M po (x 4) (x 1) * M po (x 0) (x 1) := by
  unfold treeStep₄
  rw [adj_value, bare_value]
  simp only [rot_value, treeStep₃_value]
  rfl

/-- **The value of the tree core.** -/
theorem treeCore_value (y po : Fin b) (x : Fin 4 → C) :
    (treeCore y po).value M x =
      ∑ u, ∑ v, M po (x 0) u * M po (x 3) u * (M po (x 1) v * M po (x 2) v) * M y u v := by
  unfold treeCore
  rw [rot_value, sum0_value]
  simp only [rot_value, treeStep₄_value]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  show M y u v * M po (x 1) v * M po (x 2) v * M po (x 3) u * M po (x 0) u = _
  ring

/-- **The tree core reads `Outer.seedCore`.** -/
theorem treeCore_value_map (φ : K →+* ℂ) (E : Setoid C) (Y : Matrix C C ℂ) (y po : Fin b)
    (hpo : ∀ c c', φ (M po c c') = if E.r c c' then 1 else 0) (hy : ∀ c c', φ (M y c c') = Y c c')
    (x : Fin 4 → C) :
    φ ((treeCore y po).value M x) =
      SymPlGH.Hardness.Ordinary.Outer.seedCore E Y (x 0) (x 1) (x 2) (x 3) := by
  rw [treeCore_value]
  unfold SymPlGH.Hardness.Ordinary.Outer.seedCore SymPlGH.Hardness.Ordinary.Outer.edgeInd
  simp only [map_sum, map_mul, hpo, hy]

end Value

/-- The tree core gadget is linked. -/
theorem treeCore_linked (y po : Fin b) : Linked (treeCore y po) := by
  unfold treeCore treeStep₄ treeStep₃ treeStep₂ treeStep₁
  refine rot_linked _ (sum0_linked _ (rot_linked _ (rot_linked _ (rot_linked _ (rot_linked _ ?_)))))
  refine bare_adj_linked _ po (rot_linked _ (rot_linked _ (rot_linked _ ?_)))
  refine bare_adj_linked _ po (sum0_linked _ (rot_linked _ (rot_linked _ (rot_linked _ ?_))))
  refine bare_adj_linked _ po (rot_linked _ (rot_linked _ ?_))
  exact bare_adj_linked _ po (rot_linked _ (edge_linked y))

/-- With labels of charge zero every vertex of the tree core has tally zero. -/
theorem treeCore_tallied (charge : Fin b → ℤ) (y po : Fin b) (hy : charge y = 0) (hpo : charge po = 0) :
    Tallied (treeCore y po) charge (fun _ => 0) := by
  have e := edge_tallied charge y
  rw [hy] at e
  have zero : ∀ {n : ℕ} (g : Gadget b n) {t : Fin n → ℤ}, Tallied g charge t → t = (fun _ => 0) →
      Tallied g charge (fun _ => 0) := by
    intro n g t h ht
    subst ht
    exact h
  have r : ∀ {n : ℕ} (g : Gadget b (n + 2)), Tallied g charge (fun _ => 0) →
      Tallied (rot g) charge (fun _ => 0) := fun g h => zero _ (rot_tallied charge g h) rfl
  have s : ∀ {n : ℕ} (g : Gadget b (n + 2)), Tallied g charge (fun _ => 0) →
      Tallied (sum0 g) charge (fun _ => 0) := fun g h => zero _ (sum0_tallied charge g h rfl) rfl
  have a : ∀ {n : ℕ} (g : Gadget b (n + 1)), Tallied g charge (fun _ => 0) →
      Tallied (adj (bare g) ⟨0, by omega⟩ po) charge (fun _ => 0) := by
    intro n g h
    refine zero _ (adj_tallied charge _ _ po (bare_tallied charge g h)) ?_
    funext p
    rw [hpo]
    simp only [ite_self, add_zero]
    exact Fin.cases rfl (fun _ => rfl) p
  unfold treeCore treeStep₄ treeStep₃ treeStep₂ treeStep₁
  exact r _ (s _ (r _ (r _ (r _ (r _ (a _ (r _ (r _ (r _ (a _ (s _ (r _ (r _ (r _
    (a _ (r _ (r _ (a _ (r _ e)))))))))))))))))))

end SymPlGH.Drawn
