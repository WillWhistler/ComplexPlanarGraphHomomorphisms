module

public import SymPlGH.Hardness.Ordinary.CableUnary
public import SymPlGH.Hardness.Ordinary.OuterCrossAtom
public import SymPlGH.Problem.GadgetSeam

/-!
# The drawn gadgets of the crossing test (Lemma 32.5)

The networks on indices of the reduction of Lemma 32.5, as drawn gadgets with ordered ports.

* `rim k g`: the four ports of `g` joined in a cycle by edges of label `k` (the outer edges of
  the cube, `rim_value`).
* `eqPath k`: three ports joined in a path by edges of label `k` (`eqPath_value`).
* `widen2`, `widen3`, `widen4`: a second port after every port, joined to it by an edge of a
  label whose entries are all `1`; on the cable of width two these are the dummy strands
  (`widen2_value`, `widen3_value`, `widen4_value`, `rot_widen2_value`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CrossingTestPrinted

open SymPlGH.Drawn PlanarHom PlanarHom.MultiGraph PlanarHom.Fisher SymPlGH.HolantNetwork
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

variable {b : ℕ}

/-- A new port after the last port, joined to it by an edge of label `k`. -/
abbrev tagStep {n : ℕ} (k : Fin b) (g : Gadget b (n + 1)) : Gadget b (n + 2) :=
  adj (rot (bare g)) ⟨0, by omega⟩ k

/-- A second port after each of two ports. -/
def widen2 (k : Fin b) (g : Gadget b 2) : Gadget b 4 := tagStep k (tagStep k g)

/-- A second port after each of three ports. -/
def widen3 (k : Fin b) (g : Gadget b 3) : Gadget b 6 := tagStep k (tagStep k (tagStep k g))

/-- A second port after each of four ports. -/
def widen4 (k : Fin b) (g : Gadget b 4) : Gadget b 8 :=
  tagStep k (tagStep k (tagStep k (tagStep k g)))

/-- Three ports joined in a path. -/
def eqPath (k : Fin b) : Gadget b 3 := adj (bare (edge k)) ⟨0, by omega⟩ k

/-- The four ports joined in a cycle. -/
def rim (k : Fin b) (g : Gadget b 4) : Gadget b 4 :=
  rot (rot (rot (adj (rot (adj (adj (adj g ⟨0, by omega⟩ k) ⟨1, by omega⟩ k) ⟨2, by omega⟩ k))
    ⟨0, by omega⟩ k)))

section Value

variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

theorem tagStep_value {n : ℕ} (k : Fin b) (g : Gadget b (n + 1)) (x : Fin (n + 2) → C) :
    (tagStep k g).value M x =
      g.value M (fun i => x (finRotate (n + 2) i.succ)) * M k (x 0) (x 1) := by
  rw [adj_value, rot_value, bare_value]
  rfl

theorem widen2_value {k : Fin b} (hk : ∀ u v, M k u v = 1) (g : Gadget b 2) (x : Fin 4 → C) :
    (widen2 k g).value M x = g.value M ![x 0, x 2] := by
  unfold widen2
  rw [tagStep_value, tagStep_value, hk, hk, mul_one, mul_one]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem rot_widen2_value {k : Fin b} (hk : ∀ u v, M k u v = 1) (g : Gadget b 2) (x : Fin 4 → C) :
    (rot (widen2 k g)).value M x = g.value M ![x 1, x 3] := by
  rw [rot_value, widen2_value M hk]
  rfl

theorem widen3_value {k : Fin b} (hk : ∀ u v, M k u v = 1) (g : Gadget b 3) (x : Fin 6 → C) :
    (widen3 k g).value M x = g.value M ![x 0, x 2, x 4] := by
  unfold widen3
  rw [tagStep_value, tagStep_value, tagStep_value, hk, hk, hk, mul_one, mul_one, mul_one]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem widen4_value {k : Fin b} (hk : ∀ u v, M k u v = 1) (g : Gadget b 4) (x : Fin 8 → C) :
    (widen4 k g).value M x = g.value M ![x 0, x 2, x 4, x 6] := by
  unfold widen4
  rw [tagStep_value, tagStep_value, tagStep_value, tagStep_value, hk, hk, hk, hk, mul_one, mul_one,
    mul_one, mul_one]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem eqPath_value (k : Fin b) (x : Fin 3 → C) :
    (eqPath k).value M x = M k (x 1) (x 2) * M k (x 0) (x 1) := by
  unfold eqPath
  rw [adj_value, bare_value, edge_value]
  rfl

theorem rim_value (k : Fin b) (g : Gadget b 4) (x : Fin 4 → C) :
    (rim k g).value M x =
      g.value M x * M k (x 0) (x 1) * M k (x 1) (x 2) * M k (x 2) (x 3) * M k (x 3) (x 0) := by
  unfold rim
  rw [rot_value, rot_value, rot_value, adj_value, rot_value, adj_value, adj_value, adj_value]
  have e : ((((x ∘ finRotate 4) ∘ finRotate 4) ∘ finRotate 4) ∘ finRotate 4) = x := by
    funext i; fin_cases i <;> rfl
  rw [e]
  simp only [Function.comp_apply]
  have h0 : (pathSource (⟨0, by omega⟩ : Fin (4 - 1))) = (0 : Fin 4) := rfl
  have h1 : (pathTarget (⟨0, by omega⟩ : Fin (4 - 1))) = (1 : Fin 4) := rfl
  have h2 : (pathSource (⟨1, by omega⟩ : Fin (4 - 1))) = (1 : Fin 4) := rfl
  have h3 : (pathTarget (⟨1, by omega⟩ : Fin (4 - 1))) = (2 : Fin 4) := rfl
  have h4 : (pathSource (⟨2, by omega⟩ : Fin (4 - 1))) = (2 : Fin 4) := rfl
  have h5 : (pathTarget (⟨2, by omega⟩ : Fin (4 - 1))) = (3 : Fin 4) := rfl
  rw [h0, h1, h2, h3, h4, h5]
  have r0 : (finRotate (2 + 2) ((finRotate (2 + 2)) ((finRotate (2 + 2)) 0))) = 3 := rfl
  have r1 : (finRotate (2 + 2) ((finRotate (2 + 2)) ((finRotate (2 + 2)) 1))) = 0 := rfl
  rw [r0, r1]

end Value

section Linked

theorem tagStep_linked {n : ℕ} (k : Fin b) (g : Gadget b (n + 1)) (h : Linked g) :
    Linked (tagStep k g) :=
  rot_bare_adj_linked g k h

theorem widen2_linked (k : Fin b) (g : Gadget b 2) (h : Linked g) : Linked (widen2 k g) :=
  tagStep_linked k _ (tagStep_linked k g h)

theorem widen3_linked (k : Fin b) (g : Gadget b 3) (h : Linked g) : Linked (widen3 k g) :=
  tagStep_linked k _ (tagStep_linked k _ (tagStep_linked k g h))

theorem widen4_linked (k : Fin b) (g : Gadget b 4) (h : Linked g) : Linked (widen4 k g) :=
  tagStep_linked k _ (tagStep_linked k _ (tagStep_linked k _ (tagStep_linked k g h)))

theorem eqPath_linked (k : Fin b) : Linked (eqPath k) :=
  bare_adj_linked (edge k) k (edge_linked k)

theorem rim_linked (k : Fin b) (g : Gadget b 4) (h : Linked g) : Linked (rim k g) :=
  rot_linked _ (rot_linked _ (rot_linked _ (adj_linked _ _ k (rot_linked _
    (adj_linked _ _ k (adj_linked _ _ k (adj_linked _ _ k h)))))))

end Linked

section Tallied

variable (charge : Fin b → ℤ)

theorem tagStep_tallied {n : ℕ} {k : Fin b} (hk : charge k = 0) (g : Gadget b (n + 1))
    (h : Tallied g charge fun _ => 0) : Tallied (tagStep k g) charge fun _ => 0 :=
  adj_tallied_zero charge _ _ k hk (rot_tallied_zero charge _ (bare_tallied_zero charge g h))

theorem widen2_tallied {k : Fin b} (hk : charge k = 0) (g : Gadget b 2)
    (h : Tallied g charge fun _ => 0) : Tallied (widen2 k g) charge fun _ => 0 :=
  tagStep_tallied charge hk _ (tagStep_tallied charge hk g h)

theorem widen3_tallied {k : Fin b} (hk : charge k = 0) (g : Gadget b 3)
    (h : Tallied g charge fun _ => 0) : Tallied (widen3 k g) charge fun _ => 0 :=
  tagStep_tallied charge hk _ (tagStep_tallied charge hk _ (tagStep_tallied charge hk g h))

theorem widen4_tallied {k : Fin b} (hk : charge k = 0) (g : Gadget b 4)
    (h : Tallied g charge fun _ => 0) : Tallied (widen4 k g) charge fun _ => 0 :=
  tagStep_tallied charge hk _ (tagStep_tallied charge hk _
    (tagStep_tallied charge hk _ (tagStep_tallied charge hk g h)))

theorem edge_tallied_zero {k : Fin b} (hk : charge k = 0) :
    Tallied (edge k) charge fun _ => 0 :=
  (edge_tallied charge k).congr charge (by funext p; exact hk)

theorem eqPath_tallied {k : Fin b} (hk : charge k = 0) : Tallied (eqPath k) charge fun _ => 0 :=
  adj_tallied_zero charge _ _ k hk (bare_tallied_zero charge _ (edge_tallied_zero charge hk))

theorem rim_tallied {k : Fin b} (hk : charge k = 0) (g : Gadget b 4)
    (h : Tallied g charge fun _ => 0) : Tallied (rim k g) charge fun _ => 0 :=
  rot_tallied_zero charge _ (rot_tallied_zero charge _ (rot_tallied_zero charge _
    (adj_tallied_zero charge _ _ k hk (rot_tallied_zero charge _ (adj_tallied_zero charge _ _ k hk
      (adj_tallied_zero charge _ _ k hk (adj_tallied_zero charge _ _ k hk h)))))))

theorem loop_tallied_zero {n : ℕ} {k : Fin b} (hk : charge k = 0) (g : Gadget b n) (j : Fin n)
    (h : Tallied g charge fun _ => 0) : Tallied (loop g j k) charge fun _ => 0 :=
  (loop_tallied charge g j k h).congr charge (by funext p; simp [hk])

end Tallied

end SymPlGH.Paper.CrossingTestPrinted
