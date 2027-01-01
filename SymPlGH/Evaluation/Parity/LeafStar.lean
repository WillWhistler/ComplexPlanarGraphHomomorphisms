module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroAssembly
public import SymPlGH.Problem.WeightedRootedAttachment
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue

/-!
# Rooted stars of pendant edges

A rooted graph whose edges all run from the root to distinct private
vertices is planar: the root at the origin, the private vertices on a
horizontal line, straight segments (`pendantStar_planar`). Its rooted
weighted value is the product over the private vertices of the local
sums (`rootedWeightedValue_pendantStar`).

`leafStar W e` is the two-sorted macro with `e ≤ W` pendant edges from a
left root to `W` private right vertices: the right leaves of the leaf
adjustment of Section 16.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom PlanarHom.MultiGraph unitInterval
open scoped BigOperators Classical

section Star

variable {V E : Type*}

/-- **Pendant stars are planar.** -/
theorem pendantStar_planar (G : RootedGraph V E) (f : E → V) (hf : Function.Injective f)
    (idx : V → ℕ) (hidx : Function.Injective idx)
    (hsrc : ∀ e, G.src e = .inl PUnit.unit) (hdst : ∀ e, G.dst e = .inr (f e)) : G.Planar := by
  let point : PUnit ⊕ V → Plane := Sum.elim (fun _ => (0, 0)) (fun v => ((idx v : ℝ), 1))
  have point_injective : Function.Injective point := by
    rintro (a | a) (b | b) h
    · rfl
    · simp [point] at h
    · simp [point] at h
    · simp only [point, Sum.elim_inr, Prod.mk.injEq, Nat.cast_inj, and_true] at h
      rw [hidx h]
  let curve : E → C(I, Plane) := fun e =>
    ⟨fun t => ((t : ℝ) * idx (f e), (t : ℝ)), by fun_prop⟩
  refine ⟨{
    point := point
    point_injective := point_injective
    curve := curve
    curve_zero := fun e => by
      rw [hsrc]; simp [curve, point]
    curve_one := fun e => by
      rw [hdst]; simp [curve, point]
    interior_injective := fun e e' s t hs ht h => ?_
    interior_avoids := fun e t ht v => ?_ }⟩
  · simp only [curve, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    have hst : s = t := Subtype.ext h.2
    subst hst
    have hne : (s : ℝ) ≠ 0 := ne_of_gt hs.1
    have hj : (idx (f e) : ℝ) = idx (f e') := mul_left_cancel₀ hne h.1
    exact ⟨hf (hidx (by exact_mod_cast hj)), rfl⟩
  · intro h
    rcases v with v | v
    · simp only [curve, point, ContinuousMap.coe_mk, Sum.elim_inl, Prod.mk.injEq] at h
      exact absurd h.2 (ne_of_gt ht.1)
    · simp only [curve, point, ContinuousMap.coe_mk, Sum.elim_inr, Prod.mk.injEq] at h
      exact absurd h.2 (ne_of_lt ht.2)

end Star

section Value

variable {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]

/-- **The value of a pendant star** factors over the private vertices. -/
theorem rootedWeightedValue_pendantStar (G : RootedGraph V E) (f : E → V)
    (hsrc : ∀ e, G.src e = .inl PUnit.unit) (hdst : ∀ e, G.dst e = .inr (f e))
    (kernel : C → C → K) (field : V → C → K) (root : C) :
    SymPlGH.rootedWeightedValue G kernel field root =
      ∏ v, ∑ c, field v c * kernel root c ^ (Finset.univ.filter (fun e => f e = v)).card := by
  unfold SymPlGH.rootedWeightedValue
  rw [Finset.prod_univ_sum]
  refine Fintype.sum_congr _ _ fun a => ?_
  simp only [hsrc, hdst, Sum.elim_inl, Sum.elim_inr]
  rw [← SymPlGH.TwoSorted.prod_weight_pow_fibreCount f (fun v => kernel root (a v)),
    ← Finset.prod_mul_distrib]

end Value

section Macro

open SymPlGH.TwoSorted

/-- `e` pendant edges from a left root to the first `e` of `W` private
right vertices. -/
def leafStar (W e : ℕ) (he : e ≤ W) : RootedBipartiteMacro 0 W e where
  sameEnd _ := none
  oppositeEnd k := Fin.castLE he k

/-- The same as a variable-size macro. -/
def leafCode (W e : ℕ) (he : e ≤ W) : VariableRootedBipartiteMacro 0 W := ⟨e, leafStar W e he⟩

/-- The code of a leaf is planar. -/
theorem leafCode_planar (W e : ℕ) (he : e ≤ W) (side : Bool) (hside : side = false) :
    ((leafCode W e he).oriented side).Planar := by
  subst hside
  refine pendantStar_planar _ (fun k : Fin e => (Sum.inr (Fin.castLE he k) : Fin 0 ⊕ Fin W))
    (fun a b h => Fin.castLE_injective he (Sum.inr_injective h))
    (Sum.elim (fun i => i.elim0) (fun j => j.val))
    (by rintro (a | a) (b | b) h; exacts [a.elim0, a.elim0, b.elim0, congrArg Sum.inr (Fin.ext h)])
    (fun k => rfl) (fun k => rfl)

/-- The empty macro with `W` isolated private vertices. -/
def emptyCode (W : ℕ) : VariableRootedBipartiteMacro 0 W :=
  ⟨0, ⟨Fin.elim0, Fin.elim0⟩⟩

/-- The empty code is planar. -/
theorem emptyCode_planar (W : ℕ) (side : Bool) : ((emptyCode W).oriented side).Planar := by
  refine pendantStar_planar _ (fun k : Fin 0 => k.elim0) (fun a => a.elim0)
    (Sum.elim (fun i => i.elim0) (fun j => j.val))
    (by rintro (a | a) (b | b) h; exacts [a.elim0, a.elim0, b.elim0, congrArg Sum.inr (Fin.ext h)])
    (fun k => k.elim0) (fun k => k.elim0)

end Macro

end SymPlGH.Evaluation.Parity
