module

public import PlanarHom.PlanarEdgeOperations
public import PlanarHom.Gadgets
public import Mathlib.Data.Matrix.Basic

/-!
# Contracting an equality occurrence

Summing with an equality edge restricts the endpoint colours to
be equal. The contracted vertex supplies that colour once. Pin
conditions follow the same vertex map, including when two pins
are identified.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {V E I C K : Type} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [CommSemiring K]

omit [Fintype E] in
/-- One diagonal constraint exactly sums over the contracted vertex domain. -/
theorem sum_with_equality_of_contractVertex [DecidableEq C] (G : MultiGraph V E)
    (e : E) (hne : G.src e ≠ G.dst e) (f : (V → C) → K) :
    (∑ colour : V → C, if colour (G.src e) = colour (G.dst e) then f colour else 0) =
      ∑ colour : {v : V // v ≠ G.dst e} → C, f (colour ∘ G.contractVertex e hne) := by
  let split := Equiv.funSplitAt (G.dst e) C
  let weight (colour : V → C) :=
    if colour (G.src e) = colour (G.dst e) then f colour else 0
  change (∑ colour, weight colour) = _
  rw [← split.symm.sum_comp weight, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro colouring _
  let a := colouring ⟨G.src e,hne⟩
  have value (c : C) :
      weight (split.symm (c,colouring)) = if c = a then f (split.symm (c,colouring)) else 0 := by
    have src : split.symm (c,colouring) (G.src e) = a := by
      simp [split,Equiv.funSplitAt_symm_apply,hne,a]
    have dst : split.symm (c,colouring) (G.dst e) = c := by
      simp [split,Equiv.funSplitAt_symm_apply]
    simp only [weight,src,dst]
    rcases eq_or_ne a c with equal | different
    · rw [ite_eq_left equal,ite_eq_left equal.symm]
    · rw [ite_eq_right different,ite_eq_right (Ne.symm different)]
  simp only [value, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply congrArg f
  funext v
  by_cases atDst : v = G.dst e
  · simp [split,Equiv.funSplitAt_symm_apply,contractVertex,atDst,a]
  · simp [split,Equiv.funSplitAt_symm_apply,contractVertex,atDst]

/-- A labelled graph with any specified list of vertex pins. -/
def pinnedPlaneGraphValue (G : MultiGraph V E) (W : E → Matrix C C K)
    (ports : I → V) (pins : I → C) : K :=
  ∑ colour : V → C, if ∀ i, colour (ports i) = pins i then
    ∏ e, W e (colour (G.src e)) (colour (G.dst e)) else 0

/-- Delete the selected occurrence and keep all its vertices. -/
def eraseOccurrence (G : MultiGraph V E) (e : E) : MultiGraph V {f : E // f ≠ e} where
  src f := G.src f.val
  dst f := G.dst f.val

omit [Fintype V] [Fintype C] [DecidableEq V] in
private theorem product_with_equality_factor [DecidableEq E] [DecidableEq C]
    (G : MultiGraph V E) (W : E → Matrix C C K) (e : E) (equality : W e = 1)
    (colour : V → C) :
    (∏ f, W f (colour (G.src f)) (colour (G.dst f))) =
      if colour (G.src e) = colour (G.dst e) then
        ∏ f : {f : E // f ≠ e}, W f.val (colour (G.src f.val)) (colour (G.dst f.val))
      else 0 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),equality,Matrix.one_apply]
  simp only [ite_mul,one_mul,zero_mul]
  congr 1
  exact Finset.prod_subtype _ (by simp) _

/-- Contracting a nonloop equality occurrence preserves every pinned
value through the map on vertices. -/
theorem pinnedPlaneGraphValue_contract_equality
    [DecidableEq E] [DecidableEq C] (G : MultiGraph V E)
    (W : E → Matrix C C K) (e : E) (hne : G.src e ≠ G.dst e)
    (equality : W e = 1) (ports : I → V) (pins : I → C) :
    pinnedPlaneGraphValue G W ports pins =
      pinnedPlaneGraphValue (G.contractEdge e hne) (fun f => W f.val)
        (G.contractVertex e hne ∘ ports) pins := by
  let term (colour : V → C) := if ∀ i, colour (ports i) = pins i then
    ∏ f : {f : E // f ≠ e}, W f.val (colour (G.src f.val)) (colour (G.dst f.val)) else 0
  have term_eq (colour : V → C) :
      (if ∀ i, colour (ports i) = pins i then
        ∏ f, W f (colour (G.src f)) (colour (G.dst f)) else 0) =
      if colour (G.src e) = colour (G.dst e) then term colour else 0 := by
    by_cases fits : ∀ i, colour (ports i) = pins i
    · rw [ite_eq_left fits,product_with_equality_factor G W e equality colour]
      simp only [term,ite_eq_left fits]
    · simp [term,fits]
  unfold pinnedPlaneGraphValue
  simp only [term_eq]
  exact sum_with_equality_of_contractVertex G e hne term

/-- An equality loop contributes one at every fixed colour. -/
theorem pinnedPlaneGraphValue_erase_equalityLoop
    [DecidableEq E] [DecidableEq C] (G : MultiGraph V E)
    (W : E → Matrix C C K) (e : E) (loop : G.src e = G.dst e) (equality : W e = 1)
    (ports : I → V) (pins : I → C) :
    pinnedPlaneGraphValue G W ports pins =
      pinnedPlaneGraphValue (eraseOccurrence G e) (fun f => W f.val) ports pins := by
  unfold pinnedPlaneGraphValue
  apply Finset.sum_congr rfl
  intro colour _
  have prod := product_with_equality_factor G W e equality colour
  rw [loop] at prod
  simp only [ite_true] at prod
  rw [prod]
  rfl

end SymPlGH
