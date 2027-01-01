module

public import SymPlGH.Problem.Masked.MaskedAnnulusLayer
public import SymPlGH.Core.MaskedHadamardAnnulus

/-!
# The signed terms and incidence counts of the fixed annulus

Every radial site contributes one positive and one conjugate
incidence. Each sector contributes two of each. At a rim site
the two sector incidences cancel in the degree residue.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH
open scoped Classical BigOperators

private def edgeIndex : (Fin 4 × Bool) ⊕ (Fin 4 × Fin 4) ≃ Edge where
  toFun := Sum.elim (fun e => .radial e.1 e.2) (fun e => .sector e.1 e.2)
  invFun
    | .radial i b => .inl (i,b)
    | .sector i k => .inr (i,k)
  left_inv e := by rcases e with ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
  right_inv e := by cases e <;> rfl

/-- The positive edge is used once and the conjugate edge uses the
inverse exponent at the actual full entry period. -/
def copies (period : ℕ) (e : Edge) : ℕ :=
  if conjugated e then period-1 else 1

/-- The degree added at a vertex of the layer. -/
def addedDegree (period : ℕ) (v : Vertex) : ℕ :=
  (∑ e, if graph.src e = v then copies period e else 0) +
    (∑ e, if graph.dst e = v then copies period e else 0)

/-- For a positive period, the degree added at each annulus vertex is: the period plus its radial
    copies at an inner or outer vertex, the period at a radial vertex, and twice the period at a
    sector vertex. -/
theorem addedDegree_eq (period : ℕ) (positive : 0 < period) (v : Vertex) :
    addedDegree period v =
      match v with
      | .inner i => period+copies period (.radial i false)
      | .outer i => period+copies period (.radial i true)
      | .radial _ => period
      | .sector _ => 2*period := by
  unfold addedDegree
  rw [← edgeIndex.sum_comp (fun e => if graph.src e = v then copies period e else 0),
    ← edgeIndex.sum_comp (fun e => if graph.dst e = v then copies period e else 0)]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,edgeIndex,
    Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_four]
  rcases v with i | i | i | i <;> fin_cases i <;>
    norm_num [graph,copies,conjugated] <;> omega

variable {I J : Type}

/-- The colouring of the layer vertices. -/
def layerColour (a z : Fin 4 → I) (s k : Fin 4 → J) : Vertex → I ⊕ J
  | .outer i => .inl (a i)
  | .inner i => .inl (z i)
  | .sector i => .inr (s i)
  | .radial i => .inr (k i)

/-- The original interaction with the sign of the numbered incidence. -/
def signedLayerKernel (H : Matrix I J ℂ) (f : Vertex → I ⊕ J) (e : Edge) : ℂ :=
  match f (graph.src e),f (graph.dst e) with
  | .inl x,.inr y => if conjugated e then star (H x y) else H x y
  | _,_ => 0

/-- The literal signed edge product splits into the sector Gram
terms and the radial Gram terms at the two ordered boundaries. -/
theorem layer_edge_product (H : Matrix I J ℂ) (a z : Fin 4 → I) (s k : Fin 4 → J) :
    (∏ e, signedLayerKernel H (layerColour a z s k) e) =
      (∏ i, annulusSector H a i (s i) * star (annulusSector H z i (s i))) *
      ∏ i, annulusRadial H a i (k i) * star (annulusRadial H z i (k i)) := by
  rw [← edgeIndex.prod_comp (signedLayerKernel H (layerColour a z s k)),Fintype.prod_sum_type,
    Fintype.prod_prod_type,Fintype.prod_prod_type,mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.prod_univ_four,edgeIndex,Equiv.coe_fn_mk,Sum.elim_inr]
    simp [signedLayerKernel,layerColour,graph,conjugated,annulusSector]
    ring
  · apply Finset.prod_congr rfl
    intro i _
    by_cases even : Even i.val <;>
      simp [edgeIndex,signedLayerKernel,layerColour,graph,conjugated,annulusRadial,
        alternatingEntry,even,mul_comm]

end SymPlGH.TwoSorted.MaskedAnnulusLayer
