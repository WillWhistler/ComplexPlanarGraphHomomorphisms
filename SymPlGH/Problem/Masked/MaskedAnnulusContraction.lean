module

public import SymPlGH.Problem.Masked.MaskedAnnulusNumbering
public import SymPlGH.Problem.WeightedRootedAttachment

/-!
# Contract one annulus into an arbitrary marked host

The common inner colours are summed once. All private marks of
both pieces stay in their original factors. The term read treats
one bundle as its exact power at the prescribed incidence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
    (G : MultiGraph V E) (ports : Fin 4 ↪ V)

/-- Expand the exact copy count at each occurrence of the augmented graph. -/
def augmentBundled (period : ℕ) : MultiGraph (V ⊕ NewSite)
    (Σ e : E ⊕ Edge, Fin (Sum.elim (fun _ => 1) (copies period) e)) :=
  (augment ports G).replicateOccurrences (Sum.elim (fun _ => 1) (copies period))

/-- The fixed colours of the layer and its interface with the host. -/
def readLayer (inner : Fin 4 → C) (u : NewSite → C) : Vertex → C
  | .inner i => inner i
  | .outer i => u (.outer i)
  | .radial i => u (.radial i)
  | .sector i => u (.sector i)

/-- The term of one annulus layer. -/
def layerTerm (period : ℕ) (kernel : C → C → K) (weight : NewSite → C → K)
    (outer inner : Fin 4 → C) (u : NewSite → C) : K :=
  (∏ i, if u (.outer i) = outer i then (1 : K) else 0) *
    (∏ x, weight x (u x)) *
    ∏ e, kernel (readLayer inner u (graph.src e)) (readLayer inner u (graph.dst e)) ^ copies period e

/-- Read the fixed layer at both ordered boundaries. This evaluation
uses the literal radial and sector words and one factor per occurrence. -/
def layerValue (period : ℕ) (kernel : C → C → K) (weight : NewSite → C → K)
    (outer inner : Fin 4 → C) : K :=
  ∑ u, layerTerm period kernel weight outer inner u

private theorem sum_innerPins (f : (Fin 4 → C) → K) (actual : Fin 4 → C) :
    (∑ z : Fin 4 → C, (∏ i, if actual i = z i then (1 : K) else 0) * f z) = f actual := by
  rw [Finset.sum_eq_single actual]
  · simp
  · intro z _ different
    have bad : ∃ i, actual i ≠ z i := by
      by_contra! all
      exact different (funext all).symm
    obtain ⟨i,off⟩ := bad
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right off),zero_mul]
  · simp

/-- The literal augmented graph composes the annulus with the host
tensor on the four old terminal colours. -/
theorem weightedValue_withBundles (period : ℕ) (kernel : C → C → K)
    (old : V → C → K) (new : NewSite → C → K) (outer : Fin 4 → C) :
    weightedPinnedGraphValue (augmentBundled G ports period) kernel (Sum.elim old new)
      (outerPorts V : Fin 4 → V ⊕ NewSite) outer =
      ∑ z : Fin 4 → C, layerValue period kernel new outer z *
        weightedPinnedGraphValue G kernel old ports z := by
  let host (a : V → C) := (∏ v, old v (a v)) * ∏ e, kernel (a (G.src e)) (a (G.dst e))
  let layer := layerTerm period kernel new outer
  let assignment := Equiv.sumArrowEquivProdArrow V NewSite C
  have read (a : V → C) (u : NewSite → C) (v : Vertex) :
      Sum.elim a u (attachSite ports v) = readLayer (a ∘ ports) u v := by
    cases v <;> rfl
  calc
    _ = ∑ p : (V → C) × (NewSite → C), host p.1 * layer (p.1 ∘ ports) p.2 := by
      unfold weightedPinnedGraphValue
      refine Finset.sum_equiv assignment (fun _ => by simp) ?_
      intro combined _
      obtain ⟨⟨a,u⟩,rfl⟩ := assignment.symm.surjective combined
      rw [Equiv.apply_symm_apply]
      have same : (assignment.symm (a,u) : V ⊕ NewSite → C) = Sum.elim a u := rfl
      rw [same]
      simp only [outerPorts,Sum.elim_inr,Sum.elim_inl,Fintype.prod_sum_type,
        augmentBundled,replicateOccurrences,Fintype.prod_sigma,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,augment,Function.comp_apply,pow_one,host,layer,layerTerm,read]
      ac_rfl
    _ = ∑ a : V → C, host a * layerValue period kernel new outer (a ∘ ports) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      change (∑ u, host a * layer (a ∘ ports) u) = host a * ∑ u, layer (a ∘ ports) u
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := by
      calc
        _ = ∑ a : V → C, ∑ z : Fin 4 → C,
            host a * ((∏ i, if a (ports i) = z i then (1 : K) else 0) *
              layerValue period kernel new outer z) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.mul_sum]
          exact congrArg (host a * ·) (sum_innerPins _ (a ∘ ports)).symm
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z _
          unfold weightedPinnedGraphValue
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          dsimp only [host]
          ac_rfl

end SymPlGH.TwoSorted.MaskedAnnulusLayer
