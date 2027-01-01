module

public import SymPlGH.Problem.PinnedGraphReindex
public import PlanarHom.PlanarHeterogeneousGadgetInsertion

/-!
# The pinned value after actual edge insertion

Every inserted private colour sum belongs to one original
occurrence. The original pins are kept on their original vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical BigOperators Matrix

variable {I V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
  [Fintype I] [DecidableEq V]

set_option backward.isDefEq.respectTransparency false in
/-- Replacing each original edge by a two-terminal graph gives
the same pinned value as its exact two-terminal table. -/
theorem pinnedPlaneGraphValue_insertFamily
    (G : MultiGraph V E) {W F : E → Type} [∀ e,Fintype (W e)] [∀ e,Fintype (F e)]
    [DecidableEq (V ⊕ (Σ e,W e))]
    (H : ∀ e, TwoTerminal (W e) (F e)) (labels : ∀ e, F e → Matrix C C K)
    (ports : I → V) (pins : I → C) :
    pinnedPlaneGraphValue (G.insertFamily H) (fun e => labels e.1 e.2) (Sum.inl ∘ ports) pins =
      pinnedPlaneGraphValue G (fun e => coloredSignature (H e) (labels e) (fun _ => 1)) ports pins := by
  let summand (colour : V ⊕ (Σ e,W e) → C) : K :=
    if ∀ i, colour (.inl (ports i)) = pins i then
      ∏ e : (Σ e,F e), labels e.1 e.2 (colour ((G.insertFamily H).src e))
        (colour ((G.insertFamily H).dst e))
    else 0
  have split : pinnedPlaneGraphValue (G.insertFamily H) (fun e => labels e.1 e.2)
      (Sum.inl ∘ ports) pins = ∑ pair : (V → C) × ((Σ e,W e) → C),
        summand (Sum.elim pair.1 pair.2) := by
    unfold pinnedPlaneGraphValue
    let index := Equiv.sumArrowEquivProdArrow V (Σ e,W e) C
    apply Fintype.sum_equiv index
    intro colour
    have merged : Sum.elim (index colour).1 (index colour).2 = colour := by
      funext v
      cases v <;> rfl
    rw [merged]
    by_cases good : ∀ i, colour (.inl (ports i)) = pins i <;>
      simp [summand,Function.comp_apply,good]
  rw [split,Fintype.sum_prod_type]
  unfold pinnedPlaneGraphValue
  apply Finset.sum_congr rfl
  intro colour _
  simp only [summand,Sum.elim_inl]
  by_cases good : ∀ i, colour (ports i) = pins i
  · simp only [ite_eq_left good]
    have read (privateColour : (Σ e,W e) → C) (e : E) (v : Bool ⊕ W e) :
        Sum.elim colour privateColour (G.insertFamilyVertex e v) =
          extend (colour (G.src e)) (colour (G.dst e)) (fun w => privateColour ⟨e,w⟩) v := by
      rcases v with b | w
      · cases b <;> rfl
      · rfl
    let term (e : E) (f : W e → C) :=
      ∏ k : F e, labels e k
        (extend (colour (G.src e)) (colour (G.dst e)) f ((H e).src k))
        (extend (colour (G.src e)) (colour (G.dst e)) f ((H e).dst k))
    calc
      _ = ∑ priv : (Σ e,W e) → C, ∏ e, term e (fun w => priv ⟨e,w⟩) := by
        apply Finset.sum_congr rfl
        intro f _
        rw [Fintype.prod_sigma]
        simp only [insertFamily,read,term]
      _ = ∑ priv : ∀ e, W e → C, ∏ e, term e (priv e) := by
        exact Fintype.sum_equiv (Equiv.piCurry (fun _ _ => C)) _ _ (fun _ => rfl)
      _ = ∏ e, ∑ f : W e → C, term e f := (Fintype.prod_sum term).symm
      _ = _ := by
        simp only [coloredSignature,term,Finset.prod_const_one,one_mul]
  · simp [good]

/-- Multiplying each label by a fixed scalar multiplies
every value by the product, independent of the pins. -/
theorem pinnedPlaneGraphValue_scaleLabels
    (G : MultiGraph V E) (W : E → Matrix C C K) (scale : E → K)
    (ports : I → V) (pins : I → C) :
    pinnedPlaneGraphValue G (fun e => scale e • W e) ports pins =
      (∏ e, scale e) * pinnedPlaneGraphValue G W ports pins := by
  unfold pinnedPlaneGraphValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro colour _
  by_cases good : ∀ i, colour (ports i) = pins i
  · simp only [ite_eq_left good,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  · simp [good]

end SymPlGH
