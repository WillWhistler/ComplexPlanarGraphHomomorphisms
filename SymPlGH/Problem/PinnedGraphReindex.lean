module

public import SymPlGH.Problem.Marked.MarkedBoundaryReadout
public import PlanarHom.ColoredSeriesGadget

/-!
# Pinned values under reindexing and an isolated terminal
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical

variable {V E I C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K] [DecidableEq V]

/-- Reindexing the boundary keeps the pinned plane graph value. -/
theorem pinnedPlaneGraphValue_reindex {U : Type} [Fintype U] [DecidableEq U]
    (G : MultiGraph V E) (W : E → Matrix C C K) (ports : I → V) (pins : I → C)
    (vertex : V ≃ U) :
    pinnedPlaneGraphValue G W ports pins =
      pinnedPlaneGraphValue (G.reindex vertex (Equiv.refl E)) W (vertex ∘ ports) pins := by
  unfold pinnedPlaneGraphValue
  apply Fintype.sum_equiv (vertex.arrowCongr (Equiv.refl C))
  intro f
  simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply,
    Equiv.symm_apply_apply, MultiGraph.reindex, Equiv.refl_symm]

/-- The assignments of the two Boolean-indexed terminals. -/
def pairPins (x y : C) : Bool → C := fun b => if b then y else x

/-- The binary reader of the two numbered terminals is the usual
coloured signature. -/
theorem pinnedPlaneGraphValue_pair_eq_coloredSignature
    (G : TwoTerminal V E) (W : E → Matrix C C K) (x y : C) :
    pinnedPlaneGraphValue G W Sum.inl (pairPins x y) =
      coloredSignature G W (fun _ => 1) x y := by
  let pins := pairPins x y
  let split := Equiv.sumArrowEquivProdArrow Bool V C
  let product (u : Bool → C) (v : V → C) :=
    ∏ e, W e (Sum.elim u v (G.src e)) (Sum.elim u v (G.dst e))
  let term (p : (Bool → C) × (V → C)) :=
    if p.1 = pins then product p.1 p.2 else 0
  calc
    _ = ∑ p, term p := by
      unfold pinnedPlaneGraphValue
      apply Fintype.sum_equiv split
      intro σ
      have pins_eq : (∀ b : Bool, σ (.inl b) = pairPins x y b) ↔ (fun b => σ (.inl b)) = pins := funext_iff.symm
      have decomp (v : Bool ⊕ V) : (Sum.elim (fun b => σ (.inl b)) (fun w => σ (.inr w))) v = σ v := by
        rcases v with i | w <;> rfl
      have parts : split σ = ((fun b => σ (.inl b)),fun w => σ (.inr w)) := rfl
      simp only [term,parts,product,pins_eq,decomp]
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      have extend_eq (p : V → C) (v : Bool ⊕ V) : Sum.elim pins p v = extend x y p v := by
        rcases v with (b|v)
        · cases b <;> rfl
        · rfl
      simp only [term,Finset.sum_ite_eq',Finset.mem_univ,ite_true,product,
        extend_eq,coloredSignature,Finset.prod_const_one,one_mul]
      apply Finset.sum_congr (by ext f; simp)
      intro f _
      rfl

/-- Once the two pin vertices coincide, the matrix is just the
diagonal of the unary value at that vertex. -/
theorem pinnedPlaneGraphValue_repeated_pair (G : MultiGraph V E) (W : E → Matrix C C K)
    (v : V) (x y : C) :
    pinnedPlaneGraphValue G W (fun _ : Bool => v) (pairPins x y) =
      if x = y then pinnedPlaneGraphValue G W (fun _ : Unit => v) (fun _ => x) else 0 := by
  rcases eq_or_ne x y with rfl | different
  · simp [pinnedPlaneGraphValue,pairPins]
  · rw [ite_eq_right different]
    unfold pinnedPlaneGraphValue
    apply Finset.sum_eq_zero
    intro σ _
    have conflict : ¬ ∀ b : Bool, σ v = pairPins x y b := by
      intro h
      exact different ((h false).symm.trans (h true))
    rw [ite_eq_right conflict]

/-- An isolated pinned vertex contributes one, whatever its pin. -/
theorem pinnedPlaneGraphValue_with_isolated_terminal (G : MultiGraph V E)
    (W : E → Matrix C C K) (v : V) (x y : C) :
    pinnedPlaneGraphValue (addIsolatedVertex G) W
      (fun b : Bool => if b then .inr () else .inl v) (pairPins x y) =
      pinnedPlaneGraphValue G W (fun _ : Unit => v) (fun _ => x) := by
  let split := (Equiv.sumArrowEquivProdArrow V Unit C).trans
    (Equiv.prodCongr (Equiv.refl (V → C)) (Equiv.funUnique Unit C))
  let product (h : V → C) := ∏ e, W e (h (G.src e)) (h (G.dst e))
  let term (f : (V → C) × C) := if f.1 v = x ∧ f.2 = y then product f.1 else 0
  calc
    _ = ∑ p, term p := by
      unfold pinnedPlaneGraphValue
      apply Fintype.sum_equiv split
      intro f
      have fits :
          (∀ b : Bool, f (if b then .inr () else .inl v) = pairPins x y b) ↔
            f (.inl v) = x ∧ f (.inr ()) = y := by
        simp [Bool.forall_bool,pairPins]
      have parts : split f = ((fun a => f (.inl a)),f (.inr ())) := rfl
      simp only [fits,term,product,parts,addIsolatedVertex]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold pinnedPlaneGraphValue
      apply Finset.sum_congr rfl
      intro f _
      by_cases cut : f v = x
      · simp [term,product,cut]
      · simp [term,cut]

end SymPlGH
