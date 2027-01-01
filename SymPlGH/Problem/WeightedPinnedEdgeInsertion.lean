module

public import SymPlGH.Problem.WeightedRootedAttachment
public import SymPlGH.Problem.TypedBinaryCompositionValue
public import PlanarHom.PlanarHeterogeneousGadgetInsertion

/-!
# The exact weighted sum of an inserted strip

The terminal weights stay on their old vertices. The private words
are multiplied at each occurrence of the fixed strip and summed
independently before the old colour sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open SymPlGH.TwoSorted (weightedBinaryInteraction)
open scoped Classical BigOperators Matrix

variable {V E I W F C K : Type} [Fintype V] [Fintype E] [Fintype I]
  [Fintype W] [Fintype F] [Fintype C] [Field K]

set_option backward.isDefEq.respectTransparency false in
/-- Pinning the original vertices commutes with evaluating the fixed
weighted strip on every original edge occurrence. -/
theorem weightedPinnedGraphValue_insertFixed
    (G : MultiGraph V E) (H : TwoTerminal W F) (M : Matrix C C K)
    (oldWeight : V → C → K) (privateWeight : W → C → K)
    (ports : I → V) (pins : I → C) :
    weightedPinnedGraphValue (G.insertFamily (fun _ => H)) M
      (Sum.elim oldWeight (privateWeight ∘ Sigma.snd)) (Sum.inl ∘ ports) pins =
      weightedPinnedGraphValue G (weightedBinaryInteraction H privateWeight M) oldWeight ports pins := by
  let fixed (a : V → C) := ∏ i, if a (ports i) = pins i then (1 : K) else 0
  let ow (a : V → C) := ∏ v, oldWeight v (a v)
  let term (a : V → C) (e : E) (x : W → C) :=
    (∏ w, privateWeight w (x w)) *
      ∏ f, M (extend (a (G.src e)) (a (G.dst e)) x (H.src f))
        (extend (a (G.src e)) (a (G.dst e)) x (H.dst f))
  let inserted := G.insertFamily (fun _ => H)
  let assignments := Equiv.sumArrowEquivProdArrow V (Σ _ : E, W) C
  have expand :
      weightedPinnedGraphValue inserted M (Sum.elim oldWeight (privateWeight ∘ Sigma.snd))
        (Sum.inl ∘ ports) pins =
        ∑ pair : (V → C) × ((Σ _ : E, W) → C),
          (fixed pair.1 * ow pair.1) * ∏ e, term pair.1 e (fun w => pair.2 ⟨e,w⟩) := by
    unfold weightedPinnedGraphValue
    let : DecidableEq (V ⊕ (Σ _ : E, W)) := fun x y => Classical.propDecidable (x = y)
    apply Fintype.sum_equiv assignments
    intro c
    let a := (assignments c).1
    let b := (assignments c).2
    have read (e : E) (v : Bool ⊕ W) :
        c (G.insertFamilyVertex e v) =
          extend (a (G.src e)) (a (G.dst e)) (fun w => b ⟨e,w⟩) v := by
      rcases v with v | w
      · cases v <;> rfl
      · rfl
    change (fixed a * (∏ v : V ⊕ (Σ _ : E, W),
        Sum.elim oldWeight (privateWeight ∘ Sigma.snd) v (c v))) *
        (∏ e : Σ _ : E, F, M (c (inserted.src e)) (c (inserted.dst e))) = _
    rw [Fintype.prod_sum_type,Fintype.prod_sigma,Fintype.prod_sigma]
    simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,inserted,insertFamily,read,term,Finset.prod_mul_distrib]
    change (fixed a * (ow a * _)) * _ = (fixed a * ow a) * (_ * _)
    ac_rfl
  rw [expand,Fintype.sum_prod_type]
  unfold weightedPinnedGraphValue
  apply Finset.sum_congr rfl
  intro a _
  change (∑ b : (Σ _ : E, W) → C, (fixed a * ow a) * ∏ e, term a e (fun w => b ⟨e,w⟩)) =
    (fixed a * ow a) * ∏ e, ∑ x, term a e x
  rw [← Finset.mul_sum]
  apply congrArg (fun value => (fixed a * ow a) * value)
  calc
    _ = ∑ b : E → W → C, ∏ e, term a e (b e) :=
      Fintype.sum_equiv (Equiv.piCurry (fun _ _ => C)) _ _ (fun _ => rfl)
    _ = _ := (Fintype.prod_sum (term a)).symm

end SymPlGH
