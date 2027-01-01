module

public import SymPlGH.Problem.Masked.MaskedAnnulusContraction
public import SymPlGH.Core.Finite.FinitePinnedAssignmentSum
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# Read the masked layer on its two typed boundaries

Each radial field is supported on the column shore. Fixing the
outer pins leaves just the four sector colours and the four
radial colours. At the full entry period the edge bundles read
the signed Gram product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Classical BigOperators ComplexConjugate

variable {l r : ℕ}

/-- An annulus has unit fields at the outer and sector sites and
the indicated field at each radial site. Each field is supported
on its designated shore. -/
def annulusSiteWeight {K : Type} [Zero K] [One K] (radial : Fin r → K)
    (v : NewSite) (x : Fin (l+r)) : K :=
  match v,finSumFinEquiv.symm x with
  | .outer _, .inl _ => 1
  | .sector _, .inr _ => 1
  | .radial _, .inr y => radial y
  | _, _ => 0

private def siteIndex : (Fin 4 ⊕ (Fin 4 ⊕ Fin 4)) ≃ NewSite where
  toFun := Sum.elim NewSite.outer (Sum.elim NewSite.sector NewSite.radial)
  invFun
    | .outer i => .inl i
    | .sector i => .inr (.inl i)
    | .radial i => .inr (.inr i)
  left_inv u := by rcases u with i | i | i <;> rfl
  right_inv u := by cases u <;> rfl

abbrev MaskedAnnulusLayerRead.leftColour (x : Fin l) : Fin (l+r) := finSumFinEquiv (Sum.inl x)
open MaskedAnnulusLayerRead
private abbrev rightColour (y : Fin r) : Fin (l+r) := finSumFinEquiv (Sum.inr y)

private def assignment (a : Fin 4 → Fin l) (s k : Fin 4 → Fin r) : NewSite → Fin (l+r)
  | .outer i => leftColour (a i)
  | .sector i => rightColour (s i)
  | .radial i => rightColour (k i)

private def typed (a : Fin 4 → Fin l) (u : NewSite → Fin (l+r)) : Prop :=
  (∀ i, u (.outer i) = leftColour (a i)) ∧
  (∀ i, ∃ y : Fin r, u (.sector i) = rightColour y) ∧
  ∀ i, ∃ y : Fin r, u (.radial i) = rightColour y

private def typedAssignment (a : Fin 4 → Fin l) :
    ((Fin 4 → Fin r) × (Fin 4 → Fin r)) ≃ {u : NewSite → Fin (l+r) // typed a u} where
  toFun sk := ⟨assignment a sk.1 sk.2,
    fun _ => rfl,fun i => ⟨sk.1 i,rfl⟩,fun i => ⟨sk.2 i,rfl⟩⟩
  invFun u := (fun i => Classical.choose (u.property.2.1 i),fun i => Classical.choose (u.property.2.2 i))
  left_inv sk := by
    apply Prod.ext <;> funext i
    · exact Sum.inr_injective (finSumFinEquiv.injective (Classical.choose_spec
        (show ∃ y : Fin r, rightColour (l := l) (sk.1 i) = rightColour y from ⟨sk.1 i,rfl⟩)).symm)
    · exact Sum.inr_injective (finSumFinEquiv.injective (Classical.choose_spec
        (show ∃ y : Fin r, rightColour (l := l) (sk.2 i) = rightColour y from ⟨sk.2 i,rfl⟩)).symm)
  right_inv u := by
    apply Subtype.ext
    funext v
    cases v with
    | outer i => exact (u.property.1 i).symm
    | sector i => exact (Classical.choose_spec (u.property.2.1 i)).symm
    | radial i => exact (Classical.choose_spec (u.property.2.2 i)).symm

variable {K : Type} [Field K]

private theorem no_unsupported_column (radial : Fin r → K) (u : NewSite → Fin (l+r))
    (bottom : ∃ i, (¬ ∃ y, u (.sector i) = rightColour y) ∨ (¬ ∃ y, u (.radial i) = rightColour y)) :
    ∏ v, annulusSiteWeight radial v (u v) = 0 := by
  obtain ⟨i,bad | bad⟩ := bottom
  · refine Finset.prod_eq_zero (Finset.mem_univ (.sector i)) ?_
    obtain ⟨colour,read⟩ := finSumFinEquiv.surjective (u (.sector i))
    cases colour with
    | inl x => simp [← read,annulusSiteWeight]
    | inr y => exact (bad ⟨y,read.symm⟩).elim
  · refine Finset.prod_eq_zero (Finset.mem_univ (.radial i)) ?_
    obtain ⟨colour,read⟩ := finSumFinEquiv.surjective (u (.radial i))
    cases colour with
    | inl x => simp [← read,annulusSiteWeight]
    | inr y => exact (bad ⟨y,read.symm⟩).elim

private theorem layerTerm_zero_of_not_typed (period : ℕ) (M : Fin l → Fin r → K)
    (radial : Fin r → K) (a z : Fin 4 → Fin l) (u : NewSite → Fin (l+r)) (bad : ¬ typed a u) :
    layerTerm period (symmetricBlock M) (annulusSiteWeight radial) (leftColour ∘ a) (leftColour ∘ z) u = 0 := by
  unfold layerTerm
  by_cases read : ∀ i, u (.outer i) = leftColour (a i)
  · have unsupported : ∃ i, (¬ ∃ y, u (.sector i) = rightColour y) ∨ (¬ ∃ y, u (.radial i) = rightColour y) := by
      by_contra! fit
      exact bad ⟨read,fun i => fit i |>.1,fun i => fit i |>.2⟩
    rw [no_unsupported_column radial u unsupported,mul_zero,zero_mul]
  · obtain ⟨i,off⟩ := not_forall.mp read
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right off),zero_mul,zero_mul]

private theorem layerTerm_assigned (period : ℕ) (M : Fin l → Fin r → K)
    (radial : Fin r → K) (a z : Fin 4 → Fin l) (s k : Fin 4 → Fin r) :
    layerTerm period (symmetricBlock M) (annulusSiteWeight radial) (leftColour ∘ a) (leftColour ∘ z)
        (assignment a s k) = (∏ i, radial (k i)) *
      ∏ e, symmetricBlock M (finSumFinEquiv (layerColour a z s k (graph.src e)))
        (finSumFinEquiv (layerColour a z s k (graph.dst e))) ^ copies period e := by
  have compare (v : Vertex) :
      readLayer (leftColour ∘ z) (assignment a s k) v = finSumFinEquiv (layerColour a z s k v) := by
    cases v <;> rfl
  unfold layerTerm
  rw [← siteIndex.prod_comp (fun v => annulusSiteWeight radial v (assignment a s k v))]
  simp [Fintype.prod_sum_type,siteIndex,assignment,annulusSiteWeight,compare]

/-- Only the column colours remain to be summed once the two
ordered row boundaries have been fixed. -/
theorem layerValue_on_left (period : ℕ) (M : Fin l → Fin r → K)
    (radial : Fin r → K) (a z : Fin 4 → Fin l) :
    layerValue period (symmetricBlock M) (annulusSiteWeight radial) (leftColour ∘ a) (leftColour ∘ z) =
      ∑ s : Fin 4 → Fin r, ∑ k : Fin 4 → Fin r, (∏ i, radial (k i)) *
        ∏ e, symmetricBlock M (finSumFinEquiv (layerColour a z s k (graph.src e)))
          (finSumFinEquiv (layerColour a z s k (graph.dst e))) ^ copies period e := by
  let t := layerTerm period (symmetricBlock M) (annulusSiteWeight radial) (leftColour ∘ a) (leftColour ∘ z)
  change (∑ u, t u) = _
  calc
    _ = ∑ u, if typed a u then t u else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases fit : typed a u
      · simp [fit]
      · rw [ite_eq_right fit]
        exact layerTerm_zero_of_not_typed period M radial a z u fit
    _ = ∑ u : {u // typed a u}, t u.val := SymPlGH.Core.finite_predicate_sum (typed a) t
    _ = _ := by
      simp_rw [← layerTerm_assigned]
      rw [← Fintype.sum_prod_type (fun sk : (Fin 4 → Fin r) × (Fin 4 → Fin r) => t (assignment a sk.1 sk.2))]
      exact (Fintype.sum_equiv (typedAssignment a) _ _ fun _ => rfl).symm

private theorem signedPower_at_edge {period : ℕ} (positive : 0 < period)
    (embed : K →+* ℂ) (M : Fin l → Fin r → K)
    (torsion : ∀ a b, embed (M a b) ^ period = 1)
    (a z : Fin 4 → Fin l) (s k : Fin 4 → Fin r) (e : Edge) :
    embed (symmetricBlock M (finSumFinEquiv (layerColour a z s k (graph.src e)))
      (finSumFinEquiv (layerColour a z s k (graph.dst e))) ^ copies period e) =
        signedLayerKernel (Matrix.of fun x y => embed (M x y)) (layerColour a z s k) e := by
  obtain ⟨x,y,source,target⟩ : ∃ x y, layerColour a z s k (graph.src e) = .inl x ∧
      layerColour a z s k (graph.dst e) = .inr y := by
    cases e with
    | radial i b => cases b <;> exact ⟨_,_,rfl,rfl⟩
    | sector i j => fin_cases j <;> exact ⟨_,_,rfl,rfl⟩
  first | rw [source,target,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,symmetricBlock_left_right,map_pow] | (rw [source]; dsimp only; rw [target, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, symmetricBlock_left_right, map_pow])
  unfold signedLayerKernel copies
  first | rw [source,target] | (rw [source]; dsimp only; rw [target])
  by_cases negative : conjugated e
  · simp only [negative,ite_true,Matrix.of_apply]
    exact (finiteOrderPhase_conjugate_eq_power _ period positive (torsion x y)).symm
  · simp [negative]

/-- At the full entry period, a literal characteristic mask gives
the Gram matrix of the positive annulus. -/
theorem embed_layerValue_eq_gram {period : ℕ} (positive : 0 < period)
    (embed : K →+* ℂ) (M : Fin l → Fin r → K)
    (torsion : ∀ a b, embed (M a b) ^ period = 1)
    (radial : Fin r → K) (S : Finset (Fin r))
    (mask : ∀ j, embed (radial j) = if j ∈ S then 1 else 0) (a z : Fin 4 → Fin l) :
    embed (layerValue period (symmetricBlock M) (annulusSiteWeight radial) (leftColour ∘ a) (leftColour ∘ z)) =
      maskedAnnulusGram (Matrix.of fun x y => embed (M x y)) S a z := by
  let H := Matrix.of fun x y => embed (M x y)
  let sector (i : Fin 4) (j : Fin r) := annulusSector H a i j * star (annulusSector H z i j)
  let rad (i : Fin 4) (j : Fin r) := annulusRadial H a i j * star (annulusRadial H z i j)
  let ρ (j : Fin r) : ℂ := if j ∈ S then 1 else 0
  rw [layerValue_on_left,map_sum,maskedAnnulusGram_apply]
  simp_rw [map_sum,map_mul,map_prod,mask,signedPower_at_edge positive embed M torsion,layer_edge_product]
  change ∑ s : Fin 4 → Fin r, ∑ k : Fin 4 → Fin r, (∏ i, ρ (k i)) *
      ((∏ i, sector i (s i)) * ∏ i, rad i (k i)) = _
  have factor (s k : Fin 4 → Fin r) :
      (∏ i, ρ (k i)) * ((∏ i, sector i (s i)) * ∏ i, rad i (k i)) =
        (∏ i, sector i (s i)) * ∏ i, (ρ (k i) * rad i (k i)) := by
    simp only [Finset.prod_mul_distrib]
    ac_rfl
  simp_rw [factor,← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i j => ρ j * rad i j),← Finset.sum_mul,← Fintype.prod_sum sector]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.prod_congr rfl
  intro i _
  change (∑ j : Fin r, ρ j * rad i j) = ∑ j : S, rad i j.val
  have sumOn : (∑ j : S, rad i j.val) = ∑ j ∈ S, rad i j := Finset.sum_attach S (rad i)
  rw [sumOn]
  simp [ρ]

end SymPlGH.TwoSorted.MaskedAnnulusLayer
