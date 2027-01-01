module

public import SymPlGH.Problem.Masked.MaskedAnnulusNumberedValue
public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead

/-!
# Actual powers of the masked annulus

One induction preserves the four alternating currents. Each
value is the next Gram iterate of the previous tensor in the
same ordered left colours. Finite raw type then bounds the
projective orbit over the chosen complex embedding.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH Matrix
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private def onLeft : (Fin 4 → Fin l) ↪ (Fin 4 → Fin l ⊕ Fin r) :=
  ⟨fun a => Sum.inl ∘ a,fun _ _ equal => funext fun i => Sum.inl_injective (congrFun equal i)⟩

private theorem fits_left (z : Fin 4 → Fin l ⊕ Fin r) (fits : ∀ i, shoreSide (z i) = false) :
    ∃ a, onLeft a = z := by
  have existsLeft (i : Fin 4) : ∃ a, Sum.inl a = z i := by
    cases eq : z i with
    | inl a => exact ⟨a,rfl⟩
    | inr b =>
      have fit := fits i
      simp [eq,shoreSide] at fit
  exact ⟨fun i => Classical.choose (existsLeft i),funext fun i => Classical.choose_spec (existsLeft i)⟩

private def leftRead :
    ((Fin 4 → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] ((Fin 4 → Fin l) → P.field.K) where
  toFun f := f ∘ onLeft
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (mask : Fin P.rightFields.length) (common : R.rightOrder = R.leftOrder)
    (neutralMask : R.right_grade mask = 0)

abbrev MaskedAnnulusOrbit.Boundary := ResidueBoundaryGadget R (fun _ : Fin 4 => false)
open MaskedAnnulusOrbit

/-- Every iterate is an actual ordered gadget with the same
charged interface as the seed. -/
def iterate (seed : Boundary (R := R)) (start : AlternatingCurrent seed) :
    ℕ → {H : Boundary (R := R) // AlternatingCurrent H}
  | 0 => ⟨seed,start⟩
  | n+1 =>
    let old := iterate seed start n
    ⟨attach old.val mask common neutralMask old.property,
      attach_alternatingCurrent old.val mask common neutralMask old.property⟩

variable (embed : P.field.K →+* ℂ) (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1)
    (S : Finset (Fin r)) (maskRead : ∀ j, embed (P.rightFields.get mask j) = if j ∈ S then 1 else 0)

abbrev MaskedAnnulusOrbit.block : Matrix (Fin l) (Fin r) ℂ := Matrix.of fun a b => embed (P.block a b)

include torsion maskRead in
private theorem embed_attach (H : Boundary (R := R)) (current : AlternatingCurrent H) :
    (embed ∘ leftRead (attach H mask common neutralMask current).tensor) =
      maskedAnnulusGram (block (P := P) embed) S *ᵥ (embed ∘ leftRead H.tensor) := by
  funext a
  change embed ((attach H mask common neutralMask current).tensor (onLeft a)) = _
  rw [attach_tensor]
  let term (z : Fin 4 → Fin l ⊕ Fin r) :=
    layerValue R.leftOrder (symmetricBlock P.block) (annulusSiteWeight (P.rightFields.get mask))
      (finSumFinEquiv ∘ onLeft a) (finSumFinEquiv ∘ z) * H.tensor z
  let included := (Finset.univ : Finset (Fin 4 → Fin l)).map (onLeft (r := r))
  have restrict : (∑ z ∈ included, term z) = ∑ z, term z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ off
    have wrong : ¬ ∀ i, shoreSide (z i) = false := by
      intro fits
      obtain ⟨b,rfl⟩ := fits_left z fits
      exact off (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩)
    have vanishes : H.tensor z = 0 := by
      rw [H.tensor_eq_weightedRead]
      exact ite_eq_right wrong
    simp only [term,vanishes,mul_zero]
  change embed (∑ z, term z) = _
  rw [← restrict,Finset.sum_map,map_sum]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro b _
  unfold term
  rw [map_mul]
  exact congrArg (· * embed (H.tensor (onLeft b)))
    (embed_layerValue_eq_gram R.leftPositive embed P.block torsion _ S maskRead a b)

include torsion maskRead in
private theorem embed_iterate (seed : Boundary (R := R)) (start : AlternatingCurrent seed) (n : ℕ) :
    embed ∘ leftRead (iterate mask common neutralMask seed start n).val.tensor =
      (maskedAnnulusGram (block (P := P) embed) S)^n *ᵥ (embed ∘ leftRead seed.tensor) := by
  induction n with
  | zero => rw [pow_zero,one_mulVec]; rfl
  | succ n ih =>
    rw [iterate,embed_attach mask common neutralMask embed torsion S maskRead,ih,pow_succ',mulVec_mulVec]

include mask common neutralMask torsion maskRead in
/-- Finite actual four-port type bounds the complex projective
orbit of the Gram operator on any alternating actual seed. -/
theorem finite_annulusOrbit (seed : Boundary (R := R)) (start : AlternatingCurrent seed)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 4 => false)).Finite) :
    (Set.range (fun n : ℕ => projectiveRay ℂ
      ((maskedAnnulusGram (Matrix.of fun a b => embed (P.block a b)) S)^n *ᵥ
        (fun a => embed (seed.tensor (fun i => .inl (a i))))))).Finite := by
  let f (n : ℕ) := leftRead (iterate mask common neutralMask seed start n).val.tensor
  have rays := ResidueBoundaryGadget.finite_linearRead_rays
    (fun n => (iterate mask common neutralMask seed start n).val) leftRead finite
  have mapped := finite_projectiveRays_coefficientMap embed (Set.range f) rays
  apply mapped.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨embed ∘ f n,⟨f n,Set.mem_range_self n,rfl⟩,
    congrArg (projectiveRay ℂ) (embed_iterate mask common neutralMask embed torsion S maskRead seed start n)⟩

end SymPlGH.TwoSorted.MaskedAnnulusLayer
