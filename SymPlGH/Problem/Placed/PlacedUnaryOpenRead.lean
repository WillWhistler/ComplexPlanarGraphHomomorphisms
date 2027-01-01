module

public import SymPlGH.Problem.Placed.PlacedUnaryOpenGraph

/-!
# The open unary substitution and its scalar

Every attached private sum is evaluated at its original host
colour. This replacement preserves the ordered tensor up to one
nonzero factor, even when some entries vanish.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.PlacedUnaryPalette.OpenInput

open SymPlGH SymPlGH PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag nativeColourTag_finSumFinEquiv)
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (A : PlacedUnaryPalette R) {word : Fin n → Bool}
  (H : ResidueBoundaryGadget A.residuePalette word)

/-- The scale of the word placement at a host vertex. -/
def siteScale : Host A H → P.field.K :=
  Sum.elim (fun i => (A.leftWordPlacement (H.input.leftMarks i)).scale)
    (fun i => (A.rightWordPlacement (H.input.rightMarks i)).scale)

/-- The site scale is nonzero. -/
theorem siteScale_ne_zero (v : Host A H) : siteScale A H v ≠ 0 := by
  rcases v with i | i
  · exact (A.leftWordPlacement (H.input.leftMarks i)).scaleLive
  · exact (A.rightWordPlacement (H.input.rightMarks i)).scaleLive

/-- The total scale of the substitution: the product of the site scales. -/
def totalScale : P.field.K := ∏ v, siteScale A H v

/-- The total scale is nonzero. -/
theorem totalScale_ne_zero : totalScale A H ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => siteScale_ne_zero A H v

private def rowWeight (v : Vertex A H) (x : Fin (l+r)) : P.field.K :=
  Sum.elim (gradedProductTable P.leftFields (leftRows A H v))
    (gradedProductTable P.rightFields (rightRows A H v)) (finSumFinEquiv.symm x)

private def rootWeight (v : Host A H) (x : Fin (l+r)) : P.field.K :=
  sideSupportedWeight (shoreSide v) (rowWeight A H (.inl v)) x

private abbrev baseWeight :=
  fun v => sideSupportedWeight (shoreSide v) (mergeShoreWeights
    (fun i => gradedProductTable A.leftFields (H.input.leftMarks i))
    (fun i => gradedProductTable A.rightFields (H.input.rightMarks i)) v)

private theorem weight_cases :
    (fun v => sideSupportedWeight (side A H v) (rowWeight A H v)) =
      Sum.elim (rootWeight A H) (fun p : Sigma (Private A H) => (piece A H p.1).oneRootPrivateWeight p.2) := by
  funext v x
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  rcases v with v | ⟨i,w⟩
  · rfl
  · cases site : w.val <;> cases z
    all_goals simp [rowWeight,side,leftRows,rightRows,sideSupportedWeight,shoreSide,boolShoreTag,
      ResidueBoundaryGadget.oneRootPrivateWeight,ResidueBoundaryGadget.oneRootWeight,mergeShoreWeights,site]

private theorem site_read (v : Host A H) (x : Fin (l+r)) :
    rootWeight A H v x * rootedWeightedValue (piece A H v).oneRootGraph (symmetricBlock P.block)
        (piece A H v).oneRootPrivateWeight x =
      siteScale A H v * baseWeight A H v x := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  rcases v with i | i <;> rcases z with a | b
  · let U := A.leftWordPlacement (H.input.leftMarks i)
    have tensor := (piece A H (.inl i)).unary_tensor_eq_rootWord_mul ⟨.inl a,rfl⟩
    have source := U.read ⟨.inl a,rfl⟩
    have host : rootWeight A H (.inl i) (finSumFinEquiv (.inl a)) =
        shoreWordValue P false (piece A H (.inl i)).unaryRootWord ⟨.inl a,rfl⟩ := by
      simp only [rootWeight,rowWeight,sideSupportedWeight,leftRows,nativeColourTag_finSumFinEquiv,
        Equiv.symm_apply_apply,Sum.elim_inl]
      exact (shoreWordValue_left (P := P) (piece A H (.inl i)).unaryRootWord a).symm
    exact (congrArg (fun w => w * _) host).trans (tensor.symm.trans
      (source.trans (by
        simp only [baseWeight,siteScale,sideSupportedWeight,nativeColourTag_finSumFinEquiv,
          Sum.elim_inl,mergeShoreWeights,Equiv.symm_apply_apply]
        rfl)))
  · simp [rootWeight,baseWeight,sideSupportedWeight,shoreSide,boolShoreTag]
  · simp [rootWeight,baseWeight,sideSupportedWeight,shoreSide,boolShoreTag]
  · let U := A.rightWordPlacement (H.input.rightMarks i)
    have tensor := (piece A H (.inr i)).unary_tensor_eq_rootWord_mul ⟨.inr b,rfl⟩
    have source := U.read ⟨.inr b,rfl⟩
    have host : rootWeight A H (.inr i) (finSumFinEquiv (.inr b)) =
        shoreWordValue P true (piece A H (.inr i)).unaryRootWord ⟨.inr b,rfl⟩ := by
      simp only [rootWeight,rowWeight,sideSupportedWeight,rightRows,nativeColourTag_finSumFinEquiv,
        Equiv.symm_apply_apply,Sum.elim_inr]
      exact (shoreWordValue_right (P := P) (piece A H (.inr i)).unaryRootWord b).symm
    exact (congrArg (fun w => w * _) host).trans (tensor.symm.trans
      (source.trans (by
        simp only [baseWeight,siteScale,sideSupportedWeight,nativeColourTag_finSumFinEquiv,
          Sum.elim_inr,mergeShoreWeights,Equiv.symm_apply_apply]
        rfl)))

/-- The augmented tensor uses the same coefficient field as the original. -/
def hostTensor : (Fin n → Fin l ⊕ Fin r) → P.field.K := H.tensor

set_option backward.isDefEq.respectTransparency false in
/-- The actual original graph realizes the new tensor up to the
product of the fixed per-site normalization factors. -/
theorem assemble_tensor (pins : Fin n → Fin l ⊕ Fin r) :
    (assemble A H).tensor pins = totalScale A H * hostTensor A H pins := by
  let G := occurrence A H
  have left : G.leftWeight G.numbering (rowWeight A H) =
      fun v => gradedProductTable P.leftFields ((assemble A H).input.leftMarks v) := by
    funext v x
    change rowWeight A H (G.vertexNumber.symm (.inl v)) (finSumFinEquiv (Sum.inl x)) = _
    simp only [rowWeight,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have right : G.rightWeight G.numbering (rowWeight A H) =
      fun v => gradedProductTable P.rightFields ((assemble A H).input.rightMarks v) := by
    funext v y
    change rowWeight A H (G.vertexNumber.symm (.inr v)) (finSumFinEquiv (Sum.inr y)) = _
    simp only [rowWeight,Equiv.symm_apply_apply,Sum.elim_inr]
    rfl
  have typed (i : Fin n) : G.side (ports A H i) = word i := H.typed i
  have read := G.weightedPinnedGraphValue_eq_numbered G.numbering G.vertexNumber_side
    P.block (rowWeight A H) (ports A H) word typed pins
  rw [left,right] at read
  rw [ResidueBoundaryGadget.tensor_eq_weightedRead]
  refine read.symm.trans ?_
  change weightedPinnedGraphValue (graph A H) (symmetricBlock P.block)
    (fun v => sideSupportedWeight (side A H v) (rowWeight A H v)) (ports A H) (finSumFinEquiv ∘ pins) = _
  rw [weight_cases]
  change weightedPinnedGraphValue ((oldGraph A H).attachFamily id (fun v => (piece A H v).oneRootGraph))
    (symmetricBlock P.block) (Sum.elim (rootWeight A H) (fun p => (piece A H p.1).oneRootPrivateWeight p.2))
    (Sum.inl ∘ H.ports) (finSumFinEquiv ∘ pins) = _
  refine (weightedPinnedGraphValue_attachFamily (oldGraph A H) id (fun v => (piece A H v).oneRootGraph)
    (symmetricBlock P.block) (rootWeight A H) (fun v => (piece A H v).oneRootPrivateWeight)
    H.ports (finSumFinEquiv ∘ pins)).trans ?_
  have base : weightedPinnedGraphValue (oldGraph A H) (symmetricBlock P.block)
      (baseWeight A H) H.ports (finSumFinEquiv ∘ pins) = hostTensor A H pins := H.occurrenceSum_eq_tensor pins
  rw [← base]
  unfold weightedPinnedGraphValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  simp only [id]
  calc
    _ = (∏ i, @ite P.field.K (assignment (H.ports i) = (finSumFinEquiv ∘ pins) i)
          (Classical.propDecidable _) 1 0) *
        (∏ v, rootWeight A H v (assignment v) *
          rootedWeightedValue (piece A H v).oneRootGraph (symmetricBlock P.block)
            (piece A H v).oneRootPrivateWeight (assignment v)) *
          ∏ e, symmetricBlock P.block (assignment ((oldGraph A H).src e)) (assignment ((oldGraph A H).dst e)) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      simp_rw [site_read]
      rw [Finset.prod_mul_distrib]
      unfold totalScale
      ring

end SymPlGH.TwoSorted.PlacedUnaryPalette.OpenInput

namespace SymPlGH.TwoSorted.PlacedUnaryPalette

open SymPlGH SymPlGH.TwoSorted.PlacedUnaryPalette.OpenInput

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (A : PlacedUnaryPalette R) {word : Fin n → Bool}

/-- Every augmented ordered boundary ray occurs in the original palette. -/
theorem rays_subset_original :
    ResidueBoundaryGadget.rays (P := A.presentation) A.residuePalette word ⊆
      ResidueBoundaryGadget.rays (P := P) R word := by
  rintro _ ⟨H,live,rfl⟩
  have table : (assemble A H).tensor = totalScale A H • hostTensor A H :=
    funext (assemble_tensor A H)
  have live' : (assemble A H).tensor ≠ 0 := by
    rw [table]
    exact smul_ne_zero (totalScale_ne_zero A H) (show hostTensor A H ≠ 0 from live)
  have same := (congrArg (projectiveRay P.field.K) table).trans
    (projectiveRay_smul_nonzero P.field.K _ (totalScale_ne_zero A H) (hostTensor A H))
  exact ⟨assemble A H,live',same⟩

/-- Adding actual scaled unary fields preserves finite raw type
on every original ordered shore word. -/
theorem finite_rays_of_original
    (finite : (ResidueBoundaryGadget.rays R word).Finite) :
    (ResidueBoundaryGadget.rays A.residuePalette word).Finite :=
  finite.subset A.rays_subset_original

end SymPlGH.TwoSorted.PlacedUnaryPalette
