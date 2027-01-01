module

public import SymPlGH.Paper.Section15BundlesLabelsActString

/-!
# Lemma 15.68: the pairs act on the doubled wire naturally for the coarse codes

Lemma 15.68 (the two actions of the host commute with the two actions of `𝒪`), Lemma 13.19 (numbering (d)).

At the place `p_c` the lists of the letter `V` are the place alone, and the place is passed literally by the codes, so
`l(p_c)` on `𝒪 ⊗ V` is the insertion `v ↦ p_c ⊗ v` followed by its adjoint, both natural. Beside the place the pairs act
on `(𝒪 ⊗ Vᵛ) ⊗ W ⊗ V` by the bare action on `Vᵛ ⊗ W ⊗ V`, the lists of `Vᵛ` kept. So the action at the doubled wire with
its middle at the place, `H ⊗ W ⊗_𝒪 M → 𝒪 ⊗ Vᵛ V`, is natural for the coarse codes (`hatPair_cut_hom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **A place of one label of each side is a single list.** -/
theorem place_eq_indicator (hpc : IsPlace M bundleSort pc) : ∃ c₀ : G, ∀ z, pc z = if z = c₀ then 1 else 0 := by
  obtain ⟨lnum, rnum, hl, hr, a, b', ha, hb, rfl⟩ := hpc
  have hl0 : lnum = 0 := by
    fin_cases lnum
    · rfl
    · exact absurd hl (by decide)
  have hr1 : rnum = 1 := by
    fin_cases rnum
    · exact absurd hr (by decide)
    · rfl
  subst hl0 hr1
  have hlt : (0 : Fin 2) < 1 := by decide
  refine ⟨bundleTupOf a b', fun z => ?_⟩
  rw [place_apply (F := shoreFamily M) (sort := bundleSort) hlt a b' z]
  by_cases h : z = bundleTupOf a b'
  · subst h; simp [bundleTupOf]
  · have : ¬ (z 0 = a ∧ z 1 = b') := fun ⟨h0, h1⟩ => h (bundleTup_ext z _ h0 h1)
    by_cases h0 : z 0 = a
    · simp [h, h0, show ¬ z 1 = b' from fun h1 => this ⟨h0, h1⟩]
    · simp [h, h0]

/-- **The codes pass the place literally**: every block of the passage of a code through the lists keeps `p_c`. -/
theorem place_transparent_tup (hpc : IsPlace M bundleSort pc) (s : Bool) :
    Transparent ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).pass s) pc := by
  have h := transparent_of_passesTail (shoreFamily M) bundleSort ![s] pc (passesTail_place M bundleSort ![s] hpc)
  rw [longTailCarrier, listRhoPass_one] at h
  intro a b
  have k := h ((oneTupEquiv s).symm a) ((oneTupEquiv s).symm b)
  have e : passageBlock (((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).pass s).submatrix
      (Prod.map id (oneTupEquiv s)) (Prod.map (oneTupEquiv s) id)) ((oneTupEquiv s).symm a) ((oneTupEquiv s).symm b) =
      passageBlock ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).pass s) a b := by
    ext y z
    simp only [passageBlock, Matrix.submatrix_apply, Prod.map_apply, id, Equiv.apply_symm_apply]
  rw [e] at k
  rw [k]
  simp only [(oneTupEquiv s).symm.injective.eq_iff]

/-- **The insertion of the place beside `V` is natural**, from `V` to `𝒪 ⊗ V`. -/
theorem placeIns_hom (hpc : IsPlace M bundleSort pc) :
    CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier [true]) (legStrCar M [true])
      (vecInsL (X := strType q [true]) pc) := by
  refine hom_of_commutesPass M fun s => ?_
  rw [CodeFamily.Carrier.tensor_pass]
  exact commutesPass_vecInsL (place_transparent_tup M hpc s)

/-- **The leg `l(p_c)` on `𝒪 ⊗ V` is the insertion of the place followed by its adjoint.** -/
theorem legMs_eq_placeIns (hpc : IsPlace M bundleSort pc) :
    legMs (q := q) bundleSort pc = vecInsL (X := strType q [true]) pc * (vecInsL (X := strType q [true]) pc)ᴴ := by
  obtain ⟨c₀, hc⟩ := place_eq_indicator M hpc
  ext ⟨z, y⟩ ⟨x, y'⟩
  simp only [legMs, adjLeft, Matrix.kroneckerMap_apply, listLeft_bundle_apply, Matrix.one_apply, Matrix.mul_apply,
    vecInsL, Matrix.of_apply, Matrix.conjTranspose_apply, hc]
  by_cases h1 : z = c₀ <;> by_cases h2 : x = c₀ <;> by_cases h3 : y = y' <;> simp [h1, h2, h3, eq_comm]

/-- **The leg `r(p_c)` on `𝒪 ⊗ Vᵛ` is natural for the coarse codes.** -/
theorem legHs_hom (hpc : IsPlace M bundleSort pc) :
    CodeFamily.Carrier.Hom (legStrCar M [false]) (legStrCar M [false]) (legHs (shoreKindCharts M) bundleSort pc) := by
  refine hom_of_commutesPass M fun c => ?_
  have k := legHs_longStrPass M bundleSort ![c] pc hpc
  rw [longStrPass, longTailCarrier, listStrPass_one] at k
  exact commutesPass_of_reindexLabel _ k

/-- **The pairs act on `(𝒪 ⊗ Vᵛ) ⊗ W ⊗ V`**, the lists of `Vᵛ` kept: `ŵ₁` on `Vᵛ` from the right, `ŵ₂` on `V` from the
left. -/
def hatPairV (b : Bool) :
    Matrix ((G × strType q [false]) × strType q [true])
      (((G × strType q [false]) × stringWire d (pairWord b)) × strType q [true]) ℂ :=
  Matrix.of fun o i => (if o.1.1 = i.1.1.1 then (1 : ℂ) else 0) *
    (loopHat d b (pairSplit d b i.1.2).1 i.1.1.2.1 o.1.2.1 * loopHat d b (pairSplit d b i.1.2).2 o.2.1 i.2.1)

/-- **The action beside the lists is the bare action on `Vᵛ ⊗ W ⊗ V`**, regrouped. -/
theorem hatPairV_eq (b : Bool) :
    hatPairV M d b =
      CodeFamily.Carrier.assocMat G (strType q [false]) (strType q [true]) *
        ((1 : Matrix G G ℂ) ⊗ₖ pairAct0 M d b) *
        (CodeFamily.Carrier.assocMat G (strType q [false] × stringWire d (pairWord b)) (strType q [true]))ᴴ *
        ((CodeFamily.Carrier.assocMat G (strType q [false]) (stringWire d (pairWord b)))ᴴ ⊗ₖ
          (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) := by
  ext ⟨⟨g, c⟩, m⟩ ⟨⟨⟨g₁, c₁⟩, w⟩, m₂⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, CodeFamily.Carrier.assocMat_mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, CodeFamily.Carrier.assocMat, Matrix.of_apply, apply_ite star, star_one, star_zero,
    Prod.mk.injEq, ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, pairAct0_apply,
    hatPairV]

/-- **The action beside the lists is natural for the coarse codes.** -/
theorem hatPairV_hom (b : Bool) :
    CodeFamily.Carrier.Hom (((legStrCar M [false]).tensor (wordCarrier M d (pairWord b))).tensor
        ((shoreKindCharts M).strCarrier [true]))
      ((legStrCar M [false]).tensor ((shoreKindCharts M).strCarrier [true])) (hatPairV M d b) := by
  have h1 := (CodeFamily.Carrier.Hom.assoc (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)
    ((shoreKindCharts M).strCarrier [false]) (wordCarrier M d (pairWord b))).adjoint.kron
      (CodeFamily.Carrier.Hom.id ((shoreKindCharts M).strCarrier [true]))
  have h2 := (CodeFamily.Carrier.Hom.assoc (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)
    (((shoreKindCharts M).strCarrier [false]).tensor (wordCarrier M d (pairWord b)))
    ((shoreKindCharts M).strCarrier [true])).adjoint
  have h3 := (CodeFamily.Carrier.Hom.id (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)).kron
    (pairAct0_hom M d b)
  have h4 := CodeFamily.Carrier.Hom.assoc (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)
    ((shoreKindCharts M).strCarrier [false]) ((shoreKindCharts M).strCarrier [true])
  rw [hatPairV_eq]
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

/-- **The pairs act past the insertion of the place** beside `V`. -/
theorem hatPair_placeIns (b : Bool) :
    hatPair M d b * ((1 : Matrix ((G × strType q [false]) × stringWire d (pairWord b))
        ((G × strType q [false]) × stringWire d (pairWord b)) ℂ) ⊗ₖ vecInsL (X := strType q [true]) pc) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ vecInsL (X := strType q [true]) pc) *
        hatPairV M d b := by
  ext ⟨⟨g, c⟩, ⟨g', m⟩⟩ ⟨⟨⟨g₁, c₁⟩, w⟩, m₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, hatPair, hatPairV, vecInsL, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  by_cases h1 : g = g₁ <;> simp [h1, eq_comm] <;> ring

/-- **Lemma 15.68, the pairs act on the doubled wire naturally for the coarse codes**: the action with the middle of the
doubled wire at the place, `H ⊗ W ⊗_𝒪 M → 𝒪 ⊗ Vᵛ V`, commutes with the passages of the coarse codes. -/
theorem hatPair_cut_hom (hpc : IsPlace M bundleSort pc) (b : Bool) :
    CodeFamily.Carrier.Hom (((legStrCar M [false]).tensor (wordCarrier M d (pairWord b))).tensor (legStrCar M [true]))
      (legStrCar M [false, true]) (hatPairCut M d (pc := pc) b) := by
  have e : hatPairCut M d (pc := pc) b =
      strConcat (shoreKindCharts M) bundleSort [false] [true] *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ vecInsL (X := strType q [true]) pc) *
        hatPairV M d b *
        ((legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
          (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) ⊗ₖ
          (vecInsL (X := strType q [true]) pc)ᴴ) := by
    unfold hatPairCut
    rw [legMs_eq_placeIns M hpc, Matrix.mul_assoc _ (_ ⊗ₖ _) (hatPairV M d b), ← hatPair_placeIns,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h1 := ((legHs_hom M hpc).kron (CodeFamily.Carrier.Hom.id (wordCarrier M d (pairWord b)))).kron
    (placeIns_hom M hpc).adjoint
  have h2 := hatPairV_hom M d b
  have h3 := (CodeFamily.Carrier.Hom.id (legStrCar M [false])).kron (placeIns_hom M hpc)
  have h4 := strConcatTo_hom M [false] [true] [false, true] rfl
  rw [e]
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

end SymPlGH.Paper.Section15Steps
