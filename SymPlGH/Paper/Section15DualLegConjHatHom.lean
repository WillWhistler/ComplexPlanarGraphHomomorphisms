module

public import SymPlGH.Paper.Section15BundlesLabelsActStringHatHom
public import SymPlGH.Paper.Section15DualLegLetterHom
public import SymPlGH.Paper.Section15DualLegLegCaps

/-!
# Lemma 15.68 for `J′`: the conjugate hats act on `V Vᵛ` naturally for the coarse codes

Lemma 15.68 (the structure `J′`, the action on `V Vᵛ`), Lemma 15.17(a), Lemma 15.46.

The matrices of the fine classes on the leg are self-adjoint (`classDiag_conjTranspose`). So the vector of a
coordinate `w` of `𝖢` built from the letters `ȷ′` of the dual leg and the cap of the two middle letters is the
conjugate hat, `(w ↦ ŵ̄)` read on `Vᵛ V` (`loopVecK'_apply`); it is natural, the letters `ȷ′` and the caps of the
dual leg being natural (`loopVecK'_hom`). With the caps of `V` and `Vᵛ` it gives the actions `V ⊗ 𝖢 → V`,
`v ↦ ŵ̄ᵀ v`, and `𝖢 ⊗ Vᵛ → Vᵛ`, `e ↦ ŵ̄ e` (`loopActVK'`, `loopActHK'`), natural for the coarse codes.

A pair `w₁ ⊗ w₂` of coordinates acts on `(𝒪 ⊗ V) ⊗ (𝒪 ⊗ Vᵛ)` by `ŵ̄₁ᵀ` on `V` and `ŵ̄₂` on `Vᵛ`, the lists kept
(`conjHatPair`). At the place the lists of `Vᵛ` are the place alone, and the cut of `V` is natural; so the action at
the wire `V Vᵛ` with its middle at the place, `M′ ⊗ W ⊗_𝒪 H′ → 𝒪 ⊗ V Vᵛ`, is natural for the coarse codes
(`conjHatPairCut_hom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Loops

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts) (d : FineCodeData M.X S.charts.right S.charts.left)

/-- **The matrix of a fine class on the leg is self-adjoint**: a real diagonal projection for the rows, the same
transported by the edge for the columns. -/
theorem classDiag_conjTranspose : ∀ (b : Bool) (φ : fineWire d b), (classDiag M d b φ)ᴴ = classDiag M d b φ
  | false, φ => by
    simp only [classDiag, Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    split_ifs with h <;> simp [h]
  | true, ψ => by
    have hD : (Matrix.diagonal (fun x => if (S.charts.left.row x).2 = ψ then (1 : ℂ) else 0))ᴴ =
        Matrix.diagonal (fun x => if (S.charts.left.row x).2 = ψ then (1 : ℂ) else 0) := by
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext x
      split_ifs with h <;> simp [h]
    simp only [classDiag]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD,
      Matrix.mul_assoc]

theorem classDiag_star_apply (b : Bool) (φ : fineWire d b) (i j : Fin q) :
    star (classDiag M d b φ i j) = classDiag M d b φ j i := by
  have h := congrFun (congrFun (classDiag_conjTranspose M d b φ) j) i
  rw [Matrix.conjTranspose_apply] at h
  exact h

/-- **The vector of a coordinate of `𝖢` on `Vᵛ V`, from the letters of the dual leg**: the vectors `ȷ′` of its two
fine classes, juxtaposed, and the cap of the two middle letters. -/
def loopVecK' (b : Bool) : Matrix (strType q [true, false]) (stringWire d (loopWord b)) ℂ :=
  capMidTF (q := q) * appendTF (q := q) * (classLegK' M d b ⊗ₖ classLegK' M d (!b)) *
    ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (fineWire d (!b)))

/-- The cap of the two middle letters is natural for the charts of the dual leg. -/
theorem capMidTF_homK' :
    CodeFamily.Carrier.Hom ((dualLegCharts M).strCarrier [true, false, true, false])
      ((dualLegCharts M).strCarrier [true, false]) (capMidTF (q := q)) := by
  unfold capMidTF capStr
  exact appendRightMap_hom (dualLegCharts M) [true] _
    (appendLeftMap_hom (dualLegCharts M) [false] _ (legCap_homK' M))

/-- **The vector of a coordinate from the letters of the dual leg is a map of carriers**, from the string
`F_b F_{!b}` to `Vᵛ V`. -/
theorem loopVecK'_hom (b : Bool) :
    CodeFamily.Carrier.Hom (wordCarrier M d (loopWord b)) ((dualLegCharts M).strCarrier [true, false])
      (loopVecK' M d b) := by
  have hw : wordCarrier M d (loopWord b) =
      (fineCarrier M d b).tensor ((fineCarrier M d (!b)).tensor (CodeFamily.Carrier.unitC (shoreFamily M))) := by
    simp only [loopWord, wordCarrier, objLetterCarrier, Bool.false_eq_true, ite_false]
  rw [hw]
  have h1 : CodeFamily.Carrier.Hom ((fineCarrier M d b).tensor ((fineCarrier M d (!b)).tensor
        (CodeFamily.Carrier.unitC (shoreFamily M)))) ((fineCarrier M d b).tensor (fineCarrier M d (!b)))
      ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (fineWire d (!b))) :=
    (CodeFamily.Carrier.Hom.id (fineCarrier M d b)).kron (CodeFamily.Carrier.hom_rightUnitor (fineCarrier M d (!b)))
  have h2 := (jmathLeg_homK' M d b).kron (jmathLeg_homK' M d (!b))
  have h3 : CodeFamily.Carrier.Hom (((dualLegCharts M).strCarrier [true, false]).tensor
        ((dualLegCharts M).strCarrier [true, false]))
      ((dualLegCharts M).strCarrier [true, false, true, false]) (appendTF (q := q)) :=
    appendMat_hom (dualLegCharts M) [true, false] [true, false]
  have h4 := capMidTF_homK' M
  unfold loopVecK'
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

/-- **The entries of the vector of a coordinate from the letters of the dual leg are those of the conjugate hat**:
`(i, j) ↦ conj ŵ(i, j)`. -/
theorem loopVecK'_apply (b : Bool) (w : strType q [true, false]) (z : stringWire d (loopWord b)) :
    loopVecK' M d b w z = star (loopHat d b z w.1 w.2.1) := by
  obtain ⟨i, j, u⟩ := w
  obtain ⟨ψ, φ, v⟩ := z
  have hcap : capMidTF (q := q) = ∑ c : Fin q, funMat (Corner.capIns (q := q) [true] [false] false c) :=
    Corner.capStr_eq_sum M [true] [false] false
  have hB : ∀ (K : Matrix (strType q [true, false] × strType q [true, false])
      (fineWire d b × (fineWire d (!b) × Unit)) ℂ) (z : strType q [true, false, true, false])
      (x : fineWire d b × (fineWire d (!b) × Unit)),
      (appendTF (q := q) * K) z x = K (strAppendEquiv (q := q) [true, false] [true, false] z) x := by
    intro K z x
    simp only [appendTF, appendMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hA : ∀ (y : strType q [true, false] × strType q [true, false]),
      ((classLegK' M d b ⊗ₖ classLegK' M d (!b)) *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (fineWire d (!b)))) y
          (ψ, φ, v) = classLegK' M d b y.1 ψ * classLegK' M d (!b) y.2 φ := by
    intro y
    rw [Matrix.mul_apply, Finset.sum_eq_single (ψ, φ)]
    · simp [Matrix.kroneckerMap_apply, CodeFamily.Carrier.rightUnitorMat]
    · rintro ⟨ψ', φ'⟩ - hne
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, CodeFamily.Carrier.rightUnitorMat, Matrix.of_apply]
      by_cases h1 : ψ' = ψ
      · subst h1
        have h2 : φ' ≠ φ := fun h => hne (by rw [h])
        simp [h2, Ne.symm h2]
      · simp [h1]
    · simp
  have e : star (loopHat d b (ψ, φ, v) i j) =
      ∑ c : Fin q, classLegK' M d b (i, c, ()) ψ * classLegK' M d (!b) (c, j, ()) φ := by
    simp only [loopHat, Matrix.mul_apply, star_sum, star_mul', ← classDiag_eq_fineCornerOf M d, classDiag_star_apply,
      classLegK', Matrix.of_apply, mul_comm]
  rw [e, loopVecK', Matrix.mul_assoc, Matrix.mul_assoc, hcap, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  erw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (Corner.capIns (q := q) [true] [false] false c (i, j, u))]
  · erw [funMat_apply, if_pos rfl, one_mul, hB, hA]
    rfl
  · intro z _ hz
    erw [funMat_apply, if_neg hz, zero_mul]
  · simp

/-- **The cap of `V` with the first letter of `Vᵛ V` is natural**: `V ⊗ (Vᵛ V) → V`. -/
theorem capRight_homK' :
    CodeFamily.Carrier.Hom (((dualLegCharts M).strCarrier [false]).tensor ((dualLegCharts M).strCarrier [true, false]))
      ((dualLegCharts M).strCarrier [false]) (capRight (q := q)) := by
  have h1 := appendMat_hom (dualLegCharts M) [false] [true, false]
  have h2 := (appendMat_hom (dualLegCharts M) [false, true] [false]).adjoint
  have h3 := (legCap_homK' M).kron (CodeFamily.Carrier.Hom.id ((dualLegCharts M).strCarrier [false]))
  have h4 := CodeFamily.Carrier.hom_unitor ((dualLegCharts M).strCarrier [false])
  unfold capRight
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

/-- **The cap of the second letter of `Vᵛ V` with `Vᵛ` is natural**: `(Vᵛ V) ⊗ Vᵛ → Vᵛ`. -/
theorem capLeft_homK' :
    CodeFamily.Carrier.Hom (((dualLegCharts M).strCarrier [true, false]).tensor ((dualLegCharts M).strCarrier [true]))
      ((dualLegCharts M).strCarrier [true]) (capLeft (q := q)) := by
  have h1 := appendMat_hom (dualLegCharts M) [true, false] [true]
  have h2 := (appendMat_hom (dualLegCharts M) [true] [false, true]).adjoint
  have h3 := (CodeFamily.Carrier.Hom.id ((dualLegCharts M).strCarrier [true])).kron (legCap_homK' M)
  have h4 := CodeFamily.Carrier.hom_rightUnitor ((dualLegCharts M).strCarrier [true])
  unfold capLeft
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

/-- **A coordinate of `𝖢` acting on `V` from the right of the string**: `v ⊗ w ↦ ŵ̄ᵀ v`. -/
def loopActVK' (b : Bool) : Matrix (strType q [false]) (strType q [false] × stringWire d (loopWord b)) ℂ :=
  capRight (q := q) * ((1 : Matrix (strType q [false]) (strType q [false]) ℂ) ⊗ₖ loopVecK' M d b)

/-- **A coordinate of `𝖢` acting on `Vᵛ` from the left of the string**: `w ⊗ e ↦ ŵ̄ e`. -/
def loopActHK' (b : Bool) : Matrix (strType q [true]) (stringWire d (loopWord b) × strType q [true]) ℂ :=
  capLeft (q := q) * (loopVecK' M d b ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ))

theorem loopActVK'_hom (b : Bool) :
    CodeFamily.Carrier.Hom (((dualLegCharts M).strCarrier [false]).tensor (wordCarrier M d (loopWord b)))
      ((dualLegCharts M).strCarrier [false]) (loopActVK' M d b) :=
  ((CodeFamily.Carrier.Hom.id _).kron (loopVecK'_hom M d b)).comp (capRight_homK' M)

theorem loopActHK'_hom (b : Bool) :
    CodeFamily.Carrier.Hom ((wordCarrier M d (loopWord b)).tensor ((dualLegCharts M).strCarrier [true]))
      ((dualLegCharts M).strCarrier [true]) (loopActHK' M d b) :=
  ((loopVecK'_hom M d b).kron (CodeFamily.Carrier.Hom.id _)).comp (capLeft_homK' M)

theorem loopActVK'_apply (b : Bool) (o : strType q [false]) (c : strType q [false]) (z : stringWire d (loopWord b)) :
    loopActVK' M d b o (c, z) = star (loopHat d b z c.1 o.1) := by
  rw [loopActVK', Matrix.mul_apply, Finset.sum_eq_single
    ((c, ((c.1, (o.1, ())) : strType q [true, false])) : strType q [false] × strType q [true, false])]
  · rw [capRight_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, if_pos ⟨rfl, rfl⟩, if_pos rfl, one_mul, one_mul,
      loopVecK'_apply]
  · rintro ⟨c', w⟩ _ hne
    rw [capRight_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : c'.1 = w.1 ∧ w.2.1 = o.1
    · by_cases h2 : c' = c
      · exfalso; apply hne
        subst h2
        obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨w₁, w₂, u⟩ := w
        simp only at h1a h1b
        subst h1a; subst h1b; rfl
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp
  · simp

theorem loopActHK'_apply (b : Bool) (o : strType q [true]) (z : stringWire d (loopWord b)) (y : strType q [true]) :
    loopActHK' M d b o (z, y) = star (loopHat d b z o.1 y.1) := by
  rw [loopActHK', Matrix.mul_apply, Finset.sum_eq_single
    ((((o.1, (y.1, ())) : strType q [true, false]), y) : strType q [true, false] × strType q [true])]
  · rw [capLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, if_pos ⟨rfl, rfl⟩, if_pos rfl, one_mul, mul_one,
      loopVecK'_apply]
  · rintro ⟨w, y'⟩ _ hne
    rw [capLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : w.1 = o.1 ∧ w.2.1 = y'.1
    · by_cases h2 : y' = y
      · exfalso; apply hne
        subst h2
        obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨w₁, w₂, u⟩ := w
        simp only at h1a h1b
        subst h1a; subst h1b; rfl
      · have h2' : y ≠ y' := fun h => h2 h.symm
        simp [h2, h2']
    · rw [if_neg h1]; simp
  · simp

/-- The regrouping along the splitting of `𝖢 𝖢` is natural for the charts of the dual leg. -/
theorem pairRegroup_homK' (b : Bool) :
    CodeFamily.Carrier.Hom ((((dualLegCharts M).strCarrier [false]).tensor (wordCarrier M d (pairWord b))).tensor
        ((dualLegCharts M).strCarrier [true]))
      ((((dualLegCharts M).strCarrier [false]).tensor (wordCarrier M d (loopWord b))).tensor
        ((wordCarrier M d (loopWord b)).tensor ((dualLegCharts M).strCarrier [true])))
      (pairRegroup M d b) := by
  have h1 := ((CodeFamily.Carrier.Hom.id ((dualLegCharts M).strCarrier [false])).kron (pairSplitMat_hom M d b)).kron
    (CodeFamily.Carrier.Hom.id ((dualLegCharts M).strCarrier [true]))
  have h2 := (CodeFamily.Carrier.Hom.assoc ((dualLegCharts M).strCarrier [false]) (wordCarrier M d (loopWord b))
    (wordCarrier M d (loopWord b))).kron (CodeFamily.Carrier.Hom.id ((dualLegCharts M).strCarrier [true]))
  have h3 := (CodeFamily.Carrier.Hom.assoc (((dualLegCharts M).strCarrier [false]).tensor
    (wordCarrier M d (loopWord b))) (wordCarrier M d (loopWord b)) ((dualLegCharts M).strCarrier [true])).adjoint
  unfold pairRegroup
  simp only [Matrix.mul_assoc]
  exact (h1.comp h2).comp h3

/-- **A pair of coordinates of `𝖢` acting on `V Vᵛ`, the string `V 𝖢 𝖢 Vᵛ`**: the first by `ŵ̄₁ᵀ` on `V`, the second
by `ŵ̄₂` on `Vᵛ`. -/
def pairAct0K' (b : Bool) : Matrix (strType q [false] × strType q [true])
    ((strType q [false] × stringWire d (pairWord b)) × strType q [true]) ℂ :=
  (loopActVK' M d b ⊗ₖ loopActHK' M d b) * pairRegroup M d b

theorem pairAct0K'_hom (b : Bool) :
    CodeFamily.Carrier.Hom ((((dualLegCharts M).strCarrier [false]).tensor (wordCarrier M d (pairWord b))).tensor
        ((dualLegCharts M).strCarrier [true]))
      (((dualLegCharts M).strCarrier [false]).tensor ((dualLegCharts M).strCarrier [true])) (pairAct0K' M d b) :=
  (pairRegroup_homK' M d b).comp ((loopActVK'_hom M d b).kron (loopActHK'_hom M d b))

theorem pairAct0K'_apply (b : Bool) (o : strType q [false] × strType q [true])
    (x : (strType q [false] × stringWire d (pairWord b)) × strType q [true]) :
    pairAct0K' M d b o x = star (loopHat d b (pairSplit d b x.1.2).1 x.1.1.1 o.1.1) *
      star (loopHat d b (pairSplit d b x.1.2).2 o.2.1 x.2.1) := by
  rw [pairAct0K', Matrix.mul_apply, Finset.sum_eq_single
    ((x.1.1, (pairSplit d b x.1.2).1), ((pairSplit d b x.1.2).2, x.2))]
  · rw [pairRegroup_apply, if_pos rfl, mul_one, Matrix.kroneckerMap_apply, loopActVK'_apply, loopActHK'_apply]
  · intro r _ hr
    rw [pairRegroup_apply, if_neg hr, mul_zero]
  · simp

end Loops

section Cut

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The pairs act on `(𝒪 ⊗ V) ⊗ 𝖢𝖢 ⊗ Vᵛ`**, the lists of `V` kept: `ŵ̄₁ᵀ` on `V`, `ŵ̄₂` on `Vᵛ`. -/
def conjHatPairV (b : Bool) :
    Matrix ((G × strType q [false]) × strType q [true])
      (((G × strType q [false]) × stringWire d (pairWord b)) × strType q [true]) ℂ :=
  Matrix.of fun o i => (if o.1.1 = i.1.1.1 then (1 : ℂ) else 0) *
    (star (loopHat d b (pairSplit d b i.1.2).1 i.1.1.2.1 o.1.2.1) *
      star (loopHat d b (pairSplit d b i.1.2).2 o.2.1 i.2.1))

/-- **The action beside the lists is the bare action on `V ⊗ 𝖢𝖢 ⊗ Vᵛ`**, regrouped. -/
theorem conjHatPairV_eq (b : Bool) :
    conjHatPairV M d b =
      CodeFamily.Carrier.assocMat G (strType q [false]) (strType q [true]) *
        ((1 : Matrix G G ℂ) ⊗ₖ pairAct0K' M d b) *
        (CodeFamily.Carrier.assocMat G (strType q [false] × stringWire d (pairWord b)) (strType q [true]))ᴴ *
        ((CodeFamily.Carrier.assocMat G (strType q [false]) (stringWire d (pairWord b)))ᴴ ⊗ₖ
          (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) := by
  ext ⟨⟨g, c⟩, m⟩ ⟨⟨⟨g₁, c₁⟩, w⟩, m₂⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, CodeFamily.Carrier.assocMat_mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, CodeFamily.Carrier.assocMat, Matrix.of_apply, apply_ite star, star_one, star_zero,
    Prod.mk.injEq, ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, pairAct0K'_apply,
    conjHatPairV]

/-- **The action beside the lists is natural for the coarse codes.** -/
theorem conjHatPairV_hom (b : Bool) :
    CodeFamily.Carrier.Hom
      ((((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
        ((dualLegCharts M).strCarrier [false])).tensor (wordCarrier M d (pairWord b))).tensor
        ((dualLegCharts M).strCarrier [true]))
      (((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
        ((dualLegCharts M).strCarrier [false])).tensor ((dualLegCharts M).strCarrier [true])) (conjHatPairV M d b) := by
  have h1 := (CodeFamily.Carrier.Hom.assoc (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)
    ((dualLegCharts M).strCarrier [false]) (wordCarrier M d (pairWord b))).adjoint.kron
      (CodeFamily.Carrier.Hom.id ((dualLegCharts M).strCarrier [true]))
  have h2 := (CodeFamily.Carrier.Hom.assoc (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)
    (((dualLegCharts M).strCarrier [false]).tensor (wordCarrier M d (pairWord b)))
    ((dualLegCharts M).strCarrier [true])).adjoint
  have h3 := (CodeFamily.Carrier.Hom.id (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)).kron
    (pairAct0K'_hom M d b)
  have h4 := CodeFamily.Carrier.Hom.assoc (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)
    ((dualLegCharts M).strCarrier [false]) ((dualLegCharts M).strCarrier [true])
  rw [conjHatPairV_eq]
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

/-- **A pair acts on `(𝒪 ⊗ V) ⊗ (𝒪 ⊗ Vᵛ)`** (Lemma 15.68 for `J′`): a coordinate `w₁ ⊗ w₂` of the string of the pairs
acts by `ŵ̄₁ᵀ` on the letter `V` and by `ŵ̄₂` on the letter `Vᵛ`, the lists kept. -/
def conjHatPair (b : Bool) :
    Matrix ((G × strType q [true]) × (G × strType q [false]))
      (((G × strType q [true]) × stringWire d (pairWord b)) × (G × strType q [false])) ℂ :=
  Matrix.of fun o i => ((if o.1.1 = i.1.1.1 then (1 : ℂ) else 0) * (if o.2.1 = i.2.1 then (1 : ℂ) else 0)) *
    (star (loopHat d b (pairSplit d b i.1.2).1 i.1.1.2.1 o.1.2.1) *
      star (loopHat d b (pairSplit d b i.1.2).2 o.2.2.1 i.2.2.1))

/-- **The insertion of the place beside `Vᵛ` is natural**, from `Vᵛ` to `𝒪 ⊗ Vᵛ`. -/
theorem placeInsF_hom (hpc : IsPlace M bundleSort pc) :
    CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier [false]) (legStrCar M [false])
      (vecInsL (X := strType q [false]) pc) := by
  refine hom_of_commutesPass M fun s => ?_
  rw [CodeFamily.Carrier.tensor_pass]
  exact commutesPass_vecInsL (place_transparent_tup M hpc s)

/-- **The left action `l(p_c)` on `𝒪 ⊗ Vᵛ` is the insertion of the place followed by its adjoint.** -/
theorem adjLeftF_eq_placeIns (hpc : IsPlace M bundleSort pc) :
    adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc =
      vecInsL (X := strType q [false]) pc * (vecInsL (X := strType q [false]) pc)ᴴ := by
  obtain ⟨c₀, hc⟩ := place_eq_indicator M hpc
  ext ⟨z, y⟩ ⟨x, y'⟩
  simp only [adjLeft, Matrix.kroneckerMap_apply, listLeft_bundle_apply, Matrix.one_apply, Matrix.mul_apply,
    vecInsL, Matrix.of_apply, Matrix.conjTranspose_apply, hc]
  by_cases h1 : z = c₀ <;> by_cases h2 : x = c₀ <;> by_cases h3 : y = y' <;> simp [h1, h2, h3, eq_comm]

/-- **The cut `r(p_c)` of `𝒪 ⊗ V` is natural for the coarse codes.** -/
theorem adjRightV_hom (hpc : IsPlace M bundleSort pc) :
    CodeFamily.Carrier.Hom (legStrCar M [true]) (legStrCar M [true])
      (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc) := by
  refine hom_of_commutesPass M fun c => ?_
  have k := adjRight_longStrPass (shoreKindCharts M) bundleSort ![c] [true] pc
    (transparent_of_passesTail (shoreFamily M) bundleSort ![c] pc (passesTail_place M bundleSort ![c] hpc))
  rw [longStrPass, longTailCarrier, listStrPass_one] at k
  exact commutesPass_of_reindexLabel _ k

/-- **The pairs act past the insertion of the place** beside `Vᵛ`. -/
theorem conjHatPair_placeIns (b : Bool) :
    conjHatPair M d b * ((1 : Matrix ((G × strType q [true]) × stringWire d (pairWord b))
        ((G × strType q [true]) × stringWire d (pairWord b)) ℂ) ⊗ₖ vecInsL (X := strType q [false]) pc) =
      HMul.hMul (α := Matrix ((G × strType q [true]) × (G × strType q [false]))
          ((G × strType q [true]) × strType q [false]) ℂ)
        (β := Matrix ((G × strType q [true]) × strType q [false])
          (((G × strType q [true]) × stringWire d (pairWord b)) × strType q [false]) ℂ)
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ vecInsL (X := strType q [false]) pc)
        (conjHatPairV M d b) := by
  ext ⟨⟨g, c⟩, ⟨g', m⟩⟩ ⟨⟨⟨g₁, c₁⟩, w⟩, m₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjHatPair, conjHatPairV, vecInsL, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  by_cases h1 : g = g₁
  · simp [h1, eq_comm]; ring
  · simp [h1, eq_comm]

/-- The action at the wire `V Vᵛ` with its middle at the place, read on `M′ ⊗ W ⊗ H′`. -/
abbrev conjHatPairCut (b : Bool) :
    Matrix (G × strType q [true, false])
      (((G × strType q [true]) × stringWire d (pairWord b)) × (G × strType q [false])) ℂ :=
  strConcat (shoreKindCharts M) bundleSort [true] [false] * conjHatPair M d b *
    ((adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) ⊗ₖ
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc)

/-- **Lemma 15.68 for `J′`, the pairs act on `V Vᵛ` naturally for the coarse codes**: the action with the middle of the
wire at the place, `M′ ⊗ W ⊗_𝒪 H′ → 𝒪 ⊗ V Vᵛ`, commutes with the passages of the coarse codes. -/
theorem conjHatPairCut_hom (hpc : IsPlace M bundleSort pc) (b : Bool) :
    CodeFamily.Carrier.Hom (((legStrCar M [true]).tensor (wordCarrier M d (pairWord b))).tensor (legStrCar M [false]))
      (legStrCar M [true, false]) (conjHatPairCut M d (pc := pc) b) := by
  have e : conjHatPairCut M d (pc := pc) b =
      strConcat (shoreKindCharts M) bundleSort [true] [false] *
        HMul.hMul (α := Matrix ((G × strType q [true]) × (G × strType q [false]))
            ((G × strType q [true]) × strType q [false]) ℂ)
          (β := Matrix ((G × strType q [true]) × strType q [false])
            (((G × strType q [true]) × stringWire d (pairWord b)) × strType q [false]) ℂ)
          ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ vecInsL (X := strType q [false]) pc)
          (conjHatPairV M d b) *
        ((adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
          (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) ⊗ₖ
          (vecInsL (X := strType q [false]) pc)ᴴ) := by
    unfold conjHatPairCut
    rw [adjLeftF_eq_placeIns M hpc, ← conjHatPair_placeIns]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h1 := ((adjRightV_hom M hpc).kron (CodeFamily.Carrier.Hom.id (wordCarrier M d (pairWord b)))).kron
    (placeInsF_hom M hpc).adjoint
  have h2 := conjHatPairV_hom M d b
  have h3 := (CodeFamily.Carrier.Hom.id (legStrCar M [true])).kron (placeInsF_hom M hpc)
  have h4 := strConcatTo_hom M [true] [false] [true, false] rfl
  rw [e]
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

end Cut

end SymPlGH.Paper.Section15Steps
