module

public import SymPlGH.Paper.Section15DualLegConjHatHom
public import SymPlGH.Paper.Section15DualLegShoreCharts
public import SymPlGH.Paper.Section15DualLegLetterLegs
public import SymPlGH.Paper.Section15StepsDoubledChartLegs
public import SymPlGH.Paper.Section15BundlesLabelsActStringRealisable
public import SymPlGH.Paper.Section15SecondWireConjString

/-!
# Lemma 15.68 for `J′ = J̄`: the conjugate hats act on `V Vᵛ` realisably

Lemma 15.68 (the structure `J′`, the action on `V Vᵛ`), Lemma 15.17(a), Lemma 15.46.

At the charts `K′ = dualLegCharts M` of the shore with the dual leg in the place of the leg, the vector of a coordinate
`w` of `𝖢` built from the letters `ȷ′` of the dual leg and the cap of the two middle letters is the conjugate hat
(`loopVecK'`); the letters `ȷ′`, the juxtaposition and the caps of `K′` are realisable, so is this vector. With the
caps of `V` and `Vᵛ` it gives the actions `V ⊗ 𝖢 → V` and `𝖢 ⊗ Vᵛ → Vᵛ` (`loopActVK'`, `loopActHK'`), realisable;
so is the action of a pair of coordinates on `V 𝖢 𝖢 Vᵛ` (`pairAct0K'`) and on `(𝒪 ⊗ V) ⊗ 𝖢 𝖢 ⊗ Vᵛ` beside the
lists (`conjHatPairV`).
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
open WordChart
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Relabel

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem sw_coordRelabel_adj (e : Y ≃ X) : (coordRelabel e)ᴴ = coordRelabel e.symm := by
  ext x y
  simp only [Matrix.conjTranspose_apply, coordRelabel_apply, star_ite, star_one, star_zero]
  by_cases h : e y = x
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; exact h (by rw [← h', Equiv.apply_symm_apply])

theorem sw_appendMat_eq {q : ℕ} (S S' : List Bool) :
    appendMat (q := q) S S' = coordRelabel (strAppendEquiv (q := q) S S') := by
  ext y x
  rw [coordRelabel_apply]
  rfl

theorem sw_leftUnitor_eq : CodeFamily.Carrier.leftUnitorMat Y = coordRelabel (Equiv.punitProd Y).symm := by
  ext y p
  simp only [CodeFamily.Carrier.leftUnitorMat, Matrix.of_apply, coordRelabel_apply]
  obtain ⟨u, y'⟩ := p
  by_cases h : y' = y
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; exact h (congrArg Prod.snd h').symm

theorem sw_rightUnitor_eq : CodeFamily.Carrier.rightUnitorMat Y = coordRelabel (Equiv.prodPUnit Y).symm := by
  ext y p
  simp only [CodeFamily.Carrier.rightUnitorMat, Matrix.of_apply, coordRelabel_apply]
  obtain ⟨y', u⟩ := p
  by_cases h : y' = y
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; exact h (congrArg Prod.fst h').symm

theorem sw_assocMat_eq {Z : Type} [Fintype Z] [DecidableEq Z] :
    CodeFamily.Carrier.assocMat X Y Z = coordRelabel (Equiv.prodAssoc X Y Z) := by
  ext ⟨⟨x, y⟩, z⟩ ⟨x', y', z'⟩
  simp only [coordRelabel_apply, Equiv.prodAssoc_apply, CodeFamily.Carrier.assocMat, Matrix.of_apply, Prod.mk.injEq]

end Relabel

section Hats

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "Ks" => KindCharts.legString (dualLegCharts M)

include conj keep positive in
/-- **The cap of `V` with the first letter of `Vᵛ V` is realisable**, at the charts `K′`. -/
theorem capRight_realisableK' :
    ((Ks [false]).tensor (Ks [true, false])).Realisable (Ks [false]) (capRight (q := q)) := by
  have s2 := legString_join_realisableK' M positive [false] [true, false]
  have s3 := legString_split_realisableK' M positive [false, true] [false]
  have s4 := (legStringCap_realisableK' M conj keep C positive false).tensor (legString_wireK' M C positive [false])
  have s5 := (legString_wireK' M C positive [false]).unitLeft_symm
  refine (((s2.comp s3).comp s4).comp s5).of_eq ?_
  unfold capRight capVecFT appF_TF appFT_F
  rw [sw_appendMat_eq, sw_appendMat_eq, sw_coordRelabel_adj, sw_leftUnitor_eq]
  simp only [Matrix.mul_assoc]
  rfl

include conj keep positive in
/-- **The cap of the second letter of `Vᵛ V` with `Vᵛ` is realisable**, at the charts `K′`. -/
theorem capLeft_realisableK' :
    ((Ks [true, false]).tensor (Ks [true])).Realisable (Ks [true]) (capLeft (q := q)) := by
  have s2 := legString_join_realisableK' M positive [true, false] [true]
  have s3 := legString_split_realisableK' M positive [true] [false, true]
  have s4 := (legString_wireK' M C positive [true]).tensor (legStringCap_realisableK' M conj keep C positive false)
  have s5 := (legString_wireK' M C positive [true]).unitRight_symm
  refine (((s2.comp s3).comp s4).comp s5).of_eq ?_
  unfold capLeft capVecFT appTF_T appT_FT
  rw [sw_appendMat_eq, sw_appendMat_eq, sw_coordRelabel_adj, sw_rightUnitor_eq]
  simp only [Matrix.mul_assoc]
  rfl

include conj keep positive in
/-- **The cap of the two middle letters is realisable** at the charts `K′`. -/
theorem capMidTF_realisableK' :
    (Ks [true, false, true, false]).Realisable (Ks [true, false]) (capMidTF (q := q)) := by
  have hL : (Ks [false, true]).Realisable (Ks []) (legCapVec q) :=
    legStringCap_realisableK' M conj keep C positive false
  have hLt := hL.tensor (legString_wireK' M C positive [false])
  have sp2 := legString_split_realisableK' M positive [false, true] [false]
  have jn2 := legString_join_realisableK' M positive [] [false]
  have inner := (sp2.comp hLt).comp jn2
  have sp1 := legString_split_realisableK' M positive [true] [false, true, false]
  have jn1 := legString_join_realisableK' M positive [true] [false]
  have outer := (sp1.comp ((legString_wireK' M C positive [true]).tensor inner)).comp jn1
  refine outer.of_eq ?_
  have hsub : ∀ {Y Z Z' Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Z']
      [DecidableEq Z'] [Fintype Y'] [DecidableEq Y'] (A : Matrix Z Z' ℂ) (e : Y ≃ Z) (f : Y' ≃ Z'),
      A.submatrix e f = coordRelabel e * A * coordRelabel f.symm := by
    intro Y Z Z' Y' _ _ _ _ _ _ _ _ A e f
    rw [coordRelabel_mul, mul_coordRelabel, Equiv.symm_symm, Matrix.submatrix_submatrix]
    rfl
  unfold capMidTF capStr appendRightMap appendLeftMap
  rw [hsub, hsub]
  simp only [Matrix.mul_assoc]
  rfl

include positive in
/-- **The juxtaposition of two copies of `Vᵛ V` is realisable** at the charts `K′`. -/
theorem appendTF_realisableK' :
    ((Ks [true, false]).tensor (Ks [true, false])).Realisable (Ks [true, false, true, false]) (appendTF (q := q)) := by
  refine (legString_join_realisableK' M positive [true, false] [true, false]).of_eq ?_
  ext y x
  rw [coordRelabel_apply]
  rfl

theorem stringWC_loopWord (b : Bool) :
    stringWC M (d := d) (loopWord b) =
      (fineWordAt M d b).tensor ((fineWordAt M d (!b)).tensor (emptyWord (R := LP))) := by
  show stringWC M (d := d) ((b, false) :: (!b, false) :: []) = _
  rw [stringWC_cons, stringWC_cons, stringWC_nil]

include xfer roots conj keep positive in
/-- **The vector of a coordinate of `𝖢` from the letters of the dual leg is realisable**, from the string `F_b F_{!b}`
to `Vᵛ V` of the charts `K′`. -/
theorem loopVecK'_realisable (b : Bool) :
    (stringWC M (d := d) (loopWord b)).Realisable (Ks [true, false]) (loopVecK' M d b) := by
  rw [stringWC_loopWord]
  have f1 := fineWordAt_wire M xfer (d := d) b
  have f2 := fineWordAt_wire M xfer (d := d) (!b)
  have r1 := f1.tensor f2.unitRight_symm
  have j1 := jmathLeg_realisableK' M xfer conj keep d roots positive b
  have j2 := jmathLeg_realisableK' M xfer conj keep d roots positive (!b)
  rw [fineWord_eq_fineWordAt] at j1 j2
  have r2 := j1.tensor j2
  have r3 := appendTF_realisableK' M positive
  have r4 := capMidTF_realisableK' M conj keep positive
  refine (((r1.comp r2).comp r3).comp r4).of_eq ?_
  unfold loopVecK'
  rw [sw_rightUnitor_eq, jmathLegK'_eq_classLegK', jmathLegK'_eq_classLegK']
  simp only [Matrix.mul_assoc]

include xfer roots conj keep positive in
/-- **A coordinate of `𝖢` acting on `V` from the right of the string is realisable**: `V ⊗ 𝖢 → V`, `v ⊗ w ↦ ŵ̄ᵀ v`. -/
theorem loopActVK'_realisable (b : Bool) :
    ((Ks [false]).tensor (stringWC M (d := d) (loopWord b))).Realisable (Ks [false]) (loopActVK' M d b) := by
  have r1 := (legString_wireK' M C positive [false]).tensor (loopVecK'_realisable M xfer roots conj keep positive d b)
  exact (r1.comp (capRight_realisableK' M conj keep positive)).of_eq rfl

include xfer roots conj keep positive in
/-- **A coordinate of `𝖢` acting on `Vᵛ` from the left of the string is realisable**: `𝖢 ⊗ Vᵛ → Vᵛ`,
`w ⊗ e ↦ ŵ̄ e`. -/
theorem loopActHK'_realisable (b : Bool) :
    ((stringWC M (d := d) (loopWord b)).tensor (Ks [true])).Realisable (Ks [true]) (loopActHK' M d b) := by
  have r1 := (loopVecK'_realisable M xfer roots conj keep positive d b).tensor (legString_wireK' M C positive [true])
  exact (r1.comp (capLeft_realisableK' M conj keep positive)).of_eq rfl

include xfer in
/-- **The splitting of `𝖢 𝖢` into its two loops is realisable.** -/
theorem pairSplitMat_realisable (b : Bool) :
    (stringWC M (d := d) (pairWord b)).Realisable
      ((stringWC M (d := d) (loopWord b)).tensor (stringWC M (d := d) (loopWord b))) (pairSplitMat M d b) := by
  have f1 := fineWordAt_wire M xfer (d := d) b
  have f2 := fineWordAt_wire M xfer (d := d) (!b)
  have hL := stringWC_wire M xfer d (loopWord b)
  have e : (emptyWord (R := LP)).Realisable (emptyWord (R := LP)) (1 : Matrix Unit Unit ℂ) := by
    have h := stringWC_wire M xfer d []
    rwa [stringWC_nil] at h
  have hp : stringWC M (d := d) (pairWord b) =
      (fineWordAt M d b).tensor ((fineWordAt M d (!b)).tensor (stringWC M (d := d) (loopWord b))) := by
    show stringWC M (d := d) ((b, false) :: (!b, false) :: loopWord b) = _
    rw [stringWC_cons, stringWC_cons]
  rw [hp]
  have r1 := f1.tensor (f2.tensor hL.unitLeft)
  have r2 := f1.tensor (Realisable.assocL f2 e hL)
  have r3 := Realisable.assocL f1 (f2.tensor_one e) hL
  have c := (r1.comp r2).comp r3
  rw [stringWC_loopWord M d b] at c ⊢
  refine c.of_eq ?_
  unfold pairSplitMat
  rw [sw_assocMat_eq, sw_assocMat_eq, sw_leftUnitor_eq, sw_coordRelabel_adj, Equiv.symm_symm]
  simp only [Matrix.mul_assoc]

include xfer roots conj keep positive in
/-- **The regrouping along the splitting of `𝖢 𝖢` is realisable.** -/
theorem pairRegroup_realisable (b : Bool) :
    (((Ks [false]).tensor (stringWC M (d := d) (pairWord b))).tensor (Ks [true])).Realisable
      (((Ks [false]).tensor (stringWC M (d := d) (loopWord b))).tensor
        ((stringWC M (d := d) (loopWord b)).tensor (Ks [true]))) (pairRegroup M d b) := by
  have hV := legString_wireK' M C positive [false]
  have hH := legString_wireK' M C positive [true]
  have hL := stringWC_wire M xfer d (loopWord b)
  have r1 := (hV.tensor (pairSplitMat_realisable M xfer d b)).tensor hH
  have r2 := (Realisable.assocL hV hL hL).tensor hH
  have r3 := Realisable.assocR (hV.tensor_one hL) hL hH
  refine ((r1.comp r2).comp r3).of_eq ?_
  unfold pairRegroup
  rw [sw_assocMat_eq, sw_assocMat_eq, sw_coordRelabel_adj]
  simp only [Matrix.mul_assoc]

include xfer roots conj keep positive in
/-- **A pair of coordinates of `𝖢` acting on `V Vᵛ` is realisable**, from the string `V 𝖢 𝖢 Vᵛ`. -/
theorem pairAct0K'_realisable (b : Bool) :
    (((Ks [false]).tensor (stringWC M (d := d) (pairWord b))).tensor (Ks [true])).Realisable
      ((Ks [false]).tensor (Ks [true])) (pairAct0K' M d b) := by
  have r := (loopActVK'_realisable M xfer roots conj keep positive d b).tensor
    (loopActHK'_realisable M xfer roots conj keep positive d b)
  exact ((pairRegroup_realisable M xfer roots conj keep positive d b).comp r).of_eq rfl

include xfer roots conj keep positive in
/-- **The conjugate pairs acting beside the lists are realisable**: `(𝒪 ⊗ V) ⊗ 𝖢 𝖢 ⊗ Vᵛ → (𝒪 ⊗ V) ⊗ Vᵛ`. -/
theorem conjHatPairV_realisable (b : Bool) :
    (((((shoreKindCharts M).listChart bundleSort).tensor (Ks [false])).tensor
        (stringWC M (d := d) (pairWord b))).tensor (Ks [true])).Realisable
      ((((shoreKindCharts M).listChart bundleSort).tensor (Ks [false])).tensor (Ks [true])) (conjHatPairV M d b) := by
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have hV := legString_wireK' M C positive [false]
  have hH := legString_wireK' M C positive [true]
  have hW := stringWC_wire M xfer d (pairWord b)
  have r1 := (Realisable.assocR hLC hV hW).tensor hH
  have r2 := Realisable.assocR hLC (hV.tensor_one hW) hH
  have r3 := hLC.tensor (pairAct0K'_realisable M xfer roots conj keep positive d b)
  have r4 := Realisable.assocL hLC hV hH
  refine (((r1.comp r2).comp r3).comp r4).of_eq ?_
  rw [conjHatPairV_eq, sw_assocMat_eq, sw_assocMat_eq, sw_assocMat_eq, sw_coordRelabel_adj, sw_coordRelabel_adj]
  simp only [Matrix.mul_assoc]

end Hats

section Legs

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "LC" => KindCharts.listChart (shoreKindCharts M) bundleSort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer roots conj keep positive in
/-- The conjugate pairs acting beside the lists are realisable, at the charts of the shore. -/
theorem conjHatPairV_realisable_shore (b : Bool) :
    ((((LC).tensor (Ls [true])).tensor (stringWC M (d := d) (pairWord b))).tensor (Ls [false])).Realisable
      (((LC).tensor (Ls [true])).tensor (Ls [false])) (conjHatPairV M d b) :=
  conjHatPairV_realisable M xfer roots conj keep positive d b

include xfer roots positive in
/-- **The insertion of the point of the place beside `Vᵛ` is realisable**: `Vᵛ → 𝒪 ⊗ Vᵛ`, `e_m ↦ p_c ⊗ e_m`. -/
theorem vecInsLF_realisable (hpc : IsPlace M bundleSort pc) :
    (Ls [false]).Realisable ((LC).tensor (Ls [false])) (vecInsL (X := strType q [false]) pc) := by
  have h1 := legString_wire (M := M) C positive [false]
  refine (h1.unitLeft.comp ((placeState_realisable M xfer roots hpc).tensor h1)).of_eq ?_
  rw [mul_coordRelabel]
  ext o i
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, vecInsL, Matrix.of_apply, id,
    Equiv.punitProd_symm_apply]

include xfer roots conj keep positive in
/-- **The conjugate pairs after a padding are realisable** (Lemma 15.68 for `J′ = J̄`): for a realisable map
`Ψ : (𝒪 ⊗ T) ⊗ (𝒪 ⊗ V) → (𝒪 ⊗ V) ⊗ 𝖢 𝖢` landing in `M′ ⊗ 𝖢 𝖢`, `υ̌′ (Ψ ⊗ 1)` is realisable: it reads the last leg only
at the place, where the list of the last leg is the point of the place, and the pairs act on the legs beside the
list. -/
theorem secondActLegsConj_kron_realisable (hpc : IsPlace M bundleSort pc) (b : Bool) {T : List Bool}
    (Ψ : Matrix ((G × strType q [true]) × stringWire d (pairWord b)) ((G × strType q T) × (G × strType q [true])) ℂ)
    (hΨ : (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) * Ψ = Ψ)
    (hrΨ : (((LC).tensor (Ls T)).tensor ((LC).tensor (Ls [true]))).Realisable
      (((LC).tensor (Ls [true])).tensor (stringWC M (d := d) (pairWord b))) Ψ) :
    ((((LC).tensor (Ls T)).tensor ((LC).tensor (Ls [true]))).tensor ((LC).tensor (Ls [false]))).Realisable
      ((LC).tensor (Ls [true, false]))
      (secondActLegsConj M d b * (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))) := by
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have hT := hLC.tensor_one (legString_wire (M := M) C positive T)
  have hM := hLC.tensor_one (legString_wire (M := M) C positive [true])
  have h0 := legString_wire (M := M) C positive [false]
  have hI := vecInsLF_realisable M xfer roots positive hpc
  have r0 := (hT.tensor_one hM).tensor (hI.adjoint C conj keep)
  have r1 := hrΨ.tensor h0
  have r2 := conjHatPairV_realisable_shore M xfer roots conj keep positive d b
  have r3 := hM.tensor hI
  have r4 := concatsRealisable_kinds M xfer roots conj keep bundleSort positive [true] [false]
  have c1 := r0.comp r1
  have c2 := c1.comp r2
  have c3 := c2.comp r3
  have c4 := c3.comp r4
  refine c4.of_eq ?_
  rw [secondActLegsConj_cut M d hpc b Ψ hΨ, adjLeftF_eq_placeIns M hpc, oneKron_mul]
  unfold secondActLegsConj
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))
    ((1 : Matrix ((G × strType q T) × (G × strType q [true])) ((G × strType q T) × (G × strType q [true])) ℂ) ⊗ₖ
      vecInsL (X := strType q [false]) pc), kronOne_comm_oneKron Ψ (vecInsL (X := strType q [false]) pc)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (conjHatPair M d b), conjHatPair_placeIns]
  simp only [Matrix.mul_assoc]

end Legs

end SymPlGH.Paper.Section15Steps
