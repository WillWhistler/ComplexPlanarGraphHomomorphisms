module

public import SymPlGH.Paper.Section15StepsLiftsRealisableProjectionsProduct
public import SymPlGH.Paper.Section15StepsLiftsLetterPaddings

/-!
# Section 15.11, Lemma 15.47: the lifted product read through the realisations is realisable

With the charts of the charged supports, every factor of
`ρ μ^♮ ρ_{PP}^* = λ₀⁻¹ J S_host^* S_host (1 ⊗ μ ⊗ 1) J'^*` (`letterProduct_eq`) is realisable: the readout `J` of the
letter, the host sandwich, the product `μ` of the fine wire (the adjoint of its COPY), and the readout `J'` of the
juxtaposition, a planar composite of the concatenation, `J ⊗ J`, `Ω` and the passage of the letter through the
host.

* `stringWC_nil`, `stringWC_cons`: the chart of a string is the product of the charts of its letters.
* `fineCopy_realisable`, `strMul_realisable`: the COPY of the fine wire and the product of the string `l l`.
* `stringPair_split_realisable`: `W W → W ⊗ W` for the string of two letters.
* `juxtSplit_realisable`, `letterPairReadout_realisable`.
* `realisedProduct_letter_realisable`: **`ρ μ^♮ ρ_{PP}^*` is realisable** (Lemma 15.47, proof of (15.umult)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)

local notation "LP" => FramedCyclicPresentation.localPalette D period

/-- The chart of the empty string is the empty wire. -/
theorem stringWC_nil : stringWC M (d := d) [] = emptyWord (R := LP) := by
  unfold stringWC emptyWord
  congr 1
  funext i; exact i.elim0

/-- **The chart of a string is the product of the charts of its letters.** -/
theorem stringWC_cons (l : FineLetter) (L : List FineLetter) :
    stringWC M (d := d) (l :: L) = (fineWordAt M d l.1).tensor (stringWC M (d := d) L) := by
  unfold stringWC WordChart.tensor fineWordAt
  congr 1
  exact (SymPlGH.finAppend_zero_zero _ _).symm

include xfer in
/-- **The COPY of the fine wire of a side is realisable**, `e_x ↦ e_x ⊗ e_x` (transferred from the fine palette). -/
theorem fineCopy_realisable (b : Bool) :
    (fineWordAt M d b).Realisable ((fineWordAt M d b).tensor (fineWordAt M d b)) coordinateCopy := by
  have h := d.F.copy b
  rw [SymPlGH.finAppend_zero_zero] at h
  have h' := fineToLocal_zero xfer h
  show coordinateCopy ∈ (LP).currentCodeMapBank _ _ _ (Fin.append 0 0) _ _
  rw [SymPlGH.finAppend_zero_zero]
  exact h'

include xfer conj keep in
/-- **The product of the string of two letters `l l` is realisable**, `W W → W`: the adjoint of the COPY. -/
theorem strMul_realisable (b : Bool) :
    (stringWC M (d := d) [(b, false), (b, false)]).Realisable (stringWC M (d := d) [(b, false)]) (strMul d b) := by
  rw [stringWC_cons, stringWC_cons, stringWC_nil]
  have hF := fineWordAt_wire M xfer (d := d) b
  have u1 := hF.tensor hF.unitRight_symm
  have cA := (fineCopy_realisable M xfer d b).adjoint C conj keep
  have u2 := hF.unitRight C conj keep
  refine ((u1.comp cA).comp u2).of_eq ?_
  ext ⟨x, ⟨⟩⟩ ⟨y₁, y₂, ⟨⟩⟩
  show _ = (if x = y₁ ∧ x = y₂ then (1 : ℂ) else 0)
  simp [ coordRelabel_apply, coordinateCopy, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  simp only [Equiv.refl_apply, Matrix.of_apply, ite_true]
  by_cases h1 : y₁ = x
  · subst h1
    by_cases h2 : y₂ = y₁
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

include xfer conj keep in
/-- **The string of two letters is the two strings of one letter side by side**, `W W → W ⊗ W`. -/
theorem stringPair_split_realisable (b : Bool) :
    (stringWC M (d := d) [(b, false), (b, false)]).Realisable
      ((stringWC M (d := d) [(b, false)]).tensor (stringWC M (d := d) [(b, false)]))
      (coordRelabel (stringAppendEquiv d [(b, false)] [(b, false)]).symm) := by
  rw [stringWC_cons, stringWC_cons, stringWC_nil]
  have hF := fineWordAt_wire M xfer (d := d) b
  have hFE := hF.unitRight_symm.comp (hF.unitRight C conj keep)
  have u1 := hF.tensor hF.unitRight_symm
  have u2 := (hF.unitRight C conj keep).tensor hF
  have u3 := hFE.tensor (hF.unitRight C conj keep)
  refine ((u1.comp u2).comp u3).of_eq ?_
  ext ⟨⟨x₁, ⟨⟩⟩, ⟨x₂, ⟨⟩⟩⟩ ⟨y₁, y₂, ⟨⟩⟩
  show _ = (if ((x₁, (x₂, ())) : fineWire d b × (fineWire d b × Unit)) = (y₁, (y₂, ())) then (1 : ℂ) else 0)
  simp [coordRelabel_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;> simp [h1, h2]

section Split

variable {Hh Mm W W₁ W₂ : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm] [Fintype W]
  [DecidableEq W] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]

/-- **The readout of a juxtaposition, as a planar composite, is realisable**: `j(F₂)` is `W W → W ⊗ W` on the
string, regrouped, then `1 ⊗ F₂`, regrouped. -/
theorem juxtSplit_realisable {Hc : WordChart LP Hh} {Mc : WordChart LP Mm} {Wc : WordChart LP W}
    {W1c : WordChart LP W₁} {W2c : WordChart LP W₂} (hH : Hc.Realisable Hc 1) (hM : Mc.Realisable Mc 1)
    (hW1 : W1c.Realisable W1c 1) (hW2 : W2c.Realisable W2c 1) (e : W ≃ W₁ × W₂)
    (he : Wc.Realisable (W1c.tensor W2c) (coordRelabel e.symm))
    (F₂ : Matrix (Mm × (Hh × (W₂ × Mm))) (W₂ × Mm) ℂ)
    (hF : (W2c.tensor Mc).Realisable (Mc.tensor (Hc.tensor (W2c.tensor Mc))) F₂) :
    (Hc.tensor (Wc.tensor Mc)).Realisable ((Hc.tensor (W1c.tensor Mc)).tensor (Hc.tensor (W2c.tensor Mc)))
      (juxtSplit F₂ e) := by
  have hZ := Realisable.one_tensor_one hH (Realisable.one_tensor_one hW2 hM)
  have hW1M := Realisable.one_tensor_one hW1 hM
  have s1 := hH.tensor (he.tensor hM)
  have s2 := hH.tensor (Realisable.assocR hW1 hW2 hM)
  have s3 := hH.tensor (hW1.tensor hF)
  have s4 := hH.tensor (Realisable.assocL hW1 hM hZ)
  have s5 := Realisable.assocL hH hW1M hZ
  refine ((((s1.comp s2).comp s3).comp s4).comp s5).of_eq ?_
  ext ⟨⟨h₁, w₁, m₁⟩, ⟨h₂, w₂, m₂⟩⟩ ⟨h, w, m⟩
  simp only [juxtSplit, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    coordRelabel_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_apply_eq,
    Prod.mk.injEq, ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  rw [Finset.sum_eq_single h (fun x _ hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [hx]) (by simp)]
  rw [Finset.sum_eq_single (e w).1 (fun x _ hx => Finset.sum_eq_zero fun y _ => by
      rw [ite_eq_right (fun h' => hx (by rw [← h']))]) (by simp)]
  rw [Finset.sum_eq_single (e w).2 (fun y _ hy => by rw [ite_eq_right (fun h' => hy (by rw [← h']))]) (by simp)]
  simp

end Split

section Readouts

variable {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer roots conj keep in
/-- **The readout `J' = ε (J ⊗ J) j(F')` of the juxtaposition of two letters is realisable**, from `H ⊗ W W ⊗ M` to
`𝒩 ⊗ (Vᵛ V Vᵛ V)²`. -/
theorem letterPairReadout_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool) :
    (((LC).tensor (Ls [false])).tensor ((stringWC M (d := d) [(b, false), (b, false)]).tensor
      ((LC).tensor (Ls [true])))).Realisable ((LC).tensor (Ls (realPow 1 ++ realPow 1)))
      (letterPairReadout M d sort pc (FP := FP) b) := by
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hX := letter_wire M xfer (d := d) b
  have hunit := unitRealisable_kinds M xfer roots sort
  have hconc := concatsRealisable_kinds M xfer roots conj keep sort positive
  have hΩ := capVec_realisable M xfer conj keep sort hunit hconc positive pc
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
  have hD := liftHostPass_realisable M xfer conj keep sort hconc positive (pc := pc) hX
    (cX := fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [(b, false)])
    (cutStringThrough_single_realisable M xfer roots conj keep d sort positive hpc (FP := FP) b [])
  have hF := hostSplitMap_realisable C conj keep hH hX hM _ _ hΩ hD
  have js := juxtSplit_realisable hH hM hX hX (stringAppendEquiv d [(b, false)] [(b, false)])
    (stringPair_split_realisable M xfer conj keep d b) _ hF
  have hJ := letterString_realisable M xfer roots conj keep d sort positive hpc b
  have jj := hJ.tensor hJ
  have cc := hconc (realPow 1) (realPow 1)
  refine ((js.comp jj).comp cc).of_eq ?_
  unfold letterPairReadout
  rfl


include xfer roots conj keep in
/-- **Lemma 15.47, proof of (15.umult): the lifted product read through the realisations is realisable.** For the lift
`P` of the string of one letter `(b, false)` at a place, read out by `ρ = J_{[l]} A`, the lifted product `μ^♮` read
through the identification `U` of the lift of `l l` with `P ⊗_𝒩 P`: `ρ μ^♮ ρ_{PP}^*` is realisable from
`𝒩 ⊗ (Vᵛ V Vᵛ V)²` to `𝒩 ⊗ Vᵛ V Vᵛ V`. -/
theorem realisedProduct_letter_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U) (hμ : IsLiftOf P2 Pw (strMul d b) μl) :
    (K).Realisable sort (realPow 1 ++ realPow 1) (realPow 1)
      (letterString M d sort pc (b, false) * liftEncoding Pw * μl *
        (realProd (Pw := Pw) (P2 := P2) (letterString M d sort pc (b, false) * liftEncoding Pw) U)ᴴ) := by
  obtain ⟨hP, hPh, hQ, lam, hlam, hgram, t, ht⟩ := place_leg_facts M sort hpc
  have ht0 : t⁻¹ ≠ 0 := by
    refine inv_ne_zero fun h => hlam ?_
    rw [← ht, h, map_zero]
  have hti : D.presentation.field.complexEmbedding t⁻¹ = lam⁻¹ := by rw [map_inv₀, ht]
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hX := letter_wire M xfer (d := d) b
  have hunit := unitRealisable_kinds M xfer roots sort
  have hconc := concatsRealisable_kinds M xfer roots conj keep sort positive
  have hS := hostSandwich_realisable M xfer conj keep sort hunit hconc positive hX
    (cX := fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [(b, false)])
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
    (cutStringThrough_single_realisable M xfer roots conj keep d sort positive hpc (FP := FP) b [])
  have hJ := letterString_realisable M xfer roots conj keep d sort positive hpc b
  have hJ' := (letterPairReadout_realisable M xfer roots conj keep d sort positive hpc (FP := FP) b).adjoint C conj keep
  have hm := hH.tensor ((strMul_realisable M xfer conj keep d b).tensor hM)
  have h := (((((hJ'.comp hm).comp hS).comp (hS.adjoint C conj keep)).comp hJ).smul ht0)
  rw [hti] at h
  refine h.of_eq ?_
  rw [letterProduct_eq hpc b Pw P2 U μl hprod hμ lam hlam hgram]
  simp only [Matrix.mul_assoc]

include xfer roots conj keep in
/-- **The same, in the form of the readouts of the strings**: `ρ = J_{[l]} A` with `J` the readouts built letter
by letter, at any scale of the empty string. -/
theorem realisedProduct_readout_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (lam : ℂ)
    (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U) (hμ : IsLiftOf P2 Pw (strMul d b) μl) :
    (K).Realisable sort (realPow 1 ++ realPow 1) (realPow 1)
      (realOfString (stringJ M d sort pc FP lam) Pw * μl *
        (realProd (Pw := Pw) (P2 := P2) (realOfString (stringJ M d sort pc FP lam) Pw) U)ᴴ) :=
  realisedProduct_letter_realisable M xfer roots conj keep d sort positive hpc b Pw P2 U μl hprod hμ

end Readouts

end SymPlGH.Paper.Section15Steps
