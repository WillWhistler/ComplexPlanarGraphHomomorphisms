module

public import SymPlGH.Paper.Section15StepsBundlesTauRealSandwich

/-!
# Section 15.11, Lemma 15.56: the passage of the further lists through the lift is a realisable unitary

Let `𝒩' = 𝒩 ⊗ ℛ` be a list algebra with further numbers and `X^♮` the lift of an object `X` of grade zero at a place
of `𝒩`, on the range of an isometry `i` with `i i^* = Π`. The passage `τ : ℛ ⊗ X^♮ → X^♮ ⊗ ℛ` of the further lists
through the lift (`longTau`) is realisable: a map between fine strings is realisable when the map between strings of
legs that it becomes between the realisations is (Section 15.11, before Lemma 15.55); the list wire `ℛ` is its own
realisation and `X^♮` has the realisation `ρ_X = J_W (1 ⊗ ι ⊗ 1) A_X` of Lemma 15.46. So `τ` is realisable when
`(ρ_X ⊗ 1) τ (1 ⊗ ρ_X^*)` is realisable from `ℛ ⊗ 𝒩 ⊗ T_X` to `𝒩 ⊗ T_X ⊗ ℛ`.

The encoding `A_X` of the lift is `V̂ i`, so `(ρ_X ⊗ 1) τ (1 ⊗ ρ_X^*) = (J V̂ Π ⊗ 1) Ψ (1 ⊗ (J V̂ Π)^*)`; read in the planar
order `H ⊗ X ⊗ M`, `V̂` and `Π` are composites of realisable maps (`Section15StepsBundlesTauRealSandwich`), and so is
the passage `Ψ` of `ℛ` through `H`, `X` and `M` (`Section15StepsBundlesTauRealLists`).

* `sandwich_reindex`: `(W ⊗ 1) Q (1 ⊗ W^*)` read through a relabelling of the middle wire.
* `longTau_realised_eq`: `(ρ ⊗ 1) τ (1 ⊗ ρ^*) = c^{-3} (Θ ⊗ 1) Ψ_{HXM} (1 ⊗ Θ^*)`.
* `longTau_realisable`: **Lemma 15.56, `τ` is realisable**, for a realisable readout.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open WordChart
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {A B B' R : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype R] [DecidableEq R]

/-- **A sandwich read through a relabelling of the middle wire**: if `Q` is `Q'` relabelled by `e`, then
`((W' relabelled) ⊗ 1) Q (1 ⊗ (W' relabelled)^*) = (W' ⊗ 1) Q' (1 ⊗ W'^*)`. -/
theorem sandwich_reindex (W' : Matrix A B' ℂ) (e : B ≃ B') (Q' : Matrix (B' × R) (R × B') ℂ) :
    ((W'.submatrix id e) ⊗ₖ (1 : Matrix R R ℂ)) * Q'.submatrix (Prod.map e id) (Prod.map id e) *
        ((1 : Matrix R R ℂ) ⊗ₖ (W'.submatrix id e)ᴴ) =
      (W' ⊗ₖ (1 : Matrix R R ℂ)) * Q' * ((1 : Matrix R R ℂ) ⊗ₖ W'ᴴ) := by
  have h1 : (W'.submatrix id e) ⊗ₖ (1 : Matrix R R ℂ) =
      (W' ⊗ₖ (1 : Matrix R R ℂ)).submatrix id (Equiv.prodCongr e (Equiv.refl R)) := by
    ext ⟨a, r⟩ ⟨b, r'⟩; rfl
  have h2 : (1 : Matrix R R ℂ) ⊗ₖ (W'.submatrix id e)ᴴ =
      ((1 : Matrix R R ℂ) ⊗ₖ W'ᴴ).submatrix (Equiv.prodCongr (Equiv.refl R) e) id := by
    ext ⟨r, b⟩ ⟨r', a⟩; rfl
  rw [show Q'.submatrix (Prod.map e id) (Prod.map id e) =
      Q'.submatrix (Equiv.prodCongr e (Equiv.refl R)) (Equiv.prodCongr (Equiv.refl R) e) from rfl, h1, h2,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

end Generic

section Charged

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin (Pt + 1) → Bool) {pc : (shoreFamily M).Tup s → ℂ} {c : ℝ}

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "K" => shoreKindCharts M
local notation "Gm" => CodeFamily.Tup (shoreFamily M) s × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) s × strType q [false]

/-- **The map read through the realisations, before the normalisations**:
`Θ = J_W (1 ⊗ ι ⊗ 1) V̂' Π'`, with `V̂'` and `Π'` the composites on `H ⊗ X ⊗ M` without their normalisations. -/
abbrev tauTheta {FP : ∀ T : List Bool, FinePasses (K) s (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRange M d s pc FP) (J : Readout M d s) :
    Matrix ((shoreFamily M).Tup s × strType q (realPow (wordLen X.word))) (Gh × (X.Xo × Gm)) ℂ :=
  J X.word * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (X.incl ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
    (genSandwich (capConZ M s pc) (liftHostPass (M := M) (sort := s) X.pass) (omegaIns M s pc) *
      genSandwich (capConZ M s pc) (liftHostPass (M := M) (sort := s) X.pass) (cupInsZ M s pc))

/-- **`τ` read through the realisations**: `(ρ_X ⊗ 1) τ (1 ⊗ ρ_X^*) = c^{-3} (Θ ⊗ 1) Ψ_{HXM} (1 ⊗ Θ^*)`. -/
theorem longTau_realised_eq (hpc : IsPlace M s pc)
    {FP : ∀ T : List Bool, FinePasses (K) s (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRange M d s pc FP) (H : HostHyps pc c (X.pass [])) (Y : Lifted X)
    (i : Matrix (X.Xo × (Gh × Gm)) Y.Λ.L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c (X.pass []))
    (hψ : Y.Λ.ψ = liftPsi pc c (X.pass []) i) (J : Readout M d s)
    (ΦN : Matrix ((X.Xo × Gm) × (shoreFamily M).Tup t) ((shoreFamily M).Tup t × (X.Xo × Gm)) ℂ) :
    (realOf J Y ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * longTau M s t ΦN i *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ (realOf J Y)ᴴ) =
      ((c : ℂ)⁻¹ ^ 3) • ((tauTheta M d s X J ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        hxmPass (shoreFamily M) t (legHPass M s t) ΦN *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ (tauTheta M d s X J)ᴴ)) := by
  obtain ⟨hP, hPh, -, -⟩ := place_leg_facts M s hpc
  set I1 := (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) with hI1
  set J' := J X.word * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (X.incl ⊗ₖ (1 : Matrix Gm Gm ℂ))) with hJ'
  set e := hxmEquiv X.Xo Gh Gm with he
  have hA : liftEncoding Y = encodingHat pc c (X.pass []) * i := by
    rw [← liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita]
    exact liftEncodingR_eq_encodingHat Y i hψ
  have hρ : realOf J Y = J' * encodingHat pc c (X.pass []) * i := by
    unfold realOf; rw [hA, hJ']; simp only [Matrix.mul_assoc]
  set W := J' * encodingHat pc c (X.pass []) * hostPiFull pc c (X.pass []) with hW
  have hρi : realOf J Y * iᴴ = W := by rw [hρ, hW, Matrix.mul_assoc _ i, hii]
  have hherm : (hostPiFull pc c (X.pass []))ᴴ = hostPiFull pc c (X.pass []) := by
    rw [← hii, conjTranspose_mul, conjTranspose_conjTranspose]
  have step1 : (realOf J Y ⊗ₖ I1) * longTau M s t ΦN i * (I1 ⊗ₖ (realOf J Y)ᴴ) =
      (W ⊗ₖ I1) * besidePass (shoreFamily M) t (legHPass M s t) ΦN * (I1 ⊗ₖ Wᴴ) := by
    unfold longTau compressThrough
    rw [← hρi, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (realOf J Y ⊗ₖ I1), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  -- `W` read on `H ⊗ X ⊗ M`
  set sc : ℂ := ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) with hsc
  have hW' : W.submatrix id e.symm = (sc ^ 3) • tauTheta M d s X J := by
    rw [hW, Matrix.mul_assoc J', show (J' * (encodingHat pc c (X.pass []) * hostPiFull pc c (X.pass []))).submatrix id
        e.symm = J' * (encodingHat pc c (X.pass []) * hostPiFull pc c (X.pass [])).submatrix id e.symm from rfl,
      ← Matrix.submatrix_mul_equiv _ _ id e.symm e.symm, encodingHat_reindex H, hostPiFull_reindex,
      capConN_eq_smul, cupInsN_eq_smul, genSandwich_smul_left, genSandwich_smul_left, genSandwich_smul_right]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  have hWe : W = (W.submatrix id e.symm).submatrix id e := by
    rw [Matrix.submatrix_submatrix]; simp
  rw [step1, besidePass_eq_hxmPass, hWe, sandwich_reindex, hW']
  have hst : star sc = sc := by rw [hsc]; exact Complex.conj_ofReal _
  have hs2 : sc * sc = (c : ℂ)⁻¹ := by
    rw [hsc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt H.hc.le, Complex.ofReal_inv]
  have hsc3 : star (sc ^ 3) * sc ^ 3 = (c : ℂ)⁻¹ ^ 3 := by
    rw [star_pow, hst, ← hs2]; ring
  rw [Matrix.conjTranspose_smul, Matrix.smul_kronecker, Matrix.kronecker_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hsc3]

include xfer roots conj keep positive in
/-- **The passage of an object of grade zero through the host is realisable**, in the chart of its string. -/
theorem objPass_nil_realisable (hpc : IsPlace M s pc)
    {FPc : ∀ T : List Bool, FinePasses (K) s (shoreFineWires M d) pc T}
    (X : GradeZeroRange M d s pc (fun T => FPc (padded T))) (T : List Bool) :
    ((rangeChart (stringWC M (d := d) X.word) X.incl X.iso).tensor (((K).listChart s).tensor ((K).legString (padded T)))).Realisable
      ((((K).listChart s).tensor ((K).legString (padded T))).tensor (rangeChart (stringWC M (d := d) X.word) X.incl X.iso))
      (X.pass T) := by
  have hPr := GradeZeroRange.inclProj_realisable M xfer d s X
  have hX := rangeChart_wire X.iso hPr
  have hι := rangeChart_incl X.iso hPr
  have hιa := rangeChart_incl_adjoint X.iso hPr
  have hY := Realisable.one_tensor_one (listChart_wire (M := M) xfer positive s) (legString_wire (M := M) C positive (padded T))
  have r1 := hX.tensor (kindList_returning_realisable M xfer roots conj keep s positive hpc (padded T))
  have r2 := hι.tensor hY
  have r3 := stringThrough_realisable M xfer conj keep d s positive (fun T => FPc (padded T)) T X.word
  have r4 := hY.tensor hιa
  exact (((r1.comp r2).comp r3).comp r4).of_eq (by unfold GradeZeroRange.pass; simp only [Matrix.mul_assoc])

include xfer roots conj keep positive in
/-- **`Θ` is realisable**, from `H ⊗ X ⊗ M` to `𝒩 ⊗ T_X`, for a realisable readout `J_W`. -/
theorem tauTheta_realisable (hpc : IsPlace M s pc)
    {FPc : ∀ T : List Bool, FinePasses (K) s (shoreFineWires M d) pc T}
    (X : GradeZeroRange M d s pc (fun T => FPc (padded T))) (J : Readout M d s)
    (hJ : ((((K).listChart s).tensor ((K).legString [false])).tensor ((stringWC M (d := d) X.word).tensor
        (((K).listChart s).tensor ((K).legString [true])))).Realisable
      (((K).listChart s).tensor ((K).legString (realPow (wordLen X.word)))) (J X.word)) :
    ((((K).listChart s).tensor ((K).legString [false])).tensor ((rangeChart (stringWC M (d := d) X.word) X.incl X.iso).tensor
        (((K).listChart s).tensor ((K).legString [true])))).Realisable
      (((K).listChart s).tensor ((K).legString (realPow (wordLen X.word)))) (tauTheta M d s X J) := by
  have hPr := GradeZeroRange.inclProj_realisable M xfer d s X
  have hX := rangeChart_wire X.iso hPr
  have hι := rangeChart_incl X.iso hPr
  have hLC := listChart_wire (M := M) xfer positive s
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hJ' := (hH.tensor (hι.tensor hM)).comp hJ
  have hD := liftHostPass_realisable M xfer conj keep s (concatsRealisable_kinds M xfer roots conj keep s positive)
    positive (pc := pc) hX (objPass_nil_realisable M xfer roots conj keep positive d s hpc X [])
  have hZ := capConZ_realisable M xfer roots conj keep positive s hpc
  have g1 := genSandwich_realisable hH hX hM _ _ _ hZ hD (omegaIns_realisable M xfer roots conj keep positive s hpc)
  have g2 := genSandwich_realisable hH hX hM _ _ _ hZ hD (cupInsZ_realisable M xfer roots conj keep positive s hpc)
  exact ((g2.comp g1).comp hJ').of_eq (by unfold tauTheta; simp only [Matrix.mul_assoc])

include xfer roots conj keep positive in
/-- **The passage of the further lists through `H ⊗ X ⊗ M` is realisable**, `X` read in the chart of its string. -/
theorem hxmPass_realisable (hpc : IsPlace M s pc)
    {FP : ∀ T : List Bool, FinePasses (K) s (shoreFineWires M d) pc (padded T)} (X : GradeZeroRange M d s pc FP) :
    (((K).listChart t).tensor ((((K).listChart s).tensor ((K).legString [false])).tensor
        ((rangeChart (stringWC M (d := d) X.word) X.incl X.iso).tensor (((K).listChart s).tensor ((K).legString [true]))))).Realisable
      (((((K).listChart s).tensor ((K).legString [false])).tensor
        ((rangeChart (stringWC M (d := d) X.word) X.incl X.iso).tensor (((K).listChart s).tensor ((K).legString [true])))).tensor
        ((K).listChart t))
      (hxmPass (shoreFamily M) t (legHPass M s t)
        (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ
          (longPhi (shoreFamily M) s t ((K).strCarrier [true])))) := by
  have hPr := GradeZeroRange.inclProj_realisable M xfer d s X
  have hX := rangeChart_wire X.iso hPr
  have hLC := listChart_wire (M := M) xfer positive s
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hN := Realisable.successive ((objRho_realisable M xfer roots conj keep positive d t X).adjoint C conj keep)
    (longPhi_realisable M xfer conj keep positive t s [true]) hX hM
  exact Realisable.successive (longPhi_realisable M xfer conj keep positive t s [false]) hN hH
    (Realisable.one_tensor_one hX hM)

include xfer roots conj keep positive in
/-- **Lemma 15.56: the passage `τ` of the further lists through the lift is realisable**: read through the realisation
`ρ_X = J_W (1 ⊗ ι ⊗ 1) A_X` of the lift (and the identity of `ℛ`), `(ρ_X ⊗ 1) τ (1 ⊗ ρ_X^*)` is realisable from
`ℛ ⊗ 𝒩 ⊗ T_X` to `𝒩 ⊗ T_X ⊗ ℛ`, for every realisable readout `J_W` of the string of `X`. -/
theorem longTau_realisable (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (H : HostHyps pc c (X.pass [])) (Y : Lifted X)
    (i : Matrix (X.Xo × (Gh × Gm)) Y.Λ.L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c (X.pass []))
    (hψ : Y.Λ.ψ = liftPsi pc c (X.pass []) i) (J : Readout M d s)
    (hJ : ((((K).listChart s).tensor ((K).legString [false])).tensor ((stringWC M (d := d) X.word).tensor
        (((K).listChart s).tensor ((K).legString [true])))).Realisable
      (((K).listChart s).tensor ((K).legString (realPow (wordLen X.word)))) (J X.word)) :
    (((K).listChart t).tensor (((K).listChart s).tensor ((K).legString (realPow (wordLen X.word))))).Realisable
      ((((K).listChart s).tensor ((K).legString (realPow (wordLen X.word)))).tensor ((K).listChart t))
      ((realOf J Y ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ (realOf J Y)ᴴ)) := by
  rw [longTau_realised_eq M d s t hpc X H Y i hi hii hψ J]
  have hΘ := tauTheta_realisable M xfer roots conj keep positive d s hpc X J hJ
  have hc := Realisable.sandwich (listChart_wire (M := M) xfer positive t) hΘ (hΘ.adjoint C conj keep)
    (hxmPass_realisable M xfer roots conj keep positive d s t hpc X)
  -- the scalar `c⁻³` is a nonzero number of the field
  obtain ⟨-, -, -, lam, hlam, hgram, tl, htl⟩ := place_leg_facts M s hpc
  by_cases hG : Nonempty ((shoreFamily M).Tup s)
  · obtain ⟨g⟩ := hG
    have hcl : (c : ℂ) = lam := by
      have e := congrFun (congrFun (H.h.symm.trans hgram) g) g
      simpa using e
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr H.hc.ne'
    have htl0 : tl ≠ 0 := fun h => hlam (by rw [← htl, h, map_zero])
    have h3 : D.presentation.field.complexEmbedding (tl⁻¹ ^ 3) = (c : ℂ)⁻¹ ^ 3 := by
      rw [map_pow, map_inv₀, htl, hcl]
    have := hc.smul (pow_ne_zero 3 (inv_ne_zero htl0))
    rw [h3] at this
    exact this
  · refine hc.of_eq ?_
    ext ⟨⟨z, _⟩, _⟩ y
    exact (hG ⟨z⟩).elim

include xfer roots conj keep positive in
/-- **Lemma 15.56, as printed: `τ` is a realisable unitary**: at a place, for the passages of Lemma 15.39, with the
realisation `ρ_X` of the lift read out by the readouts of Lemma 15.46 (`placeReadout`), `(ρ_X ⊗ 1) τ (1 ⊗ ρ_X^*)` is
realisable; `τ` is unitary by `longTau_unitary`. -/
theorem longTau_realisable_place (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (H : HostHyps pc c (X.pass [])) (Y : Lifted X)
    (i : Matrix (X.Xo × (Gh × Gm)) Y.Λ.L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c (X.pass []))
    (hψ : Y.Λ.ψ = liftPsi pc c (X.pass []) i) :
    (((K).listChart t).tensor (((K).listChart s).tensor ((K).legString (realPow (wordLen X.word))))).Realisable
      ((((K).listChart s).tensor ((K).legString (realPow (wordLen X.word)))).tensor ((K).listChart t))
      ((realOf (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc)) Y ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
          (realOf (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc)) Y)ᴴ)) := by
  obtain ⟨-, hlam0⟩ := place_legCap_gram hpc
  have hl0 : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  have hl0K : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
      ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) :=
    ⟨(pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card * (q : D.presentation.field.K)⁻¹, by
      rw [map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]; push_cast; rfl⟩
  exact longTau_realisable M xfer roots conj keep positive d s t hpc X H Y i hi hii hψ _
    (stringJ_realisable M xfer roots conj keep d s positive hpc _ _ hl0 hl0K X.word)

end Charged

end SymPlGH.Paper.Section15Steps
