module

public import SymPlGH.Paper.Section15StepsBundlesTauRealIntertwine
public import SymPlGH.Paper.Section15StepsBundlesTauRealHost
public import SymPlGH.Paper.Section15StepsBundlesTauRealReadout
public import SymPlGH.Paper.Section15StepsBundlesLongerStrings

/-!
# Section 15.11, Lemma 15.56 (v), for a string of fine classes: `τ` is the compression by `ρ_W`

The argument of `longTau_intertwines_of` for a lift on the range of an isometry `i` with `i i^* = Π`, whatever the
passing object: if the passage `Ψ` of the further lists through `X ⊗ H ⊗ M` commutes with `Π`, the passage of the
object through the host commutes with the passages of `ℛ`, and the readout `W₀ : H ⊗ X ⊗ M → 𝒩 ⊗ T` does, then
`(W₀ A ⊗ 1) τ = Φ_T (1 ⊗ W₀ A)` for the encoding `A` of the lift (`tau_intertwines_core`). For a string `W` of fine
classes, with the realisation `ρ_W = J_W A_W` read out by the readouts of Lemma 15.46:

* `longTau_intertwines_string`: `(ρ_W ⊗ 1) τ = Φ_{T_W} (1 ⊗ ρ_W)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) {pc : (shoreFamily M).Tup s → ℂ} {c : ℝ}

local notation "K" => shoreKindCharts M
local notation "Gm" => CodeFamily.Tup (shoreFamily M) s × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) s × strType q [false]

/-- **The intertwining for a lift on the range of `i`, whatever the passing object**: if `Ψ` commutes with `Π`, the
passage of the object through the host commutes with the passages of `ℛ` and so does the readout `W₀`, then
`(W₀ A ⊗ 1) τ = Φ_T (1 ⊗ W₀ A)`, `A` the encoding of the lift. -/
theorem tau_intertwines_core (t : Fin Pt → Bool) (hpc : IsPlace M s pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix (((shoreFamily M).Tup s × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup s × strType q (padded T))) ℂ}
    (H : HostHyps pc c (cX [])) (Y : PlaceLift (M := M) (sort := s) (pc := pc) Xo cX)
    (i : Matrix (Xo × (Gh × Gm)) Y.Λ.L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c (cX []))
    (hψ : Y.Λ.ψ = liftPsi pc c (cX []) i) (ΦX : Matrix (Xo × (shoreFamily M).Tup t) ((shoreFamily M).Tup t × Xo) ℂ)
    (hcomm : (hostPiFull pc c (cX []) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        besidePass (shoreFamily M) t (legHPass M s t)
          (successiveCarrierPassage ΦX (longPhi (shoreFamily M) s t ((K).strCarrier [true]))) =
      besidePass (shoreFamily M) t (legHPass M s t)
          (successiveCarrierPassage ΦX (longPhi (shoreFamily M) s t ((K).strCarrier [true]))) *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ hostPiFull pc c (cX [])))
    (nD : CommutesPass (successiveCarrierPassage ΦX
        (successiveCarrierPassage (longStrPass (K) s t [true]) (longStrPass (K) s t [false])))
      (successiveCarrierPassage (successiveCarrierPassage (longStrPass (K) s t [true]) (longStrPass (K) s t [false])) ΦX)
      (liftHostPass (M := M) (sort := s) cX))
    (hu : Transparent (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t)) ((shoreFamily M).frameUnit s))
    {T : List Bool} (W₀ : Matrix ((shoreFamily M).Tup s × strType q T) (Gh × (Xo × Gm)) ℂ)
    (nW : CommutesPass (successiveCarrierPassage (longStrPass (K) s t [false])
        (successiveCarrierPassage ΦX (longStrPass (K) s t [true]))) (longStrPass (K) s t T) W₀) :
    ((W₀ * liftEncoding Y) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longTau M s t (successiveCarrierPassage ΦX (longPhi (shoreFamily M) s t ((K).strCarrier [true]))) i =
      longPhi (shoreFamily M) s t ((K).strCarrier T) *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ (W₀ * liftEncoding Y)) := by
  obtain ⟨hP, hPh, -, -⟩ := place_leg_facts M s hpc
  set I1 := (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) with hI1
  set e := hxmEquiv Xo Gh Gm with he
  set ΦN := successiveCarrierPassage ΦX (longPhi (shoreFamily M) s t ((K).strCarrier [true])) with hΦN
  set Ψ := besidePass (shoreFamily M) t (legHPass M s t) ΦN with hΨ
  set Ψh := hxmPass (shoreFamily M) t (legHPass M s t) ΦN with hΨh
  set V := genSandwich (capConN M s pc c) (liftHostPass (M := M) (sort := s) cX) (omegaIns M s pc) with hV
  have hA : liftEncoding Y = encodingHat pc c (cX []) * i := by
    rw [← liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita]
    exact liftEncodingR_eq_encodingHat Y i hψ
  have hρ : W₀ * liftEncoding Y = W₀ * encodingHat pc c (cX []) * i := by rw [hA, Matrix.mul_assoc]
  have hVe : encodingHat pc c (cX []) = V.submatrix id e := by
    rw [hV, ← encodingHat_reindex H, Matrix.submatrix_submatrix, he]; simp
  have nV : CommutesPass Ψh Ψh V :=
    genSandwich_commutes _ _ _ (capConN_commutes M s t hpc) nD (omegaIns_commutes M s t hpc hu)
  have nat : ((W₀ * V) ⊗ₖ I1) * Ψh = longStrPass (K) s t T * (I1 ⊗ₖ (W₀ * V)) := (nV.passComp nW).symm
  have hPii : hostPiFull pc c (cX []) * i = i := by rw [← hii, Matrix.mul_assoc, hi, Matrix.mul_one]
  set W := W₀ * encodingHat pc c (cX []) with hW
  have k1 : (W * i) ⊗ₖ I1 = (W ⊗ₖ I1) * (i ⊗ₖ I1) := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have k2 : (i ⊗ₖ I1) * (iᴴ ⊗ₖ I1) = hostPiFull pc c (cX []) ⊗ₖ I1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hii]
  have k3 : (I1 ⊗ₖ hostPiFull pc c (cX [])) * (I1 ⊗ₖ i) = I1 ⊗ₖ i := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPii]
  have step : ((W₀ * liftEncoding Y) ⊗ₖ I1) * longTau M s t ΦN i = (W ⊗ₖ I1) * Ψ * (I1 ⊗ₖ i) := by
    show ((W₀ * liftEncoding Y) ⊗ₖ I1) * ((iᴴ ⊗ₖ I1) * Ψ * (I1 ⊗ₖ i)) = _
    rw [hρ]
    calc ((W * i) ⊗ₖ I1) * ((iᴴ ⊗ₖ I1) * Ψ * (I1 ⊗ₖ i))
        = (W ⊗ₖ I1) * ((i ⊗ₖ I1) * (iᴴ ⊗ₖ I1)) * Ψ * (I1 ⊗ₖ i) := by
          rw [k1]; simp only [Matrix.mul_assoc]
      _ = (W ⊗ₖ I1) * (Ψ * ((I1 ⊗ₖ hostPiFull pc c (cX [])) * (I1 ⊗ₖ i))) := by
          rw [k2, Matrix.mul_assoc (W ⊗ₖ I1) _ Ψ, hcomm]; simp only [Matrix.mul_assoc]
      _ = (W ⊗ₖ I1) * Ψ * (I1 ⊗ₖ i) := by rw [k3, Matrix.mul_assoc]
  have k4 : (I1 ⊗ₖ (W₀ * V)).submatrix id (Equiv.prodCongr (Equiv.refl ((shoreFamily M).Tup t)) e) =
      I1 ⊗ₖ ((W₀ * V).submatrix id e) := by
    ext ⟨r, a⟩ ⟨r', b⟩; rfl
  rw [step, hW, hVe, show W₀ * V.submatrix id e = (W₀ * V).submatrix id e from rfl, hΨ, besidePass_eq_hxmPass,
    ← hΨh, kron_one_mul_submatrix_pass, nat,
    show (longStrPass (K) s t T * (I1 ⊗ₖ (W₀ * V))).submatrix id
        (Equiv.prodCongr (Equiv.refl ((shoreFamily M).Tup t)) e) =
      longStrPass (K) s t T *
        (I1 ⊗ₖ (W₀ * V)).submatrix id (Equiv.prodCongr (Equiv.refl ((shoreFamily M).Tup t)) e) from rfl,
    k4, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hρ, hW, hVe]
  rfl

include xfer roots conj keep positive in
/-- **The passage of a string of fine classes through the host commutes with the passages of the further lists**,
read on `M ⊗ H`. -/
theorem liftHostPass_string_commutes (t : Fin Pt → Bool) (hpc : IsPlace M s pc) (L : List FineLetter) :
    CommutesPass (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
        (successiveCarrierPassage (longStrPass (K) s t [true]) (longStrPass (K) s t [false])))
      (successiveCarrierPassage (successiveCarrierPassage (longStrPass (K) s t [true]) (longStrPass (K) s t [false]))
        (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ)
      (liftHostPass (M := M) (sort := s) (fun T => cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) T L)) := by
  have b1 := (CommutesPass.passOne (cX := (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ)).passKron
    (strConcatTo_longStrPass (K) s t [true] [false] (padded []) rfl)
  have b2 := cutString_rho_braid M xfer roots conj keep positive d s t hpc [] L
  have b3 := (hostConc_longStrPass_adjoint M s t).passKron
    (CommutesPass.passOne (cX := (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ))
  unfold liftHostPass
  exact b1.passComp (b2.passComp b3)

include xfer roots conj keep positive in
/-- **Lemma 15.56 (v), for a string of fine classes: `τ` is the compression by the realisation `ρ_W` of the passage of
`ℛ` through `𝒩 ⊗ T_W`**: at a place, for the passages of Lemma 15.39 and the realisation read out by the readouts of
Lemma 15.46, `(ρ_W ⊗ 1) τ = Φ_{T_W} (1 ⊗ ρ_W)`. -/
theorem longTau_intertwines_string (t : Fin (Pt + 1) → Bool) (hpc : IsPlace M s pc) (L : List FineLetter)
    (H : HostHyps pc c (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
      (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L))
    (Y : LiftedString (M := M) (d := d) (sort := s) (pc := pc)
      (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) L)
    (i : Matrix (stringWire d L × (Gh × Gm)) Y.Λ.L ℂ) (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc c (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
      (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L))
    (hψ : Y.Λ.ψ = liftPsi pc c (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
      (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L) i) :
    (realOfString (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc)) Y ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * longTau M s t (longerStrPassN M d s t L) i =
      longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow (wordLen L))) *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
          realOfString (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc)) Y) := by
  have hcomm := hostPi_besidePass_comm (M := M) (s := s) (t := t) (longerStrPassN M d s t L)
    (longerStrPassN_leftProductLaw M d s t L) (longerStrPassN_unitary M d s t L)
    (longHost_core_string M xfer roots conj keep positive d s t c hpc L)
  exact tau_intertwines_core M s t hpc H Y i hi hii hψ _ hcomm
    (liftHostPass_string_commutes M xfer roots conj keep positive d s t hpc L)
    (frameUnit_transparent_rho (shoreFamily M) s t) _
    (placeReadout_natural M xfer roots conj keep positive d s t hpc L)

end Shores

end SymPlGH.Paper.Section15Steps
