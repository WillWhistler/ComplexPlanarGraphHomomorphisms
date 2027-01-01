module

public import SymPlGH.Paper.Section15StepsBundlesLongerJoinRealisation
public import SymPlGH.Paper.Section15StepsBundlesTauRealIntertwineString
public import SymPlGH.Paper.Section15StepsBundlesLongerStringsAssembled

/-!
# Section 15.11, Lemma 15.56 (vi): the realisation of the lift of a string over the longer lists is `Γ^* (ρ_W ⊗ 1)`

Let `𝒩' = 𝒩 ⊗ ℛ` be a list algebra with further numbers and `W` a string of fine classes at a place of `𝒩` (at the
passages of Lemma 15.39) whose lift over `𝒩` lies on the range of an isometry `i`. The realisation of the lift of `W`
over `𝒩'` read out by the readouts over `𝒩'` (Lemma 15.46) is `ρ'_W = Γ^* (ρ_W ⊗ 1)`: with the further lists joined on
`H ⊗ W ⊗ M`, `ℛ` passing `W` letter by letter, the readout and the encoding over `𝒩'` are those over `𝒩` beside `ℛ`,
and the embedding of the lift over `𝒩` beside `ℛ` is the regrouping.

* `beside_assemble_two`: two maps beside `ℛ`, closed by the embedding;
* `realOfString_eq_genSandwich`: `ρ_W = J_W V̂ i`, `V̂` read on `H ⊗ W ⊗ M`;
* `joinRule_liftHostPass_string`, `joinRule_encodingSandwich_string`;
* `realOfString_longer`: **Lemma 15.56 (vi), for a string**.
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {R : Type} [Fintype R] [DecidableEq R] {T T' Wg' Hx Hx' Lg L : Type} [Fintype T] [DecidableEq T] [Fintype T']
  [DecidableEq T'] [Fintype Wg'] [DecidableEq Wg'] [Fintype Hx] [DecidableEq Hx] [Fintype Hx'] [DecidableEq Hx']
  [Fintype Lg] [DecidableEq Lg] [Fintype L] [DecidableEq L]

/-- **Two maps beside `ℛ`, closed by the embedding**: if `Γ (J' V') = ((J V) ⊗ 1) g` and `g E = P`, with
`P (i ⊗ 1) = i₂ ⊗ 1`, then `Γ (J' V' (E (i ⊗ 1))) = (J V i₂) ⊗ 1`. -/
theorem beside_assemble_two {Γ : Matrix (T × R) T' ℂ} {J' : Matrix T' Hx' ℂ} {V' : Matrix Hx' Hx' ℂ}
    {J : Matrix T Hx ℂ} {V : Matrix Hx Hx ℂ} {g : Matrix (Hx × R) Hx' ℂ} {E : Matrix Hx' (Lg × R) ℂ}
    {Pm : Matrix (Hx × R) (Lg × R) ℂ} {i : Matrix Lg L ℂ} {i₂ : Matrix Hx L ℂ}
    (hJ : Γ * (J' * V') = ((J * V) ⊗ₖ (1 : Matrix R R ℂ)) * g) (hE : g * E = Pm)
    (hP : Pm * (i ⊗ₖ (1 : Matrix R R ℂ)) = i₂ ⊗ₖ (1 : Matrix R R ℂ)) :
    Γ * (J' * V' * (E * (i ⊗ₖ (1 : Matrix R R ℂ)))) = (J * V * i₂) ⊗ₖ (1 : Matrix R R ℂ) := by
  calc Γ * (J' * V' * (E * (i ⊗ₖ (1 : Matrix R R ℂ))))
      = Γ * (J' * V') * E * (i ⊗ₖ (1 : Matrix R R ℂ)) := by simp only [Matrix.mul_assoc]
    _ = ((J * V) ⊗ₖ (1 : Matrix R R ℂ)) * (g * E) * (i ⊗ₖ (1 : Matrix R R ℂ)) := by
        rw [hJ]; simp only [Matrix.mul_assoc]
    _ = ((J * V) ⊗ₖ (1 : Matrix R R ℂ)) * (i₂ ⊗ₖ (1 : Matrix R R ℂ)) := by
        rw [hE, Matrix.mul_assoc, hP]
    _ = _ := by rw [← mul_kronecker_mul, Matrix.mul_one]

end Generic

section Readout

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)

/-- **The realisation of the lift of a string, on `H ⊗ W ⊗ M`** (Lemma 15.46): for the lift on the range of an isometry
`i` with `i i^* = Π`, `ρ_W = J_W V̂ i`, with `V̂ = genSandwich Z D_host ι_Ω` read on `H ⊗ W ⊗ M`. -/
theorem realOfString_eq_genSandwich {k : ℕ} (sort : Fin (k + 2) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (L : List FineLetter) {c : ℝ}
    (H : HostHyps pc c (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] L))
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L)
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup sort × strType q [false]) ×
      ((shoreFamily M).Tup sort × strType q [true]))) Y.Λ.L ℂ)
    (hψ : Y.Λ.ψ = liftPsi pc c (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] L) i)
    (J : Readout M d sort) :
    realOfString J Y = J L *
      genSandwich (capConN M sort pc c) (liftHostPass (M := M) (sort := sort)
          (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L))
        (omegaIns M sort pc) *
      i.submatrix (hxmEquiv (stringWire d L) ((shoreFamily M).Tup sort × strType q [false])
        ((shoreFamily M).Tup sort × strType q [true])).symm id := by
  obtain ⟨hP, hPh, -, -⟩ := place_leg_facts M sort hpc
  have hA : liftEncoding Y = encodingHat pc c
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] L) * i := by
    rw [← liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita]
    exact liftEncodingR_eq_encodingHat Y i hψ
  set e := hxmEquiv (stringWire d L) ((shoreFamily M).Tup sort × strType q [false])
    ((shoreFamily M).Tup sort × strType q [true]) with he
  set V := genSandwich (capConN M sort pc c) (liftHostPass (M := M) (sort := sort)
      (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L))
    (omegaIns M sort pc) with hV
  have hVe : encodingHat pc c (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] L) =
      V.submatrix id e := by
    rw [hV, ← encodingHat_reindex H, Matrix.submatrix_submatrix, he]; simp
  have hVi : V.submatrix id e * i = V * i.submatrix e.symm id := by
    ext a l
    simp only [Matrix.mul_apply, submatrix_apply, id]
    exact (Fintype.sum_equiv e _ _ (fun w => by simp)).symm.trans rfl |>.symm
  unfold realOfString
  rw [hA, hVe, Matrix.mul_assoc, hVi, ← Matrix.mul_assoc]

end Readout

section Charged

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

local notation "Ks" => shoreKindCharts M
local notation "mR" => CodeFamily.frameMul (shoreFamily M) t
local notation "Rt" => CodeFamily.Tup (shoreFamily M) t
local notation "Γ[" T "]" => longOut (shoreFamily M) s t (KindCharts.strCarrier (shoreKindCharts M) T)
local notation "LS[" T "]" => longPhi (shoreFamily M) s t (KindCharts.strCarrier (shoreKindCharts M) T)

include xfer roots conj keep positive in
/-- **The passage of a string of fine classes through the host, read on `M ⊗ H`, over `𝒩'` is the passage over `𝒩`
beside `ℛ`**: the further lists, carried past the host, pass the string letter by letter. -/
theorem joinRule_liftHostPass_string (hpc : IsPlace M s pc) (L : List FineLetter) :
    JoinRule (joinProd mR (unitJoin Rt (stringWire d L)) (joinProd mR Γ[[true]] Γ[[false]] LS[[false]])
        (successiveCarrierPassage LS[[true]] LS[[false]]))
      (joinProd mR (joinProd mR Γ[[true]] Γ[[false]] LS[[false]]) (unitJoin Rt (stringWire d L))
        (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ)
      (liftHostPass (M := M) (sort := s) (fun T => cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) T L))
      (liftHostPass (M := M) (N := Pt + (n + 1)) (sort := CodeFamily.appendSort t s)
        (fun T => cutStringThrough (M := M) (d := d) (sort := CodeFamily.appendSort t s)
          (pc := (shoreFamily M).appendedConst t s pc)
          (FP := fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
            (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) T L)) := by
  have hFP := fun (T : List Bool) (b : Bool) => Corner.finePassOf_appended M xfer roots conj keep positive d t hpc
    (padded T) b
  have r1 := JoinRule.kron (m := mR) (JoinRule.unlifted (R := Rt) (1 : Matrix (stringWire d L) (stringWire d L) ℂ))
    (joinRule_strConcatTo M s t [true] [false] (padded []) rfl)
    (strConcatTo_longStrPass Ks s t [true] [false] (padded []) rfl)
  have hpb := cutString_appended M d t hpc hFP [] L
  have hpb' : PassBeside Γ[padded []]
      (cutStringThrough (M := M) (d := d) (sort := CodeFamily.appendSort t s)
        (pc := (shoreFamily M).appendedConst t s pc)
        (FP := fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
          (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) [] L)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)
      (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴᴴ := by
    rw [conjTranspose_conjTranspose]; exact hpb
  have r2 := JoinRule.of_passBeside (frameMul_leftUnitLaw (shoreFamily M) t) (frameMul_rightUnitLaw (shoreFamily M) t)
    Γ[padded []] LS[padded []] (furtherPass_unitAcross (shoreFamily M) s t _)
    (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
    (by rw [show (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴᴴ = listRhoPass (shoreFamily M) t
          (wordCarrier M d L) from conjTranspose_conjTranspose _]
        exact (stringRho_unitary M d t L).1) hpb'
  have r3 := JoinRule.kron (m := mR) (joinRule_strConcatTo_adjoint M s t [true] [false] (padded []) rfl)
    (JoinRule.unlifted (R := Rt) (1 : Matrix (stringWire d L) (stringWire d L) ℂ))
    (CommutesPass.passOne (cX := (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ))
  have k := (r1.comp r2).comp r3
  unfold liftHostPass
  exact k.of_eq (Matrix.mul_assoc _ _ _).symm (Matrix.mul_assoc _ _ _).symm

include xfer roots conj keep positive in
/-- **The encoding of the lift of a string over `𝒩'`, read on `H ⊗ W ⊗ M`, is the encoding over `𝒩` beside `ℛ`.** -/
theorem joinRule_encodingSandwich_string (hpc : IsPlace M s pc) (L : List FineLetter) (c : ℝ) :
    JoinRule (readoutJoinHWM M d s t L) (readoutJoinHWM M d s t L)
      (genSandwich (capConN M s pc c) (liftHostPass (M := M) (sort := s)
          (fun T => cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
            (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) T L))
        (omegaIns M s pc))
      (genSandwich (capConN M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c)
        (liftHostPass (M := M) (N := Pt + (n + 1)) (sort := CodeFamily.appendSort t s)
          (fun T => cutStringThrough (M := M) (d := d) (sort := CodeFamily.appendSort t s)
            (pc := (shoreFamily M).appendedConst t s pc)
            (FP := fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
              (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) T L))
        (omegaIns M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc))) := by
  have hRXM : RightProductLaw (longerStrPassN M d s t L) mR :=
    rightProductLaw_of_leftProductLaw _ _ (longerStrPassN_unitary M d s t L) (longerStrPassN_leftProductLaw M d s t L)
  rw [capConN_eq_smul, capConN_eq_smul, genSandwich_smul_left, genSandwich_smul_left]
  refine JoinRule.smul _ ?_
  exact JoinRule.genSandwich (frameMul_mulAssoc (shoreFamily M) t) Γ[[false]] (unitJoin Rt (stringWire d L))
    Γ[[true]] LS[[false]] (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ LS[[true]]
    (longPhi_rightProductLaw (shoreFamily M) s t _) hRXM
    (joinRule_capConZ M s pc t hpc) (joinRule_liftHostPass_string M xfer roots conj keep positive d s t hpc L)
    (joinRule_omegaIns M s pc t hpc) (liftHostPass_string_commutes M xfer roots conj keep positive d s t hpc L)
    (omegaIns_commutes M s t hpc (frameUnit_transparent_rho (shoreFamily M) s t))

end Charged

section Longer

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin (Pt + 1) → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **Lemma 15.56 (vi), the realisation of the lift of a string over the longer lists**: for a string `W` of fine classes
at a place of `𝒩`, at the passages of Lemma 15.39, whose lift over `𝒩` lies on the range of an isometry `i`, the
realisation of its lift over `𝒩' = 𝒩 ⊗ ℛ` read out by the readouts over `𝒩'` (Lemma 15.46) is `ρ'_W = Γ^* (ρ_W ⊗ 1)`,
`ρ_W` the realisation of the lift over `𝒩` read out by the readouts over `𝒩`. -/
theorem realOfString_longer (hpc : IsPlace M s pc) (L : List FineLetter) {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)) :
    realOfString (placeReadout (N := Pt + 1 + (n + 1)) M d (CodeFamily.appendSort t s)
        ((shoreFamily M).appendedConst t s pc)
        (Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
          (isPlace_appended M s t hpc)))
      (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii) =
      longerStringReal M xfer roots conj keep positive d s t hpc L i hi hii := by
  have H := stringHostHyps M xfer roots conj keep positive d s hpc L
  have H' := stringHostHyps M xfer roots conj keep positive d (N := Pt + 1 + n) (CodeFamily.appendSort t s)
    (isPlace_appended M s t hpc) L
  have hL := realOfString_eq_genSandwich M d (k := Pt + 1 + n) (CodeFamily.appendSort t s)
    (isPlace_appended M s t hpc) L H' (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii)
    (longLiftIso (besideEmbed M s t (longerStrPassN M d s t L)) i) rfl
    (placeReadout (N := Pt + 1 + (n + 1)) M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc)
        (Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
          (isPlace_appended M s t hpc)))
  have hS := realOfString_eq_genSandwich M d s hpc L H
    (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii) i rfl
    (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc))
  have rJ := joinRule_stringJ M xfer roots conj keep positive d s t hpc
    ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) L
  have rE := joinRule_encodingSandwich_string M xfer roots conj keep positive d s t hpc L
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
  have rAll := rE.comp rJ
  unfold JoinRule at rAll
  have hcl := joinProd_longEmbed (shoreFamily M) t (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (furtherPass_unitAcross (shoreFamily M) s t _)
    (longerStrPassN_unitary M d s t L).1
    (longOut_unitary (shoreFamily M) s t _).1 (longOut_unitary (shoreFamily M) s t _).1
  have hsub : (longLiftIso (besideEmbed M s t (longerStrPassN M d s t L)) i).submatrix
      (hxmEquiv (stringWire d L) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
        ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])).symm id =
      (besideEmbed M s t (longerStrPassN M d s t L)).submatrix
        (hxmEquiv (stringWire d L) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
          ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])).symm id *
        (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
    unfold longLiftIso
    ext a b
    simp only [submatrix_apply, Matrix.mul_apply, id]
  have key := beside_assemble_two rAll hcl (longIdx2_mul_kron i)
  have uT := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow (wordLen L)))
  rw [hL]
  erw [hsub]
  unfold longerStringReal stringBaseReal
  rw [hS]
  exact eq_adjoint_mul_of_mul_eq uT.2 key

end Longer

end SymPlGH.Paper.Section15Steps
