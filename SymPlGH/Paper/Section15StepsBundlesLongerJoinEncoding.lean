module

public import SymPlGH.Paper.Section15StepsBundlesLongerJoinReadout
public import SymPlGH.Paper.Section15StepsBundlesTauRealIntertwine
public import SymPlGH.Paper.Section15StepsBundlesTauRealHost
public import SymPlGH.Paper.Section15StepsBundlesLongerListsAssembled

/-!
# Section 15.11, Lemma 15.56 (v), (vi): the encoding of the lift and its embedding, beside `ℛ`

Over `𝒩' = 𝒩 ⊗ ℛ`, at a place of `𝒩`, for an object `X` of grade zero at the passages of Lemma 15.39, read with the
further lists joined on `H ⊗ X ⊗ M` (`hxmJoin`, `g_{HXM} = m_{H,XM}(Γ_H ⊗ m_{X,M}(𝟙 ⊗ Γ_M))`, `ℛ` passing `X` by
`Φ_X = (objRhoOf X)^*`): the encoding `V̂` of the lift over `𝒩'` is the encoding over `𝒩` beside `ℛ`, the inclusion of
`X` into its string is beside `ℛ`, and the embedding of `X^♮ ⊗ ℛ` into the space of the lift over `𝒩'` is the
regrouping (proof of Lemma 15.56, (iii) to (v)).

* `JoinRule.genSandwich`: the composite of a contraction, a passage and an insertion is beside `ℛ` when its pieces are;
* `joinRule_capConZ`, `joinRule_liftHostPass`, `joinRule_encodingSandwich`, `joinRule_inclHXM`;
* `gamma_hxm_mul_adjoint`, `joinProd_longEmbed`: `g_{HXM} J = 1` up to the coordinates.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {R : Type} [Fintype R] [DecidableEq R] {m : Matrix R (R × R) ℂ}
  {Hh Xo Mm Hh' Xo' Mm' : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Xo] [DecidableEq Xo] [Fintype Mm]
  [DecidableEq Mm] [Fintype Hh'] [DecidableEq Hh'] [Fintype Xo'] [DecidableEq Xo'] [Fintype Mm'] [DecidableEq Mm']

/-- The inverse regrouping of three wires, as a relabelling. -/
theorem coordRelabel_prodAssoc_symm_eq {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] :
    coordRelabel (Equiv.prodAssoc X Y Z).symm = (Carrier.assocMat X Y Z)ᴴ := by
  rw [← coordRelabel_prodAssoc_eq]
  ext a b
  simp only [Matrix.conjTranspose_apply, coordRelabel_apply, apply_ite star, star_one, star_zero]
  by_cases hab : (Equiv.prodAssoc X Y Z) b = a
  · have hab' : (Equiv.prodAssoc X Y Z).symm a = b := by rw [← hab, Equiv.symm_apply_apply]
    simp only [hab, hab', ite_true]
  · have hab' : ¬ (Equiv.prodAssoc X Y Z).symm a = b := fun h' => hab (by rw [← h', Equiv.apply_symm_apply])
    simp only [hab, hab', ite_false]

set_option maxHeartbeats 4000000 in
/-- **The composite of a contraction, a passage and an insertion, beside `ℛ`**: if the contraction `Z`, the passage
`D` and the insertion `ι` over `𝒩'` are the same maps over `𝒩` beside `ℛ`, the composite `genSandwich` over `𝒩'` on
`H ⊗ X ⊗ M` is the composite over `𝒩` beside `ℛ`. -/
theorem JoinRule.genSandwich (hAs : MulAssoc m) (gH : Matrix (Hh × R) Hh' ℂ) (gX : Matrix (Xo × R) Xo' ℂ)
    (gM : Matrix (Mm × R) Mm' ℂ) (ΦH : Matrix (Hh × R) (R × Hh) ℂ) (ΦX : Matrix (Xo × R) (R × Xo) ℂ)
    (ΦM : Matrix (Mm × R) (R × Mm) ℂ) (hRM : RightProductLaw ΦM m)
    (hRXM : RightProductLaw (successiveCarrierPassage ΦX ΦM) m)
    {Z : Matrix Hh (Hh × (Mm × Hh)) ℂ} {Z' : Matrix Hh' (Hh' × (Mm' × Hh')) ℂ}
    {Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ} {Dm' : Matrix ((Mm' × Hh') × Xo') (Xo' × (Mm' × Hh')) ℂ}
    {ι : Matrix (Mm × (Hh × Mm)) Mm ℂ} {ι' : Matrix (Mm' × (Hh' × Mm')) Mm' ℂ}
    (hZ : JoinRule (joinProd m gH (joinProd m gM gH ΦH) (successiveCarrierPassage ΦM ΦH)) gH Z Z')
    (hD : JoinRule (joinProd m gX (joinProd m gM gH ΦH) (successiveCarrierPassage ΦM ΦH))
      (joinProd m (joinProd m gM gH ΦH) gX ΦX) Dm Dm')
    (hι : JoinRule gM (joinProd m gM (joinProd m gH gM ΦM) (successiveCarrierPassage ΦH ΦM)) ι ι')
    (hDc : CommutesPass (successiveCarrierPassage ΦX (successiveCarrierPassage ΦM ΦH))
      (successiveCarrierPassage (successiveCarrierPassage ΦM ΦH) ΦX) Dm)
    (hιc : CommutesPass ΦM (successiveCarrierPassage ΦM (successiveCarrierPassage ΦH ΦM)) ι) :
    JoinRule (joinProd m gH (joinProd m gX gM ΦM) (successiveCarrierPassage ΦX ΦM))
      (joinProd m gH (joinProd m gX gM ΦM) (successiveCarrierPassage ΦX ΦM))
      (genSandwich Z Dm ι) (genSandwich Z' Dm' ι') := by
  -- `1_H ⊗ (1_X ⊗ ι)`
  have s1 := JoinRule.kron (m := m) (JoinRule.one gH)
    (JoinRule.kron (m := m) (JoinRule.one gX) hι hιc)
    ((CommutesPass.passOne (cX := ΦX)).passKron hιc)
  -- `1_H ⊗ (1_X ⊗ α_{M,H,M})`
  have a1 := JoinRule.assoc hAs gM gH gM ΦH ΦM hRM
  have c1 : CommutesPass (successiveCarrierPassage ΦM (successiveCarrierPassage ΦH ΦM))
      (successiveCarrierPassage (successiveCarrierPassage ΦM ΦH) ΦM) (Carrier.assocMat Mm Hh Mm) :=
    commutesPass_assoc ΦM ΦH ΦM
  have s2 := JoinRule.kron (m := m) (JoinRule.one gH) (JoinRule.kron (m := m) (JoinRule.one gX) a1 c1)
    ((CommutesPass.passOne (cX := ΦX)).passKron c1)
  -- `1_H ⊗ α_{X,MH,M}`
  have a2 := JoinRule.assoc hAs gX (joinProd m gM gH ΦH) gM (successiveCarrierPassage ΦM ΦH) ΦM hRM
  have c2 := commutesPass_assoc ΦX (successiveCarrierPassage ΦM ΦH) ΦM
  have s3 := JoinRule.kron (m := m) (JoinRule.one gH) a2 c2
  -- `1_H ⊗ (D ⊗ 1_M)`
  have s4 := JoinRule.kron (m := m) (JoinRule.one gH) (JoinRule.kron (m := m) hD (JoinRule.one gM)
    (CommutesPass.passOne (cX := ΦM))) (hDc.passKron (CommutesPass.passOne (cX := ΦM)))
  -- `1_H ⊗ α_{MH,X,M}^*`
  have a5 := (JoinRule.assoc hAs (joinProd m gM gH ΦH) gX gM ΦX ΦM hRM).symm_of_unitary assocMat_unitary.1
    assocMat_unitary.2
  have c5 := commutesPass_assoc_symm (successiveCarrierPassage ΦM ΦH) ΦX ΦM
  rw [coordRelabel_prodAssoc_symm_eq] at c5
  have s5 := JoinRule.kron (m := m) (JoinRule.one gH) a5 c5
  -- `α_{H,MH,XM}`
  have s6 := JoinRule.assoc hAs gH (joinProd m gM gH ΦH) (joinProd m gX gM ΦM) (successiveCarrierPassage ΦM ΦH)
    (successiveCarrierPassage ΦX ΦM) hRXM
  -- `Z ⊗ 1_{XM}`
  have s7 := JoinRule.kron (m := m) hZ (JoinRule.one (joinProd m gX gM ΦM))
    (CommutesPass.passOne (cX := successiveCarrierPassage ΦX ΦM))
  have k := ((((((s1.comp s2).comp s3).comp s4).comp s5).comp s6).comp s7)
  rw [genSandwich_eq_chain, genSandwich_eq_chain]
  simp only [coordRelabel_prodAssoc_eq, coordRelabel_prodAssoc_symm_eq]
  exact k

end Generic


section Shores

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {n : ℕ} (s : Fin (n + 2) → Bool) (pc : (shoreFamily M).Tup s → ℂ) {P : ℕ} (t : Fin P → Bool)

local notation "Ks" => shoreKindCharts M
local notation "mR" => CodeFamily.frameMul (shoreFamily M) t
local notation "Γ[" T "]" => longOut (shoreFamily M) s t (KindCharts.strCarrier (shoreKindCharts M) T)
local notation "LS[" T "]" => longPhi (shoreFamily M) s t (KindCharts.strCarrier (shoreKindCharts M) T)

/-- **The contraction `Z : H ⊗ (M ⊗ H) → H` over `𝒩'` is the contraction over `𝒩` beside `ℛ`.** -/
theorem joinRule_capConZ (hpc : IsPlace M s pc) :
    JoinRule (joinProd mR Γ[[false]] (joinProd mR Γ[[true]] Γ[[false]] LS[[false]])
        (successiveCarrierPassage LS[[true]] LS[[false]])) Γ[[false]]
      (capConZ M s pc) (capConZ M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc)) := by
  have a := JoinRule.assoc (frameMul_mulAssoc (shoreFamily M) t) Γ[[false]] Γ[[true]] Γ[[false]] LS[[true]]
    LS[[false]] (longPhi_rightProductLaw (shoreFamily M) s t _)
  have b := JoinRule.kron (m := mR) (joinRule_legCapN M s pc t hpc) (JoinRule.one Γ[[false]])
    (CommutesPass.passOne (cX := LS[[false]]))
  have c := joinRule_strConcatTo M s t [] [false] [false] rfl
  have k := (a.comp b).comp c
  unfold capConZ
  rw [← mul_coordRelabel', ← mul_coordRelabel', coordRelabel_prodAssoc_eq, coordRelabel_prodAssoc_eq]
  exact k.of_eq rfl rfl

variable (Xo : Type) [Fintype Xo] [DecidableEq Xo] in
/-- **The further lists of `H ⊗ X ⊗ M`, joined**, for a wire `X` that the lists do not touch and that `ℛ` passes by
`Φ_X`: `g_{HXM} = m_{H,XM} (Γ_H ⊗ m_{X,M} (𝟙 ⊗ Γ_M))`. -/
abbrev hxmJoin (ΦX : Matrix (Xo × CodeFamily.Tup (shoreFamily M) t) (CodeFamily.Tup (shoreFamily M) t × Xo) ℂ) :=
  joinProd mR Γ[[false]] (joinProd mR (unitJoin (CodeFamily.Tup (shoreFamily M) t) Xo) Γ[[true]] LS[[true]])
    (successiveCarrierPassage ΦX LS[[true]])

end Shores

section Readout

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)

/-- **The realisation read out of the string, on `H ⊗ X ⊗ M`** (Lemma 15.46): for the lift on the range of an isometry
`i` with `i i^* = Π`, `ρ_X = J_W (1 ⊗ ι ⊗ 1) V̂ i`, with `V̂ = genSandwich Z D_host ι_Ω` read on `H ⊗ X ⊗ M`. -/
theorem realOf_eq_genSandwich {k : ℕ} (sort : Fin (k + 2) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRange M d sort pc FP) {c : ℝ} (H : HostHyps pc c (X.pass [])) (Y : Lifted X)
    (i : Matrix (X.Xo × (((shoreFamily M).Tup sort × strType q [false]) × ((shoreFamily M).Tup sort × strType q [true])))
      Y.Λ.L ℂ)
    (hψ : Y.Λ.ψ = liftPsi pc c (X.pass []) i) (J : Readout M d sort) :
    realOf J Y = J X.word * ((1 : Matrix ((shoreFamily M).Tup sort × strType q [false])
        ((shoreFamily M).Tup sort × strType q [false]) ℂ) ⊗ₖ (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort ×
          strType q [true]) ((shoreFamily M).Tup sort × strType q [true]) ℂ))) *
      genSandwich (capConN M sort pc c) (liftHostPass (M := M) (sort := sort) X.pass) (omegaIns M sort pc) *
      i.submatrix (hxmEquiv X.Xo ((shoreFamily M).Tup sort × strType q [false])
        ((shoreFamily M).Tup sort × strType q [true])).symm id := by
  obtain ⟨hP, hPh, -, -⟩ := place_leg_facts M sort hpc
  have hA : liftEncoding Y = encodingHat pc c (X.pass []) * i := by
    rw [← liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita]
    exact liftEncodingR_eq_encodingHat Y i hψ
  set e := hxmEquiv X.Xo ((shoreFamily M).Tup sort × strType q [false]) ((shoreFamily M).Tup sort × strType q [true])
    with he
  set V := genSandwich (capConN M sort pc c) (liftHostPass (M := M) (sort := sort) X.pass) (omegaIns M sort pc)
    with hV
  have hVe : encodingHat pc c (X.pass []) = V.submatrix id e := by
    rw [hV, ← encodingHat_reindex H, Matrix.submatrix_submatrix, he]; simp
  have hVi : V.submatrix id e * i = V * i.submatrix e.symm id := by
    ext a l
    simp only [Matrix.mul_apply, submatrix_apply, id]
    exact (Fintype.sum_equiv e _ _ (fun w => by simp)).symm.trans rfl |>.symm
  unfold realOf
  rw [hA, hVe, hVi]
  simp only [Matrix.mul_assoc]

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
/-- **The passage of an object of grade zero through the host, read on `M ⊗ H`, over `𝒩'` is the passage over `𝒩`
beside `ℛ`**: the further lists, carried past the host, pass the object by `Φ_X = (objRhoOf X)^*` (proof of
Lemma 15.56, (iv)). -/
theorem joinRule_liftHostPass (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T))) :
    JoinRule (joinProd mR (unitJoin Rt X.Xo) (joinProd mR Γ[[true]] Γ[[false]] LS[[false]])
        (successiveCarrierPassage LS[[true]] LS[[false]]))
      (joinProd mR (joinProd mR Γ[[true]] Γ[[false]] LS[[false]]) (unitJoin Rt X.Xo)
        (objRhoOf M d X.word X.incl t)ᴴ)
      (liftHostPass (M := M) (sort := s) X.pass)
      (liftHostPass (M := M) (N := Pt + (n + 1)) (sort := CodeFamily.appendSort t s)
        (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
          positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).pass) := by
  have hFP := fun (T : List Bool) (b : Bool) => Corner.finePassOf_appended M xfer roots conj keep positive d t hpc
    (padded T) b
  have hk' := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X
  have hk : X.KeepsAll := GradeZeroRange.keepsAll xfer conj keep _
  have uρ := objRho_unitary M d t hpc hFP X hk'
  have r1 := JoinRule.kron (m := mR) (JoinRule.unlifted (R := Rt) (1 : Matrix X.Xo X.Xo ℂ))
    (joinRule_strConcatTo M s t [true] [false] (padded []) rfl)
    (strConcatTo_longStrPass Ks s t [true] [false] (padded []) rfl)
  have hpb := objectPass_appended M d t hpc hFP X hk []
  have hpb' : PassBeside Γ[padded []] (objPassAppended M d t (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer
      roots conj keep positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) X [])
      (X.pass []) (objRhoOf M d X.word X.incl t)ᴴᴴ := by
    rw [conjTranspose_conjTranspose]; exact hpb
  have r2 := JoinRule.of_passBeside (frameMul_leftUnitLaw (shoreFamily M) t) (frameMul_rightUnitLaw (shoreFamily M) t)
    Γ[padded []] LS[padded []] (furtherPass_unitAcross (shoreFamily M) s t _) (objRhoOf M d X.word X.incl t)ᴴ
    (by rw [conjTranspose_conjTranspose]; exact uρ.1) hpb'
  have r3 := JoinRule.kron (m := mR) (joinRule_strConcatTo_adjoint M s t [true] [false] (padded []) rfl)
    (JoinRule.unlifted (R := Rt) (1 : Matrix X.Xo X.Xo ℂ))
    (CommutesPass.passOne (cX := (objRhoOf M d X.word X.incl t)ᴴ))
  have k := (r1.comp r2).comp r3
  unfold liftHostPass
  exact k.of_eq (Matrix.mul_assoc _ _ _).symm (Matrix.mul_assoc _ _ _).symm

include xfer roots conj keep positive in
/-- **The encoding of the lift over `𝒩'`, read on `H ⊗ X ⊗ M`, is the encoding over `𝒩` beside `ℛ`**: the composite
`V̂ = genSandwich Z D_host ι_Ω` of the contraction, the passage of the object through the host and the insertion of
`Ω`, with the further lists joined on `H ⊗ X ⊗ M` on both sides. -/
theorem joinRule_encodingSandwich (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (c : ℝ) :
    JoinRule (hxmJoin M s t X.Xo (objRhoOf M d X.word X.incl t)ᴴ) (hxmJoin M s t X.Xo (objRhoOf M d X.word X.incl t)ᴴ)
      (genSandwich (capConN M s pc c) (liftHostPass (M := M) (sort := s) X.pass) (omegaIns M s pc))
      (genSandwich (capConN M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c)
        (liftHostPass (M := M) (N := Pt + (n + 1)) (sort := CodeFamily.appendSort t s)
          (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
            positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).pass)
        (omegaIns M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc))) := by
  have hk' := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X
  have hRXM : RightProductLaw (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ LS[[true]]) mR :=
    rightProductLaw_of_leftProductLaw _ _ (longerPassN_unitary M xfer roots conj keep positive d s t hpc X hk')
      (longerPassN_leftProductLaw M xfer roots conj keep positive d s t hpc X hk')
  rw [capConN_eq_smul, capConN_eq_smul, genSandwich_smul_left, genSandwich_smul_left]
  refine JoinRule.smul _ ?_
  exact JoinRule.genSandwich (frameMul_mulAssoc (shoreFamily M) t) Γ[[false]] (unitJoin Rt X.Xo) Γ[[true]]
    LS[[false]] (objRhoOf M d X.word X.incl t)ᴴ LS[[true]] (longPhi_rightProductLaw (shoreFamily M) s t _) hRXM
    (joinRule_capConZ M s pc t hpc) (joinRule_liftHostPass M xfer roots conj keep positive d s t hpc X)
    (joinRule_omegaIns M s pc t hpc) (liftHostPass_commutes M xfer roots conj keep positive d s t hpc X hk')
    (omegaIns_commutes M s t hpc (frameUnit_transparent_rho (shoreFamily M) s t))

include xfer roots conj keep positive in
/-- **The inclusion of an object of grade zero into its string, beside `H` and `M`, over `𝒩'` is the inclusion over
`𝒩` beside `ℛ`**, with the further lists joined on `H ⊗ X ⊗ M` and on `H ⊗ W ⊗ M`. -/
theorem joinRule_inclHXM (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T))) :
    JoinRule (hxmJoin M s t X.Xo (objRhoOf M d X.word X.incl t)ᴴ) (readoutJoinHWM M d s t X.word)
      ((1 : Matrix ((shoreFamily M).Tup s × strType q [false]) ((shoreFamily M).Tup s × strType q [false]) ℂ) ⊗ₖ
        (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ)))
      ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
          ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ℂ) ⊗ₖ
        (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])
          ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ℂ))) := by
  have hk' := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X
  exact JoinRule.kron (m := mR) (JoinRule.one Γ[[false]])
    (JoinRule.kron (m := mR) (JoinRule.unlifted (R := Rt) X.incl) (JoinRule.one Γ[[true]])
      (CommutesPass.passOne (cX := LS[[true]])))
    ((objIncl_commutes M xfer roots conj keep positive d s t hpc X hk').passKron
      (CommutesPass.passOne (cX := LS[[true]])))

end Charged

section Close

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)
  {Xo H M H' M' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M]
  [Fintype H'] [DecidableEq H'] [Fintype M'] [DecidableEq M']

/-- `Γ` on `H ⊗ X ⊗ M` after the adjoint of `Γ` beside `X` is the regrouping, for coisometric `Γ`. -/
theorem gamma_hxm_mul_adjoint (Γh : Matrix (H × F.Tup t) H' ℂ) (Γm : Matrix (M × F.Tup t) M' ℂ)
    (hh : Γh * Γhᴴ = 1) (hm : Γm * Γmᴴ = 1) :
    (Γh ⊗ₖ (Carrier.assocMat Xo M (F.Tup t) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Γm))) *
        (((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ).submatrix (hxmEquiv Xo H' M').symm id =
      (1 : Matrix ((H × F.Tup t) × ((Xo × M) × F.Tup t)) ((H × F.Tup t) × ((Xo × M) × F.Tup t)) ℂ).submatrix id
        (longIdx1 Xo H M (F.Tup t)) := by
  have eh : ∀ a b, ∑ h'', Γh a h'' * star (Γh b h'') = if a = b then 1 else 0 := by
    intro a b; have e := congrFun (congrFun hh a) b
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using e
  have em : ∀ a b, ∑ m'', Γm a m'' * star (Γm b m'') = if a = b then 1 else 0 := by
    intro a b; have e := congrFun (congrFun hm a) b
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using e
  ext ⟨⟨h, r₁⟩, ⟨⟨x, mm⟩, r₂⟩⟩ ⟨x', ⟨⟨h', r₁'⟩, ⟨m', r₂'⟩⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Carrier.assocMat_mul_apply, submatrix_apply, id, conjTranspose_apply, hxmEquiv,
    Equiv.coe_fn_symm_mk, kroneckerMap_apply, Matrix.one_apply, longIdx1, Equiv.coe_fn_mk, Fintype.sum_prod_type,
    apply_ite star, star_one, star_zero, star_mul', ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Prod.mk.injEq]
  have e2 : ∑ a, ∑ b, Γh (h, r₁) a * Γm (mm, r₂) b * (star (Γh (h', r₁') a) * star (Γm (m', r₂') b)) =
      (∑ a, Γh (h, r₁) a * star (Γh (h', r₁') a)) * ∑ b, Γm (mm, r₂) b * star (Γm (m', r₂') b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e2, eh, em]
  by_cases hx : x = x' <;> by_cases h1 : h = h' <;> by_cases h2 : r₁ = r₁' <;> by_cases h3 : mm = m' <;>
    by_cases h4 : r₂ = r₂' <;> simp [hx, h1, h2, h3, h4]

/-- **The embedding of `X^♮ ⊗ ℛ` read with the further lists joined on `H ⊗ X ⊗ M` is the regrouping** (proof of
Lemma 15.56, (v)): `g_{HXM} J = 1` up to the coordinates, for `g_{HXM} = m_{H,XM}(Γ_H ⊗ m_{X,M}(𝟙 ⊗ Γ_M))` and the
embedding `J` built from the same passage `Φ_N = Φ_X · Φ_M`. -/
theorem joinProd_longEmbed (ΦX : Matrix (Xo × F.Tup t) (F.Tup t × Xo) ℂ) (ΦM : Matrix (M × F.Tup t) (F.Tup t × M) ℂ)
    (Γh : Matrix (H × F.Tup t) H' ℂ) (Γm : Matrix (M × F.Tup t) M' ℂ) (huM : UnitAcross ΦM)
    (hN : successiveCarrierPassage ΦX ΦM * (successiveCarrierPassage ΦX ΦM)ᴴ = 1)
    (hh : Γh * Γhᴴ = 1) (hm : Γm * Γmᴴ = 1) :
    joinProd (F.frameMul t) Γh (joinProd (F.frameMul t) (unitJoin (F.Tup t) Xo) Γm ΦM)
        (successiveCarrierPassage ΦX ΦM) *
        (longEmbed F t (successiveCarrierPassage ΦX ΦM)ᴴ Γh Γm).submatrix (hxmEquiv Xo H' M').symm id =
      (1 : Matrix ((H × (Xo × M)) × F.Tup t) ((H × (Xo × M)) × F.Tup t) ℂ).submatrix id
        (longIdx2 Xo H M (F.Tup t)) := by
  set ΦN := successiveCarrierPassage ΦX ΦM with hΦN
  set Lm := longMul H ΦN (F.frameMul t) with hLm
  have hg : joinProd (F.frameMul t) Γh (joinProd (F.frameMul t) (unitJoin (F.Tup t) Xo) Γm ΦM) ΦN =
      Lm * (Γh ⊗ₖ (Carrier.assocMat Xo M (F.Tup t) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Γm))) := by
    unfold joinProd
    rw [show longMul Xo ΦM (F.frameMul t) * (unitJoin (F.Tup t) Xo ⊗ₖ Γm) =
      joinProd (F.frameMul t) (unitJoin (F.Tup t) Xo) Γm ΦM from rfl,
      joinProd_unit_left (frameMul_leftUnitLaw F t) Γm ΦM huM]
  have hE : (longEmbed F t ΦNᴴ Γh Γm).submatrix (hxmEquiv Xo H' M').symm id =
      (((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ).submatrix (hxmEquiv Xo H' M').symm id *
        (Lmᴴ).submatrix (longIdx1 Xo H M (F.Tup t)) (longIdx2 Xo H M (F.Tup t)) := by
    rw [longEmbed_eq_absJ, absJ_eq_longMul, ← hLm, ← Matrix.submatrix_id_id ((longMul H ΦN (F.frameMul t))ᴴ.submatrix
      (longIdx1 Xo H M (F.Tup t)) (longIdx2 Xo H M (F.Tup t))), ← hLm]
    ext a b
    simp only [submatrix_apply, Matrix.mul_apply, id]
  have hLL : Lm * Lmᴴ = 1 := longMul_coiso H ΦN (F.frameMul t) hN (listMul_coisometry F t)
  have h3 : (1 : Matrix ((H × F.Tup t) × ((Xo × M) × F.Tup t)) ((H × F.Tup t) × ((Xo × M) × F.Tup t)) ℂ).submatrix id
      (longIdx1 Xo H M (F.Tup t)) * (Lmᴴ).submatrix (longIdx1 Xo H M (F.Tup t)) (longIdx2 Xo H M (F.Tup t)) =
      (Lmᴴ).submatrix id (longIdx2 Xo H M (F.Tup t)) := by
    rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]
  have h4 : Lm * (Lmᴴ).submatrix id (longIdx2 Xo H M (F.Tup t)) = (Lm * Lmᴴ).submatrix id (longIdx2 Xo H M (F.Tup t)) := by
    ext a b; simp only [Matrix.mul_apply, submatrix_apply, id]
  rw [hg, hE, Matrix.mul_assoc, ← Matrix.mul_assoc (Γh ⊗ₖ _), gamma_hxm_mul_adjoint F t Γh Γm hh hm, h3, h4, hLL]

end Close


end SymPlGH.Paper.Section15Steps
