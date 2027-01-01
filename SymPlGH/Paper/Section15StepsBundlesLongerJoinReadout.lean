module

public import SymPlGH.Paper.Section15StepsBundlesLongerJoinLegs
public import SymPlGH.Paper.Section15StepsBundlesLongerLists
public import SymPlGH.Paper.Section15StepsBundlesTauRealHost
public import SymPlGH.Paper.Section15StepsBundlesTauRealReadout

/-!
# Section 15.11, Lemma 15.56 (vi): the readouts of the strings over the longer lists

Over `𝒩' = 𝒩 ⊗ ℛ`, at a place of `𝒩`, at the passages of Lemma 15.39, the readout `J'_W : H' ⊗ W ⊗ M' → 𝒩' ⊗
(Vᵛ V Vᵛ V)^n` of a string `W` of fine classes (Lemma 15.46), read with the further lists joined on its two sides, is the
readout `J_W` over `𝒩` beside `ℛ`: `Γ J'_W = (J_W ⊗ 1) g_{HWM}`, `g_{HWM} = m_{H,WM} (Γ_H ⊗ m_{W,M}(𝟙 ⊗ Γ_M))`. By
induction on the string, as the readouts are built: the cap of the leg, the readout `ε (1_H ⊗ ȷ ⊗ 1_M)` of a letter,
and `ε (J_{[l]} ⊗ J_W)(1 ⊗ F_W)` with the splitter `F_W` (proof of Lemma 15.56, (iii) and (vi)).

* `readoutJoinWM`, `readoutJoinHWM`: the joined further lists on `W ⊗ M` and on `H ⊗ W ⊗ M`;
* `longOut_vecInsL_unit`, `joinRule_jmath`, `joinRule_letterString`, `joinRule_capRow`;
* `joinRule_stringHostPass`, `joinRule_hostSplitter`, `joinRule_juxtMat`;
* `joinRule_stringJ`: **every readout over `𝒩'` is the readout over `𝒩` beside `ℛ`**.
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {R : Type} [Fintype R] [DecidableEq R] {m : Matrix R (R × R) ℂ}
  {A A' B B' C C' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

/-- **The inverse associator of three products beside `ℛ`.** -/
theorem JoinRule.assoc_symm (hAs : MulAssoc m) (gA : Matrix (A × R) A' ℂ) (gB : Matrix (B × R) B' ℂ)
    (gC : Matrix (C × R) C' ℂ) (ΦB : Matrix (B × R) (R × B) ℂ) (ΦC : Matrix (C × R) (R × C) ℂ)
    (hRC : RightProductLaw ΦC m) :
    JoinRule (joinProd m (joinProd m gA gB ΦB) gC ΦC)
      (joinProd m gA (joinProd m gB gC ΦC) (successiveCarrierPassage ΦB ΦC))
      (Carrier.assocMat A B C)ᴴ (Carrier.assocMat A' B' C')ᴴ :=
  (JoinRule.assoc hAs gA gB gC ΦB ΦC hRC).symm_of_unitary assocMat_unitary.1 assocMat_unitary.2

/-- The rightward product law of two successive unitary passages with the leftward law. -/
theorem rightProductLaw_successive {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (ΦX : Matrix (X × R) (R × X) ℂ) (ΦY : Matrix (Y × R) (R × Y) ℂ) (hX : LeftProductLaw ΦX m)
    (hY : LeftProductLaw ΦY m) (uX : ΦX * ΦXᴴ = 1 ∧ ΦXᴴ * ΦX = 1) (uY : ΦY * ΦYᴴ = 1 ∧ ΦYᴴ * ΦY = 1) :
    RightProductLaw (successiveCarrierPassage ΦX ΦY) m := by
  have hs := successiveCarrierPassage_unitary ΦX ΦY uX.2 uX.1 uY.2 uY.1
  exact rightProductLaw_of_leftProductLaw _ _ ⟨hs.2, hs.1⟩ (leftProductLaw_successive _ _ _ hX hY)

/-- **A unit factor dropped beside `ℛ`**: `(v^* ⊗ 1) α (1_U ⊗ Γ) = Γ v'^*` for the insertion `v` of the one vector of a
one-point wire `U`. -/
theorem vecInsL_unit_drop {U X X' : Type} [Fintype U] [DecidableEq U] [Unique U] [Fintype X] [DecidableEq X]
    [Fintype X'] [DecidableEq X'] (Γ : Matrix (X × R) X' ℂ) :
    ((vecInsL (X := X) (fun _ : U => (1 : ℂ)))ᴴ ⊗ₖ (1 : Matrix R R ℂ)) *
        (Carrier.assocMat U X R * ((1 : Matrix U U ℂ) ⊗ₖ Γ)) =
      Γ * (vecInsL (X := X') (fun _ : U => (1 : ℂ)))ᴴ := by
  ext ⟨x, r⟩ ⟨u, x'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, kroneckerMap_apply, conjTranspose_apply, vecInsL, of_apply, star_mul', star_one,
    one_mul, apply_ite star, star_zero, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Carrier.assocMat_mul_apply]
  rw [Unique.eq_default u]
  simp

/-- A map commuting with the passages has its two-sided inverse commuting with them. -/
theorem commutesPass_of_inverse {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype D]
    [DecidableEq D] {c : Matrix (X × D) (D × X) ℂ} {c' : Matrix (Y × D) (D × Y) ℂ} {f : Matrix Y X ℂ}
    {g : Matrix X Y ℂ} (hgf : g * f = 1) (hfg : f * g = 1) (h : CommutesPass c c' f) : CommutesPass c' c g := by
  unfold CommutesPass at h ⊢
  calc c * ((1 : Matrix D D ℂ) ⊗ₖ g) = (g ⊗ₖ (1 : Matrix D D ℂ)) * ((f ⊗ₖ (1 : Matrix D D ℂ)) * c) *
        ((1 : Matrix D D ℂ) ⊗ₖ g) := by
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hgf, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]
    _ = (g ⊗ₖ (1 : Matrix D D ℂ)) * c' * (((1 : Matrix D D ℂ) ⊗ₖ f) * ((1 : Matrix D D ℂ) ⊗ₖ g)) := by
        rw [← h]; simp only [Matrix.mul_assoc]
    _ = (g ⊗ₖ (1 : Matrix D D ℂ)) * c' := by
        rw [← mul_kronecker_mul, hfg, Matrix.one_mul, one_kronecker_one, Matrix.mul_one]

/-- The inverse of the right unitor, as a relabelling. -/
theorem relabelR_rightUnitor {Y : Type} [Fintype Y] [DecidableEq Y] :
    relabelR (fun y : Y => ((y, ()) : Y × Unit)) * Carrier.rightUnitorMat Y = 1 ∧
      Carrier.rightUnitorMat Y * relabelR (fun y : Y => ((y, ()) : Y × Unit)) = 1 := by
  constructor
  · ext ⟨y, u⟩ ⟨y', u'⟩
    simp [Matrix.mul_apply, relabelR, Carrier.rightUnitorMat, Matrix.one_apply, Prod.ext_iff]
  · ext y y'
    simp [Matrix.mul_apply, relabelR, Carrier.rightUnitorMat, Matrix.one_apply, Fintype.sum_prod_type, eq_comm]

end Generic

section Unit

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool) {Y : Type} [Fintype Y]
  [DecidableEq Y]

/-- **The unit of `𝒩'` inserted beside a wire, read through `Γ`, is the unit of `𝒩` beside the wire and the unit of
`ℛ`**: `Γ (𝟙_{𝒩'} ⊗ y) = (𝟙_𝒩 ⊗ y) ⊗ 𝟙_ℛ`. -/
theorem longOut_vecInsL_unit (Pc : F.Carrier Y) :
    longOut F s t Pc * vecInsL (X := Y) (F.frameUnit (CodeFamily.appendSort t s)) =
      (vecInsL (X := Y) (F.frameUnit s) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * unitJoin (F.Tup t) Y := by
  have hu := framePassage_unitAcross F t Pc
  ext ⟨⟨g, y⟩, r⟩ y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin t s]
  simp only [longOut_apply', vecInsL, of_apply, CodeFamily.frameUnit, one_mul, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [hu y r y', Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, vecInsL, of_apply, CodeFamily.frameUnit, Matrix.one_apply, unitJoin_apply, one_mul,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

end Unit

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

local notation "Ks" => shoreKindCharts M
local notation "mR" => CodeFamily.frameMul (shoreFamily M) t
local notation "Rt" => CodeFamily.Tup (shoreFamily M) t
local notation "Γ[" T "]" => longOut (shoreFamily M) s t (KindCharts.strCarrier (shoreKindCharts M) T)
local notation "LS[" T "]" => longPhi (shoreFamily M) s t (KindCharts.strCarrier (shoreKindCharts M) T)
local notation "ΦW[" L "]" => (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
local notation "ΦF[" b "]" => (listRhoPass (shoreFamily M) t (fineCarrier M d b))ᴴ
local notation "s4" => CodeFamily.appendSort t s
local notation "pc4" => CodeFamily.appendedConst (shoreFamily M) t s pc
local notation "Gm" => CodeFamily.Tup (shoreFamily M) s × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) s × strType q [false]

/-- **The further lists of `W ⊗ M`, joined**: `g_{WM} = m_{W,M} (𝟙 ⊗ Γ_M)`. -/
abbrev readoutJoinWM (L : List FineLetter) :=
  joinProd mR (unitJoin Rt (stringWire d L)) Γ[[true]] LS[[true]]

/-- **The further lists of `H ⊗ W ⊗ M`, joined**: `g_{HWM} = m_{H,WM} (Γ_H ⊗ g_{WM})`. -/
abbrev readoutJoinHWM (L : List FineLetter) :=
  joinProd mR Γ[[false]] (readoutJoinWM M d s t L) (successiveCarrierPassage ΦW[L] LS[[true]])

/-- **The action `ȷ` of a letter on the leg over `𝒩'` is `ȷ` over `𝒩` beside `ℛ`.** -/
theorem joinRule_jmath (hpc : IsPlace M s pc) (l : FineLetter) :
    JoinRule (unitJoin Rt (fineWire d l.1)) Γ[[true, false]] (jmath M d s pc l) (jmath M d s4 pc4 l) := by
  have hu := JoinRule.unlifted (R := Rt) (jmathLeg M d l.1)
  unfold JoinRule at hu ⊢
  rw [jmath_eq_returning_vecInsL M d s l, jmath_eq_returning_vecInsL M d (n := Pt + n) s4 l,
    ← Matrix.mul_assoc, longOut_returning M s t hpc [true, false], Matrix.mul_assoc, ← Matrix.mul_assoc Γ[[true, false]],
    longOut_vecInsL_unit, Matrix.mul_assoc, hu]
  simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

/-- The passage of the further lists through the string `[l]` and through its letter agree, through the unitor. -/
theorem rightUnitor_rho_comm (l : FineLetter) :
    CommutesPass ΦW[[l]] ΦF[l.1] (Carrier.rightUnitorMat (fineWire d l.1)) := by
  rw [← framePassage_objLetter M d t l]
  unfold CommutesPass
  simp only [listRhoPass, conjTranspose_conjTranspose]
  exact framePassage_hom_kron (CodeFamily.Carrier.hom_rightUnitor (objLetterCarrier M d l)) t

include xfer roots conj keep positive in
/-- **The readout of a string of one letter over `𝒩'` is its readout over `𝒩` beside `ℛ`.** -/
theorem joinRule_letterString (hpc : IsPlace M s pc) (l : FineLetter) :
    JoinRule (readoutJoinHWM M d s t [l]) Γ[realPow (wordLen [l])] (letterString M d s pc l)
      (letterString M d s4 pc4 l) := by
  have hAs := frameMul_mulAssoc (shoreFamily M) t
  have hRM : RightProductLaw LS[[true]] mR := longPhi_rightProductLaw (shoreFamily M) s t _
  have r1 := JoinRule.kron (m := mR) (JoinRule.one Γ[[false]])
    (JoinRule.kron (m := mR) (JoinRule.unlifted (R := Rt) (Carrier.rightUnitorMat (fineWire d l.1)))
      (JoinRule.one Γ[[true]]) (CommutesPass.passOne (cX := LS[[true]])))
    ((rightUnitor_rho_comm M d t l).passKron (CommutesPass.passOne (cX := LS[[true]])))
  have r2 := JoinRule.assoc hAs Γ[[false]] (unitJoin Rt (fineWire d l.1)) Γ[[true]] ΦF[l.1] LS[[true]] hRM
  have r3a := JoinRule.kron (m := mR) (JoinRule.one Γ[[false]]) (joinRule_jmath M d s t hpc l)
    (jmath_rho_natural M xfer roots conj keep positive d s t hpc l)
  have r3b := joinRule_strConcatTo M s t [false] [true, false] [false, true, false] rfl
  have r3 := JoinRule.kron (m := mR) (r3a.comp r3b) (JoinRule.one Γ[[true]]) (CommutesPass.passOne (cX := LS[[true]]))
  have r4 := joinRule_strConcatTo M s t [false, true, false] [true] realString rfl
  have k := ((r1.comp r2).comp r3).comp r4
  rw [letterString_eq_mul M d s l, letterReadout_eq_mul M d s l, letterString_eq_mul M d (n := Pt + n) s4 l,
    letterReadout_eq_mul M d (n := Pt + n) s4 l]
  exact k.of_eq (by simp only [Matrix.mul_assoc] <;> rfl) (by simp only [Matrix.mul_assoc] <;> rfl)

/-- The cap of the leg after the inclusion of `𝒩` into `𝒩 ⊗ ∅` is the cap onto `𝒩 ⊗ ∅`. -/
theorem vecInsR_legCap {N : ℕ} (sort : Fin (N + 2) → Bool) (p : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    vecInsR (X := CodeFamily.Tup (shoreFamily M) sort)
        (fun _ : strType q (realPow (wordLen ([] : List FineLetter))) => (1 : ℂ)) * legCap Ks sort p =
      legCapN M sort p := by
  ext ⟨g, u⟩ x
  simp [Matrix.mul_apply, vecInsR, legCapN]

/-- **The unit string dropped from `W ⊗ M`**, with the further lists joined. -/
theorem joinRule_dropUnit :
    JoinRule (readoutJoinWM M d s t []) Γ[[true]] (vecInsL (X := Gm) (fun _ : stringWire d [] => (1 : ℂ)))ᴴ
      (vecInsL (X := CodeFamily.Tup (shoreFamily M) s4 × strType q [true]) (fun _ : stringWire d [] => (1 : ℂ)))ᴴ := by
  unfold JoinRule readoutJoinWM
  rw [joinProd_unit_left (frameMul_leftUnitLaw (shoreFamily M) t) _ _ (furtherPass_unitAcross _ s t _)]
  haveI : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  rw [vecInsL_unit_drop]

include xfer roots conj keep positive in
/-- **The readout of the empty string over `𝒩'` is its readout over `𝒩` beside `ℛ`.** -/
theorem joinRule_capRow (hpc : IsPlace M s pc) (lam : ℂ) :
    JoinRule (readoutJoinHWM M d s t []) Γ[realPow (wordLen ([] : List FineLetter))] (capRow M d s pc lam)
      (capRow M d s4 pc4 lam) := by
  have hu := rhoWord_adjoint_unitary M t (wordCarrier M d [])
  have hM := longStrPass_unitary (shoreKindCharts M) s t [true]
  have hs := successiveCarrierPassage_unitary ΦW[[]] LS[[true]] hu.1 hu.2 hM.2 hM.1
  have hv : CommutesPass LS[[true]] (successiveCarrierPassage ΦW[[]] LS[[true]])
      (vecInsL (X := Gm) (fun _ : stringWire d [] => (1 : ℂ))) :=
    commutesPass_vecInsL (rhoNil_transparent M d t)
  have hdrop := hv.adjoint_of_passUnitary hM.1 hs.1
  have r1 := JoinRule.kron (m := mR) (JoinRule.one Γ[[false]]) (joinRule_dropUnit M d s t) hdrop
  have r2 := joinRule_legCapN M s pc t hpc
  have k := (r1.comp r2).smul lam⁻¹
  rw [capRow_eq_mul M d s lam, capRow_eq_mul M d (n := Pt + n) s4 lam, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (vecInsR _), ← Matrix.mul_assoc (vecInsR _), vecInsR_legCap, vecInsR_legCap]
  exact k

local notation "FPs[" h "]" => fun (T : List Bool) => Corner.bothSidesFP M xfer roots conj keep positive d s h (padded T)
local notation "FP4[" h "]" => fun (T : List Bool) => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
  positive d (CodeFamily.appendSort t s) (isPlace_appended M s t h) (padded T)

/-- The joined further lists of `M ⊗ H`. -/
abbrev readoutJoinMH := joinProd mR Γ[[true]] Γ[[false]] LS[[false]]

include xfer roots conj keep positive in
/-- **The passage of a string of fine classes through the host over `𝒩'` is the passage over `𝒩` beside `ℛ`.** -/
theorem joinRule_stringHostPass (hpc : IsPlace M s pc) (L : List FineLetter) :
    JoinRule (joinProd mR (unitJoin Rt (stringWire d L)) (readoutJoinMH M s t)
        (successiveCarrierPassage LS[[true]] LS[[false]]))
      (joinProd mR (readoutJoinMH M s t) (unitJoin Rt (stringWire d L)) ΦW[L])
      (stringHostPass FPs[hpc] L) (stringHostPass FP4[hpc] L) := by
  have r1 := JoinRule.kron (m := mR) (JoinRule.one (unitJoin Rt (stringWire d L)))
    (joinRule_strConcatTo M s t [true] [false] (padded []) rfl)
    (strConcatTo_longStrPass (shoreKindCharts M) s t [true] [false] (padded []) rfl)
  have hpb := stringPass_appended M d Γ[padded []]
    (longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded [])))
    (fun b => longer_finePass M xfer roots conj keep positive d s t hpc [] b) L
  have hpb' : PassBeside Γ[padded []] (stringThrough M d s4 pc4 FP4[hpc] [] L) (stringThrough M d s pc FPs[hpc] [] L)
      (ΦW[L])ᴴ := by
    rw [conjTranspose_conjTranspose]; exact hpb
  have r2 := JoinRule.of_passBeside (frameMul_leftUnitLaw (shoreFamily M) t) (frameMul_rightUnitLaw (shoreFamily M) t)
    Γ[padded []] LS[padded []] (furtherPass_unitAcross _ s t _) ΦW[L]
    (rhoWord_adjoint_unitary M t (wordCarrier M d L)).2 hpb'
  have r3 := JoinRule.kron (m := mR) (joinRule_strConcatTo_adjoint M s t [true] [false] (padded []) rfl)
    (JoinRule.one (unitJoin Rt (stringWire d L))) (CommutesPass.passOne (cX := ΦW[L]))
  have k := (r1.comp r2).comp r3
  unfold stringHostPass
  exact k.of_eq (by simp only [Matrix.mul_assoc] <;> rfl) (by simp only [Matrix.mul_assoc] <;> rfl)

/-- The rightward product law of `ρ_W^*` then `Φ_M`. -/
theorem rightProductLaw_wordM (L : List FineLetter) :
    RightProductLaw (successiveCarrierPassage ΦW[L] LS[[true]]) mR := by
  have hW : LeftProductLaw ΦW[L] mR := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact leftProductLaw_framePassage _ t _
  have uW := rhoWord_adjoint_unitary M t (wordCarrier M d L)
  exact rightProductLaw_successive _ _ hW (longPhi_leftProductLaw _ s t _) ⟨uW.2, uW.1⟩
    (longListPass_unitary (shoreFamily M) s t _)

/-- The rightward product law of the passage through `H ⊗ W ⊗ M`. -/
theorem rightProductLaw_wordHM (L : List FineLetter) :
    RightProductLaw (successiveCarrierPassage LS[[false]] (successiveCarrierPassage ΦW[L] LS[[true]])) mR := by
  have hW : LeftProductLaw ΦW[L] mR := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact leftProductLaw_framePassage _ t _
  have uW := rhoWord_adjoint_unitary M t (wordCarrier M d L)
  have uM := longListPass_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])
  have uWM := successiveCarrierPassage_unitary ΦW[L] LS[[true]] uW.1 uW.2 uM.2 uM.1
  exact rightProductLaw_successive _ _ (longPhi_leftProductLaw _ s t _)
    (leftProductLaw_successive _ _ _ hW (longPhi_leftProductLaw _ s t _))
    (longListPass_unitary (shoreFamily M) s t _) ⟨uWM.2, uWM.1⟩

include xfer roots conj keep positive in
/-- **The splitter over `𝒩'` is the splitter over `𝒩` beside `ℛ`.** -/
theorem joinRule_hostSplitter (hpc : IsPlace M s pc) (L : List FineLetter) :
    JoinRule (readoutJoinWM M d s t L)
      (joinProd mR Γ[[true]] (readoutJoinHWM M d s t L)
        (successiveCarrierPassage LS[[false]] (successiveCarrierPassage ΦW[L] LS[[true]])))
      (hostSplitter FPs[hpc] L) (hostSplitter FP4[hpc] L) := by
  have hAs := frameMul_mulAssoc (shoreFamily M) t
  have hRM : RightProductLaw LS[[true]] mR := longPhi_rightProductLaw (shoreFamily M) s t _
  have hom := JoinRule.insertRight (frameMul_rightUnitLaw (shoreFamily M) t) Γ[[true]]
    (joinProd mR Γ[[false]] Γ[[true]] LS[[true]]) (successiveCarrierPassage LS[[false]] LS[[true]]) (capVec M s pc)
    (capVec M s4 pc4) (joinProd_legs_capVec M s pc t hpc) (legKappa_transparent M s pc t hpc)
  have r1 := JoinRule.kron (m := mR) (JoinRule.one (unitJoin Rt (stringWire d L))) hom
    (capVecIns_longStrPass M s t hpc)
  have r2 := JoinRule.kron (m := mR) (JoinRule.one (unitJoin Rt (stringWire d L)))
    (JoinRule.assoc hAs Γ[[true]] Γ[[false]] Γ[[true]] LS[[false]] LS[[true]] hRM)
    (commutesPass_assoc LS[[true]] LS[[false]] LS[[true]])
  have r3 := JoinRule.assoc hAs (unitJoin Rt (stringWire d L)) (readoutJoinMH M s t) Γ[[true]]
    (successiveCarrierPassage LS[[true]] LS[[false]]) LS[[true]] hRM
  have r4 := JoinRule.kron (m := mR) (joinRule_stringHostPass M xfer roots conj keep positive d s t hpc L)
    (JoinRule.one Γ[[true]]) (CommutesPass.passOne (cX := LS[[true]]))
  have r5 := JoinRule.assoc_symm hAs (readoutJoinMH M s t) (unitJoin Rt (stringWire d L)) Γ[[true]] ΦW[L] LS[[true]]
    hRM
  have r6 := JoinRule.assoc_symm hAs Γ[[true]] Γ[[false]] (readoutJoinWM M d s t L) LS[[false]]
    (successiveCarrierPassage ΦW[L] LS[[true]]) (rightProductLaw_wordM M d s t L)
  have k := ((((r1.comp r2).comp r3).comp r4).comp r5).comp r6
  rw [hostSplitter_eq_composite M d s L, hostSplitter_eq_composite M d (n := Pt + n) s4 L]
  exact k.of_eq (by simp only [Matrix.mul_assoc] <;> rfl) (by simp only [Matrix.mul_assoc] <;> rfl)

include xfer roots conj keep positive in
/-- **The readout of a juxtaposition over `𝒩'` is the readout over `𝒩` beside `ℛ`**, when the readouts of the two
strings are, the second commuting with the passages of the further lists. -/
theorem joinRule_juxtMat (hpc : IsPlace M s pc) (l : FineLetter) (L₂ : List FineLetter)
    (J₁ : Matrix ((shoreFamily M).Tup s × strType q (realPow (wordLen [l]))) (Gh × (stringWire d [l] × Gm)) ℂ)
    (J₁' : Matrix ((shoreFamily M).Tup s4 × strType q (realPow (wordLen [l])))
      (((shoreFamily M).Tup s4 × strType q [false]) × (stringWire d [l] × ((shoreFamily M).Tup s4 × strType q [true]))) ℂ)
    (J₂ : Matrix ((shoreFamily M).Tup s × strType q (realPow (wordLen L₂))) (Gh × (stringWire d L₂ × Gm)) ℂ)
    (J₂' : Matrix ((shoreFamily M).Tup s4 × strType q (realPow (wordLen L₂)))
      (((shoreFamily M).Tup s4 × strType q [false]) × (stringWire d L₂ × ((shoreFamily M).Tup s4 × strType q [true]))) ℂ)
    (h₁ : JoinRule (readoutJoinHWM M d s t [l]) Γ[realPow (wordLen [l])] J₁ J₁')
    (h₂ : JoinRule (readoutJoinHWM M d s t L₂) Γ[realPow (wordLen L₂)] J₂ J₂')
    (c₂ : CommutesPass (hwmPass M d s t L₂) (longStrPass (shoreKindCharts M) s t (realPow (wordLen L₂))) J₂) :
    JoinRule (readoutJoinHWM M d s t (l :: L₂)) Γ[realPow (wordLen ([l] ++ L₂))]
      (juxtMat M d s pc FPs[hpc] [l] L₂ J₁ J₂) (juxtMat M d s4 pc4 FP4[hpc] [l] L₂ J₁' J₂') := by
  have hAs := frameMul_mulAssoc (shoreFamily M) t
  have hRM : RightProductLaw LS[[true]] mR := longPhi_rightProductLaw (shoreFamily M) s t _
  have huW₂ : UnitAcross ΦW[L₂] := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact framePassage_unitAcross _ t _
  have eU : unitJoin Rt (stringWire d (l :: L₂)) =
      joinProd mR (unitJoin Rt (fineWire d l.1)) (unitJoin Rt (stringWire d L₂)) ΦW[L₂] :=
    (joinProd_unit_unit (frameMul_leftUnitLaw (shoreFamily M) t) ΦW[L₂] huW₂).symm
  have eΦ : ΦW[l :: L₂] = successiveCarrierPassage ΦF[l.1] ΦW[L₂] := by
    rw [rhoWord_cons_adjoint M d t l L₂, framePassage_objLetter M d t l]
  have cb1 := (commutesPass_assoc ΦF[l.1] ΦW[L₂] LS[[true]]).adjoint_of_unitary assocMat_unitary.1
    assocMat_unitary.2
  have b1 := JoinRule.kron (m := mR) (JoinRule.one Γ[[false]])
    (JoinRule.assoc_symm hAs (unitJoin Rt (fineWire d l.1)) (unitJoin Rt (stringWire d L₂)) Γ[[true]] ΦW[L₂]
      LS[[true]] hRM) cb1
  have b2 := JoinRule.assoc hAs Γ[[false]] (unitJoin Rt (fineWire d l.1)) (readoutJoinWM M d s t L₂) ΦF[l.1]
    (successiveCarrierPassage ΦW[L₂] LS[[true]]) (rightProductLaw_wordM M d s t L₂)
  have cins : CommutesPass ΦF[l.1] ΦW[[l]] (relabelR (fun φ : fineWire d l.1 => ((φ, ()) : stringWire d [l]))) :=
    commutesPass_of_inverse (relabelR_rightUnitor (Y := fineWire d l.1)).1 (relabelR_rightUnitor (Y := fineWire d l.1)).2
      (rightUnitor_rho_comm M d t l)
  have b3 := JoinRule.kron (m := mR)
    (JoinRule.kron (m := mR) (JoinRule.one Γ[[false]])
      (JoinRule.unlifted (R := Rt) (relabelR (fun φ : fineWire d l.1 => ((φ, ()) : stringWire d [l])))) cins)
    (JoinRule.one (readoutJoinWM M d s t L₂)) (CommutesPass.passOne (cX := successiveCarrierPassage ΦW[L₂] LS[[true]]))
  have a2 := JoinRule.kron (m := mR) (JoinRule.one (joinProd mR Γ[[false]] (unitJoin Rt (stringWire d [l])) ΦW[[l]]))
    (joinRule_hostSplitter M xfer roots conj keep positive d s t hpc L₂)
    (hostSplitter_rho_braid M xfer roots conj keep positive d s t hpc L₂)
  have c1 := JoinRule.assoc hAs (joinProd mR Γ[[false]] (unitJoin Rt (stringWire d [l])) ΦW[[l]]) Γ[[true]]
    (readoutJoinHWM M d s t L₂) LS[[true]] (successiveCarrierPassage LS[[false]] (successiveCarrierPassage ΦW[L₂] LS[[true]]))
    (rightProductLaw_wordHM M d s t L₂)
  have c2 := JoinRule.kron (m := mR)
    (JoinRule.assoc_symm hAs Γ[[false]] (unitJoin Rt (stringWire d [l])) Γ[[true]] ΦW[[l]] LS[[true]] hRM)
    (JoinRule.one (readoutJoinHWM M d s t L₂))
    (CommutesPass.passOne (cX := successiveCarrierPassage LS[[false]] (successiveCarrierPassage ΦW[L₂] LS[[true]])))
  have a4 := JoinRule.kron (m := mR) h₁ h₂ c₂
  have a5 := joinRule_strConcatTo M s t (realPow (wordLen [l])) (realPow (wordLen L₂)) (realPow (wordLen ([l] ++ L₂)))
    (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append])
  have b1' := b1.congr_g (by
    show _ = joinProd mR Γ[[false]] (joinProd mR (unitJoin Rt (stringWire d (l :: L₂))) Γ[[true]] LS[[true]])
      (successiveCarrierPassage ΦW[l :: L₂] LS[[true]])
    rw [eU, eΦ]) rfl
  have hα := relabelR_split_eq (A := Gh) (F := fineWire d l.1) (W := stringWire d L₂) (Mm := Gm)
    (V := stringWire d [l]) (fun φ => ((φ, ()) : stringWire d [l]))
  have hα' := relabelR_split_eq (A := (shoreFamily M).Tup s4 × strType q [false]) (F := fineWire d l.1)
    (W := stringWire d L₂) (Mm := (shoreFamily M).Tup s4 × strType q [true])
    (V := stringWire d [l]) (fun φ => ((φ, ()) : stringWire d [l]))
  have kα : JoinRule (readoutJoinHWM M d s t (l :: L₂)) _
      (relabelR (fun p : Gh × (stringWire d (l :: L₂) × Gm) =>
        (((p.1, (p.2.1.1, ())), (p.2.1.2, p.2.2)) : (Gh × stringWire d [l]) × (stringWire d L₂ × Gm))))
      (relabelR (fun p : ((shoreFamily M).Tup s4 × strType q [false]) × (stringWire d (l :: L₂) ×
          ((shoreFamily M).Tup s4 × strType q [true])) =>
        (((p.1, (p.2.1.1, ())), (p.2.1.2, p.2.2)) : (((shoreFamily M).Tup s4 × strType q [false]) × stringWire d [l]) ×
          (stringWire d L₂ × ((shoreFamily M).Tup s4 × strType q [true]))))) :=
    ((b1'.comp b2).comp b3).of_eq ((Matrix.mul_assoc _ _ _).symm.trans hα.symm)
      ((Matrix.mul_assoc _ _ _).symm.trans hα'.symm)
  have k := (((((kα.comp a2).comp c1).comp c2).comp a4).comp a5)
  rw [juxtMat_eq_composite M d s l L₂ J₁ J₂, juxtMat_eq_composite M d (n := Pt + n) s4 l L₂ J₁' J₂',
    relabelL_regroup_eq, relabelL_regroup_eq]
  exact k.of_eq (by simp only [Matrix.mul_assoc] <;> rfl) (by simp only [Matrix.mul_assoc] <;> rfl)

include xfer roots conj keep positive in
/-- **Lemma 15.56 (vi), the readouts**: at a place, for every string `W` of fine classes, the readout `J'_W` over
`𝒩' = 𝒩 ⊗ ℛ`, with the further lists joined on its two sides, is the readout `J_W` over `𝒩` beside `ℛ`:
`Γ J'_W = (J_W ⊗ 1) g_{HWM}`. -/
theorem joinRule_stringJ (hpc : IsPlace M s pc) (lam : ℂ) :
    ∀ L : List FineLetter, JoinRule (readoutJoinHWM M d s t L) Γ[realPow (wordLen L)]
      (stringJ M d s pc FPs[hpc] lam L) (stringJ M d s4 pc4 FP4[hpc] lam L)
  | [] => joinRule_capRow M xfer roots conj keep positive d s t hpc lam
  | [l] => joinRule_letterString M xfer roots conj keep positive d s t hpc l
  | l :: l' :: L => by
    rw [stringJ_cons_cons, stringJ_cons_cons]
    exact joinRule_juxtMat M xfer roots conj keep positive d s t hpc l (l' :: L) _ _ _ _
      (joinRule_letterString M xfer roots conj keep positive d s t hpc l)
      (joinRule_stringJ hpc lam (l' :: L))
      (stringJ_rho_natural M xfer roots conj keep positive d s t hpc lam (l' :: L))

end Shores

end SymPlGH.Paper.Section15Steps
