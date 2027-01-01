module

public import SymPlGH.Paper.Section15StepsBundlesLongStringMaps
public import SymPlGH.Paper.Section15StepsBundlesLiftPassageForms
public import SymPlGH.Paper.Section15StepsBundlesLongerLists
public import SymPlGH.Paper.Section15StepsLiftsStringLiftBlocks

/-!
# Section 15.11, Lemma 15.56 (vi): the passages through the strings over the longer lists

Over `𝒩' = 𝒩 ⊗ ℛ`, at a place of `𝒩`, for an object `X` of grade zero and a string `T`, the passage `R̃'_{X,T}` of
Lemma 15.43(iv) over `𝒩'`, read through the embedding `J` of `X ⊗ H ⊗ M ⊗ ℛ` (`besideEmbed`) and through `Γ_T`, is
the passage `R̃_{X,T}` over `𝒩` beside the identity of `ℛ`.

* `longPassOut_eq`, `longPassIn_eq`: the comparison maps are the multiplications beside `ℛ` after `Γ`;
* `strPassT_eq_absPiS`: `R̃_{X,T} = (β_T ⊗ 1)(1 ⊗ K_T)` in coordinates;
* `longString_transport`: the identity carried to the coordinates of `Section15StepsBundlesLongStringAbstract`;
* `strPassT_core_full`: **`m_{U,W}(1 ⊗ J^*) R̃' (J ⊗ 1) = (R̃ ⊗ 1) m_{W,U}`** through `Γ_T`;
* `strPassT_core`: the same cut by `(Π ⊗ 1) ⊗ 1`.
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

section Forms

variable {U U' V R : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype V] [DecidableEq V]
  [Fintype R] [DecidableEq R]

/-- The target comparison is the multiplication beside `ℛ` after `Γ`. -/
theorem longPassOut_eq (Γ : Matrix (U × R) U' ℂ) (Ψ : Matrix (V × R) (R × V) ℂ) (m : Matrix R (R × R) ℂ) :
    longPassOut Γ Ψ m = longMul U Ψ m * (Γ ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ)) := by
  ext ⟨⟨u, v⟩, r⟩ ⟨u', ⟨v', r'⟩⟩
  simp only [longPassOut, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, longMul_apply, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The source comparison is the multiplication beside `ℛ` after `Γ`. -/
theorem longPassIn_eq (Γ : Matrix (U × R) U' ℂ) (Φ : Matrix (U × R) (R × U) ℂ) (m : Matrix R (R × R) ℂ) :
    longPassIn (V := V) Γ Φ m = longMul V Φ m * ((1 : Matrix (V × R) (V × R) ℂ) ⊗ₖ Γ) := by
  ext ⟨⟨v, u⟩, r⟩ ⟨⟨v', rv⟩, u'⟩
  simp only [longPassIn, longPassFurther, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, longMul_apply,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero, one_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq,
    ite_and, Finset.sum_mul]
  split_ifs
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rfl

theorem absJ_eq_longMul {H N : Type} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
    (ΦN : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ) : absJ (H := H) ΦN m = (longMul H ΦN m)ᴴ := by
  ext ⟨⟨h, ra⟩, ⟨n, rb⟩⟩ ⟨⟨h₁, n₁⟩, r⟩
  simp only [absJ, of_apply, conjTranspose_apply, longMul_apply, apply_ite star, star_sum, star_mul', star_zero]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem submatrix_mul3 {A B C D A' B' C' D' : Type} [Fintype B] [Fintype C] [Fintype B'] [Fintype C']
    (X : Matrix A B ℂ) (Y : Matrix B C ℂ) (Z : Matrix C D ℂ) (e₁ : A' → A) (e₂ : B' ≃ B) (e₃ : C' ≃ C) (e₄ : D' → D) :
    X.submatrix e₁ e₂ * Y.submatrix e₂ e₃ * Z.submatrix e₃ e₄ = (X * Y * Z).submatrix e₁ e₄ := by
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

theorem kron_submatrix_right {A B C D A' B' : Type} (X : Matrix C D ℂ) (Y : Matrix A B ℂ) (e : A' ≃ A) (f : B' ≃ B) :
    X ⊗ₖ Y.submatrix e f = (X ⊗ₖ Y).submatrix (Equiv.prodCongr (Equiv.refl C) e) (Equiv.prodCongr (Equiv.refl D) f) := by
  ext ⟨c, a⟩ ⟨d, b⟩
  rfl

theorem kron_submatrix_left {A B C D A' B' : Type} (Y : Matrix A B ℂ) (X : Matrix C D ℂ) (e : A' ≃ A) (f : B' ≃ B) :
    Y.submatrix e f ⊗ₖ X = (Y ⊗ₖ X).submatrix (Equiv.prodCongr e (Equiv.refl C)) (Equiv.prodCongr f (Equiv.refl D)) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  rfl

end Forms

section Reindex

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool) {U Xo H M H' M' : Type} [Fintype U] [DecidableEq U]
  [Fintype Xo] [DecidableEq Xo] [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M] [Fintype H'] [DecidableEq H']
  [Fintype M'] [DecidableEq M']

theorem longMul_besidePass (ΦH : Matrix (H × F.Tup t) (F.Tup t × H) ℂ)
    (ΦN : Matrix ((Xo × M) × F.Tup t) (F.Tup t × (Xo × M)) ℂ) (m : Matrix (F.Tup t) (F.Tup t × F.Tup t) ℂ) :
    longMul U (besidePass F t ΦH ΦN) m = (longMul U (successiveCarrierPassage ΦH ΦN) m).submatrix
      (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl U) (besideEquiv Xo H M)) (Equiv.refl _))
      (Equiv.prodCongr (Equiv.refl _) (longIdx2 Xo H M (F.Tup t))) := by
  ext ⟨⟨u, x, h, mm⟩, r⟩ ⟨⟨u', ru⟩, ⟨⟨x', h', m'⟩, rw⟩⟩
  simp only [longMul_apply, submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id, besideEquiv,
    longIdx2, Equiv.coe_fn_mk, besidePass, of_apply, successiveCarrierPassage_apply]

theorem longMul_reindexW (ΦU : Matrix (U × F.Tup t) (F.Tup t × U) ℂ) (m : Matrix (F.Tup t) (F.Tup t × F.Tup t) ℂ) :
    longMul (Xo × (H × M)) ΦU m = (longMul (H × (Xo × M)) ΦU m).submatrix
      (Equiv.prodCongr (Equiv.prodCongr (besideEquiv Xo H M) (Equiv.refl U)) (Equiv.refl _))
      (Equiv.prodCongr (longIdx2 Xo H M (F.Tup t)) (Equiv.refl _)) := by
  ext ⟨⟨⟨x, h, mm⟩, u⟩, r⟩ ⟨⟨⟨x', h', m'⟩, rw⟩, ⟨u', ru⟩⟩
  simp only [longMul_apply, submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id, besideEquiv,
    longIdx2, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : h = h' <;> by_cases h3 : mm = m' <;> simp [h1, h2, h3]

theorem legsBeside_eq (Γh : Matrix (H × F.Tup t) H' ℂ) (Γm : Matrix (M × F.Tup t) M' ℂ) :
    (1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm) =
      (Γh ⊗ₖ longBesideX Xo Γm).submatrix (longIdx1 Xo H M (F.Tup t)) (besideEquiv Xo H' M') := by
  ext ⟨x, ⟨h, r₁⟩, ⟨mm, r₂⟩⟩ ⟨x', h', m'⟩
  simp only [kroneckerMap_apply, submatrix_apply, longBesideX, longIdx1, besideEquiv, Equiv.coe_fn_mk,
    Equiv.prodAssoc_apply, Matrix.one_apply, id]
  split_ifs <;> ring

end Reindex

section Transport

variable {Uu Uq R W W' Gd Wa Wd : Type} [Fintype Uu] [DecidableEq Uu] [Fintype Uq] [DecidableEq Uq] [Fintype R]
  [DecidableEq R] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype Gd] [DecidableEq Gd]
  [Fintype Wa] [DecidableEq Wa] [Fintype Wd] [DecidableEq Wd]

/-- The passage through a string read through an embedding `J = G^* A` and `Γ`, transported to the coordinates in
which every factor is a reindexing of the constructions beside `ℛ`. -/
theorem longString_transport (Lψ : Matrix ((Uu × W) × R) ((Uu × R) × (W × R)) ℂ) (ΓU : Matrix (Uu × R) Uq ℂ)
    (G : Matrix Gd W' ℂ) (A : Matrix Gd (W × R) ℂ) (J : Matrix W' (W × R) ℂ) (R' : Matrix (Uq × W') (W' × Uq) ℂ)
    (Rt : Matrix (Uu × W) (W × Uu) ℂ) (LW : Matrix ((W × Uu) × R) ((W × R) × (Uu × R)) ℂ)
    (La : Matrix ((Uu × Wa) × R) ((Uu × R) × (Wa × R)) ℂ) (Mk : Matrix ((Uu × R) × (Wa × R)) ((Uu × R) × Wd) ℂ)
    (Y : Matrix ((Uu × R) × Wd) (Wd × (Uu × R)) ℂ) (Nk : Matrix (Wd × (Uu × R)) ((Wa × R) × (Uu × R)) ℂ)
    (Z : Matrix ((Uu × Wa) × R) ((Wa × Uu) × R) ℂ) (Lw : Matrix ((Wa × Uu) × R) ((Wa × R) × (Uu × R)) ℂ)
    (e0 : (Uu × W) × R ≃ (Uu × Wa) × R) (c1 : (Uu × R) × (W × R) ≃ (Uu × R) × (Wa × R))
    (c2 : (Uu × R) × Gd ≃ (Uu × R) × Wd) (c3 : Gd × (Uu × R) ≃ Wd × (Uu × R))
    (c4 : (W × R) × (Uu × R) ≃ (Wa × R) × (Uu × R)) (d1 : (W × Uu) × R ≃ (Wa × Uu) × R)
    (hJ : J = Gᴴ * A) (hU : ΓUᴴ * ΓU = 1) (hψ : Lψ = La.submatrix e0 c1)
    (hA : (1 : Matrix (Uu × R) (Uu × R) ℂ) ⊗ₖ Aᴴ = Mk.submatrix c1 c2)
    (hR' : (ΓU ⊗ₖ G) * R' * (G ⊗ₖ ΓU)ᴴ = Y.submatrix c2 c3)
    (hA' : A ⊗ₖ (1 : Matrix (Uu × R) (Uu × R) ℂ) = Nk.submatrix c3 c4)
    (hRt : Rt ⊗ₖ (1 : Matrix R R ℂ) = Z.submatrix e0 d1) (hW : LW = Lw.submatrix d1 c4)
    (habs : La * Mk * Y * Nk = Z * Lw) :
    Lψ * (ΓU ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ)) * ((1 : Matrix Uq Uq ℂ) ⊗ₖ Jᴴ) * R' * (J ⊗ₖ (1 : Matrix Uq Uq ℂ)) =
      (Rt ⊗ₖ (1 : Matrix R R ℂ)) * (LW * ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ ΓU)) := by
  have e1 : (ΓU ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ)) * ((1 : Matrix Uq Uq ℂ) ⊗ₖ Jᴴ) =
      ((1 : Matrix (Uu × R) (Uu × R) ℂ) ⊗ₖ Aᴴ) * (ΓU ⊗ₖ G) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hJ, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have e2 : J ⊗ₖ (1 : Matrix Uq Uq ℂ) = (G ⊗ₖ ΓU)ᴴ * (A ⊗ₖ (1 : Matrix (Uu × R) (Uu × R) ℂ)) *
      ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ ΓU) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hU, hJ]
  calc _ = Lψ * ((1 : Matrix (Uu × R) (Uu × R) ℂ) ⊗ₖ Aᴴ) * ((ΓU ⊗ₖ G) * R' * (G ⊗ₖ ΓU)ᴴ) *
        (A ⊗ₖ (1 : Matrix (Uu × R) (Uu × R) ℂ)) * ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ ΓU) := by
        rw [Matrix.mul_assoc Lψ, e1, e2]; simp only [Matrix.mul_assoc]
    _ = (La * Mk * Y * Nk).submatrix e0 c4 * ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ ΓU) := by
        rw [hψ, hA, hR', hA', submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv]
    _ = _ := by rw [habs, ← submatrix_mul_equiv Z Lw e0 d1 c4, ← hRt, ← hW, Matrix.mul_assoc]

end Transport

section Shores

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {n : ℕ} (s : Fin (n + 2) → Bool)
  (pc : (shoreFamily M).Tup s → ℂ) (c : ℝ) {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- **The passage `R̃_{X,T}` in coordinates**: `(β_T ⊗ 1)(1 ⊗ K_T)`, `K_T` the insertion followed by `c_T`. -/
theorem strPassT_eq_absPiS (T : List Bool)
    (cT : Matrix (((shoreFamily M).Tup s × strType q (padded T)) × Xo) (Xo × ((shoreFamily M).Tup s × strType q (padded T))) ℂ) :
    strPassT M s pc c cT = (absPiS (strCon M s pc c T) (insPassS cT (strIns M s pc c T))).submatrix
      (Equiv.prodCongr (Equiv.refl _) (besideEquiv Xo _ _)) (Equiv.prodCongr (besideEquiv Xo _ _) (Equiv.refl _)) := by
  ext ⟨u, x, h, mm⟩ ⟨⟨x', h', m'⟩, u'⟩
  simp only [strPassT, blkPass, strBlkR, strBlk, of_apply, submatrix_apply, absPiS, insPassS, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, passageBlock, besideEquiv, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

end Shores

section Core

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ} (c : ℝ)

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.56, (vi): the passage through a string over the longer lists, in full**: the passage `R̃'_{X,T}` over
`𝒩'`, read through the embedding `J` and `Γ_T`, is `R̃_{X,T}` beside the identity of `ℛ`. -/
theorem strPassT_core_full (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll) (T : List Bool) :
    longPassOut (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) (besidePass (shoreFamily M) t (legHPass M s t) (longerPassN M xfer roots conj keep positive d s t hpc X)) ((shoreFamily M).frameMul t) *
        ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X))ᴴ) *
        strPassT (n := Pt + n) M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c
          (objPassAppended M d t (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) X T) *
        (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) =
      (strPassT M s pc c (X.pass T) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPassIn (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t) := by
  set ρ := objRhoOf M d X.word X.incl t with hρ
  set Γh := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) with hΓh
  set Γm := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) with hΓm
  set ΓE := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)) with hΓE
  set ΓU := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T) with hΓU
  set mR := (shoreFamily M).frameMul t with hmR
  have hFP : ∀ (T : List Bool) (b : Bool), PassBeside
      (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) b)
      (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) b)
      (listRhoPass (shoreFamily M) t (fineCarrier M d b)) :=
    fun T b => Corner.finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b
  have hk := GradeZeroRange.keepsAll xfer conj keep X
  have hS := objectPass_appended M d t hpc hFP X hk T
  generalize objPassAppended M d t (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) X T = cT' at hS ⊢
  have uρ := objRho_unitary M d t hpc hFP X hk'
  have ut := longStrPass_unitary (shoreKindCharts M) s t [true]
  have uN := successiveCarrierPassage_unitary ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (by rw [conjTranspose_conjTranspose]; exact uρ.2) (by rw [conjTranspose_conjTranspose]; exact uρ.1) ut.2 ut.1
  have hRN : RightProductLaw (longerPassN M xfer roots conj keep positive d s t hpc X) mR :=
    rightProductLaw_of_leftProductLaw _ _ ⟨uN.2, uN.1⟩ (objLongPassage_leftProductLaw M d t hpc hFP X hk' [true])
  have hK := insPassS_natural (X.pass T) (strIns M s pc c T) ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
    (objectPass_rho_braid M xfer roots conj keep positive d t hpc X hk' T) (strIns_natural M s pc c t hpc T)
  have habs := longMul_absPiS (strCon M s pc c T) (insPassS (X.pass T) (strIns M s pc c T)) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))) (longerPassN M xfer roots conj keep positive d s t hpc X) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) mR (fun r a b t' => (shoreFamily M).frameMul_assoc t r a b t')
    (listMul_coisometry (shoreFamily M) t) (longStrPass_unitary (shoreKindCharts M) s t [false]).1 uN.2 hRN
    (longPhi_rightProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) hK
  have hβ := strCon_long M s pc c t hpc T
  have hι := strIns_long M s pc c t hpc T
  have hKt := insPassS_tilde ΓE Γm ΓU cT'
    (strIns M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T) (X.pass T)
    (strIns M s pc c T) ρ _ _ mR hS hι
  have uE := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))
  have uU := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)
  have hconj := absPiS_conj ΓU Γh (longBesideX X.Xo Γm) ΓE uE.2
    (strCon M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T)
    (insPassS cT'
      (strIns M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T))
  rw [hβ, hKt] at hconj
  have hJ := longEmbed_eq_absJ (shoreFamily M) t (longerPassN M xfer roots conj keep positive d s t hpc X) Γh Γm
  rw [longPassOut_eq, longPassIn_eq]
  refine longString_transport (c2 := Equiv.prodCongr (Equiv.refl _) (longIdx1 X.Xo ((shoreFamily M).Tup s × strType q [false])
      ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup t)))
    (c3 := Equiv.prodCongr (longIdx1 X.Xo ((shoreFamily M).Tup s × strType q [false])
      ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup t)) (Equiv.refl _))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJ uU.2
    (longMul_besidePass (shoreFamily M) t (legHPass M s t) (longerPassN M xfer roots conj keep positive d s t hpc X) mR) ?_ ?_ ?_ ?_
    (longMul_reindexW (shoreFamily M) t _ mR) habs
  · rw [conjTranspose_submatrix, absJ_eq_longMul, conjTranspose_conjTranspose, kron_submatrix_right]
  · rw [legsBeside_eq (shoreFamily M) t Γh Γm,
      strPassT_eq_absPiS M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T,
      kron_submatrix_right, kron_submatrix_left, conjTranspose_submatrix]
    exact (submatrix_mul3 _ _ _ _ _ _ _).trans (congrArg (fun Z => Matrix.submatrix Z _ _) hconj)
  · rw [absJ_eq_longMul, kron_submatrix_left]
  · rw [strPassT_eq_absPiS M s pc c T, kron_submatrix_left]

/-- **Lemma 15.56, (vi): the passage through a string over the longer lists** (the form used for the passages of the
lift over `𝒩'`): `R̃'_{X,T}` read through `J` and `Γ_T` and cut to the range of `Π ⊗ 1` is `R̃_{X,T}` beside the
identity of `ℛ`, the further list of the string carried through `X ⊗ H ⊗ M` at the end. -/
theorem strPassT_core (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll) (T : List Bool) :
      longPassOut (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
          (besidePass (shoreFamily M) t (legHPass M s t) (longerPassN M xfer roots conj keep positive d s t hpc X)) ((shoreFamily M).frameMul t) *
          ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X))ᴴ) *
          strPassT (n := Pt + n) M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c (objPassAppended M d t (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) X T) *
          (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) *
          ((hostPiFull pc c (X.pass []) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) =
        (strPassT M s pc c (X.pass T) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          longPassIn (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
            (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t) *
          ((hostPiFull pc c (X.pass []) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) := by
  rw [strPassT_core_full M xfer roots conj keep positive d s t c hpc X hk' T]

end Core

end SymPlGH.Paper.Section15Steps
