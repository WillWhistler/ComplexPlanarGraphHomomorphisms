module

public import SymPlGH.Paper.Section15StepsTransferLetters
public import SymPlGH.Paper.Section15StepsLegCaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.36 (7e): the passage through the transfer wire commutes with the two actions of the list algebra

On `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y` the coarse classes of columns pass `Ȳ` and `Y` by the exchange and the host `Z` as
`D ⊗ L_{R,0}`; the entries of the passage `c_𝒱` of the fine classes of rows are natural for these passages
(the self-passage and the four-cycle are natural, (7b), (7d)), so they commute with the two actions of the
list algebra on `𝒱`. The isometry `Ξ` of `𝒱` into the string `Vᵛ V Vᵛ V` and the copying `δ ⊗ δ` are natural,
so `ι` carries the two actions on `𝒥` to those on `𝒱`; the range of `ι` being preserved by `c_𝒱`, the
compression `c_𝒥` commutes with the two actions on `𝒥`.

* `adjRight_trueHom`: a map natural for the passages of the coarse classes of columns commutes with the right
  action of the lists of these classes.
* `transferPass_actions`: Lemma 15.36, `c_𝒥` commutes with the two actions of the list algebra.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section TrueHom

variable {F : CodeFamily Bool} {X Y Z W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **A map natural for the passages of the coarse classes of columns**: it intertwines every entry of the
passages of the codes of the sort `true`. -/
def TrueHom (P : F.Carrier X) (Q : F.Carrier Y) (f : Matrix Y X ℂ) : Prop :=
  ∀ a b, passageBlock (Q.pass true) a b * f = f * passageBlock (P.pass true) a b

namespace TrueHom

variable {P : F.Carrier X} {Q : F.Carrier Y} {R : F.Carrier Z} {S : F.Carrier W}

theorem of_hom {f : Matrix Y X ℂ} (h : Carrier.Hom P Q f) : TrueHom P Q f := fun a b => h true a b

theorem trueComp {f : Matrix Y X ℂ} {g : Matrix Z Y ℂ} (h₁ : TrueHom P Q f) (h₂ : TrueHom Q R g) :
    TrueHom P R (g * f) := fun a b => by
  rw [← Matrix.mul_assoc, h₂, Matrix.mul_assoc, h₁, Matrix.mul_assoc]

theorem trueAdjoint {f : Matrix Y X ℂ} (h : TrueHom P Q f) : TrueHom Q P fᴴ := fun a b => by
  have e := congrArg conjTranspose (h a b)
  rw [conjTranspose_mul, conjTranspose_mul, ((Q.magic true).hermitian a b).eq,
    ((P.magic true).hermitian a b).eq] at e
  exact e.symm

theorem trueKron {f : Matrix Z X ℂ} {g : Matrix W Y ℂ} (h₁ : TrueHom P R f) (h₂ : TrueHom Q S g) :
    TrueHom (P.tensor Q) (R.tensor S) (f ⊗ₖ g) := fun a b => by
  simp only [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h₁, h₂]

theorem trueSum {ι : Type} (s : Finset ι) {f : ι → Matrix Y X ℂ} (h : ∀ i, TrueHom P Q (f i)) :
    TrueHom P Q (∑ i ∈ s, f i) := fun a b => by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h i a b

end TrueHom

/-- **A map natural for the passages of the coarse classes of columns commutes with the right action of the
lists of these classes**: `(1 ⊗ f) r(η) = r(η) (1 ⊗ f)`. -/
theorem adjRight_trueHom (k : ℕ) (P : F.Carrier X) (Q : F.Carrier Y) (f : Matrix Y X ℂ) (hf : TrueHom P Q f)
    (η : F.Tup (listR k) → ℂ) :
    ((1 : Matrix (F.Tup (listR k)) (F.Tup (listR k)) ℂ) ⊗ₖ f) * adjRight F (listR k) P η =
      adjRight F (listR k) Q η * ((1 : Matrix (F.Tup (listR k)) (F.Tup (listR k)) ℂ) ⊗ₖ f) := by
  have hb : F.framePassage Q (listR k) * ((1 : Matrix (F.Tup (listR k)) (F.Tup (listR k)) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (F.Tup (listR k)) (F.Tup (listR k)) ℂ)) * F.framePassage P (listR k) :=
    (matrixCarrierNaturality_iff_block (F.framePassage P (listR k)) (F.framePassage Q (listR k)) f).2 fun v w =>
      cableBlocks_intertwine (fun i => P.pass (listR k i)) (fun i => Q.pass (listR k i)) f
        (fun _ a b => hf a b) v w
  have uP := CodeFamily.cablePass_unitary (fun i => P.pass (listR k i)) (fun i => P.magic (listR k i))
  have uQ := CodeFamily.cablePass_unitary (fun i => Q.pass (listR k i)) (fun i => Q.magic (listR k i))
  have nat : ((1 : Matrix (F.Tup (listR k)) (F.Tup (listR k)) ℂ) ⊗ₖ f) * (F.framePassage P (listR k))ᴴ =
      (F.framePassage Q (listR k))ᴴ * (f ⊗ₖ (1 : Matrix (F.Tup (listR k)) (F.Tup (listR k)) ℂ)) := by
    calc ((1 : Matrix (F.Tup (listR k)) (F.Tup (listR k)) ℂ) ⊗ₖ f) * (F.framePassage P (listR k))ᴴ
        = (F.framePassage Q (listR k))ᴴ * (F.framePassage Q (listR k) *
            ((1 : Matrix (F.Tup (listR k)) (F.Tup (listR k)) ℂ) ⊗ₖ f)) * (F.framePassage P (listR k))ᴴ := by
          rw [← Matrix.mul_assoc, uQ.2, Matrix.one_mul]
      _ = (F.framePassage Q (listR k))ᴴ * (f ⊗ₖ (1 : Matrix (F.Tup (listR k)) (F.Tup (listR k)) ℂ)) := by
          rw [hb, Matrix.mul_assoc, Matrix.mul_assoc, uP.1, Matrix.mul_one]
  exact SymPlGH.Paper.AdjoiningNumbering.rightActM_carrierMap (F.frameMul (listR k)) _ _ f nat η

end TrueHom

section Compress

variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

/-- **An action carried by a compressing map commutes with the compressed entries.** Let `ι^* ι = κ P`,
`ι ι^* = κ Q` with `κ ≠ 0`, `Q ι = ι`, `P ι^* = ι^*`, let `B` commute with `Q`, `ι` carry the action `L_J` to `L_V`,
`B` commute with `L_V` and `P` with `L_J`. Then `ι^* B ι` commutes with `L_J`. -/
theorem compress_comm {ι : Matrix V J ℂ} {B : Matrix V V ℂ} {P : Matrix J J ℂ} {Q : Matrix V V ℂ}
    {LJ : Matrix J J ℂ} {LV : Matrix V V ℂ} {κ : ℂ} (hκ : κ ≠ 0) (hιι : ιᴴ * ι = κ • P)
    (hQ : ι * ιᴴ = κ • Q) (hBQ : B * Q = Q * B) (hQι : Q * ι = ι) (hPι : P * ιᴴ = ιᴴ)
    (hI : ι * LJ = LV * ι) (hB : B * LV = LV * B) (hP : P * LJ = LJ * P) :
    ιᴴ * B * ι * LJ = LJ * (ιᴴ * B * ι) := by
  have hQ' : Q = κ⁻¹ • (ι * ιᴴ) := by rw [hQ, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  calc ιᴴ * B * ι * LJ = ιᴴ * LV * (B * (Q * ι)) := by
        rw [hQι, Matrix.mul_assoc, hI, ← Matrix.mul_assoc, Matrix.mul_assoc ιᴴ, hB, ← Matrix.mul_assoc,
          Matrix.mul_assoc]
    _ = κ⁻¹ • ((ιᴴ * ι) * LJ * (ιᴴ * B * ι)) := by
        rw [← Matrix.mul_assoc B, hBQ, hQ', Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
        congr 1
        rw [Matrix.mul_assoc ιᴴ ι, hI]
        simp only [Matrix.mul_assoc]
    _ = LJ * (ιᴴ * B * ι) := by
        rw [hιι, Matrix.smul_mul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hκ, one_smul, hP]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P, hPι]

/-- The entries of a compressed passage. -/
theorem passageBlock_compressPass {X X' Y D : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] (A : Matrix Y X ℂ) (c : Matrix (X × D) (D × X') ℂ)
    (B : Matrix X' Y ℂ) (a b : D) :
    passageBlock ((A ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ B)) a b =
      A * Matrix.of (fun x x' => c (x, a) (b, x')) * B := by
  ext y y'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Matrix.of_apply]

/-- A relation `(A ⊗ 1) c = c (1 ⊗ A)` makes every entry of `c` commute with `A`. -/
theorem passageBlock_comm_of_kron {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    (c : Matrix (X × D) (D × X) ℂ) (A : Matrix X X ℂ)
    (h : (A ⊗ₖ (1 : Matrix D D ℂ)) * c = c * ((1 : Matrix D D ℂ) ⊗ₖ A)) (a b : D) :
    A * passageBlock c a b = passageBlock c a b * A :=
  ((commutesPass_iff_block c c A).1 h.symm a b).symm

end Compress

section Blocks

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
  {F : CodeFamily Bool}

/-- The entries of a successive passage are natural when those of the two passages are. -/
theorem TrueHom.successive_blocks {P : F.Carrier X} {Q : F.Carrier Y} {c1 : Matrix (X × D) (D × X) ℂ}
    {c2 : Matrix (Y × D) (D × Y) ℂ} (h1 : ∀ a b, TrueHom P P (passageBlock c1 a b))
    (h2 : ∀ a b, TrueHom Q Q (passageBlock c2 a b)) (a b : D) :
    TrueHom (P.tensor Q) (P.tensor Q) (passageBlock (successiveCarrierPassage c1 c2) a b) := by
  rw [passageBlock_successiveCarrierPassage]
  exact TrueHom.trueSum _ fun h => (h1 h b).trueKron (h2 a h)

end Blocks

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The carrier of `Ȳ ⊗ Z ⊗ Y`** in the coordinates of `𝒱`: the coarse classes of columns pass `Ȳ` and `Y`
(coordinates `S`) by the exchange, and the host `Z` as `D ⊗ L_{R,0}`. -/
abbrev vCarrier : (OF).Carrier (pair.rightSupport × ((pair.rightSupport × Fin q) × pair.rightSupport)) :=
  M.DL.tensor ((M.DL.tensor M.AR).tensor M.DL)

/-- The carrier of the string `Vᵛ V Vᵛ V`. -/
abbrev transferAmbCarrier : (OF).Carrier (Fin q × (Fin q × (Fin q × Fin q))) :=
  M.Lv.tensor (M.L1.tensor (M.Lv.tensor M.L1))

theorem DL_true_block (a b : (OF).X true) :
    passageBlock (M.DL.pass true) a b = if a = b then 1 else 0 := by
  rw [M.DL_true]; exact coordinateCodeExchange_block a b

/-- Every map of `S` is natural for the coarse classes of columns, which pass it by the exchange. -/
theorem trueHom_DL (f : Matrix pair.rightSupport pair.rightSupport ℂ) : TrueHom M.DL M.DL f := fun a b => by
  rw [DL_true_block]; split_ifs <;> simp

/-- **The entries of the four-cycle are natural** for the coarse classes of columns on `L_{R,0}`. -/
theorem fourCycle_blocks (d d' : pair.rightSupport) :
    TrueHom M.AR M.AR (passageBlock (fourCycleS charts.right charts.rightForm M.hadamard) d d') := by
  intro a b
  have h := M.fourCycle_hom true a b
  have e1 : passageBlock ((M.AR.tensor M.DL).pass true) a b =
      passageBlock (M.AR.pass true) a b ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ) := by
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    simp only [DL_true_block, kronecker_ite', kronecker_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e2 : passageBlock ((M.DL.tensor M.AR).pass true) a b =
      (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ passageBlock (M.AR.pass true) a b := by
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    simp only [DL_true_block, ite_kronecker', zero_kronecker, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e1, e2] at h
  exact (passageBlock_comm_of_kron _ _ h d d')

/-- **The entries of the passage `c_Z` of the host are natural** for the coarse classes of columns. -/
theorem hostZPass_blocks (d d' : pair.rightSupport) :
    TrueHom (M.DL.tensor M.AR) (M.DL.tensor M.AR) (passageBlock (hostZPass M) d d') := by
  rw [hostPass_eq_successive]
  exact TrueHom.successive_blocks (fun a b => trueHom_DL M _) (fun a b => fourCycle_blocks M a b) d d'

/-- The passage of the fine classes of rows through `Ȳ ⊗ Z ⊗ Y`, letter by letter. -/
abbrev vInnerPass :
    Matrix ((pair.rightSupport × ((pair.rightSupport × Fin q) × pair.rightSupport)) × pair.rightSupport)
      (pair.rightSupport × (pair.rightSupport × ((pair.rightSupport × Fin q) × pair.rightSupport))) ℂ :=
  successiveCarrierPassage (SymPlGH.Paper.StepsDualYB.mate (cornerPass M))
    (successiveCarrierPassage (hostZPass M) (cornerPass M))

/-- **The entries of the passage of the fine classes of rows through `Ȳ ⊗ Z ⊗ Y` are natural.** -/
theorem vInnerPass_blocks (d d' : pair.rightSupport) :
    TrueHom (vCarrier M) (vCarrier M) (passageBlock (vInnerPass M) d d') :=
  TrueHom.successive_blocks (fun a b => trueHom_DL M _)
    (TrueHom.successive_blocks (fun a b => hostZPass_blocks M a b) (fun a b => trueHom_DL M _)) d d'

theorem transferAmbPass_block (k : ℕ) (d d' : pair.rightSupport) :
    passageBlock (transferAmbPass M k) d d' =
      (1 : Matrix ((OF).Tup (listR k)) ((OF).Tup (listR k)) ℂ) ⊗ₖ passageBlock (vInnerPass M) d d' :=
  passageBlock_listPass _ _ _ d d'


/-- `U_m` is natural from `S` (passed by the exchange) into `V`: the corner wire is transparent. -/
theorem maskedSource_trueHom : TrueHom M.DL M.L1 charts.right.maskedSource := fun a b => by
  obtain ⟨-, -, -, hright, -⟩ := cornerProj_block M
  obtain ⟨-, hZU⟩ := maskedSource_laws M
  rw [DL_true_block, ← hZU, ← Matrix.mul_assoc, hright]
  split_ifs <;> simp

/-- `Ū_m` is natural from `S` into `Vᵛ`. -/
theorem maskedSourceBar_trueHom : TrueHom M.DL M.Lv (charts.right.maskedSource.map star) := fun a b => by
  obtain ⟨-, hZh, hleft⟩ := cornerProj_block_dual M
  obtain ⟨iso, -⟩ := maskedSource_laws M
  have hB : passageBlock (M.Lv.pass true) a b * (cornerZ charts)ᵀ = if a = b then (cornerZ charts)ᵀ else 0 := by
    have e := congrArg conjTranspose (hleft a b)
    rw [conjTranspose_mul, ((M.Lv.magic true).hermitian a b).eq, hZh] at e
    rw [e]; split_ifs
    · exact hZh
    · simp
  have hZU : (cornerZ charts)ᵀ * charts.right.maskedSource.map star = charts.right.maskedSource.map star := by
    ext i t
    have e := congrArg (fun A : Matrix pair.rightSupport pair.rightSupport ℂ => star (A t)) iso
    simp only [cornerZ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ s, ∑ j, charts.right.maskedSource j s * star (charts.right.maskedSource i s) *
        star (charts.right.maskedSource j t) =
        star (charts.right.maskedSource i s) * (if t = s then 1 else 0) := by
      intro s
      have es := congrArg (fun A : Matrix pair.rightSupport pair.rightSupport ℂ => A t s) iso
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at es
      rw [← es, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [DL_true_block, ← hZU, ← Matrix.mul_assoc, hB]
  split_ifs <;> simp

/-- The inner part of `Ξ`: `Ū_m ⊗ G_L ⊗ U_m` from `Ȳ ⊗ Z ⊗ Y` into `Vᵛ V Vᵛ V`. -/
def xiInner : Matrix (Fin q × (Fin q × (Fin q × Fin q))) (pair.rightSupport × ((pair.rightSupport × Fin q) ×
    pair.rightSupport)) ℂ :=
  Matrix.of fun a v => star (charts.right.maskedSource a.1 v.1) * hostZChart charts (a.2.1, a.2.2.1) v.2.1 *
    charts.right.maskedSource a.2.2.2 v.2.2

theorem ambEmbed_kron (k : ℕ) :
    ambEmbed M k = (1 : Matrix ((OF).Tup (listR k)) ((OF).Tup (listR k)) ℂ) ⊗ₖ xiInner (charts := charts) := by
  ext a v
  simp only [ambEmbed, xiInner, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> ring

theorem xiInner_eq : xiInner (charts := charts) =
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Carrier.assocMat (Fin q) (Fin q) (Fin q))ᴴ) *
      (charts.right.maskedSource.map star ⊗ₖ (hostZChart charts ⊗ₖ charts.right.maskedSource)) := by
  ext ⟨a1, ⟨a2, ⟨a3, a4⟩⟩⟩ ⟨v1, ⟨v2, v3⟩⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (a1, ((a2, a3), a4))]
  · simp [xiInner, kroneckerMap_apply, Carrier.assocMat, Matrix.conjTranspose_apply, Matrix.one_apply, mul_assoc]
  · rintro ⟨b1, ⟨⟨b2, b3⟩, b4⟩⟩ _ hne
    simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Carrier.assocMat, Matrix.of_apply]
    by_cases h1 : a1 = b1
    · subst h1
      rw [if_pos rfl, one_mul, if_neg, star_zero, zero_mul]
      rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    · rw [if_neg h1, zero_mul, zero_mul]
  · simp

/-- **`Ξ` is natural**: its inner part carries the passages of the coarse classes of columns through
`Ȳ ⊗ Z ⊗ Y` to those through `Vᵛ V Vᵛ V`. -/
theorem xiInner_trueHom : TrueHom (vCarrier M) (transferAmbCarrier M) (xiInner (charts := charts)) := by
  rw [xiInner_eq]
  exact ((maskedSourceBar_trueHom M).trueKron ((TrueHom.of_hom M.chart_hom).trueKron (maskedSource_trueHom M))).trueComp
    (TrueHom.of_hom ((Carrier.Hom.id M.Lv).kron (Carrier.Hom.assoc M.L1 M.Lv M.L1).adjoint))

theorem deltaTwo_eq_assoc : (deltaTwo (q := q)) =
    (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ * (deltaMat q ⊗ₖ deltaMat q) := by
  ext ⟨a1, ⟨a2, ⟨a3, a4⟩⟩⟩ ⟨j1, j2⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((a1, a2), (a3, a4))]
  · simp [deltaTwo, kroneckerMap_apply, Carrier.assocMat, Matrix.conjTranspose_apply]
  · rintro ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ _ hne
    simp only [Matrix.conjTranspose_apply, Carrier.assocMat, Matrix.of_apply]
    rw [if_neg, star_zero, zero_mul]
    intro h; obtain ⟨h1, h2, h3⟩ := h; subst h1; subst h2; exact hne (by rw [h3])
  · simp

/-- **`δ ⊗ δ` is natural** from `A ⊗ A` into `Vᵛ V Vᵛ V`. -/
theorem deltaTwo_trueHom : TrueHom (M.AL.tensor M.AL) (transferAmbCarrier M) (deltaTwo (q := q)) := by
  rw [deltaTwo_eq_assoc]
  exact TrueHom.of_hom ((M.AL_diagR.kron M.AL_diagR).comp (Carrier.Hom.assoc M.Lv M.L1 (M.Lv.tensor M.L1)).adjoint)

local instance vCoordDecEq' (k : ℕ) : DecidableEq (VCoord M k) :=
  inferInstanceAs (DecidableEq ((OF).Tup (listR k) ×
    (pair.rightSupport × ((pair.rightSupport × Fin q) × pair.rightSupport))))

theorem transferPlace_central (k : ℕ) (r : Fin k) (η : (OF).Tup (listR k) → ℂ) :
    (OF).frameProd (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) η =
      (OF).frameProd (listR k) η (placeOne (OF) (listR k) r charts.right.referenceClass) := by
  have h := placeOne_central (OF) (listR k) r charts.right.referenceClass M.flipsR
  funext z
  have e := congrFun (congrArg (· *ᵥ η) h) z
  simp only [listLeft, listRight, leftMulM, rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply] at e
  simp only [CodeFamily.frameProd]
  calc ∑ x, ∑ y, (OF).frameMul (listR k) z (x, y) * (placeOne (OF) (listR k) r charts.right.referenceClass) x * η y
      = ∑ y, (∑ x, (OF).frameMul (listR k) z (x, y) *
          (placeOne (OF) (listR k) r charts.right.referenceClass) x) * η y := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ y, (∑ s, (OF).frameMul (listR k) z (y, s) *
          (placeOne (OF) (listR k) r charts.right.referenceClass) s) * η y := e
    _ = _ := by simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

theorem adjLeft_place_comm {Y : Type} [Fintype Y] [DecidableEq Y] (k : ℕ) (r : Fin k)
    (η : (OF).Tup (listR k) → ℂ) :
    adjLeft (Y := Y) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) *
        adjLeft (Y := Y) (OF) (listR k) η =
      adjLeft (Y := Y) (OF) (listR k) η *
        adjLeft (Y := Y) (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) := by
  rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul,
    placeOne_central (OF) (listR k) r charts.right.referenceClass M.flipsR,
    listLeft_listRight_comm]

/-- **`ι` in factors**: `ι_𝒱 = (1 ⊗ Ξ_0^*) l(p) (1 ⊗ δ ⊗ δ)`. -/
theorem iotaV_factor (k : ℕ) (r : Fin k) :
    transferIotaV M k r = ((1 : Matrix ((OF).Tup (listR k)) ((OF).Tup (listR k)) ℂ) ⊗ₖ (xiInner (charts := charts))ᴴ) *
      (adjLeft (Y := Fin q × (Fin q × (Fin q × Fin q))) (OF) (listR k)
          (placeOne (OF) (listR k) r charts.right.referenceClass) *
        ((1 : Matrix ((OF).Tup (listR k)) ((OF).Tup (listR k)) ℂ) ⊗ₖ deltaTwo (q := q))) := by
  rw [iotaV_eq, ambEmbed_kron, conjTranspose_kronecker, conjTranspose_one,
    adjLeft_grad (W := Fin q × (Fin q × (Fin q × Fin q))) (OF) (listR k) r (refC M) M.flipsR, gradMat_ite]
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **`ι` carries the right action on `𝒥` to the right action on `𝒱`.** -/
theorem iotaV_right (k : ℕ) (r : Fin k) (η : (OF).Tup (listR k) → ℂ) :
    transferIotaV M k r * adjRight (OF) (listR k) (M.AL.tensor M.AL) η =
      adjRight (OF) (listR k) (vCarrier M) η * transferIotaV M k r := by
  have h1 := adjRight_trueHom k _ _ _ (deltaTwo_trueHom M) η
  have h2 := adjLeft_adjRight_comm (OF) (listR k) (transferAmbCarrier M)
    (placeOne (OF) (listR k) r charts.right.referenceClass) η
  have h3 := adjRight_trueHom k _ _ _ (xiInner_trueHom M).trueAdjoint η
  rw [iotaV_factor, Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc (adjLeft _ _ _), h2,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (adjRight _ _ _ η), h3]
  simp only [Matrix.mul_assoc]

/-- **`ι` carries the left action on `𝒥` to the left action on `𝒱`.** -/
theorem iotaV_left (k : ℕ) (r : Fin k) (η : (OF).Tup (listR k) → ℂ) :
    transferIotaV M k r * adjLeft (Y := Fin q × Fin q) (OF) (listR k) η =
      adjLeft (Y := pair.rightSupport × ((pair.rightSupport × Fin q) × pair.rightSupport)) (OF) (listR k) η *
        transferIotaV M k r := by
  have h1 := adjLeft_kron_comm (listR k) (deltaTwo (q := q)) (F := OF) η
  have h2 := adjLeft_place_comm M (Y := Fin q × (Fin q × (Fin q × Fin q))) k r η
  have h3 := adjLeft_kron_comm (listR k) (xiInner (charts := charts))ᴴ (F := OF) η
  rw [iotaV_factor, Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc (adjLeft _ _ _), h2,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (adjLeft _ _ η), h3]
  simp only [Matrix.mul_assoc]

theorem transferProj_left (k : ℕ) (r : Fin k) (η : (OF).Tup (listR k) → ℂ) :
    transferProj M k r * adjLeft (Y := Fin q × Fin q) (OF) (listR k) η =
      adjLeft (Y := Fin q × Fin q) (OF) (listR k) η * transferProj M k r := by
  have h2 := adjLeft_adjRight_comm (OF) (listR k) (M.AL.tensor M.AL) η
    (placeOne (OF) (listR k) r charts.right.referenceClass)
  rw [transferProj, returnProj, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, adjLeft_place_comm M k r η,
    Matrix.mul_assoc]

theorem transferProj_right (k : ℕ) (r : Fin k) (η : (OF).Tup (listR k) → ℂ) :
    transferProj M k r * adjRight (OF) (listR k) (M.AL.tensor M.AL) η =
      adjRight (OF) (listR k) (M.AL.tensor M.AL) η * transferProj M k r := by
  have h2 := adjLeft_adjRight_comm (OF) (listR k) (M.AL.tensor M.AL)
    (placeOne (OF) (listR k) r charts.right.referenceClass) η
  rw [transferProj, returnProj, Matrix.mul_assoc, ← adjRight_mul, ← transferPlace_central M k r, adjRight_mul,
    ← Matrix.mul_assoc, h2, Matrix.mul_assoc]

theorem passageBlock_smul' {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] (κ : ℂ)
    (c : Matrix (X × D) (D × X) ℂ) (a b : D) : passageBlock (κ • c) a b = κ • passageBlock c a b := by
  ext x x'
  rfl

/-- **Lemma 15.36, the passage `c_𝒥` commutes with the two actions of the list algebra** on `𝒩 ⊗ A ⊗ A`. The
finite-type input is that of the range step. -/
theorem transferPass_actions (k : ℕ) (r : Fin k)
    (hfin : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r))) :
    transferPass_actions_statement M k r := by
  intro η a b
  have hR := transfer_range_step M k r hfin
  have hκ := pow_ne_zero 2 (transferScale_ne_zero (pair := pair) (q := q))
  have hBQ := (commutesPass_iff_block _ _ _).1 hR a b
  have hPι : transferProj M k r * (transferIotaV M k r)ᴴ = (transferIotaV M k r)ᴴ := by
    have e := congrArg conjTranspose (iotaV_proj M k r)
    rwa [conjTranspose_mul, transferProj_selfAdjoint] at e
  have hblock : passageBlock (transferPass M k r) a b = ((q : ℂ) * (pair.rightSupport.card : ℂ)⁻¹) ^ 2 •
      ((transferIotaV M k r)ᴴ * passageBlock (transferAmbPass M k) a b * transferIotaV M k r) := by
    rw [transferPass, passageBlock_smul', passageBlock_compressPass]
    rfl
  have key : ∀ (LJ : Matrix ((OF).Tup (listR k) × (Fin q × Fin q)) ((OF).Tup (listR k) × (Fin q × Fin q)) ℂ)
      (LV : Matrix (VCoord M k) (VCoord M k) ℂ), transferIotaV M k r * LJ = LV * transferIotaV M k r →
      passageBlock (transferAmbPass M k) a b * LV = LV * passageBlock (transferAmbPass M k) a b →
      transferProj M k r * LJ = LJ * transferProj M k r →
      passageBlock (transferPass M k r) a b * LJ = LJ * passageBlock (transferPass M k r) a b := by
    intro LJ LV hI hB hP
    rw [hblock, Matrix.smul_mul, Matrix.mul_smul,
      compress_comm hκ (iotaV_isometry M k r) (rangeProj_eq M k r) hBQ (rangeProj_mul_iotaV M k r) hPι hI hB hP]
  refine ⟨key _ _ (iotaV_left M k r η) ?_ (transferProj_left M k r η),
    key _ _ (iotaV_right M k r η) ?_ (transferProj_right M k r η)⟩
  · rw [transferAmbPass_block, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  · rw [transferAmbPass_block]
    exact adjRight_trueHom k _ _ _ (vInnerPass_blocks M a b) η

end Corner

end SymPlGH.Paper.Section15Steps
