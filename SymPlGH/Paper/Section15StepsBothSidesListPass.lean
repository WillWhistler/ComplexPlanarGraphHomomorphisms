module

public import SymPlGH.Paper.Section15StepsBothSidesStrip
public import SymPlGH.Paper.Section15HostCarrierProduct
public import SymPlGH.Paper.Section15StepsShoreChartsKinds
public import SymPlGH.Paper.Section15StepsLiftsCap
public import SymPlGH.Paper.Section15StepsLiftsCups
public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Evaluation.Odd.Fine.PairedCrossing

/-!
# Section 15.11, Lemma 15.39 (7h): the fine classes pass the lists of both kinds

The fine classes of rows pass the list wire of any sort of numbers by the inverse `ρ = P_{𝒩D}^{-1}` of the passage
of the lists through them. This passage respects the product of the list algebra (the product law of the cabled
passage), and a place `p_c = γ_𝔩(e_{rsup}) γ_𝔯(e_{csup})` is transparent for it: the coarse classes of
rows pass `D` literally at `rsup`, and those of columns pass `D` by the exchange.

* `framePassage_natural`: the passage of the list wire through a carrier is natural for the product;
* `listRhoPass`, `rhoPass_mul`: `ρ` and the product of the lists;
* `cableBlocks_eq_zero_of`, `rhoPass_place_transparent`: a place is transparent for `ρ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Opened (cableBlocks cableBlocks_succ cablePass)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {N : ℕ} (w : Fin N → σ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of the list wire through a carrier is natural for the product of the list algebra.** -/
theorem framePassage_natural (P : F.Carrier Y) :
    MatrixPassNatural (successiveCablePassage (F.framePassage P w) (F.framePassage P w)) (F.framePassage P w)
      (F.frameMul w) := by
  rw [matrixPassNatural_iff_block]
  intro a u
  obtain ⟨x, y⟩ := u
  have h := CodeFamily.frameMul_cable F (fun t => P.pass t) (fun t => P.magic t) (fun t t' => P.braid t t') w a x y
  rw [Fintype.sum_prod_type]
  simpa only [passageBlock_successiveCablePassage, SymPlGH.Evaluation.Odd.Opened.passageBlock_cablePass] using h

/-- **The inverse passage `ρ` of the list wire through a carrier**: the carrier passes the lists. -/
abbrev listRhoPass (P : F.Carrier Y) : Matrix (F.Tup w × Y) (Y × F.Tup w) ℂ := (F.framePassage P w)ᴴ

theorem framePassage_unitary (P : F.Carrier Y) :
    F.framePassage P w * (F.framePassage P w)ᴴ = 1 ∧ (F.framePassage P w)ᴴ * F.framePassage P w = 1 :=
  CodeFamily.cablePass_unitary (fun i => P.pass (w i)) (fun i => P.magic (w i))

/-- **`ρ` respects the product of the lists**: `ρ (1 ⊗ m) = (m ⊗ 1) (ρ ρ)`. -/
theorem rhoPass_mul (P : F.Carrier Y) :
    CommutesPass (successiveCarrierPassage (listRhoPass F w P) (listRhoPass F w P)) (listRhoPass F w P) (F.frameMul w) := by
  have hN := framePassage_natural F w P
  unfold MatrixPassNatural at hN
  obtain ⟨u1, u2⟩ := framePassage_unitary F w P
  set U := F.framePassage P w
  have hS := successiveCablePassage_unitary U U u2 u1 u2 u1
  have e : successiveCarrierPassage (listRhoPass F w P) (listRhoPass F w P) = (successiveCablePassage U U)ᴴ := by
    rw [successiveCarrierPassage, conjTranspose_conjTranspose]
  unfold CommutesPass
  rw [e]
  calc Uᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ F.frameMul w)
      = Uᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ F.frameMul w) * (successiveCablePassage U U * (successiveCablePassage U U)ᴴ) := by
        rw [hS.2, Matrix.mul_one]
    _ = Uᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ F.frameMul w) * successiveCablePassage U U) * (successiveCablePassage U U)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = Uᴴ * (U * (F.frameMul w ⊗ₖ (1 : Matrix Y Y ℂ))) * (successiveCablePassage U U)ᴴ := by rw [hN]
    _ = _ := by rw [← Matrix.mul_assoc Uᴴ, u2, Matrix.one_mul]

end Generic

section Transparent

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {N : ℕ} {w : Fin N → σ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A cable vanishes when one of its factors does. -/
theorem cableBlocks_eq_zero_of (P : F.Carrier Y) (a c : F.Tup w) (i : Fin N)
    (h : passageBlock (P.pass (w i)) (a i) (c i) = 0) : cableBlocks (fun i => P.pass (w i)) a c = 0 := by
  unfold cableBlocks
  exact List.prod_eq_zero (List.mem_ofFn.2 ⟨i, h⟩)

theorem passageBlock_rhoPass (P : F.Carrier Y) (a b : Y) (z z' : F.Tup w) :
    passageBlock (listRhoPass F w P) a b z z' = star (cableBlocks (fun i => P.pass (w i)) z' z b a) := by
  simp only [passageBlock, listRhoPass, Matrix.conjTranspose_apply, Matrix.of_apply]
  rfl

/-- **A set of tuples that the cable does not leave has a transparent indicator** for `ρ`. -/
theorem rhoPass_transparent_ind (P : F.Carrier Y) (A : F.Tup w → Prop) [DecidablePred A]
    (h1 : ∀ z z', A z' → ¬ A z → cableBlocks (fun i => P.pass (w i)) z' z = 0)
    (h2 : ∀ z z', A z → ¬ A z' → cableBlocks (fun i => P.pass (w i)) z' z = 0) :
    Transparent (listRhoPass F w P) (fun z => if A z then 1 else 0) := by
  have hcol := CodeFamily.cableBlocks_colSum_of (fun i => P.pass (w i)) (fun i c => (P.magic (w i)).columnSum c)
  intro a b
  funext z
  simp only [Matrix.mulVec, dotProduct, passageBlock_rhoPass, mul_ite, mul_one, mul_zero]
  by_cases hz : A z
  · have e : ∑ z', (if A z' then star (cableBlocks (fun i => P.pass (w i)) z' z b a) else 0) =
        ∑ z', star (cableBlocks (fun i => P.pass (w i)) z' z b a) := by
      refine Finset.sum_congr rfl fun z' _ => ?_
      by_cases hz' : A z'
      · rw [if_pos hz']
      · rw [if_neg hz', h2 z z' hz hz']; simp
    rw [e, ← star_sum]
    have hs := congrFun (congrFun (hcol z) b) a
    simp only [Matrix.sum_apply, Matrix.one_apply] at hs
    rw [hs]
    by_cases hab : a = b
    · subst hab; simp [hz]
    · rw [if_neg (Ne.symm hab), if_neg hab]; simp
  · split_ifs <;> simp only [hz, if_false, Pi.zero_apply] <;> exact Finset.sum_eq_zero fun z' _ => by
      by_cases hz' : A z'
      · rw [if_pos hz', h1 z z' hz' hz]; simp
      · rw [if_neg hz']

end Transparent

section Actions

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {N : ℕ} {w : Fin N → σ}
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The passage of a carrier through a wire passes the lists**: if `u : Z Y → Y Z` is a map of carriers, the
carrier `Y` passes `𝒩 ⊗ Z` letter by letter the same way after the lists are carried past `Z`:
`(u ρ) (1 ⊗ P^*) = (P^* ⊗ 1) (ρ u)`, `P` the passage of the lists through `Z`. -/
theorem rhoPass_framePassage_comm (V : F.Carrier Y) (W : F.Carrier Z) {u : Matrix (Z × Y) (Y × Z) ℂ}
    (hu : CodeFamily.Carrier.Hom (V.tensor W) (W.tensor V) u) :
    CommutesPass (successiveCarrierPassage u (listRhoPass F w V)) (successiveCarrierPassage (listRhoPass F w V) u)
      (F.framePassage W w)ᴴ := by
  have hb := (CodeFamily.Carrier.hom_tensor_iff_braid V W u).1 hu
  have hc := ProbeHalfBraid.cablePass (fun i => V.pass (w i)) (fun i => W.pass (w i)) u (fun i => hb (w i))
  obtain ⟨u1, u2⟩ := framePassage_unitary F w V
  have h' := SymPlGH.Evaluation.Odd.Fine.ProbeHalfBraid.inverse_cross hc u2 u1
  have key := commutesPass_of_braid h'
  obtain ⟨v1, v2⟩ := framePassage_unitary F w W
  exact key.adjoint_of_unitary v2 v1

end Actions

section ActMaps

variable {F : CodeFamily Bool} {N : ℕ} (w : Fin N → Bool) {Y Z : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

theorem leftActMap_eq :
    leftActMap (F := F) w Z = (F.frameMul w ⊗ₖ (1 : Matrix Z Z ℂ)) * Carrier.assocMat (F.Tup w) (F.Tup w) Z := by
  ext ⟨x, t⟩ ⟨w1, w2, t'⟩
  rw [Carrier.mul_assocMat_apply]
  simp only [leftActMap, Matrix.of_apply, adjLeft, kroneckerMap_apply, listLeft,
    SymPlGH.Evaluation.Odd.Structure.leftMulM, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem mul_assocH_apply {X1 X2 X3 V : Type} [Fintype X1] [DecidableEq X1] [Fintype X2] [DecidableEq X2]
    [Fintype X3] [DecidableEq X3] (A : Matrix V (X1 × (X2 × X3)) ℂ) (v : V) (j : (X1 × X2) × X3) :
    (A * (Carrier.assocMat X1 X2 X3)ᴴ) v j = A v (j.1.1, (j.1.2, j.2)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.1.1, (j.1.2, j.2))]
  · simp [Carrier.assocMat]
  · rintro ⟨a, b, c⟩ _ h
    simp only [Matrix.conjTranspose_apply, Carrier.assocMat, Matrix.of_apply]
    rw [if_neg, star_zero, mul_zero]
    rintro ⟨h1, h2, h3⟩; exact h (by rw [h1, h2, h3])
  · simp

theorem rightActMap_eq (P : F.Carrier Z) :
    rightActMap (F := F) w P = leftActMap (F := F) w Z *
      (((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ (F.framePassage P w)ᴴ) * (Carrier.assocMat (F.Tup w) Z (F.Tup w))ᴴ) := by
  ext ⟨x, t⟩ ⟨⟨w1, t'⟩, η⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mul_assocH_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single w1]
  · simp only [if_true, rightActMap, Matrix.of_apply, adjRight, Evaluation.Odd.Structure.rightActM, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, leftActMap, adjLeft, kroneckerMap_apply,
      listLeft, SymPlGH.Evaluation.Odd.Structure.leftMulM, Matrix.one_apply, Fintype.sum_prod_type,
      Finset.sum_ite_eq, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ => by simp [ha]
  · simp

end ActMaps

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The coarse classes of rows pass the fine classes of rows literally at `rsup`.** -/
theorem DL_block_left {s : Bool} (hs : s = false) {a : (outerCodeFamily _ _ M.hL M.hR).X s}
    (ha : HEq a charts.left.referenceClass) (x : (outerCodeFamily _ _ M.hL M.hR).X s) (hx : x ≠ a) :
    passageBlock (M.DL.pass s) a x = 0 ∧ passageBlock (M.DL.pass s) x a = 0 := by
  subst hs
  obtain rfl := eq_of_heq ha
  have h1 := M.DL_leftBlock x
  rw [if_neg hx] at h1
  refine ⟨?_, h1⟩
  have hp := (M.DL.magic false).rowProduct charts.left.referenceClass x charts.left.referenceClass
  rw [if_neg hx, M.DL_leftBlock charts.left.referenceClass] at hp
  split_ifs at hp with hh
  · simpa using hp
  · exact absurd rfl hh

/-- **The coarse classes of columns pass the fine classes of rows by the exchange.** -/
theorem DL_block_right {t : Bool} (ht : t = true) (b x : (outerCodeFamily _ _ M.hL M.hR).X t) (hx : x ≠ b) :
    passageBlock (M.DL.pass t) b x = 0 ∧ passageBlock (M.DL.pass t) x b = 0 := by
  subst ht
  have e : ∀ u v : (outerCodeFamily _ _ M.hL M.hR).X true, u ≠ v → passageBlock (M.DL.pass true) u v = 0 := by
    intro u v huv
    rw [M.DL_true]
    erw [coordinateCodeExchange_block]
    exact if_neg huv
  exact ⟨e b x (Ne.symm hx), e x b hx⟩

/-- **A place is transparent for the passage `ρ` of the fine classes of rows through the lists.** -/
theorem rhoPass_place_transparent {N : ℕ} (sort : Fin N → Bool) {pc : (outerCodeFamily _ _ M.hL M.hR).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) : Transparent (listRhoPass (outerCodeFamily _ _ M.hL M.hR) sort M.DL) pc := by
  obtain ⟨l, r, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have fa := shore_flipsL M hl ha
  have fb := shore_flipsR M hr hb
  have hpi : place (outerCodeFamily _ _ M.hL M.hR) sort l r a b = fun z => if (z l = a ∧ z r = b) then 1 else 0 := by
    funext z
    have e := listLeft_rowSum (F := outerCodeFamily _ _ M.hL M.hR) sort (place (outerCodeFamily _ _ M.hL M.hR) sort l r a b) z
    rw [← e, listLeft_place sort fa fb, Finset.sum_eq_single z]
    · simp only [Matrix.diagonal_apply_eq, placeInd]
      by_cases h1 : z l = a <;> by_cases h2 : z r = b <;> simp [h1, h2]
    · intro w _ hw; exact Matrix.diagonal_apply_ne _ (Ne.symm hw)
    · simp
  rw [hpi]
  have zl : ∀ x, x ≠ a → passageBlock (M.DL.pass (sort l)) a x = 0 ∧ passageBlock (M.DL.pass (sort l)) x a = 0 :=
    fun x hx => DL_block_left M hl ha x hx
  have zr : ∀ x, x ≠ b → passageBlock (M.DL.pass (sort r)) b x = 0 ∧ passageBlock (M.DL.pass (sort r)) x b = 0 :=
    fun x hx => DL_block_right M hr b x hx
  refine rhoPass_transparent_ind M.DL _ (fun z z' hz' hz => ?_) (fun z z' hz hz' => ?_)
  · by_cases h1 : z l = a
    · have h2 : z r ≠ b := fun h2 => hz ⟨h1, h2⟩
      refine cableBlocks_eq_zero_of M.DL z' z r ?_
      rw [hz'.2]; exact (zr _ h2).1
    · refine cableBlocks_eq_zero_of M.DL z' z l ?_
      rw [hz'.1]; exact (zl _ h1).1
  · by_cases h1 : z' l = a
    · have h2 : z' r ≠ b := fun h2 => hz' ⟨h1, h2⟩
      refine cableBlocks_eq_zero_of M.DL z' z r ?_
      rw [hz.2]; exact (zr _ h2).2
    · refine cableBlocks_eq_zero_of M.DL z' z l ?_
      rw [hz.1]; exact (zl _ h1).2

end Shores

section Rows

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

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
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  (hfin : FinitePowerRays (transportedProjection (Corner.transferAmbPass M 1) (Corner.transferRangeProj M 1 0)))
  {N : ℕ} (sort : Fin N → Bool)

namespace Corner

/-- **The passage of the fine classes of rows through `𝒩 ⊗ T`**, the lists of any sort passed by `ρ`, then the
string by `u_T`. -/
abbrev rowListPass (T : List Bool) :
    Matrix (((shoreFamily M).Tup sort × strType q T) × pair.rightSupport)
      (pair.rightSupport × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
  successiveCarrierPassage (listRhoPass (shoreFamily M) sort M.DL) (stripPass M T)

/-- **The left action commutes with the passages**, the fine classes passing the list by `ρ`. -/
theorem rowListPass_left (T : List Bool) :
    CommutesPass (successiveCarrierPassage (listRhoPass (shoreFamily M) sort M.DL) (rowListPass M sort T))
      (rowListPass M sort T) (leftActMap (F := shoreFamily M) sort (strType q T)) := by
  rw [leftActMap_eq]
  exact (commutesPass_assoc _ _ _).passComp ((rhoPass_mul _ _ _).passKron CommutesPass.passOne)

include xfer roots conj keep positive d hfin in
/-- **The right action commutes with the passages**, the fine classes passing the list by `ρ`. -/
theorem rowListPass_right (T : List Bool) :
    CommutesPass (successiveCarrierPassage (rowListPass M sort T) (listRhoPass (shoreFamily M) sort M.DL))
      (rowListPass M sort T) (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) := by
  rw [rightActMap_eq]
  have s1 := (commutesPass_assoc (listRhoPass (shoreFamily M) sort M.DL) (stripPass M T)
    (listRhoPass (shoreFamily M) sort M.DL)).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have s2 := (CommutesPass.passOne (cX := listRhoPass (shoreFamily M) sort M.DL)).passKron
    (rhoPass_framePassage_comm (w := sort) M.DL ((shoreKindCharts M).strCarrier T)
      (stripPass_hom M xfer roots conj keep positive hfin d T))
  have s3 := rowListPass_left M sort T
  exact (s1.passComp s2).passComp s3

end Corner

end Rows

end SymPlGH.Paper.Section15Steps
