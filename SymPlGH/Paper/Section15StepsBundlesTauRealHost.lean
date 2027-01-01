module

public import SymPlGH.Paper.Section15StepsBundlesPhiNatural
public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsLiftsReadout

/-!
# Section 15.11, Lemma 15.56 (v): the host, the splitter and the passages of the further lists

Over `𝒩' = 𝒩 ⊗ ℛ` the further lists `ℛ` pass `𝒩 ⊗ Y` by `Φ_Y = longStrPass` and a string `W` of fine classes by
`ρ_W^*`, letter by letter. The passage `D_{host,W}` of `W` through the host and the splitter
`F_W = (D_{host,W} ⊗ 1_M)(1_{W M} ⊗ Ω)` commute with these passages: the Yang–Baxter relation of `ℛ`, the string `W`
and the host (Lemma 15.56 (iv)), with the concatenation `ε_{V,Vᵛ}` onto the host and the vector `Ω = ev^*(𝟙)`
(Lemma 15.56 (ii), (iii)).

* `transparent_mulVec_of_commutesPass`: a map of passages carries transparent vectors to transparent vectors.
* `frameUnit_transparent_rho`: the unit of `𝒩` is transparent for `ρ`.
* `capVec_transparent`, `capVecIns_longStrPass`: `Ω` is transparent, and `m ↦ m ⊗ Ω` is a map of passages.
* `stringHostPass_rho_braid`: `D_{host,W}`; `liftHostPass_rho_braid`: the passage of an object through the host.
* `hostSplitter_eq_composite`, `hostSplitter_rho_braid`: the splitter `F_W`.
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

section Generic

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A map of passages carries a transparent vector to a transparent vector.** -/
theorem transparent_mulVec_of_commutesPass {c : Matrix (X × D) (D × X) ℂ} {c' : Matrix (Y × D) (D × Y) ℂ}
    {f : Matrix Y X ℂ} (hf : CommutesPass c c' f) {v : X → ℂ} (hv : Transparent c v) :
    Transparent c' (f *ᵥ v) := by
  rw [commutesPass_iff_block] at hf
  intro a b
  rw [Matrix.mulVec_mulVec, hf a b, ← Matrix.mulVec_mulVec, hv a b]
  split_ifs <;> simp

/-- The entries of `α^* B`, `α` the associator. -/
theorem assocMat_conjTranspose_mul_apply {Z V : Type} [Fintype Z] [DecidableEq Z]
    (B : Matrix ((X × Y) × Z) V ℂ) (x : X) (y : Y) (z : Z) (v : V) :
    ((Carrier.assocMat X Y Z)ᴴ * B) (x, (y, z)) v = B ((x, y), z) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x, y), z)]
  · simp [Carrier.assocMat]
  · rintro ⟨⟨x', y'⟩, z'⟩ _ h
    simp only [Matrix.conjTranspose_apply, Carrier.assocMat, Matrix.of_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl, rfl⟩ := e; exact absurd rfl h
    · simp
  · simp

end Generic

section Unit

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The unit of `𝒩` is transparent for `ρ`**, the passage of the further lists through `𝒩`. -/
theorem frameUnit_transparent_rho :
    Transparent (listRhoPass F s (longTailCarrier F t)) (F.frameUnit s) :=
  transparent_of_passesTail F s t _ fun h A C => by
    simp only [CodeFamily.frameUnit, mul_one]
    exact long_sum_tailCross F s t h A C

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

local notation "LS" => longStrPass (shoreKindCharts M) s t
local notation "Gm" => CodeFamily.Tup (shoreFamily M) s × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) s × strType q [false]

/-- **The vector `Ω = ev^*(𝟙)` is transparent for the passages of the further lists through `H ⊗ M`**, at a place. -/
theorem capVec_transparent (hpc : IsPlace M s pc) :
    Transparent (successiveCarrierPassage (LS [false]) (LS [true])) (capVec M s pc) := by
  have hu1 := longStrPass_unitary (shoreKindCharts M) s t [false]
  have hu2 := longStrPass_unitary (shoreKindCharts M) s t [true]
  have hs := successiveCarrierPassage_unitary (LS [false]) (LS [true]) hu1.2 hu1.1 hu2.2 hu2.1
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) s (longTailCarrier (shoreFamily M) t)
  have hc : (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))ᴴ *
      listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t) = 1 := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact u1
  have h3 := (legCap_longStrPass M s t pc hpc).adjoint_of_passUnitary hs.2 hc
  unfold capVec
  exact transparent_mulVec_of_commutesPass h3 (frameUnit_transparent_rho (shoreFamily M) s t)

/-- **The insertion `m ↦ m ⊗ Ω` commutes with the passages of the further lists**, at a place:
`(Φ_M then Φ_H then Φ_M) (1 ⊗ ι_Ω) = (ι_Ω ⊗ 1) Φ_M`. -/
theorem capVecIns_longStrPass (hpc : IsPlace M s pc) :
    CommutesPass (LS [true]) (successiveCarrierPassage (LS [true]) (successiveCarrierPassage (LS [false]) (LS [true])))
      (vecInsR (X := Gm) (capVec M s pc)) :=
  commutesPass_vecInsR (capVec_transparent M s t hpc)

include xfer roots conj keep positive in
/-- **The Yang–Baxter relation of the further lists, a string of fine classes and the host** (Lemma 15.56 (iv)): the
passage `D_{host,W} = (ε^* ⊗ 1) c_{W,E} (1 ⊗ ε)` of a string `W` through the host, read on `M ⊗ H`, commutes with the
passages of the further lists, through `W` by `ρ_W^*` and through `M ⊗ H` by `Φ_M` then `Φ_H`. -/
theorem stringHostPass_rho_braid (hpc : IsPlace M s pc) (L : List FineLetter) :
    CommutesPass
      (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
        (successiveCarrierPassage (LS [true]) (LS [false])))
      (successiveCarrierPassage (successiveCarrierPassage (LS [true]) (LS [false]))
        (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ)
      (stringHostPass (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) L) := by
  have h1 := (CommutesPass.passOne (cX := (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ)).passKron
    (strConcatTo_longStrPass (shoreKindCharts M) s t [true] [false] (padded []) rfl)
  have h2 := stringThrough_rho_braid M xfer roots conj keep positive d t hpc [] L
  have h3 := (hostConc_longStrPass_adjoint M s t).passKron
    (CommutesPass.passOne (cX := (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ))
  have k := (h1.passComp h2).passComp h3
  unfold stringHostPass
  simpa only [Matrix.mul_assoc] using k

include xfer roots conj keep positive in
/-- **The Yang–Baxter relation of the further lists, an object of grade zero and the host** (Lemma 15.56 (iv)): the
passage `D_host = (ε^* ⊗ 1) c_{X,E} (1 ⊗ ε)` of an object `X` through the host commutes with the passages of the
further lists, through `X` by `Φ_X = (objRhoOf X)^*` and through `M ⊗ H` by `Φ_M` then `Φ_H`. -/
theorem liftHostPass_rho_braid (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X
      (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
        (isPlace_appended M s t hpc) (padded T))).KeepsAll) :
    CommutesPass
      (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ (successiveCarrierPassage (LS [true]) (LS [false])))
      (successiveCarrierPassage (successiveCarrierPassage (LS [true]) (LS [false])) (objRhoOf M d X.word X.incl t)ᴴ)
      (liftHostPass (M := M) (sort := s) X.pass) := by
  have h1 := (CommutesPass.passOne (cX := (objRhoOf M d X.word X.incl t)ᴴ)).passKron
    (strConcatTo_longStrPass (shoreKindCharts M) s t [true] [false] (padded []) rfl)
  have h2 := objectPass_rho_braid M xfer roots conj keep positive d t hpc X hk' []
  have h3 := (hostConc_longStrPass_adjoint M s t).passKron
    (CommutesPass.passOne (cX := (objRhoOf M d X.word X.incl t)ᴴ))
  have k := (h1.passComp h2).passComp h3
  unfold liftHostPass
  simpa only [Matrix.mul_assoc] using k

/-- **The splitter as a composite**: `F_W = α^* (D_{host,W} ⊗ 1_M) α (1_{W M} ⊗ ι_Ω)`, the associators `α` regrouping
`W ⊗ (M ⊗ (H ⊗ M))` into `(W ⊗ (M ⊗ H)) ⊗ M` and `((M ⊗ H) ⊗ W) ⊗ M` into `M ⊗ (H ⊗ (W ⊗ M))`. -/
theorem hostSplitter_eq_composite {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) s (shoreFineWires M d) pc (padded T)}
    (L : List FineLetter) :
    hostSplitter FP L =
      (Carrier.assocMat (Gm) (Gh) (stringWire d L × (Gm)))ᴴ *
        (Carrier.assocMat ((Gm) × (Gh)) (stringWire d L) (Gm))ᴴ *
        (stringHostPass FP L ⊗ₖ (1 : Matrix (Gm) (Gm) ℂ)) *
        Carrier.assocMat (stringWire d L) ((Gm) × (Gh)) (Gm) *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Carrier.assocMat (Gm) (Gh) (Gm)) *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ vecInsR (X := Gm) (capVec M s pc)) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  ext ⟨m₁, h₁, w₂, m'⟩ ⟨w, m⟩
  rw [assocMat_conjTranspose_mul_apply, assocMat_conjTranspose_mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Carrier.assocMat_mul_apply]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Carrier.assocMat_mul_apply, vecInsR, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_prod_type,
    hostSplitter, Finset.sum_ite_eq]
  simp only [Prod.ext_iff, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.eta]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

include xfer roots conj keep positive in
/-- **The splitter commutes with the passages of the further lists** (Lemma 15.56 (iv)): `F_W : W ⊗ M → M ⊗ H ⊗ W ⊗ M`,
the further lists passing `W` by `ρ_W^*` and `M`, `H` by `Φ_M`, `Φ_H`. -/
theorem hostSplitter_rho_braid (hpc : IsPlace M s pc) (L : List FineLetter) :
    CommutesPass
      (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ (LS [true]))
      (successiveCarrierPassage (LS [true]) (successiveCarrierPassage (LS [false])
        (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ (LS [true]))))
      (hostSplitter (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) L) := by
  set ΦW := (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ with hΦW
  have hI := (CommutesPass.passOne (cX := ΦW)).passKron (capVecIns_longStrPass M s t hpc)
  have hA1 := (CommutesPass.passOne (cX := ΦW)).passKron (commutesPass_assoc (LS [true]) (LS [false]) (LS [true]))
  have hA2 := commutesPass_assoc ΦW (successiveCarrierPassage (LS [true]) (LS [false])) (LS [true])
  have hD := (stringHostPass_rho_braid M xfer roots conj keep positive d s t hpc L).passKron
    (CommutesPass.passOne (cX := LS [true]))
  have hA3 := (commutesPass_assoc (successiveCarrierPassage (LS [true]) (LS [false])) ΦW (LS [true])).adjoint_of_unitary
    assocMat_unitary.1 assocMat_unitary.2
  have hA4 := (commutesPass_assoc (LS [true]) (LS [false]) (successiveCarrierPassage ΦW (LS [true]))).adjoint_of_unitary
    assocMat_unitary.1 assocMat_unitary.2
  have k := ((((hI.passComp hA1).passComp hA2).passComp hD).passComp hA3).passComp hA4
  rw [hostSplitter_eq_composite]
  simpa only [Matrix.mul_assoc] using k

end Shores

end SymPlGH.Paper.Section15Steps
