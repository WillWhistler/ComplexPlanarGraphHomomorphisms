module

public import SymPlGH.Paper.Section15StepsBundlesObjectShore
public import SymPlGH.Paper.Section15StepsLiftsBentWire
public import SymPlGH.Evaluation.Frames.CableBraid
public import SymPlGH.Core.ProbeHalfBraidReversed

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.56: the passage of an object and the further lists

Over the list algebra with further numbers `𝒩' = 𝒩 ⊗ ℛ`, the further lists `ℛ` pass `𝒩 ⊗ T⁺` by the inverse `ρ` of
the passage of `𝒩` through them, then the string by its passage `Φ_T`, and they pass an object `X` of grade zero by
`Φ_X`, the compression of their passage through the string of its letters. The passage of `X` through `𝒩 ⊗ T⁺` is a
map of these passages, the Yang–Baxter relation of `ℛ`, `X` and `𝒩 ⊗ T⁺`:
`(Φ_T then Φ_X) (1 ⊗ X.pass T) = (X.pass T ⊗ 1) (Φ_X then Φ_T)`.

* `probeHalfBraid_of_commutesPass`: a map of the successive passages is a half-braid;
* `commutesPass_successive`: the successive passage of two maps of passages is a map of passages;
* `transparent_of_passesTail`: an element of `𝒩` that passes `ℛ` by the exchange is transparent for `ρ`;
* `listRhoPass_returning`: the projection of the string returning to a place commutes with the passage of a carrier
  through `𝒩 ⊗ T`, the lists passed by `ρ`;
* `Corner.rowsPass_rho_braid`, `Corner.colsPass_rho_braid`: the fine classes, letter by letter;
* `stringThrough_rho_braid`: strings of fine classes;
* `objectPass_rho_braid`: objects of grade zero.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section BraidGeneric

variable {P Q X : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]

/-- **A map of the successive passages is a half-braid**: the converse of `commutesPass_of_braid`. -/
theorem probeHalfBraid_of_commutesPass {C : Matrix (Q × P) (P × Q) ℂ} {U : Matrix (X × P) (P × X) ℂ}
    {V : Matrix (X × Q) (Q × X) ℂ}
    (h : CommutesPass (successiveCarrierPassage C U) (successiveCarrierPassage U C) V) :
    ProbeHalfBraid C U V := by
  unfold CommutesPass at h
  rw [successiveCarrierPassage, successiveCarrierPassage] at h
  have adj := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at adj
  have nat : MatrixPassNatural (successiveCablePassage Uᴴ Cᴴ) (successiveCablePassage Cᴴ Uᴴ) Vᴴ := by
    unfold MatrixPassNatural
    exact adj.symm
  have hb := ((probeHalfBraid_iff_cableNatural Vᴴ Uᴴ Cᴴ).mpr nat).adjoint_all
  simpa only [Matrix.conjTranspose_conjTranspose] using hb

/-- **A map of the successive passages, read with the inverse passage**: if `D` passes `Q` unitarily by `C`, a map
`V : Q ⊗ X → X ⊗ Q` of the passages of `D` is a map of the passages of `Q` through `D ⊗ X` and `X ⊗ D`, with `Cᴴ`. -/
theorem commutesPass_inverse_of_commutesPass {C : Matrix (Q × P) (P × Q) ℂ} {U : Matrix (X × P) (P × X) ℂ}
    {V : Matrix (X × Q) (Q × X) ℂ} (iso : Cᴴ * C = 1) (coiso : C * Cᴴ = 1)
    (h : CommutesPass (successiveCarrierPassage C U) (successiveCarrierPassage U C) V) :
    CommutesPass (successiveCarrierPassage Cᴴ V) (successiveCarrierPassage V Cᴴ) U :=
  commutesPass_of_braid ((probeHalfBraid_of_commutesPass h).reversed iso coiso)

end BraidGeneric

section Successive

variable {D U A B : Type} [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

/-- **The successive passage of two maps of passages is a map of passages**: if `f : U ⊗ A → A ⊗ U` and
`g : U ⊗ B → B ⊗ U` commute with the passages of `D`, so does the passage of `U` through `A ⊗ B`. -/
theorem commutesPass_successive {ΦU : Matrix (U × D) (D × U) ℂ} {ΦA : Matrix (A × D) (D × A) ℂ}
    {ΦB : Matrix (B × D) (D × B) ℂ} {f : Matrix (A × U) (U × A) ℂ} {g : Matrix (B × U) (U × B) ℂ}
    (hf : CommutesPass (successiveCarrierPassage ΦU ΦA) (successiveCarrierPassage ΦA ΦU) f)
    (hg : CommutesPass (successiveCarrierPassage ΦU ΦB) (successiveCarrierPassage ΦB ΦU) g) :
    CommutesPass (successiveCarrierPassage ΦU (successiveCarrierPassage ΦA ΦB))
      (successiveCarrierPassage (successiveCarrierPassage ΦA ΦB) ΦU) (successiveCarrierPassage f g) := by
  rw [Carrier.successiveCarrierPassage_eq_assocMat f g]
  have h1 := commutesPass_assoc ΦU ΦA ΦB
  have h2 := hf.passKron (CommutesPass.passOne (cX := ΦB))
  have h3 := (commutesPass_assoc ΦA ΦU ΦB).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have h4 := (CommutesPass.passOne (cX := ΦA)).passKron hg
  have h5 := commutesPass_assoc ΦA ΦB ΦU
  exact (((h1.passComp h2).passComp h3).passComp h4).passComp h5

end Successive

section ListGeneric

variable {F : CodeFamily Bool} {N : ℕ} (w : Fin N → Bool) {V Y : Type} [Fintype V] [DecidableEq V]
  [Fintype Y] [DecidableEq Y]

/-- **The left action commutes with the passage of a carrier through `𝒩 ⊗ Y`**, the lists passed by `ρ`. -/
theorem listRhoPass_left (Pv : F.Carrier V) (S : Matrix (Y × V) (V × Y) ℂ) :
    CommutesPass (successiveCarrierPassage (listRhoPass F w Pv) (successiveCarrierPassage (listRhoPass F w Pv) S))
      (successiveCarrierPassage (listRhoPass F w Pv) S) (leftActMap (F := F) w Y) := by
  rw [leftActMap_eq]
  exact (commutesPass_assoc _ _ _).passComp ((rhoPass_mul _ _ _).passKron CommutesPass.passOne)

/-- **The right action commutes with the passage of a carrier through `𝒩 ⊗ Y`**, for a passage `S` of the carrier
through `Y` that is a map of carriers. -/
theorem listRhoPass_right (Pv : F.Carrier V) (Pc : F.Carrier Y) {S : Matrix (Y × V) (V × Y) ℂ}
    (hS : CodeFamily.Carrier.Hom (Pv.tensor Pc) (Pc.tensor Pv) S) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (listRhoPass F w Pv) S) (listRhoPass F w Pv))
      (successiveCarrierPassage (listRhoPass F w Pv) S) (rightActMap (F := F) w Pc) := by
  rw [rightActMap_eq]
  have s1 := (commutesPass_assoc (listRhoPass F w Pv) S (listRhoPass F w Pv)).adjoint_of_unitary
    assocMat_unitary.1 assocMat_unitary.2
  have s2 := (CommutesPass.passOne (cX := listRhoPass F w Pv)).passKron
    (rhoPass_framePassage_comm (w := w) Pv Pc hS)
  have s3 := listRhoPass_left w Pv S
  exact (s1.passComp s2).passComp s3

/-- **The projection of the string returning to `p` commutes with the passage of a carrier through `𝒩 ⊗ Y`**, the
lists passed by `ρ`, when `p` is transparent for `ρ`. -/
theorem listRhoPass_returning (Pv : F.Carrier V) (Pc : F.Carrier Y) {S : Matrix (Y × V) (V × Y) ℂ}
    (hS : CodeFamily.Carrier.Hom (Pv.tensor Pc) (Pc.tensor Pv) S) (p : F.Tup w → ℂ)
    (ht : Transparent (listRhoPass F w Pv) p) :
    CommutesPass (successiveCarrierPassage (listRhoPass F w Pv) S) (successiveCarrierPassage (listRhoPass F w Pv) S)
      (returnProj F w Pc p) := by
  have hL : CommutesPass (successiveCarrierPassage (listRhoPass F w Pv) S)
      (successiveCarrierPassage (listRhoPass F w Pv) S) (adjLeft (Y := Y) F w p) := by
    rw [adjLeft_eq_leftActMap]
    exact (commutesPass_vecInsL ht).passComp (listRhoPass_left w Pv S)
  have hR : CommutesPass (successiveCarrierPassage (listRhoPass F w Pv) S)
      (successiveCarrierPassage (listRhoPass F w Pv) S) (adjRight F w Pc p) := by
    rw [adjRight_eq_rightActMap]
    exact (commutesPass_vecInsR ht).passComp (listRhoPass_right w Pv Pc hS)
  exact hR.passComp hL

end ListGeneric

section FrameGeneric

variable {F : CodeFamily Bool} {P : ℕ} (t : Fin P → Bool) {U Y : Type} [Fintype U] [DecidableEq U]
  [Fintype Y] [DecidableEq Y]

/-- **A passage that is a map of carriers commutes with the passages of the further lists**: for
`S : U ⊗ Y → Y ⊗ U` natural for the codes, `(Φ_Y then Φ_U) (1 ⊗ S) = (S ⊗ 1) (Φ_U then Φ_Y)`. -/
theorem commutesPass_framePassage_of_hom (PU : F.Carrier U) (Pc : F.Carrier Y) {S : Matrix (Y × U) (U × Y) ℂ}
    (hS : CodeFamily.Carrier.Hom (PU.tensor Pc) (Pc.tensor PU) S) :
    CommutesPass (successiveCarrierPassage (F.framePassage PU t) (F.framePassage Pc t))
      (successiveCarrierPassage (F.framePassage Pc t) (F.framePassage PU t)) S := by
  have hb := (CodeFamily.Carrier.hom_tensor_iff_braid PU Pc S).1 hS
  exact commutesPass_of_braid (SymPlGH.Evaluation.Frames.ProbeHalfBraid.cablePass (fun i => PU.pass (t i)) (fun i => Pc.pass (t i)) S
    fun i => hb (t i))

end FrameGeneric

section Tail

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **An element of `𝒩` that passes the further lists by the exchange is transparent for `ρ`**, the passage of `ℛ`
through `𝒩`. -/
theorem transparent_of_passesTail (η : F.Tup s → ℂ) (h : PassesTail F s t η) :
    Transparent (listRhoPass F s (longTailCarrier F t)) η := by
  intro A C
  funext z
  simp only [Matrix.mulVec, dotProduct, passageBlock_rhoPass]
  have e : ∀ z', star (SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i => (longTailCarrier F t).pass (s i)) z' z C A) =
      F.tailCross t s z z' A C := fun z' =>
    F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t) s z' z C A
  simp only [e, h z A C]
  split_ifs <;> simp

/-- **The further lists pass `𝒩 ⊗ T` unitarily**, by `ρ` through `𝒩` and then through the string. -/
theorem longListPass_unitary {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) :
    successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t) *
        (successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t))ᴴ = 1 ∧
      (successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t))ᴴ *
        successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t) = 1 := by
  obtain ⟨a1, a2⟩ := framePassage_unitary F s (longTailCarrier F t)
  obtain ⟨b1, b2⟩ := framePassage_unitary F t Pc
  have hl1 : (listRhoPass F s (longTailCarrier F t))ᴴ * listRhoPass F s (longTailCarrier F t) = 1 := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact a1
  have hl2 : listRhoPass F s (longTailCarrier F t) * (listRhoPass F s (longTailCarrier F t))ᴴ = 1 := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact a2
  have hu := successiveCarrierPassage_unitary (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t)
    hl1 hl2 b2 b1
  exact ⟨hu.2, hu.1⟩

end Tail

/-! ### The fine classes, strings and objects of grade zero -/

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
  {N Pt : ℕ} (s : Fin N → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **The string returning to the place commutes with the passage of the further lists** through `𝒩 ⊗ T`, by `ρ`
through `𝒩` and then through the string. -/
theorem returning_longListPass (hpc : IsPlace M s pc) (T : List Bool) :
    CommutesPass
      (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
        ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t))
      (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
        ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t))
      (returning (shoreKindCharts M) s pc T) :=
  listRhoPass_returning s (longTailCarrier (shoreFamily M) t) ((shoreKindCharts M).strCarrier T)
    (SymPlGH.Paper.Section15.framePassage_hom (shoreFamily M) t ((shoreKindCharts M).strCarrier T)) pc
    (transparent_of_passesTail (shoreFamily M) s t pc (passesTail_place M s t hpc))

namespace Corner

/-- **The passage of a fine carrier through `𝒩 ⊗ T`, the lists passed by `ρ`, cut on both sides by the string
returning to the place, commutes with the passages of the further lists**, for a passage `S` through the string that is
a map of carriers. -/
theorem thetaListPass_rho_braid {U : Type} [Fintype U] [DecidableEq U] (PU : (shoreFamily M).Carrier U)
    (hpc : IsPlace M s pc) (T : List Bool) {Sm : Matrix (strType q T × U) (U × strType q T) ℂ}
    (hS : CodeFamily.Carrier.Hom (PU.tensor ((shoreKindCharts M).strCarrier T))
      (((shoreKindCharts M).strCarrier T).tensor PU) Sm) :
    CommutesPass
      (successiveCarrierPassage ((shoreFamily M).framePassage PU t)
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t)))
      (successiveCarrierPassage
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t))
        ((shoreFamily M).framePassage PU t))
      (thetaPass 1 (returning (shoreKindCharts M) s pc T)
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s PU) Sm)) := by
  have hρ := rhoPass_framePassage_comm (F := shoreFamily M) (w := s) (longTailCarrier (shoreFamily M) t) PU
    (SymPlGH.Paper.Section15.framePassage_hom (shoreFamily M) t PU)
  have hSt := commutesPass_framePassage_of_hom t PU ((shoreKindCharts M).strCarrier T) hS
  have h0 := commutesPass_successive hρ hSt
  have hΘ := returning_longListPass M s t hpc T
  have hΘh := hΘ
  rw [← returning_herm M hpc T] at hΘh
  have k1 := (CommutesPass.passOne (cX := (shoreFamily M).framePassage PU t)).passKron hΘh
  have k3 := hΘ.passKron (CommutesPass.passOne (cX := (shoreFamily M).framePassage PU t))
  have k := ((k1.passComp h0).passComp k3).passSmul ((1 : ℂ)⁻¹)
  unfold thetaPass
  simpa only [Matrix.mul_assoc] using k

include xfer roots conj keep positive d in
/-- **The fine classes of rows and the further lists** (Lemma 15.56): the passage of the fine classes of rows through
the string returning to the place commutes with the passages of the further lists. -/
theorem rowsPass_rho_braid (hpc : IsPlace M s pc) (T : List Bool) :
    CommutesPass
      (successiveCarrierPassage ((shoreFamily M).framePassage M.DL t)
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t)))
      (successiveCarrierPassage
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t))
        ((shoreFamily M).framePassage M.DL t))
      (rowsPass M s pc T) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  exact thetaListPass_rho_braid M s t M.DL hpc T (stripPass_hom M xfer roots conj keep positive hfin d T)

include xfer roots conj keep positive d in
/-- **The fine classes of columns and the further lists** (Lemma 15.56). -/
theorem colsPass_rho_braid (hpc : IsPlace M s pc) (T : List Bool) :
    CommutesPass
      (successiveCarrierPassage ((shoreFamily M).framePassage M.DR t)
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t)))
      (successiveCarrierPassage
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t))
        ((shoreFamily M).framePassage M.DR t))
      (colsPass M s pc T) := by
  have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  exact thetaListPass_rho_braid M s t M.DR hpc T (stripPassC_hom M xfer roots conj keep positive d hfinC T)

include xfer roots conj keep positive in
/-- **The fine classes of a side, read through the further lists** (Lemma 15.56): the passage of the further lists
through `𝒩 ⊗ T`, carried past the passage of the fine classes of the side `b`, is that passage followed by the
passage of the fine classes through the further lists. -/
theorem finePassOf_rho_braid {s : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ} (hpc : IsPlace M s pc)
    (T : List Bool) (b : Bool) :
    PassBeside
      (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
        ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t))
      (successiveCarrierPassage (listRhoPass (shoreFamily M) t (fineCarrier M d b))
        (finePassOf (bothSidesFP M xfer roots conj keep positive d s hpc T) b))
      (finePassOf (bothSidesFP M xfer roots conj keep positive d s hpc T) b)
      (listRhoPass (shoreFamily M) t (fineCarrier M d b)) := by
  have hc : CommutesPass
      (successiveCarrierPassage ((shoreFamily M).framePassage (fineCarrier M d b) t)
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t)))
      (successiveCarrierPassage
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t))
        ((shoreFamily M).framePassage (fineCarrier M d b) t))
      (finePassOf (bothSidesFP M xfer roots conj keep positive d s hpc T) b) := by
    cases b
    · exact rowsPass_rho_braid M xfer roots conj keep positive d s t hpc T
    · exact colsPass_rho_braid M xfer roots conj keep positive d s t hpc T
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) t (fineCarrier M d b)
  have h := commutesPass_inverse_of_commutesPass u2 u1 hc
  unfold CommutesPass at h
  unfold PassBeside
  exact h.symm

end Corner

/-- **Strings: the passage through the further lists then a string is the passage through the further lists of the
string, then through the string**, letter by letter. -/
theorem stringPass_successive_rho {W : Type} [Fintype W] [DecidableEq W]
    (c : ∀ b : Bool, Matrix (W × fineWire d b) (fineWire d b × W) ℂ) :
    ∀ L : List FineLetter,
      stringPass d (fun b => successiveCarrierPassage (listRhoPass (shoreFamily M) t (fineCarrier M d b)) (c b)) L =
        successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L)) (stringPass d c L)
  | [] => by
    have e := listRhoPass_unitC (shoreFamily M) t
    ext ⟨⟨r, w⟩, u⟩ ⟨u', ⟨r', w'⟩⟩
    rw [successiveCarrierPassage_apply]
    change (if ((r, w) : (shoreFamily M).Tup t × W) = (r', w') then (1 : ℂ) else 0) =
      ∑ h : Unit, listRhoPass (shoreFamily M) t (CodeFamily.Carrier.unitC (shoreFamily M)) (r, h) (u', r') *
        (if w = w' then (1 : ℂ) else 0)
    rw [e]
    simp only [of_apply, Fintype.sum_unique, Prod.mk.injEq]
    split_ifs <;> simp_all
  | ⟨b, du⟩ :: L => by
    have ih := stringPass_successive_rho c L
    have e : listRhoPass (shoreFamily M) t (wordCarrier M d ((b, du) :: L)) =
        successiveCablePassage (listRhoPass (shoreFamily M) t (objLetterCarrier M d (b, du)))
          (listRhoPass (shoreFamily M) t (wordCarrier M d L)) := by
      ext ⟨r, x⟩ ⟨x', r'⟩
      exact congrFun (congrFun (listRhoPass_tensor (shoreFamily M) t (objLetterCarrier M d (b, du))
        (wordCarrier M d L)) (r, x)) (x', r')
    have hl : letterPass d (fun b => successiveCarrierPassage (listRhoPass (shoreFamily M) t (fineCarrier M d b))
          (c b)) (b, du) =
        successiveCarrierPassage (listRhoPass (shoreFamily M) t (objLetterCarrier M d (b, du)))
          (letterPass d c (b, du)) := by
      cases du
      · simp only [letterPass, objLetterCarrier, Bool.false_eq_true, ite_false]
      · simp only [letterPass, objLetterCarrier, ite_true]
        rw [letterPassDual_successive, letterPassDual_listRhoPass]
    change successiveCablePassage (letterPass d _ (b, du)) (stringPass d _ L) =
      successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d ((b, du) :: L)))
        (successiveCablePassage (letterPass d c (b, du)) (stringPass d c L))
    rw [ih, hl, cable_successive_interchange, e]
    rfl

section Objects

variable {s : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ}

include xfer roots conj keep positive in
/-- **A string of fine classes and the further lists** (Lemma 15.56): the passage of a string through `𝒩 ⊗ T⁺`
commutes with the passages of the further lists, through the string of the fine classes by the passage of its letters,
and through `𝒩 ⊗ T⁺` by `ρ` and then the string. -/
theorem stringThrough_rho_braid (hpc : IsPlace M s pc) (T : List Bool) (L : List FineLetter) :
    CommutesPass
      (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (padded T)) t)))
      (successiveCarrierPassage
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (padded T)) t))
        (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ)
      (stringThrough M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) T L) := by
  have hu := longListPass_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))
  have hs := stringPass_appended M d
    (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (padded T)) t)) hu
    (c' := fun b => successiveCarrierPassage (listRhoPass (shoreFamily M) t (fineCarrier M d b))
      (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) b))
    (c := fun b => finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) b)
    (fun b => Corner.finePassOf_rho_braid M xfer roots conj keep positive d t hpc (padded T) b) L
  rw [stringPass_successive_rho M d t] at hs
  unfold PassBeside at hs
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) t (wordCarrier M d L)
  have hρ1 : (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ * listRhoPass (shoreFamily M) t (wordCarrier M d L) = 1 := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact u1
  have hρ2 : listRhoPass (shoreFamily M) t (wordCarrier M d L) * (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ = 1 := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact u2
  have hc : CommutesPass
      (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))
        (stringThrough M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) T L))
      (successiveCarrierPassage
        (stringThrough M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) T L)
        (listRhoPass (shoreFamily M) t (wordCarrier M d L)))
      (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
        ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (padded T)) t)) := by
    unfold CommutesPass
    exact hs.symm
  exact commutesPass_of_braid ((probeHalfBraid_of_commutesPass hc).reversed hρ1 hρ2)

include xfer roots conj keep positive in
/-- **The Yang–Baxter relation of the further lists, an object of grade zero and `𝒩 ⊗ T⁺`** (Lemma 15.56): the
passage of an object `X` through `𝒩 ⊗ T⁺` commutes with the passages of the further lists, through `X` by
`Φ_X = (objRhoOf X)ᴴ` and through `𝒩 ⊗ T⁺` by `ρ` and then the string:
`(Φ_T then Φ_X) (1 ⊗ X.pass T) = (X.pass T ⊗ 1) (Φ_X then Φ_T)`. -/
theorem objectPass_rho_braid (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X
      (fun T => Corner.bothSidesFP (N := Pt + N) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
        (isPlace_appended M s t hpc) (padded T))).KeepsAll) (T : List Bool) :
    CommutesPass
      (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (padded T)) t)))
      (successiveCarrierPassage
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (padded T)) t))
        (objRhoOf M d X.word X.incl t)ᴴ)
      (X.pass T) := by
  have hcomm := objRho_comm M d t hpc
    (fun T b => Corner.finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b) X hk'
  set Q := X.incl * X.inclᴴ with hQ
  set ρL := listRhoPass (shoreFamily M) t (wordCarrier M d X.word)
  have hQh : Qᴴ = Q := by rw [hQ, conjTranspose_mul, conjTranspose_conjTranspose]
  -- the passage of the further lists through the string commutes with the projection onto the object
  have hΦQ : ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ Q) =
      (Q ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ := by
    have e := congrArg Matrix.conjTranspose hcomm
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQh] at e
    exact e
  have hΦX : (objRhoOf M d X.word X.incl t)ᴴ =
      (X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl) := by
    simp only [objRhoOf, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    simp only [ρL, listRhoPass, conjTranspose_conjTranspose]
  have hI : CommutesPass (objRhoOf M d X.word X.incl t)ᴴ ρLᴴ X.incl := by
    unfold CommutesPass
    rw [hΦX]
    calc ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl)
        = ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ Q) *
            ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl) := by
          rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hQ, Matrix.mul_assoc, X.iso, Matrix.mul_one]
      _ = (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
            ((X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ *
              ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl)) := by
          rw [hΦQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
  have hIH : CommutesPass ρLᴴ (objRhoOf M d X.word X.incl t)ᴴ X.inclᴴ := by
    unfold CommutesPass
    rw [hΦX]
    calc (X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ *
          ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl) *
          ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.inclᴴ)
        = (X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
            (ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ Q)) := by
          rw [Matrix.mul_assoc _ _ ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.inclᴴ),
            ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ := by
          rw [hΦQ, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hQ, ← Matrix.mul_assoc, X.iso,
            Matrix.one_mul]
  have hΘ := returning_longListPass M s t hpc (padded T)
  have hC := stringThrough_rho_braid M xfer roots conj keep positive d t hpc T X.word
  have f1 := (CommutesPass.passOne (cX := (objRhoOf M d X.word X.incl t)ᴴ)).passKron hΘ
  have f2 := hI.passKron (CommutesPass.passOne (cX :=
    successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (padded T)) t)))
  have f4 := (CommutesPass.passOne (cX :=
    successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (padded T)) t))).passKron hIH
  have k := ((f1.passComp f2).passComp hC).passComp f4
  unfold GradeZeroRange.pass
  simpa only [Matrix.mul_assoc] using k

end Objects

end SymPlGH.Paper.Section15Steps
