module

public import SymPlGH.Paper.Section15PiecesT3_1572InsTailCut
public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15Lemma1572IIIPrinted

/-!
# Lemma 15.76: the cut at the junction of `T₁` and `T₂`

* `pieceString_cut_of_runs`: for a string `T₁` running from `k₀`, `(L_{k₀} ⊗ 1) T₁ = T₁ (right action of k_{T₁})`;
* `placeBetween_nil_kron`, `placeBetween_cut_placeHead`: the multiplication by an element of `𝒩` at the junction of
  `T₁` and `T₂` is the right action on `T₁` through its passage, placed in front of `T₂`;
* `junction_cut`: if `(L_e ⊗ 1) T₁ = T₁ (right action of f)` for a central projection `f`, the multiplication by `f`
  at the junction of `T₁` and `T₂` fixes `(L_e ⊗ 1) T₁ T₂`.

Paper: Lemma 15.76; Lemma 15.74 (T1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PBw" => passBlockDW M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "QA" => qAfter M xfer roots conj keep positive d lxfer hpc R


set_option maxHeartbeats 800000 in
/-- **A string running from `k₀` carries `k₀` to the projection `k_{T₁}` reached after it**:
`(L_{k₀} ⊗ 1) T₁ = T₁ (right action of k_{T₁})` (Lemma 15.74 (T1), letter by letter). -/
theorem pieceString_cut_of_runs
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) {e : Fin k → ℂ}, RegAlgCentral (frobRegAlg Rs) e →
      (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringRuns
        (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs) e
        (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)) →
      (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
          (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
          pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) =
        pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
          numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length
            (CutAlgebra.stringEnd e (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)))
  | [], e, he, _ => by
    change (leftMulR (frobRegAlg Rs) e ⊗ₖ _) * 1 = 1 * (rightMulR (frobRegAlg Rs) e ⊗ₖ _)
    rw [Matrix.mul_one, Matrix.one_mul, ← he]
  | (x, e₁) :: L, e, he, ⟨heq, _hne, he₁, hr⟩ => by
    have he₁c : RegAlgCentral (frobRegAlg Rs) e₁ := he₁.1.1
    have ih := pieceString_cut_of_runs Rs L he₁c hr
    have heq' : leftCut M xfer roots conj keep positive d lxfer hpc Rs e
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
      rightCut M xfer roots conj keep positive d lxfer hpc Rs e₁
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) := heq
    have hlen : ((x, e₁) :: L).map Prod.fst = x :: L.map Prod.fst := rfl
    rw [hlen, pieceString_rightCut]
    erw [← ih]
    change (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord ((L.map Prod.fst).length + 1)))
        (strType q (doubledWord ((L.map Prod.fst).length + 1))) ℂ)) *
        ((pieceProj M xfer roots conj keep positive d lxfer hpc Rs x ⊗ₖ 1) *
          afterDoubled M xfer roots conj keep positive d lxfer hpc Rs
            (pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst))).submatrix
          (doubledSplit _) (doubledSplit _) = _
    rw [leftMulR_kron_doubledSplit, Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    rw [show numLeft M xfer roots conj keep positive d lxfer hpc Rs e *
        pieceProj M xfer roots conj keep positive d lxfer hpc Rs x =
        leftCut M xfer roots conj keep positive d lxfer hpc Rs e
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) from rfl, heq']
    unfold rightCut
    have hk : (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x *
        numRight M xfer roots conj keep positive d lxfer hpc Rs e₁) ⊗ₖ
          (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ) =
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x ⊗ₖ
          (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
        (numRight M xfer roots conj keep positive d lxfer hpc Rs e₁ ⊗ₖ
          (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hk, afterDoubled_mul, ← afterDoubled_rightMulR, ← he₁c, Matrix.mul_assoc]


/-- The multiplication by an element of `𝒩` placed in front of a string. -/
theorem placeBetween_nil_kron {ι : Type} (T₂ : List ι) (N : Matrix (Fin k) (Fin k) ℂ) :
    placeBetween (cP) [] [] [] T₂ (N ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) =
      N ⊗ₖ (1 : Matrix ((Tn) T₂.length) ((Tn) T₂.length) ℂ) := by
  ext ⟨i, t⟩ ⟨j, t'⟩
  simp [placeBetween, numSplit, dwSplit, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rfl

/-- **The multiplication by an element of `𝒩` at the junction of `T₁` and `T₂`** is its conjugate by the passage
of `𝒩` through `T₁`, placed in front of `T₂`. -/
theorem placeBetween_cut_placeHead {ι : Type} (T₁ T₂ : List ι) (N : Matrix (Fin k) (Fin k) ℂ) :
    placeBetween (cP) T₁ [] [] T₂ (N ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) =
      placeHead (cP) T₁ T₁ T₂ ((numPassString (cP) T₁)ᴴ * ((1 : Matrix ((Tn) T₁.length) ((Tn) T₁.length) ℂ) ⊗ₖ N) *
        numPassString (cP) T₁) := by
  rw [placeBetween_eq_passOver, placeBetween_nil_kron M xfer roots conj keep positive d lxfer hpc R,
    passOver_kron_one_right]
  rfl

set_option maxHeartbeats 800000 in
/-- **The cut at the junction fixes the string cut by `e`** (Lemma 15.76): if `(L_e ⊗ 1) T₁ = T₁ ρ_{T₁}(f)` for a
central idempotent `f`, then the multiplication by `f` at the junction of `T₁` and `T₂` fixes `(L_e ⊗ 1) T₁ T₂`. -/
theorem junction_cut (T₁ T₂ : List (Cs.X pieceSort)) {e f : Fin k → ℂ} (hf : RegAlgCentral (frobRegAlg R) f)
    (hff : regAlgProd (frobRegAlg R) f f = f)
    (h : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) T₁.length) ((Tn) T₁.length) ℂ)) * PS T₁ = PS T₁ * Nr T₁.length f) :
    (show Matrix (Fin k × (Tn) (T₁ ++ T₂).length) (Fin k × (Tn) (T₁ ++ T₂).length) ℂ from
      placeBetween (cP) T₁ [] [] T₂ (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ))) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) (T₁ ++ T₂).length) ((Tn) (T₁ ++ T₂).length) ℂ)) * PS (T₁ ++ T₂)) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) (T₁ ++ T₂).length) ((Tn) (T₁ ++ T₂).length) ℂ)) * PS (T₁ ++ T₂) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hLR := leftMulR_rightMulR_comm (frobRegAlg R) (frobRegAlg_assoc R)
  have hcL : ∀ (y : Cs.X pieceSort) (x w : Fin k → ℂ), numPassString (cP) [y] *
        (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix ((Tn) [y].length) ((Tn) [y].length) ℂ)) * (numPassString (cP) [y])ᴴ *
        ((1 : Matrix ((Tn) [y].length) ((Tn) [y].length) ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) =
      ((1 : Matrix ((Tn) [y].length) ((Tn) [y].length) ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * (numPassString (cP) [y] *
        (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix ((Tn) [y].length) ((Tn) [y].length) ℂ)) * (numPassString (cP) [y])ᴴ) := by
    intro y x w
    rw [← carrierPass_jointLeg_eq M xfer roots conj keep positive d lxfer hpc _ R [y]]
    exact carrierPass_leftMul_conj_comm R _ x w
  have hrs : ∀ w, rightString (cP) (frobRegAlg R) T₁ w = Nr T₁.length w := fun w =>
    rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R w T₁
  have hQ : placeBetween (cP) T₁ [] [] T₂ (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) =
      placeHead (cP) T₁ T₁ T₂ (Nr T₁.length f) := by
    rw [placeBetween_cut_placeHead M xfer roots conj keep positive d lxfer hpc R, ← hrs, show leftMulR (frobRegAlg R) f =
      rightMulR (frobRegAlg R) f from hf]
    rfl
  set N := Nr T₁.length f with hN
  set Le := leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) T₁.length) ((Tn) T₁.length) ℂ) with hLe
  have hLeH : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) (T₁ ++ T₂).length) ((Tn) (T₁ ++ T₂).length) ℂ) =
      placeHead (cP) T₁ T₁ T₂ Le := kron_one_numSplit T₁ T₂ _
  have hPS := pieceString_append_after M xfer roots conj keep positive d lxfer hpc R T₁ T₂
  have hRLe : RightLinStr (cP) (frobRegAlg R) (A := T₁) (B := T₁) Le := fun w =>
    rightString_leftLin hc hLR hcL T₁ e w
  have hRN : RightLinStr (cP) (frobRegAlg R) (A := T₁) (B := T₁) N := by
    intro w
    rw [hrs, hN, ← numRightString_prod, ← numRightString_prod, regAlgProd_comm_of_central hf]
  have hX : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((Tn) T₂.length) ((Tn) T₂.length) ℂ)) * PS T₂ =
      PS T₂ * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((Tn) T₂.length) ((Tn) T₂.length) ℂ)) := fun z =>
    (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R T₂ z).symm
  have c1 := qAfter_comm_placeHead M xfer roots conj keep positive d lxfer hpc R T₁ T₂ hRLe hX
  have c2 := qAfter_comm_placeHead M xfer roots conj keep positive d lxfer hpc R T₁ T₂ hRN hX
  have hNLe : N * Le = Le * N := by
    rw [hN, ← hrs]
    exact (rightString_leftLin hc hLR hcL T₁ e f).symm
  have hNN : N * N = N := by rw [hN, ← numRightString_prod, hff]
  have hcore : N * (Le * PS T₁) = Le * PS T₁ := by
    rw [← Matrix.mul_assoc, hNLe, Matrix.mul_assoc, ← chart_pieceString_right, ← Matrix.mul_assoc, h,
      Matrix.mul_assoc, hNN]
  rw [hQ, hLeH, hPS]
  calc placeHead (cP) T₁ T₁ T₂ N * (placeHead (cP) T₁ T₁ T₂ Le *
        (qAfter M xfer roots conj keep positive d lxfer hpc R T₂ T₁ (PS T₂) * placeHead (cP) T₁ T₁ T₂ (PS T₁)))
      = qAfter M xfer roots conj keep positive d lxfer hpc R T₂ T₁ (PS T₂) *
          (placeHead (cP) T₁ T₁ T₂ N * (placeHead (cP) T₁ T₁ T₂ Le * placeHead (cP) T₁ T₁ T₂ (PS T₁))) := by
        rw [← Matrix.mul_assoc (placeHead (cP) T₁ T₁ T₂ Le), ← c1, Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← c2, Matrix.mul_assoc]
    _ = qAfter M xfer roots conj keep positive d lxfer hpc R T₂ T₁ (PS T₂) *
          (placeHead (cP) T₁ T₁ T₂ Le * placeHead (cP) T₁ T₁ T₂ (PS T₁)) := by
        rw [placeHead_mul, placeHead_mul]
        exact congrArg (fun Z => qAfter M xfer roots conj keep positive d lxfer hpc R T₂ T₁ (PS T₂) *
          placeHead (cP) T₁ T₁ T₂ Z) hcore
    _ = _ := by
        rw [← Matrix.mul_assoc, c1, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
