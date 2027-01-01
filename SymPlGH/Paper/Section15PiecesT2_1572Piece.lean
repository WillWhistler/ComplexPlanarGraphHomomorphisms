module

public import SymPlGH.Paper.Section15PiecesT2_1572Lifts
public import SymPlGH.Paper.Section15PiecesDual1572
public import SymPlGH.Paper.Section15PiecesChart1572

/-!
# Lemma 15.75 (T2a) through one piece at the family of Lemma 15.67(a)

A cut piece `eY` is the range of `Q = eG = (L_e ⊗ 1) G` on `𝒩 ⊗ Vᵛ V`, for an orthogonal projection `G` commuting with
the two actions of `𝒩` and a central projection `e`; the right action of `𝒩` on it is `numRight`.

* `numLeft_conjTranspose_of`, `leftCut_herm`, `leftCut_idem`, `leftCut_comm_numRight`: `Q` is an orthogonal
  projection commuting with the right action.
* `rightActLaws_leftCut`: the right action on the cut piece has the laws of the matrix core (`RightActLaws`).
* `cutBy`: the cut `z ↦ z ẽ` of `𝒩`; `faithful_cutBy`: **the right action is faithful on the cut piece below `ẽ`**
  (from `pieceTensor_faithful_elem_cut`).
* `exists_transport_onePiece`: **an operator on `eY ⊗ X̲` that commutes with the operators of the cut piece is
  `1 ⊗ n`**; `transport_onePiece_unique`: **the transport through one piece is unique below `ẽ`** (15.tpt-rule).

Paper: Lemma 15.75 (T2a); the proof, *the transport through one piece*.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- The left action of a central projection is self-adjoint. -/
theorem numLeft_conjTranspose_of {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) :
    (numLeft M xfer roots conj keep positive d lxfer hpc R e)ᴴ = numLeft M xfer roots conj keep positive d lxfer hpc R e := by
  unfold numLeft
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, he.2.2]

variable {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} (hGh : Gᴴ = G) (hGi : G * G = G)
  (hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z * G =
    G * numLeft M xfer roots conj keep positive d lxfer hpc R z)
  (hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
    numRight M xfer roots conj keep positive d lxfer hpc R z * G)
  {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)

include hGh hGl he in
/-- **The cut piece is self-adjoint**: `(eG)^* = eG`. -/
theorem leftCut_herm :
    (leftCut M xfer roots conj keep positive d lxfer hpc R e G)ᴴ = leftCut M xfer roots conj keep positive d lxfer hpc R e G := by
  unfold leftCut
  rw [Matrix.conjTranspose_mul, hGh, numLeft_conjTranspose_of M xfer roots conj keep positive d lxfer hpc R he, hGl]

include hGi hGl he in
/-- **The cut piece is idempotent.** -/
theorem leftCut_idem :
    leftCut M xfer roots conj keep positive d lxfer hpc R e G * leftCut M xfer roots conj keep positive d lxfer hpc R e G =
      leftCut M xfer roots conj keep positive d lxfer hpc R e G := by
  unfold leftCut
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, ← hGl, Matrix.mul_assoc, hGi, ← Matrix.mul_assoc,
    ← numLeft_prod, he.2.1]

include hGr in
/-- **The cut piece commutes with the right action.** -/
theorem leftCut_comm_numRight (z : Fin k → ℂ) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * leftCut M xfer roots conj keep positive d lxfer hpc R e G := by
  unfold leftCut
  rw [Matrix.mul_assoc, hGr, ← Matrix.mul_assoc, numLeft_numRight_comm, Matrix.mul_assoc]

include hGh hGi hGl hGr he in
/-- **The right action of `𝒩` on the cut piece has the laws of the matrix core**: a unit, products
(`numRight(z) numRight(z′) = numRight(z′z)`), adjoints (`numRight(z)^* = numRight(z^♯)`), and the cut piece `eG` an
orthogonal projection commuting with it. -/
theorem rightActLaws_leftCut :
    RightActLaws (rightActLin M xfer roots conj keep positive d lxfer hpc R)
      (leftCut M xfer roots conj keep positive d lxfer hpc R e G) where
  unit := ⟨(frobRegAlg R).unit, numRight_unit M xfer roots conj keep positive d lxfer hpc R⟩
  mul z z' := ⟨regAlgProd (frobRegAlg R) z' z, (numRight_prod M xfer roots conj keep positive d lxfer hpc R z' z).symm⟩
  star z := ⟨rightStar (frobRegAlg R) z, numRight_conjTranspose M xfer roots conj keep positive d lxfer hpc R z⟩
  Qstar := leftCut_herm M xfer roots conj keep positive d lxfer hpc R hGh hGl he
  Qidem := leftCut_idem M xfer roots conj keep positive d lxfer hpc R hGi hGl he
  Qcomm z := leftCut_comm_numRight M xfer roots conj keep positive d lxfer hpc R hGr z

/-- **The cut `z ↦ z ẽ`** of `𝒩`, a linear map. -/
def cutBy (e' : Fin k → ℂ) : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) where
  toFun z := regAlgProd (frobRegAlg R) z e'
  map_add' z z' := by
    funext i; simp only [regAlgProd, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    funext i
    simp only [regAlgProd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include hGr in
/-- **The right action is faithful on the cut piece below `ẽ`** (`pieceTensor_faithful_elem_cut`): for `eG = Gẽ`
with `ẽ` below the right end projection, `ρ(z)(eG) = 0` gives `z ẽ = 0`. -/
theorem faithful_cutBy {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    {e' : Fin k → ℂ} (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' sp = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e G = rightCut M xfer roots conj keep positive d lxfer hpc R e' G)
    (z : Fin k → ℂ)
    (h0 : rightActLin M xfer roots conj keep positive d lxfer hpc R z * leftCut M xfer roots conj keep positive d lxfer hpc R e G = 0) :
    cutBy M xfer roots conj keep positive d lxfer hpc R e' z = 0 := by
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  refine pieceTensor_faithful_elem_cut R G hGr hsp he' he'sp hee (z := regAlgProd (frobRegAlg R) z e') ?_ ?_
  · rw [regAlgProd_assoc_dual hA hmu, he'.2.1]
  · change numRight M xfer roots conj keep positive d lxfer hpc R z * _ = 0 at h0
    rw [numRight_prod, Matrix.mul_assoc, h0, Matrix.mul_zero]

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

include hGh hGi hGl hGr he in
/-- **An operator on the cut piece beside a lift that commutes with the operators of the cut piece is `1 ⊗ n`**
(Lemma 15.75, the proof, *the transport through one piece*): an operator `Ψ` of `eY ⊗ X̲` to `eY ⊗ X̲′` (on
`𝒩 ⊗ Vᵛ V ⊗ X̲`, cut by `eG ⊗ 1` on both sides) commuting with `a ⊗ 1` for every operator `a` of the cut piece that
commutes with the right action is `∑ ρ(n_{x'x}) (eG) ⊗ E_{x'x}`. -/
theorem exists_transport_onePiece {Ψ : Matrix ((Fin k × strType q [false, true]) × X') ((Fin k × strType q [false, true]) × X) ℂ}
    (hl : (leftCut M xfer roots conj keep positive d lxfer hpc R e G ⊗ₖ (1 : Matrix X' X' ℂ)) * Ψ = Ψ)
    (hr : Ψ * (leftCut M xfer roots conj keep positive d lxfer hpc R e G ⊗ₖ (1 : Matrix X X ℂ)) = Ψ)
    (hc : ∀ a, a ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e G →
      Ψ * (a ⊗ₖ (1 : Matrix X X ℂ)) = (a ⊗ₖ (1 : Matrix X' X' ℂ)) * Ψ) :
    ∃ n : X' → X → (Fin k → ℂ),
      Ψ = besideR (rightActLin M xfer roots conj keep positive d lxfer hpc R) (leftCut M xfer roots conj keep positive d lxfer hpc R e G) n := by
  have h := rightActLaws_leftCut M xfer roots conj keep positive d lxfer hpc R hGh hGi hGl hGr he
  refine eq_besideR_of_comm h hl hr fun a ha hca => hc a ⟨?_, ?_, fun z => hca z⟩
  · rw [← ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.Qidem]
  · rw [← ha, Matrix.mul_assoc, h.Qidem]

include hGh hGi hGl hGr he in
/-- **The transport through one piece is unique below `ẽ`** (15.tpt-rule, *the only map*): for passages `R_X`,
`R_{X'}` of the lifts through the cut piece with `R_X R_X^* = eG ⊗ 1`, two solutions `n`, `n′` of
`R_{X'}(g ⊗ 1) = (1 ⊗ n) R_X` on the cut agree below `ẽ`: `n_{x'x} ẽ = n′_{x'x} ẽ`. -/
theorem transport_onePiece_unique {SX SX' : Type} [Fintype SX] [DecidableEq SX] [Fintype SX'] [DecidableEq SX']
    {RX : Matrix ((Fin k × strType q [false, true]) × X) SX ℂ} {RX' : Matrix ((Fin k × strType q [false, true]) × X') SX' ℂ} {gY : Matrix SX' SX ℂ}
    (hRX : RX * RXᴴ = leftCut M xfer roots conj keep positive d lxfer hpc R e G ⊗ₖ (1 : Matrix X X ℂ))
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    {e' : Fin k → ℂ} (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' sp = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e G = rightCut M xfer roots conj keep positive d lxfer hpc R e' G)
    {n n' : X' → X → (Fin k → ℂ)}
    (hT : TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
      (leftCut M xfer roots conj keep positive d lxfer hpc R e G) RX RX' gY n)
    (hT' : TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
      (leftCut M xfer roots conj keep positive d lxfer hpc R e G) RX RX' gY n') :
    ∀ x' x, regAlgProd (frobRegAlg R) (n x' x) e' = regAlgProd (frobRegAlg R) (n' x' x) e' :=
  transportRel_unique (rightActLaws_leftCut M xfer roots conj keep positive d lxfer hpc R hGh hGi hGl hGr he) hRX hT hT'
    (cut := cutBy M xfer roots conj keep positive d lxfer hpc R e') (faithful_cutBy M xfer roots conj keep positive d lxfer hpc R hGr hsp he' he'sp hee)

/-- **The transport keeps the numbers** (Lemma 15.75 (T2c); the proof, (iv)): for `eG = Gẽ` and an element `x` of `𝒩`
with `x e = λ e`, the multiplication by `x` on the cut piece is the right multiplication by `λ ẽ`:
`x (eG) = G (λ ẽ)`. -/
theorem leftCut_number {e' x : Fin k → ℂ} {c : ℂ} (hx : regAlgProd (frobRegAlg R) x e = c • e)
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e G = rightCut M xfer roots conj keep positive d lxfer hpc R e' G) :
    numLeft M xfer roots conj keep positive d lxfer hpc R x * leftCut M xfer roots conj keep positive d lxfer hpc R e G =
      rightCut M xfer roots conj keep positive d lxfer hpc R (c • e') G := by
  have hl : numLeft M xfer roots conj keep positive d lxfer hpc R (c • e) = c • numLeft M xfer roots conj keep positive d lxfer hpc R e := by
    unfold numLeft; rw [leftMulR_smul', Matrix.smul_kronecker]
  unfold leftCut at hee ⊢
  rw [← Matrix.mul_assoc, ← numLeft_prod, hx, hl, Matrix.smul_mul, hee]
  unfold rightCut
  rw [numRight_smul, Matrix.mul_smul]

end SymPlGH.Paper.Section15Steps
