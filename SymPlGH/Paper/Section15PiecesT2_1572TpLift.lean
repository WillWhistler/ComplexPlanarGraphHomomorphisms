module

public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftCore
public import SymPlGH.Paper.Section15PiecesT2_1572Calc
public import SymPlGH.Paper.Section15NumberingPartialTrace

/-!
# Lemma 15.75 (T2a): the transport through one piece commutes with the two actions

At the family of Lemma 15.67(a), for a map `g` of the lifts from `X^♮` to `X′^♮` and a piece `Y` with the projection
`G`, the transport through `Y` is the closure over `Y` from the left of `Ψ = R_{X′,Y} (g ⊗ 1) R_{X,Y}^*` ((15.tpt),
before the division by `d`).

* `pieceTransport`: `cl_Y(Ψ)`, the closure from the left of `Ψ` over the doubled wire;
* `piecePsi_comm_numLeft`, `piecePsi_comm_afterDoubled`: `Ψ` commutes with the left action of `𝒩` and with the right
  action of `𝒩` on `X^♮` placed after the doubled wire;
* `doubledPass_cupPass`: **the cup of the doubled wire passes `𝒩`**, in coordinates;
* `pieceTransport_eq_tpCup`: the closure from the left is the closure by the cup and the cap;
* `pieceTransport_leftLinear`, `pieceTransport_rightLinear`: **the transport commutes with the two actions of `𝒩`**.

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece*, (15.tpt); Lemma 15.76.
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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- `Ψ = R_{X′,Y} (g ⊗ 1) R_{X,Y}^*` for a piece `Y` with the label `x`, on `(𝒩 ⊗ Vᵛ V) ⊗ X̲`. -/
def piecePsi (B B' : LiftObj M xfer roots conj keep positive d hpc) (x : Cs.X pieceSort)
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) : Matrix ((Fin k × DW) × B'.L) ((Fin k × DW) × B.L) ℂ :=
  piecePass M xfer roots conj keep positive d lxfer hpc R B' x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
    (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ

/-- **The transport through one piece** ((15.tpt), before the division by `d`): `Ψ` closed over the doubled wire from
the left, an operator from `𝒩 ⊗ X̲` to `𝒩 ⊗ X̲′`. -/
def pieceTransport (B B' : LiftObj M xfer roots conj keep positive d hpc) (x : Cs.X pieceSort)
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ :=
  closeLeftBeside (R.carrierPass V₀) (piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g)

variable {B B' : LiftObj M xfer roots conj keep positive d hpc}

/-- **`Ψ` commutes with the left action of `𝒩`.** -/
theorem piecePsi_comm_numLeft (x : Cs.X pieceSort) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hgl : ∀ z, g * liftLeft M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B' z * g) (z : Fin k → ℂ) :
    (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
        piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g =
      piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g *
        (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
  have h1 := piecePass_intertwine_left M xfer roots conj keep positive d lxfer hpc R B' x z
  have h2 := piecePass_adjoint_intertwine_left M xfer roots conj keep positive d lxfer hpc R B x z
  have h3 : (g ⊗ₖ (1 : Matrix DW DW ℂ)) * liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeftAct M xfer roots conj keep positive d lxfer hpc R B' z * (g ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    unfold liftLeftAct
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact congrArg (fun T => T ⊗ₖ (1 : Matrix DW DW ℂ)) (hgl z)
  unfold piecePsi
  set P' := piecePass M xfer roots conj keep positive d lxfer hpc R B' x
  set P := piecePass M xfer roots conj keep positive d lxfer hpc R B x
  set G1 := g ⊗ₖ (1 : Matrix DW DW ℂ)
  set NL' := numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B'.L B'.L ℂ)
  set NL := numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)
  set A' := liftLeftAct M xfer roots conj keep positive d lxfer hpc R B' z
  set A := liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z
  calc NL' * (P' * G1 * Pᴴ) = P' * A' * G1 * Pᴴ := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = P' * G1 * (A * Pᴴ) := by rw [Matrix.mul_assoc P' A', ← h3]; simp only [Matrix.mul_assoc]
    _ = P' * G1 * Pᴴ * NL := by rw [← h2]; simp only [Matrix.mul_assoc]

/-- **`Ψ` commutes with the right action of `𝒩` on `X^♮`, placed after the doubled wire.** -/
theorem piecePsi_comm_afterDoubled (x : Cs.X pieceSort) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hgr : ∀ z, g * liftRight M xfer roots conj keep positive d lxfer hpc R B z =
      liftRight M xfer roots conj keep positive d lxfer hpc R B' z * g) (z : Fin k → ℂ) :
    piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g *
        afterDoubled M xfer roots conj keep positive d lxfer hpc R (liftRight M xfer roots conj keep positive d lxfer hpc R B z) =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R (liftRight M xfer roots conj keep positive d lxfer hpc R B' z) *
        piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g := by
  have h1 := piecePass_intertwine_right M xfer roots conj keep positive d lxfer hpc R B' x z
  have h2 := piecePass_adjoint_intertwine_right M xfer roots conj keep positive d lxfer hpc R B x z
  have h3 := kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R
    (bundleJointCarrier lxfer Wc B) (bundleJointCarrier lxfer Wc B') g hgr
    (numRight M xfer roots conj keep positive d lxfer hpc R z)
    (fun w => (numLeft_numRight_comm M xfer roots conj keep positive d lxfer hpc R w z).symm)
  unfold piecePsi
  set P' := piecePass M xfer roots conj keep positive d lxfer hpc R B' x
  set P := piecePass M xfer roots conj keep positive d lxfer hpc R B x
  set G1 := g ⊗ₖ (1 : Matrix DW DW ℂ)
  change P' * G1 * Pᴴ * afterDoubled M xfer roots conj keep positive d lxfer hpc R
      (bundleRightAct M xfer roots conj keep positive d lxfer hpc R B z) =
    afterDoubled M xfer roots conj keep positive d lxfer hpc R
      (bundleRightAct M xfer roots conj keep positive d lxfer hpc R B' z) * (P' * G1 * Pᴴ)
  change G1 * afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)
      (numRight M xfer roots conj keep positive d lxfer hpc R z) =
    afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B')
      (numRight M xfer roots conj keep positive d lxfer hpc R z) * G1 at h3
  rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, Matrix.mul_assoc P', h3, ← Matrix.mul_assoc, h1]
  simp only [Matrix.mul_assoc]

/-- **The cup of the doubled wire passes `𝒩`**, in coordinates: for the passage `c` of `𝒩` through `Vᵛ V`,
`Σ_{t, b} c_{(s, b), (i, σ t)} c_{(s', j), (b, t)} = [s = σ s'] [j = i]`, `σ` the pairing of the two copies by the
cup (`(15.cuppass)`, Lemma 15.76). -/
theorem doubledPass_cupPass (s s' : DW) (i j : Fin k) :
    ∑ t, ∑ b, R.carrierPass V₀ (s, b) (i, dwSwap t) * R.carrierPass V₀ (s', j) (b, t) =
      if s = dwSwap s' ∧ j = i then 1 else 0 := by
  have hA := carrierPass_mul_of_hom R (legsSplit_hom M xfer roots conj keep positive d lxfer hpc (q := q))
  have hB := carrierPass_mul_of_hom R (doubledCup_hom M xfer roots conj keep positive d lxfer hpc Wc (q := q))
  have hN := carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc Wc R
  have hcup : R.carrierPass ((V₀).tensor V₀) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupDW (q := q)) =
      (cupDW (q := q) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * R.carrierPass (jointLegCarrier lxfer Wc []) := by
    rw [← legsSplit_doubledCup, ← Matrix.one_mul (1 : Matrix (Fin k) (Fin k) ℂ), Matrix.mul_kronecker_mul,
      ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [carrierPass_tensor, ← passComp_eq_successive] at hcup
  have e := congrFun (congrFun hcup ((s, s'), j)) (i, ())
  have hN' : ∀ u j' i', R.carrierPass (jointLegCarrier lxfer Wc []) (u, j') (i', ()) = if j' = i' then 1 else 0 := by
    intro u j' i'
    have := congrFun (congrFun hN (u, j')) (i', ())
    rw [this]; rfl
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passComp, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, cupDW, hN'] at e
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_mul] at e
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Fintype.sum_unique] at e
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)] at e
  simp only [if_true] at e
  rw [sum2_ite_comp] at e
  rw [e]
  by_cases h1 : j = i <;> by_cases h2 : s = dwSwap s' <;> simp [h1, h2]

theorem dwSwap_involutive (s : DW) : dwSwap (dwSwap s) = s := by
  obtain ⟨a, b, ⟨⟩⟩ := s; rfl

/-- **The closure from the left is the closure by the cup and the cap** (the cup of the doubled wire passes `𝒩`). -/
theorem pieceTransport_eq_tpCup (x : Cs.X pieceSort) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) :
    pieceTransport M xfer roots conj keep positive d lxfer hpc R B B' x g =
      tpCup (R.carrierPass V₀) dwSwap (piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g) :=
  (tpCup_eq_closeLeftBeside _ (R.carrierPass_unitary V₀).1 dwSwap dwSwap_involutive
    (doubledPass_cupPass M xfer roots conj keep positive d lxfer hpc R) _).symm

/-- **The transport through one piece commutes with the left action of `𝒩`.** -/
theorem pieceTransport_leftLinear (x : Cs.X pieceSort) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hgl : ∀ z, g * liftLeft M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B' z * g) (z : Fin k → ℂ) :
    pieceTransport M xfer roots conj keep positive d lxfer hpc R B B' x g *
        liftLeft M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B' z *
        pieceTransport M xfer roots conj keep positive d lxfer hpc R B B' x g := by
  rw [pieceTransport_eq_tpCup]
  exact tpCup_leftLinear (frobRegAlg R) _ (R.carrierPass_unitary V₀).1 _
    (fun z w => carrierPass_leftMul_conj_comm R V₀ z w) _
    (fun z => piecePsi_comm_numLeft M xfer roots conj keep positive d lxfer hpc R x g hgl z) z

/-- **The transport through one piece commutes with the right action of `𝒩`.** -/
theorem pieceTransport_rightLinear (x : Cs.X pieceSort) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hgr : ∀ z, g * liftRight M xfer roots conj keep positive d lxfer hpc R B z =
      liftRight M xfer roots conj keep positive d lxfer hpc R B' z * g) (z : Fin k → ℂ) :
    pieceTransport M xfer roots conj keep positive d lxfer hpc R B B' x g *
        liftRight M xfer roots conj keep positive d lxfer hpc R B z =
      liftRight M xfer roots conj keep positive d lxfer hpc R B' z *
        pieceTransport M xfer roots conj keep positive d lxfer hpc R B B' x g := by
  have hc := (R.carrierPass_unitary V₀).2
  have h1 := closeLeftBeside_mul_after _ hc (piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g)
    (liftRight M xfer roots conj keep positive d lxfer hpc R B z)
  have h2 := closeLeftBeside_after_mul _ hc (piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g)
    (liftRight M xfer roots conj keep positive d lxfer hpc R B' z)
  have h3 := piecePsi_comm_afterDoubled M xfer roots conj keep positive d lxfer hpc R x g hgr z
  unfold afterDoubled at h3
  unfold pieceTransport
  rw [← h1, ← h2, h3]

end SymPlGH.Paper.Section15Steps
