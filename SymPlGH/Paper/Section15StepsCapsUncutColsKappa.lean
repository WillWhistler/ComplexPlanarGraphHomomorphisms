module

public import SymPlGH.Paper.Section15StepsCapsUncutColsDiag
public import SymPlGH.Paper.Section15StepsLiftsSecondWayActions

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the diagonal of the host read on the corner wires

The algebra `A^p = p𝒩 ⊗ D_R` of the fine classes at the place acts on the corner wire `(Vᵛ)^p` of the dual mirror leg,
by the product of the lists and the action of the fine classes on the letter (7g (ii)); this action commutes with the
passages. With the cup `∑_s v_s ⊗ u_s` of the two corner wires, transparent for the pair of corner passages, the
diagonal of a host element `W` is read as the vector `κ W = ∑_s (diag W) · v_s ⊗ u_s` of `(Vᵛ)^p ⊗ V^p`; `κ` commutes
with the passages. Followed by the middle map `Φ` of (8a), it gives the map `Ψ : 𝒥' ⊗ ((V Vᵛ)^p ⊗ 𝒥') → 𝒥'` of the
uncut cap of `V Vᵛ`, which commutes with the passages.

* `commutesPass_leftAct_exchange`: the left action of the lists commutes with the passages;
* `cornerActF`, `cornerActF_commutes`: the action of `A^p` on `(Vᵛ)^p`;
* `cornerCupVec`, `cornerCupVec_transparent`: the cup of the two corner wires;
* `hostKappa`, `hostKappa_commutes`: the map `κ`;
* `hostMid`, `hostMid_commutes`: the map `Ψ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {Y Dw : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Dw] [DecidableEq Dw]

/-- **The left action of the lists commutes with a passage that commutes with it blockwise**, the lists being passed
by the exchange. -/
theorem commutesPass_leftAct_exchange (c : Matrix ((F.Tup sort × Y) × Dw) (Dw × (F.Tup sort × Y)) ℂ)
    (hc : ∀ (η : F.Tup sort → ℂ) (a b : Dw), passageBlock c a b * adjLeft (Y := Y) F sort η =
      adjLeft (Y := Y) F sort η * passageBlock c a b) :
    CommutesPass (successiveCarrierPassage (coordinateCodeExchange (D := Dw) (X := F.Tup sort)) c) c
      (leftActMap (F := F) sort Y) := by
  rw [commutesPass_leftAct_iff_blocks]
  intro a b g
  rw [hc, Finset.sum_eq_single b, Finset.sum_eq_single g]
  · rw [coordinateCodeExchange_block]
    simp
  · intro g' _ hg
    rw [coordinateCodeExchange_block]
    simp [Matrix.one_apply, hg]
  · simp
  · intro k' _ hk
    refine Finset.sum_eq_zero fun g' _ => ?_
    rw [coordinateCodeExchange_block, if_neg hk, Matrix.zero_apply, zero_smul]
  · simp

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "T'" => pair.leftSupport
local notation "NN" => ListTupC M k
local notation "FF" => ListTupC M k × strType q [false]
local notation "TT" => ListTupC M k × strType q [true]
local notation "JJ" => ListTupC M k × (Fin q × Fin q)
local notation "EE" => ListTupC M k × strType q [true, false]

/-- **The action of `A^p` on the corner wire `(Vᵛ)^p`**: `(η ⊗ d) ⊗ ȳ ↦ η · (d ȳ)`. -/
def cornerActF : Matrix FF ((NN × T') × FF) ℂ :=
  leftActMap (F := OF) (listL k) (strType q [false]) *
    ((1 : Matrix NN NN ℂ) ⊗ₖ firstLetterActionC M k false []) * (Carrier.assocMat NN T' FF)ᴴ

/-- The cup `∑_s v_s ⊗ u_s` of the two corner wires. -/
def cornerCupVec : FF × TT → ℂ :=
  (cornerInsF M k r ⊗ₖ cornerInsT M k r) *ᵥ fun p : T' × T' => SymPlGH.Paper.StepsDualYB.mateCup p ()

/-- **The map `κ`**: `W ↦ ∑_s (diag W) · v_s ⊗ u_s`. -/
def hostKappa : Matrix (FF × TT) EE ℂ :=
  (cornerActF M k ⊗ₖ (1 : Matrix TT TT ℂ)) * Carrier.assocMat (NN × T') FF TT *
    vecInsR (X := NN × T') (cornerCupVec M k r) * (diagIns M k r)ᴴ

/-- **The map `Ψ`**: `x₁ ⊗ (W ⊗ x₂) ↦ Φ (x₁ ⊗ (κ W ⊗ x₂))`, regrouped. -/
def hostMid : Matrix JJ (JJ × (EE × JJ)) ℂ :=
  middleMap M k r * ((1 : Matrix JJ JJ ℂ) ⊗ₖ ((Carrier.assocMat FF TT JJ)ᴴ * (hostKappa M k r ⊗ₖ (1 : Matrix JJ JJ ℂ))))

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))

include hfin in
/-- **The action of `A^p` on `(Vᵛ)^p` commutes with the passages.** -/
theorem cornerActF_commutes (hk : 0 < k) :
    CommutesPass (successiveCarrierPassage (listPass (OF) (listL k) (fineSelfR M)) (stringPassColumn M k r [false]))
      (stringPassColumn M k r [false]) (cornerActF M k) := by
  have ha := (commutesPass_assoc (coordinateCodeExchange (D := T') (X := NN)) (fineSelfR M)
    (stringPassColumn M k r [false])).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have hf : CommutesPass (successiveCarrierPassage (fineSelfR M) (stringPassColumn M k r [false]))
      (stringPassColumn M k r [false]) (firstLetterActionC M k false []) :=
    (stringPassAux_lawsColumn M k r hfin hk [] false).first
  have h1 := (CommutesPass.passOne (cX := coordinateCodeExchange (D := T') (X := NN))).passKron hf
  have h2 := commutesPass_leftAct_exchange (stringPassColumn M k r [false])
    (fun η a b => (stringPass_actionsColumn M k r hfin hk [false] η a b).1)
  have h := (ha.passComp h1).passComp h2
  unfold cornerActF listPass
  simpa only [Matrix.mul_assoc] using h

/-- **The cup of the two corner wires is transparent.** -/
theorem cornerCupVec_transparent :
    Transparent (successiveCarrierPassage (stringPassColumn M k r [false]) (stringPassColumn M k r [true]))
      (cornerCupVec M k r) := by
  obtain ⟨hmagic, -, -, -, -⟩ := cornerPassR_laws M
  exact (cup_transparent_mate_left hmagic).map ((cornerInsF_commutes M k r).passKron (cornerInsT_commutes M k r))

include hfin in
/-- **`κ` commutes with the passages.** -/
theorem hostKappa_commutes (hk : 0 < k) :
    CommutesPass (stringPassColumn M k r [true, false])
      (successiveCarrierPassage (stringPassColumn M k r [false]) (stringPassColumn M k r [true])) (hostKappa M k r) := by
  have h1 := hostDiag_commutes M k r hfin hk
  have h2 := commutesPass_vecInsR (c := listPass (OF) (listL k) (fineSelfR M)) (cornerCupVec_transparent M k r)
  have h3 := commutesPass_assoc (listPass (OF) (listL k) (fineSelfR M)) (stringPassColumn M k r [false])
    (stringPassColumn M k r [true])
  have h4 := (cornerActF_commutes M k r hfin hk).passKron (CommutesPass.passOne (cX := stringPassColumn M k r [true]))
  have h := ((h1.passComp h2).passComp h3).passComp h4
  unfold hostKappa
  simpa only [Matrix.mul_assoc] using h

include hfin in
/-- **`Ψ` commutes with the passages.** -/
theorem hostMid_commutes (hk : 0 < k) :
    CommutesPass (successiveCarrierPassage (transferPassC M k r)
        (successiveCarrierPassage (stringPassColumn M k r [true, false]) (transferPassC M k r)))
      (transferPassC M k r) (hostMid M k r) := by
  have hκ := (hostKappa_commutes M k r hfin hk).passKron (CommutesPass.passOne (cX := transferPassC M k r))
  have ha := (commutesPass_assoc (stringPassColumn M k r [false]) (stringPassColumn M k r [true])
    (transferPassC M k r)).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have h1 := (CommutesPass.passOne (cX := transferPassC M k r)).passKron (hκ.passComp ha)
  have h := h1.passComp (middleMap_commutes M k r hfin hk)
  unfold hostMid
  simpa only [Matrix.mul_assoc] using h

end SymPlGH.Paper.Section15Steps.Corner
