module

public import SymPlGH.Paper.Section15StepsCapsUncutColsKappa

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side, the last letter `Vᵛ`: the action of `A^p` and the map `m_J`

The algebra `A^p = p𝒩 ⊗ D_R` of the fine classes at the place acts on a mirror string `(S Vᵛ)^p` ending in `Vᵛ` from
the right, by the action of the fine classes on the last letter (7g (ii)) and the right action of the lists; this
action commutes with the passages. The map `m_J : 𝒥' → A^p` of the uncut cap, `ι₁^* (1 ⊗ tr ⊗ 1) ι`, made of the
embedding `ι` of the transfer wire, the trace `tr` of the host (the unit `𝟙` of its chart, which is transparent) and
the copy `ι₁` of `A^p` on the two corner wires, commutes with the passages.

* `commutesPass_rightAct_exchange`: the right action of the lists commutes with the passages;
* `lastActRaw`, `lastActRaw_commutes`: the action `(S Vᵛ)^p ⊗ D_R ⊗ 𝒩 → (S Vᵛ)^p`, `x ⊗ d ⊗ η ↦ (x d) η`;
* `regroupAP`, `commutesPass_regroupAP`: the regrouping to `(S Vᵛ)^p ⊗ A^p`, `A^p = p𝒩 ⊗ D_R`;
* `lastActF`, `lastActF_commutes`: the action `(S Vᵛ)^p ⊗ A^p → (S Vᵛ)^p`;
* `cornerFront`, `cornerChart`, `cornerIota`: the map `ι₁ : A^p → p𝒩 ⊗ Ȳ' ⊗ Y'` of (10h), the front of `κ` (the
  action of `A^p` on the cup of the two corner wires) read back in the corner coordinates by the charts of the corner
  wires; with `cornerFront_commutes`, `cornerChart_commutes`, `cornerIota_commutes`;
* `hostTrIns`, `hostTrIns_commutes`: the insertion of the unit `𝟙` of the host chart between the two corner wires;
* `mJ`, `mJ_commutes`: **the map `m_J = ι₁^* (1 ⊗ tr ⊗ 1) ι : 𝒥' → A^p`** of (10h), which commutes with the passages.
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

/-- **The right action of the lists commutes with a passage that commutes with it blockwise**, the lists being passed
by the exchange. -/
theorem commutesPass_rightAct_exchange (P : F.Carrier Y) (c : Matrix ((F.Tup sort × Y) × Dw) (Dw × (F.Tup sort × Y)) ℂ)
    (hc : ∀ (η : F.Tup sort → ℂ) (a b : Dw), passageBlock c a b * adjRight F sort P η =
      adjRight F sort P η * passageBlock c a b) :
    CommutesPass (successiveCarrierPassage c (coordinateCodeExchange (D := Dw) (X := F.Tup sort))) c
      (rightActMap (F := F) sort P) := by
  rw [commutesPass_rightAct_iff_blocks]
  intro a b g
  rw [hc, Finset.sum_eq_single a, Finset.sum_eq_single g]
  · rw [coordinateCodeExchange_block]
    simp
  · intro g' _ hg
    rw [coordinateCodeExchange_block]
    first
      | (simp [Matrix.one_apply]; done)
      | (simp [Matrix.one_apply]; intro h; exact absurd h hg)
      | (simp [Matrix.one_apply]; intro h; exact absurd h.symm hg)
  · simp
  · intro k' _ hk
    refine Finset.sum_eq_zero fun g' _ => ?_
    rw [coordinateCodeExchange_block, ite_eq_right (Ne.symm hk), Matrix.zero_apply, zero_smul]
  · simp

/-- Closes an equality of nested finite sums of products that agree up to the order of the sums. -/
syntax "cuf_sum_solve" : tactic
macro_rules
  | `(tactic| cuf_sum_solve) => `(tactic| first
      | ring1
      | (rw [Finset.sum_comm]; done)
      | (apply Finset.sum_congr rfl; intro _ _; cuf_sum_solve)
      | (rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; cuf_sum_solve)
      | (symm; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; cuf_sum_solve)
      | (rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; cuf_sum_solve))

/-- The regrouping `(z ⊗ d) ⊗ η ↤ z ⊗ (η ⊗ d)`. -/
def regroupAP {Z A B : Type} [DecidableEq Z] [DecidableEq A] [DecidableEq B] : Matrix ((Z × B) × A) (Z × (A × B)) ℂ :=
  Matrix.of fun i j => (if i.1.1 = j.1 then 1 else 0) * (if i.1.2 = j.2.2 then 1 else 0) * (if i.2 = j.2.1 then 1 else 0)

/-- **The regrouping commutes with the passages**, the lists being passed by the exchange: passing `η` before or after
`d` is the same. -/
theorem commutesPass_regroupAP {Z B : Type} [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B]
    (c : Matrix (Z × Dw) (Dw × Z) ℂ) (σ : Matrix (B × Dw) (Dw × B) ℂ) :
    CommutesPass (successiveCarrierPassage c (listPass F sort σ))
      (successiveCarrierPassage (successiveCarrierPassage c σ) (coordinateCodeExchange (D := Dw) (X := F.Tup sort)))
      (regroupAP (Z := Z) (A := F.Tup sort) (B := B)) := by
  unfold CommutesPass listPass
  ext ⟨⟨⟨z, b⟩, g⟩, x⟩ ⟨x', ⟨z', ⟨g', b'⟩⟩⟩
  simp only [regroupAP, coordinateCodeExchange, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap, id, Fintype.sum_prod_type,
    SymPlGH.CopyPartition.successiveCarrierPassage_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum, ite_and]
  try cuf_sum_solve

/-- The blocks of a successive passage are Hermitian when those of its two passages are. -/
theorem succ_blocks_herm {X1 X2 : Type} [Fintype X1] [DecidableEq X1] [Fintype X2] [DecidableEq X2]
    {A : Matrix (X1 × Dw) (Dw × X1) ℂ} {B : Matrix (X2 × Dw) (Dw × X2) ℂ}
    (hA : ∀ a b, (passageBlock A a b)ᴴ = passageBlock A a b) (hB : ∀ a b, (passageBlock B a b)ᴴ = passageBlock B a b)
    (a b : Dw) : (passageBlock (successiveCarrierPassage A B) a b)ᴴ = passageBlock (successiveCarrierPassage A B) a b := by
  rw [passageBlock_successiveCarrierPassage, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [Matrix.conjTranspose_kronecker, hA, hB]

/-- The blocks of the passage of the lists then a carrier are Hermitian when those of the carrier are. -/
theorem listPass_blocks_herm {X1 : Type} [Fintype X1] [DecidableEq X1] {A : Matrix (X1 × Dw) (Dw × X1) ℂ}
    (hA : ∀ a b, (passageBlock A a b)ᴴ = passageBlock A a b) (a b : Dw) :
    (passageBlock (listPass F sort A) a b)ᴴ = passageBlock (listPass F sort A) a b := by
  rw [passageBlock_listPass, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA]

/-- The blocks of the mate of a passage are Hermitian when those of the passage are. -/
theorem mate_blocks_herm {X1 : Type} [Fintype X1] [DecidableEq X1] {A : Matrix (X1 × Dw) (Dw × X1) ℂ}
    (hA : ∀ a b, (passageBlock A a b)ᴴ = passageBlock A a b) (a b : Dw) :
    (passageBlock (SymPlGH.Paper.StepsDualYB.mate A) a b)ᴴ = passageBlock (SymPlGH.Paper.StepsDualYB.mate A) a b := by
  rw [SymPlGH.Paper.StepsDualYB.passageBlock_mate]
  ext i j
  have h := congrFun (congrFun (hA b a) j) i
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star] at h ⊢
  rw [← h]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "T'" => pair.leftSupport
local notation "NN" => ListTupC M k

/-- **The action of `A^p` on `(S Vᵛ)^p` from the right**: `x ⊗ d ⊗ η ↦ (x d) η`, the fine class `d` acting on the
last letter `Vᵛ`. -/
def lastActRaw (S : List Bool) :
    Matrix (NN × strType q (S ++ [false])) (((NN × strType q (S ++ [false])) × T') × NN) ℂ :=
  rightActMap (F := OF) (listL k) ((mirrorKindCharts M).strCarrier (S ++ [false])) *
    (lastLetterActionC M k S false ⊗ₖ (1 : Matrix NN NN ℂ))

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))

include hfin in
/-- **The action of `A^p` on `(S Vᵛ)^p` commutes with the passages.** -/
theorem lastActRaw_commutes (hk : 0 < k) (S : List Bool) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r (S ++ [false]))
        (fineSelfR M)) (coordinateCodeExchange (D := T') (X := NN)))
      (stringPassColumn M k r (S ++ [false])) (lastActRaw M k S) := by
  have hf : CommutesPass (successiveCarrierPassage (stringPassColumn M k r (S ++ [false])) (fineSelfR M))
      (stringPassColumn M k r (S ++ [false])) (lastLetterActionC M k S false) :=
    stringPass_lastLetterColumn M k r hfin hk S false
  have h1 := hf.passKron (CommutesPass.passOne (cX := coordinateCodeExchange (D := T') (X := NN)))
  have h2 := commutesPass_rightAct_exchange ((mirrorKindCharts M).strCarrier (S ++ [false]))
    (stringPassColumn M k r (S ++ [false]))
    (fun η a b => (stringPass_actionsColumn M k r hfin hk (S ++ [false]) η a b).2)
  exact h1.passComp h2

/-- **The action of `A^p` on `(S Vᵛ)^p` from the right**, `x ⊗ (η ⊗ d) ↦ (x d) η`, with `A^p = p𝒩 ⊗ D_R`. -/
def lastActF (S : List Bool) :
    Matrix (NN × strType q (S ++ [false])) ((NN × strType q (S ++ [false])) × (NN × T')) ℂ :=
  lastActRaw M k S * regroupAP

include hfin in
/-- **The action of `A^p` on `(S Vᵛ)^p` commutes with the passages**, `A^p` being passed by the lists and the
self-passage `σ'`. -/
theorem lastActF_commutes (hk : 0 < k) (S : List Bool) :
    CommutesPass (successiveCarrierPassage (stringPassColumn M k r (S ++ [false])) (listPass (OF) (listL k) (fineSelfR M)))
      (stringPassColumn M k r (S ++ [false])) (lastActF M k S) :=
  (commutesPass_regroupAP (stringPassColumn M k r (S ++ [false])) (fineSelfR M)).passComp
    (lastActRaw_commutes M k r hfin hk S)


local notation "FF" => ListTupC M k × strType q [false]
local notation "TT" => ListTupC M k × strType q [true]
local notation "cA" => listPass (OF) (listL k) (fineSelfR M)
local notation "cY" => successiveCarrierPassage (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M)) (cornerPassC M)
local notation "cFT" => successiveCarrierPassage (stringPassColumn M k r [false]) (stringPassColumn M k r [true])

/-- **The front of `κ`**: `A^p → (Vᵛ)^p ⊗ V^p`, `a ↦ ∑_s a · v_s ⊗ u_s`, the action of `A^p` on the cup of the two
corner wires. -/
def cornerFront : Matrix (FF × TT) (NN × T') ℂ :=
  (cornerActF M k ⊗ₖ (1 : Matrix TT TT ℂ)) * Carrier.assocMat (NN × T') FF TT *
    vecInsR (X := NN × T') (cornerCupVec M k r)

/-- **The charts of the two corner wires**: `p𝒩 ⊗ Ȳ' ⊗ Y' → (Vᵛ)^p ⊗ V^p`, `η ⊗ e_s ⊗ e_{s'} ↦ η v_s ⊗ u_{s'}`. -/
def cornerChart : Matrix (FF × TT) (NN × (T' × T')) ℂ :=
  (leftActMap (F := OF) (listL k) (strType q [false]) ⊗ₖ (1 : Matrix TT TT ℂ)) * Carrier.assocMat NN FF TT *
    ((1 : Matrix NN NN ℂ) ⊗ₖ (cornerInsF M k r ⊗ₖ cornerInsT M k r))

/-- **The copy `ι₁` of `A^p` on the two corner wires**, in the corner coordinates. -/
def cornerIota : Matrix (NN × (T' × T')) (NN × T') ℂ :=
  (cornerChart M k r)ᴴ * cornerFront M k r

/-- **The insertion of the unit `𝟙` of the host chart** between the two corner wires, `𝒩 ⊗ Ȳ' ⊗ Y' → 𝒱`; its adjoint
is `1 ⊗ tr ⊗ 1`. -/
def hostTrIns : Matrix (VCoordC M k) (NN × (T' × T')) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ ((1 : Matrix T' T' ℂ) ⊗ₖ vecInsL (X := T') (fun _ : T' × Fin q => (1 : ℂ)))

/-- **The map `m_J = ι₁^* (1 ⊗ tr ⊗ 1) ι : 𝒥' → A^p`** of (10h). -/
def mJ : Matrix (NN × T') (NN × (Fin q × Fin q)) ℂ :=
  (cornerIota M k r)ᴴ * (hostTrIns M k)ᴴ * transferIotaVC M k r

include hfin in
theorem cFT_herm (hk : 0 < k) (a b : T') : (passageBlock cFT a b)ᴴ = passageBlock cFT a b :=
  succ_blocks_herm (stringPass_onRangeColumn M k r hfin hk [false]).hostSupply_herm
    (stringPass_onRangeColumn M k r hfin hk [true]).hostSupply_herm a b

theorem cY_herm (a b : T') : (passageBlock (listPass (OF) (listL k) cY) a b)ᴴ = passageBlock (listPass (OF) (listL k) cY) a b :=
  listPass_blocks_herm (succ_blocks_herm (mate_blocks_herm (fun a b => ((cornerPassR_laws M).1.hermitian a b).eq))
    (fun a b => ((cornerPassR_laws M).1.hermitian a b).eq)) a b

theorem cA_herm (a b : T') : (passageBlock cA a b)ᴴ = passageBlock cA a b :=
  listPass_blocks_herm (fineSelf_hermColumn M) a b

include hfin in
/-- The front of `κ` commutes with the passages. -/
theorem cornerFront_commutes (hk : 0 < k) : CommutesPass cA cFT (cornerFront M k r) := by
  have h2 := commutesPass_vecInsR (c := cA) (cornerCupVec_transparent M k r)
  have h3 := commutesPass_assoc cA (stringPassColumn M k r [false]) (stringPassColumn M k r [true])
  have h4 := (cornerActF_commutes M k r hfin hk).passKron (CommutesPass.passOne (cX := stringPassColumn M k r [true]))
  have h := (h2.passComp h3).passComp h4
  unfold cornerFront
  simpa only [Matrix.mul_assoc] using h

include hfin in
/-- The charts of the two corner wires commute with the passages. -/
theorem cornerChart_commutes (hk : 0 < k) : CommutesPass (listPass (OF) (listL k) cY) cFT (cornerChart M k r) := by
  have k1 := (CommutesPass.passOne (cX := coordinateCodeExchange (D := T') (X := NN))).passKron
    ((cornerInsF_commutes M k r).passKron (cornerInsT_commutes M k r))
  have k2 := commutesPass_assoc (coordinateCodeExchange (D := T') (X := NN)) (stringPassColumn M k r [false])
    (stringPassColumn M k r [true])
  have k3 := (commutesPass_leftAct_exchange (stringPassColumn M k r [false])
    (fun η a b => (stringPass_actionsColumn M k r hfin hk [false] η a b).1)).passKron
      (CommutesPass.passOne (cX := stringPassColumn M k r [true]))
  have h := (k1.passComp k2).passComp k3
  unfold cornerChart listPass
  simpa only [Matrix.mul_assoc] using h

include hfin in
/-- **`ι₁` commutes with the passages.** -/
theorem cornerIota_commutes (hk : 0 < k) : CommutesPass cA (listPass (OF) (listL k) cY) (cornerIota M k r) :=
  (cornerFront_commutes M k r hfin hk).passComp
    (commutesPass_adjoint_of_herm (cY_herm M k) (cFT_herm M k r hfin hk) (cornerChart_commutes M k r hfin hk))

include r in
/-- **The insertion of the unit of the host chart commutes with the passages**, the unit being transparent (7d). -/
theorem hostTrIns_commutes : CommutesPass (listPass (OF) (listL k) cY) (transferAmbPassC M k) (hostTrIns M k) := by
  have hZ : Transparent (hostZPassR M) (fun _ => (1 : ℂ)) := (host_algebraR M k r).2.2.2.2.1
  have h1 := (CommutesPass.passOne (cX := SymPlGH.Paper.StepsDualYB.mate (cornerPassC M))).passKron
    (commutesPass_vecInsL (c := cornerPassC M) hZ)
  exact (CommutesPass.passOne (cX := coordinateCodeExchange (D := T') (X := NN))).passKron h1

theorem transferAmbPassC_herm (a b : T') : (passageBlock (transferAmbPassC M k) a b)ᴴ = passageBlock (transferAmbPassC M k) a b :=
  listPass_blocks_herm (succ_blocks_herm (mate_blocks_herm (fun a b => ((cornerPassR_laws M).1.hermitian a b).eq))
    (succ_blocks_herm (hostZPassR_onRange M).hostSupply_herm (fun a b => ((cornerPassR_laws M).1.hermitian a b).eq))) a b

include hfin in
/-- **`m_J` commutes with the passages** (10h): `c_A (1 ⊗ m_J) = (m_J ⊗ 1) c_𝒥'`. -/
theorem mJ_commutes (hk : 0 < k) : CommutesPass (transferPassC M k r) cA (mJ M k r) := by
  have h1 := iota_commutesPassC M k r hfin
  have h2 := commutesPass_adjoint_of_herm (cY_herm M k) (transferAmbPassC_herm M k) (hostTrIns_commutes M k r)
  have h3 := commutesPass_adjoint_of_herm (cA_herm M k) (cY_herm M k) (cornerIota_commutes M k r hfin hk)
  have h := (h1.passComp h2).passComp h3
  unfold mJ
  simpa only [Matrix.mul_assoc] using h

end SymPlGH.Paper.Section15Steps.Corner
