module

public import SymPlGH.Paper.Section15StepsLiftsMoritaLift
public import SymPlGH.Paper.Section15StepsLiftsMoritaSplitGen

/-!
# Section 15.11, Lemma 15.43(iv): the lift on the range of `Π`, for charts with either leg

The statements below hold for charts `K` of the shore with the laws of the legs at the place
(`LegPlaceLaws K sort pc`).

* `hostPiFullGen`: **the projection `Π` on `X ⊗ H ⊗ M`**, Hermitian and idempotent;
* `hostWFullGen`, `hostVFullGen`: the two legs `W : X ⊗ M → M ⊗ (X ⊗ H ⊗ M)` and `V : (X ⊗ H ⊗ M) ⊗ H → H ⊗ X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

variable (L : LegPlaceLaws K sort pc)

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc

variable (K pc c) in
/-- **The projection `Π` on `X ⊗ H ⊗ M`** (64b). -/
def hostPiFullGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ :=
  blkMat (hostPiGen K pc c s)

variable (K pc c) in
/-- **The first leg** `W : X ⊗ M → M ⊗ (X ⊗ H ⊗ M)`. -/
def hostWFullGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Matrix (Gm × (Xo × (Gh × Gm))) (Xo × Gm) ℂ :=
  (blkMat (hostWWGen K pc c s)).submatrix (legEquivW Gm Xo Gh Gm) id

variable (K pc c) in
/-- **The second leg** `V : (X ⊗ H ⊗ M) ⊗ H → H ⊗ X`. -/
def hostVFullGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Matrix (Gh × Xo) ((Xo × (Gh × Gm)) × Gh) ℂ :=
  (blkMat (hostVVGen K pc c s)).submatrix (Equiv.prodComm Gh Xo) (legEquivV Xo Gh Gm)

variable (K pc c) in
/-- The hypotheses of Lemma 15.43(iv) on the place and the passage through the host. -/
structure HostHypsGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Prop where
  hU : HostUnitaryGen M K sort pc s
  hP : HostProductGen M K sort pc s
  hp : (shoreFamily M).frameProd sort pc pc = pc
  hc : 0 < c
  h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1
  hQi : Qh * Qh = Qh
  hPi : Pm * Pm = Pm
  hQh : Qhᴴ = Qh
  hPh : Pmᴴ = Pm
  hEh : Eᴴ = E

local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true])

/-- The right action of `𝒩` on `X ⊗ H ⊗ M`, on the leg `M`. -/
def ractYGen (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ :=
  (1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η)

include L in
theorem hostPiFull_lactGen (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    hostPiFullGen K pc c s * lactY (Xo := Xo) η = lactY η * hostPiFullGen K pc c s := by
  rw [hostPiFullGen, lactY, blkMat_kron_one, one_kron_blkMat]
  exact congrArg blkMat (funext fun y => funext fun x => hostPi_leftGen (L := L) η y x)

include L in
theorem hostPiFull_ractGen (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    hostPiFullGen K pc c s * ractYGen (K := K) (Xo := Xo) η = ractYGen (K := K) η * hostPiFullGen K pc c s := by
  rw [hostPiFullGen, ractYGen, blkMat_kron_one, one_kron_blkMat]
  exact congrArg blkMat (funext fun y => funext fun x => hostPi_rightGen (L := L) η y x)

theorem ractY_isRightGen : IsRightActionOf sort (ractYGen (M := M) (K := K) (Xo := Xo)) :=
  (isRightActionOf_adjRight _).wrap

theorem lactY_ractYGen (η η' : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    lactY (Xo := Xo) η * ractYGen (K := K) η' = ractYGen (K := K) η' * lactY η := by
  simp only [lactY, ractYGen, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem ractY_adjGen (η η' : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (h : (listLeft (shoreFamily M) sort η)ᴴ = listLeft (shoreFamily M) sort η') :
    (ractYGen (K := K) (Xo := Xo) η)ᴴ = ractYGen (K := K) η' := by
  rw [ractYGen, ractYGen, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
    adjRight_respects sort _ η η' (listRight_adj_of_listLeft_adj (shoreFamily M) sort η η' h)]

variable (K pc c) in
include L in
/-- **The bimodule `X^♮`** on the range of an isometry onto the range of `Π`. -/
def liftBimodGen {Lw : Type} [Fintype Lw] [DecidableEq Lw] (s : Matrix (Eh × Xo) (Xo × Eh) ℂ)
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFullGen K pc c s) :
    BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Lw :=
  rangeBimod i hi lactY (ractYGen (K := K)) lactY_isLeft ractY_isRightGen lactY_ractYGen lactY_adj ractY_adjGen
    (fun η => by rw [hii]; exact hostPiFull_lactGen (L := L) η) (fun η => by rw [hii]; exact hostPiFull_ractGen (L := L) η)

section Laws

variable (H : HostHypsGen K pc c s)
include H

include L in
theorem hostPiFull_adj_mulGen : (hostPiFullGen K pc c s)ᴴ * hostPiFullGen K pc c s = hostPiFullGen K pc c s := by
  have e : (fun y x => ∑ z, (hostPiGen K pc c s z y)ᴴ * hostPiGen K pc c s z x) = hostPiGen K pc c s :=
    funext fun y => funext fun x => hostPi_adj_mulGen (L := L) H.hU H.hP H.hp H.hc H.h H.hQi H.hPi H.hQh H.hPh H.hEh y x
  rw [hostPiFullGen, blkMat_conjTranspose, blkMat_mul, e]

include L in
theorem hostPiFull_hermGen : (hostPiFullGen K pc c s)ᴴ = hostPiFullGen K pc c s := by
  have e := hostPiFull_adj_mulGen (L := L) H
  rw [← e, conjTranspose_mul, conjTranspose_conjTranspose]

include L in
theorem hostPiFull_idemGen : hostPiFullGen K pc c s * hostPiFullGen K pc c s = hostPiFullGen K pc c s := by
  have hh := hostPiFull_hermGen (L := L) H
  rw [show hostPiFullGen K pc c s * hostPiFullGen K pc c s = (hostPiFullGen K pc c s)ᴴ * hostPiFullGen K pc c s by rw [hh]]
  exact hostPiFull_adj_mulGen (L := L) H

theorem hostWFull_gramGen : (hostWFullGen K pc c s)ᴴ * hostWFullGen K pc c s = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
  have e : (fun x x' => ∑ z, (hostWWGen K pc c s z x)ᴴ * hostWWGen K pc c s z x') = fun x x' => if x = x' then Pm else 0 :=
    funext fun x => funext fun x' => hostWW_gramGen H.hU H.hp H.hc H.h H.hQi H.hPi H.hQh H.hPh H.hEh x x'
  rw [hostWFullGen, sub_equiv_adj_mul, blkMat_conjTranspose, blkMat_mul, e, blkMat_diag]

include L in
theorem hostWFull_mul_adjGen : hostWFullGen K pc c s * (hostWFullGen K pc c s)ᴴ =
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiFullGen K pc c s) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((εEᴴ * E) * (εEᴴ * E)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ))).submatrix
        (legEquivW Gm Xo Gh Gm) (legEquivW Gm Xo Gh Gm) := by
  rw [hostWFullGen, sub_equiv_mul_adj, blkMat_conjTranspose, blkMat_mul]
  have e : (blkMat fun y x => ∑ z, hostWWGen K pc c s y z * (hostWWGen K pc c s x z)ᴴ) =
      (blkMat fun y y' => ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiGen K pc c s y y').submatrix (Equiv.prodAssoc Gm Gh Gm)
        (Equiv.prodAssoc Gm Gh Gm)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((εEᴴ * E) * (εEᴴ * E)ᴴ) ⊗ₖ
          (1 : Matrix Gm Gm ℂ))) := by
    rw [blkMat_kron_one]
    exact congrArg blkMat (funext fun y => funext fun x => hostWW_mixedGen (L := L) H.hU H.hP H.hp H.hQi H.hPi H.hQh H.hPh H.hEh y x)
  rw [e, ← Matrix.submatrix_mul_equiv _ _ _ (legEquivW Gm Xo Gh Gm), blkMat_reindexW]
  rfl

include L in
theorem hostVFull_mul_adjGen : hostVFullGen K pc c s * (hostVFullGen K pc c s)ᴴ = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  rw [hostVFullGen, sub2_mul_adj, blkMat_conjTranspose, blkMat_mul]
  have e : (blkMat fun y x => ∑ z, hostVVGen K pc c s y z * (hostVVGen K pc c s x z)ᴴ) = (1 : Matrix Xo Xo ℂ) ⊗ₖ Qh := by
    rw [← blkMat_diag]
    exact congrArg blkMat (funext fun y => funext fun x => hostVV_gramGen (L := L) H.hU H.hp H.hc H.h H.hQi H.hPi H.hEh y x)
  rw [e]
  ext ⟨h₁, a⟩ ⟨h₂, b⟩
  simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Matrix.kroneckerMap_apply]
  exact mul_comm _ _

include L in
theorem hostVFull_adj_mulGen : (hostVFullGen K pc c s)ᴴ * hostVFullGen K pc c s =
    (hostPiFullGen K pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((εEᴴ * E) * (εEᴴ * E)ᴴ))).submatrix
        (legEquivV Xo Gh Gm) (legEquivV Xo Gh Gm) := by
  rw [hostVFullGen, sub2_adj_mul, blkMat_conjTranspose, blkMat_mul]
  have e : (blkMat fun y x => ∑ z, (hostVVGen K pc c s z y)ᴴ * hostVVGen K pc c s z x) =
      (blkMat fun x x' => (hostPiGen K pc c s x x' ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gh Gm Gh).symm
        (Equiv.prodAssoc Gh Gm Gh).symm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ
          ((εEᴴ * E) * (εEᴴ * E)ᴴ))) := by
    rw [blkMat_kron_one]
    exact congrArg blkMat (funext fun x => funext fun x' => hostVV_mixedGen (L := L) H.hU H.hP H.hp H.hQi H.hPi H.hQh H.hEh x x')
  rw [e, ← Matrix.submatrix_mul_equiv _ _ _ (legEquivV Xo Gh Gm), blkMat_reindexV]
  rfl

include L in
theorem hostWFull_cutGen : ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiFullGen K pc c s) * hostWFullGen K pc c s = hostWFullGen K pc c s := by
  have hg := hostWFull_gramGen H
  have hP1 : hostWFullGen K pc c s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = hostWFullGen K pc c s :=
    mul_eq_of_adj_mul _ _ (by rw [conjTranspose_kronecker, conjTranspose_one, H.hPh])
      (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, H.hPi]) hg
  have h1 : hostWFullGen K pc c s * (hostWFullGen K pc c s)ᴴ * hostWFullGen K pc c s = hostWFullGen K pc c s := by
    rw [Matrix.mul_assoc, hg, hP1]
  have hPP : ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiFullGen K pc c s) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiFullGen K pc c s) =
      (1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiFullGen K pc c s := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hostPiFull_idemGen (L := L) H]
  conv_lhs => rw [← h1, hostWFull_mul_adjGen (L := L) H, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP,
    ← hostWFull_mul_adjGen (L := L) H]
  exact h1

include L in
theorem hostVFull_cutGen : hostVFullGen K pc c s * (hostPiFullGen K pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ)) = hostVFullGen K pc c s := by
  have hg := hostVFull_mul_adjGen (L := L) H
  have hQ1 : (hostVFullGen K pc c s)ᴴ * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) = (hostVFullGen K pc c s)ᴴ :=
    mul_eq_of_adj_mul _ _ (by rw [conjTranspose_kronecker, conjTranspose_one, H.hQh])
      (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, H.hQi]) (by rw [conjTranspose_conjTranspose, hg])
  have h1 : (hostVFullGen K pc c s)ᴴ * hostVFullGen K pc c s * (hostVFullGen K pc c s)ᴴ = (hostVFullGen K pc c s)ᴴ := by
    rw [Matrix.mul_assoc, hg, hQ1]
  have hPP : (hostPiFullGen K pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (hostPiFullGen K pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      hostPiFullGen K pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hostPiFull_idemGen (L := L) H]
  have h2 : (hostPiFullGen K pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (hostVFullGen K pc c s)ᴴ = (hostVFullGen K pc c s)ᴴ := by
    conv_lhs => rw [← h1, hostVFull_adj_mulGen (L := L) H, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP,
      ← hostVFull_adj_mulGen (L := L) H]
    exact h1
  have h3 := congrArg conjTranspose h2
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    hostPiFull_hermGen (L := L) H] at h3

include L in
theorem hostWFull_rightGen (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    hostWFullGen K pc c s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM η) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ ractYGen (K := K) η) * hostWFullGen K pc c s := by
  have e : (fun y x => hostWWGen K pc c s y x * rM η) = fun y x =>
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ rM η) * hostWWGen K pc c s y x :=
    funext fun y => funext fun x => hostWW_rightGen (L := L) η y x
  rw [hostWFullGen, ractYGen, ← reindexW_kron, sub_mul_right, Matrix.submatrix_mul_equiv, blkMat_kron_one, one_kron_blkMat, e]

include L in
theorem hostVFull_leftGen (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    hostVFullGen K pc c s * (lactY η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * hostVFullGen K pc c s := by
  have e : (fun y x => hostVVGen K pc c s y x * (lH η ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ))) = fun y x =>
      lH η * hostVVGen K pc c s y x := funext fun y => funext fun x => hostVV_leftGen (L := L) η y x
  rw [hostVFullGen, lactY, ← reindexV_kron, ← swap_kron (A₀ := Xo) (lH η), Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, blkMat_kron_one, one_kron_blkMat, e]

include L in
theorem hostPiFull_QcutGen : ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ))) * hostPiFullGen K pc c s =
    hostPiFullGen K pc c s := by
  rw [hostPiFullGen, one_kron_blkMat]
  exact congrArg blkMat (funext fun y => funext fun x => hostPi_QcutGen (L := L) H.hU H.hp H.hQi H.hPi H.hEh y x)

theorem hostPiFull_McutGen : ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) * hostPiFullGen K pc c s =
    hostPiFullGen K pc c s := by
  rw [hostPiFullGen, one_kron_blkMat]
  exact congrArg blkMat (funext fun y => funext fun x => hostPi_McutGen H.hQi H.hPi H.hQh H.hPh y x)

theorem host_balance_expandGen : (εEᴴ * E) * (εEᴴ * E)ᴴ =
    ∑ p : CodeFamily.Tup (shoreFamily M) sort × CodeFamily.Tup (shoreFamily M) sort,
      coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        ((rM (Pi.single p.1 1) * Pm) ⊗ₖ (lH (Pi.single p.2 1) * Qh)) := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) H.hp
  rw [conjTranspose_mul, conjTranspose_conjTranspose, H.hEh, Matrix.mul_assoc, ← Matrix.mul_assoc E E, hEE,
    ← Matrix.mul_assoc, host_mhGen, balanceWith, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul]

end Laws

section Fields

variable (K pc c) in
/-- **`φ = (M ⊗ i^*) W : X ⊗ M → M ⊗ X^♮`**. -/
def liftPhiGen {Lw : Type} [Fintype Lw] (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) :
    Matrix (Gm × Lw) (Xo × Gm) ℂ :=
  ((1 : Matrix Gm Gm ℂ) ⊗ₖ iᴴ) * hostWFullGen K pc c s

variable (K pc c) in
/-- **`ψ = V (i ⊗ H) : X^♮ ⊗ H → H ⊗ X`**. -/
def liftPsiGen {Lw : Type} [Fintype Lw] (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) :
    Matrix (Gh × Xo) (Lw × Gh) ℂ :=
  hostVFullGen K pc c s * (i ⊗ₖ (1 : Matrix Gh Gh ℂ))

include L in
theorem liftPhi_sourceGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hii : i * iᴴ = hostPiFullGen K pc c s) :
    (liftPhiGen K pc c s i)ᴴ * liftPhiGen K pc c s i = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
  rw [liftPhiGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ i), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hii, hostWFull_cutGen (L := L) H, hostWFull_gramGen H]

include L in
theorem liftPsi_rangeGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hii : i * iᴴ = hostPiFullGen K pc c s) :
    liftPsiGen K pc c s i * (liftPsiGen K pc c s i)ᴴ = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  rw [liftPsiGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (i ⊗ₖ (1 : Matrix Gh Gh ℂ)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hii,
    ← Matrix.mul_assoc, hostVFull_cutGen (L := L) H, hostVFull_mul_adjGen (L := L) H]

include L in
theorem liftPhi_rightGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFullGen K pc c s)
    (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    liftPhiGen K pc c s i * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM η) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ (liftBimodGen (L := L) K pc c s i hi hii).r η) * liftPhiGen K pc c s i := by
  change _ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ (iᴴ * ractYGen (K := K) η * i)) * liftPhiGen K pc c s i
  have hW : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (i * iᴴ)) * hostWFullGen K pc c s = hostWFullGen K pc c s := by
    rw [hii]; exact hostWFull_cutGen (L := L) H
  calc liftPhiGen K pc c s i * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM η)
      = ((1 : Matrix Gm Gm ℂ) ⊗ₖ iᴴ) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ ractYGen (K := K) η) * hostWFullGen K pc c s) := by
        rw [liftPhiGen, Matrix.mul_assoc, hostWFull_rightGen (L := L) H η]
    _ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ (iᴴ * ractYGen (K := K) η)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (i * iᴴ)) * hostWFullGen K pc c s) := by
        rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ (iᴴ * ractYGen (K := K) η * i)) * liftPhiGen K pc c s i := by
        rw [liftPhiGen, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul]
        simp only [Matrix.mul_assoc]

include L in
theorem liftPsi_leftGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFullGen K pc c s)
    (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    liftPsiGen K pc c s i * ((liftBimodGen (L := L) K pc c s i hi hii).l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * liftPsiGen K pc c s i := by
  change liftPsiGen K pc c s i * ((iᴴ * lactY η * i) ⊗ₖ (1 : Matrix Gh Gh ℂ)) = _
  have hsl : i * (iᴴ * lactY η * i) = lactY η * i := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, range_slide hi (by rw [hii]; exact hostPiFull_lactGen (L := L) η)]
  rw [liftPsiGen, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hsl,
    show (lactY η * i) ⊗ₖ (1 : Matrix Gh Gh ℂ) = (lactY η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (i ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hostVFull_leftGen (L := L) H η, Matrix.mul_assoc]

theorem lift_i_fixGen {Lw : Type} [Fintype Lw] [DecidableEq Lw] (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFullGen K pc c s) {A : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ}
    (hA : A * hostPiFullGen K pc c s = hostPiFullGen K pc c s) : A * i = i := by
  have hPii : hostPiFullGen K pc c s * i = i := by rw [← hii, Matrix.mul_assoc, hi, Matrix.mul_one]
  rw [← hPii, ← Matrix.mul_assoc, hA]

include L in
theorem liftPhi_rangeGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFullGen K pc c s) :
    liftPhiGen K pc c s i * (liftPhiGen K pc c s i)ᴴ =
      (Pm ⊗ₖ (1 : Matrix Lw Lw ℂ)) * balanceWith sort rM (liftBimodGen (L := L) K pc c s i hi hii).l := by
  have hiPi : iᴴ * hostPiFullGen K pc c s = iᴴ := by rw [← hii, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  have hQ : ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ))) * i = i := lift_i_fixGen i hi hii (hostPiFull_QcutGen (L := L) H)
  rw [liftPhiGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (hostWFullGen K pc c s), hostWFull_mul_adjGen (L := L) H, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hiPi, host_balance_expandGen H, reindexW_sum,
    Matrix.mul_sum, Matrix.sum_mul, balanceWith, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hl : (liftBimodGen (L := L) K pc c s i hi hii).l (Pi.single p.2 1) = iᴴ * lactY (Pi.single p.2 1) * i := rfl
  have hZ : iᴴ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ))) * i =
      iᴴ * lactY (Pi.single p.2 1) * i := by
    rw [show (1 : Matrix Xo Xo ℂ) ⊗ₖ ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
        lactY (Pi.single p.2 1) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ))) by
          rw [lactY, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      Matrix.mul_assoc, Matrix.mul_assoc, hQ, ← Matrix.mul_assoc]
  have hc : Pm * rM (Pi.single p.1 1) = rM (Pi.single p.1 1) * Pm := adjLeft_adjRight_comm _ sort _ pc _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hZ, hl, hc]

include L in
theorem liftPsi_sourceGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFullGen K pc c s) :
    (liftPsiGen K pc c s i)ᴴ * liftPsiGen K pc c s i =
      balanceWith sort (liftBimodGen (L := L) K pc c s i hi hii).r lH * ((1 : Matrix Lw Lw ℂ) ⊗ₖ Qh) := by
  have hiPi : iᴴ * hostPiFullGen K pc c s = iᴴ := by rw [← hii, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  have hP : ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) * i = i := lift_i_fixGen i hi hii (hostPiFull_McutGen H)
  rw [liftPsiGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (hostVFullGen K pc c s)ᴴ, hostVFull_adj_mulGen (L := L) H, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hiPi, host_balance_expandGen H, reindexV_sum, Matrix.mul_sum,
    Matrix.sum_mul, balanceWith, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hr : (liftBimodGen (L := L) K pc c s i hi hii).r (Pi.single p.1 1) = iᴴ * ractYGen (K := K) (Pi.single p.1 1) * i := rfl
  have hR : iᴴ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm))) * i =
      iᴴ * ractYGen (K := K) (Pi.single p.1 1) * i := by
    rw [show (1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm)) =
        ractYGen (K := K) (Pi.single p.1 1) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) by
          rw [ractYGen, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul],
      Matrix.mul_assoc, Matrix.mul_assoc, hP, ← Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hR, hr]

end Fields

end Shores

end SymPlGH.Paper.Section15Steps
