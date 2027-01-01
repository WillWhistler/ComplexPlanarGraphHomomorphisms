module

public import SymPlGH.Paper.Section15StepsLiftsMoritaSplit
public import SymPlGH.Paper.Section15StepsLiftsRangeBimod

/-!
# Section 15.11, Lemma 15.43(iv): the lift on the range of `Π`

* `blkMat`: the matrix on `D ⊗ R → D ⊗ C` with given entries; `blkMat_mul`, `blkMat_conjTranspose`, `blkMat_diag`;
* `hostPiFull`: **the projection `Π` on `X ⊗ H ⊗ M`**, Hermitian and idempotent;
* `hostWFull`, `hostVFull`: the two legs `W : X ⊗ M → M ⊗ (X ⊗ H ⊗ M)` and `V : (X ⊗ H ⊗ M) ⊗ H → H ⊗ X`.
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

section Blk

variable {D R C C₂ : Type} [Fintype D] [DecidableEq D] [Fintype R] [Fintype C] [Fintype C₂]

/-- The matrix on `D ⊗ R → D ⊗ C` with the entries `B(y, x) : R → C`. -/
def blkMat (B : D → D → Matrix R C ℂ) : Matrix (D × R) (D × C) ℂ := Matrix.of fun p q => B p.1 q.1 p.2 q.2

theorem blkMat_mul (B : D → D → Matrix R C ℂ) (B' : D → D → Matrix C C₂ ℂ) :
    blkMat B * blkMat B' = blkMat fun y x => ∑ z, B y z * B' z x := by
  ext ⟨y, a⟩ ⟨x, b⟩
  simp only [blkMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem blkMat_conjTranspose (B : D → D → Matrix R C ℂ) : (blkMat B)ᴴ = blkMat fun y x => (B x y)ᴴ := by
  ext ⟨y, a⟩ ⟨x, b⟩
  simp only [blkMat, Matrix.conjTranspose_apply, Matrix.of_apply]

theorem blkMat_diag (A : Matrix R C ℂ) : blkMat (fun y x : D => if y = x then A else 0) =
    (1 : Matrix D D ℂ) ⊗ₖ A := by
  ext ⟨y, a⟩ ⟨x, b⟩
  simp only [blkMat, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem blkMat_kron_one (B : D → D → Matrix R C ℂ) (A : Matrix C C₂ ℂ) :
    blkMat B * ((1 : Matrix D D ℂ) ⊗ₖ A) = blkMat fun y x => B y x * A := by
  rw [← blkMat_diag, blkMat_mul]
  congr 1
  funext y x
  rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg hb, Matrix.mul_zero]) (by simp), if_pos rfl]

theorem one_kron_blkMat {R' : Type} [Fintype R'] (A : Matrix R' R ℂ) (B : D → D → Matrix R C ℂ) :
    ((1 : Matrix D D ℂ) ⊗ₖ A) * blkMat B = blkMat fun y x => A * B y x := by
  rw [← blkMat_diag, blkMat_mul]
  congr 1
  funext y x
  rw [Finset.sum_eq_single y (fun b _ hb => by rw [if_neg (Ne.symm hb), Matrix.zero_mul]) (by simp), if_pos rfl]


/-- The reordering `M ⊗ (X ⊗ H ⊗ M) ≃ X ⊗ ((M ⊗ H) ⊗ M)` of the coordinates of the first leg. -/
def legEquivW (A₀ D Hh Mm : Type) : A₀ × (D × (Hh × Mm)) ≃ D × ((A₀ × Hh) × Mm) where
  toFun p := (p.2.1, ((p.1, p.2.2.1), p.2.2.2))
  invFun q := (q.2.1.1, (q.1, (q.2.1.2, q.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem blkMat_reindexW {A₀ Hh Mm : Type} [Fintype A₀] [DecidableEq A₀] [Fintype Hh] [DecidableEq Hh]
    [Fintype Mm] [DecidableEq Mm] (Pq : D → D → Matrix (Hh × Mm) (Hh × Mm) ℂ) :
    (blkMat fun y y' => ((1 : Matrix A₀ A₀ ℂ) ⊗ₖ Pq y y').submatrix (Equiv.prodAssoc A₀ Hh Mm)
        (Equiv.prodAssoc A₀ Hh Mm)).submatrix (legEquivW A₀ D Hh Mm) (legEquivW A₀ D Hh Mm) =
      (1 : Matrix A₀ A₀ ℂ) ⊗ₖ blkMat Pq := by
  ext ⟨a, y, h, m⟩ ⟨a', y', h', m'⟩
  simp only [blkMat, legEquivW, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.of_apply, Equiv.prodAssoc_apply,
    Matrix.kroneckerMap_apply]

theorem sub_equiv_adj_mul {R' C' D' : Type} [Fintype R'] [Fintype D'] (A : Matrix R' C' ℂ) (e : D' ≃ R') :
    (A.submatrix e id)ᴴ * A.submatrix e id = Aᴴ * A := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem sub_equiv_mul_adj {R' C' D' : Type} [Fintype C'] [Fintype D'] (A : Matrix R' C' ℂ) (e : D' ≃ R') :
    A.submatrix e id * (A.submatrix e id)ᴴ = (A * Aᴴ).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id]


/-- The reordering `(X ⊗ H ⊗ M) ⊗ H ≃ X ⊗ (H ⊗ (M ⊗ H))` of the inputs of the second leg. -/
def legEquivV (D Hh Mm : Type) : (D × (Hh × Mm)) × Hh ≃ D × (Hh × (Mm × Hh)) where
  toFun p := (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))
  invFun q := ((q.1, (q.2.1, q.2.2.1)), q.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem blkMat_reindexV {Hh Mm : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
    (Pq : D → D → Matrix (Hh × Mm) (Hh × Mm) ℂ) :
    (blkMat fun y y' => (Pq y y' ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (Equiv.prodAssoc Hh Mm Hh).symm
        (Equiv.prodAssoc Hh Mm Hh).symm).submatrix (legEquivV D Hh Mm) (legEquivV D Hh Mm) =
      blkMat Pq ⊗ₖ (1 : Matrix Hh Hh ℂ) := by
  ext ⟨⟨y, h, m⟩, h₁⟩ ⟨⟨y', h', m'⟩, h₁'⟩
  simp only [blkMat, legEquivV, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.of_apply,
    Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply]

theorem sub2_mul_adj {R' C' D' E' : Type} [Fintype C'] [Fintype E'] (A : Matrix R' C' ℂ) (e : D' ≃ R')
    (f : E' ≃ C') : A.submatrix e f * (A.submatrix e f)ᴴ = (A * Aᴴ).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  exact Fintype.sum_equiv f _ _ (fun _ => rfl)

theorem sub2_adj_mul {R' C' D' E' : Type} [Fintype R'] [Fintype D'] (A : Matrix R' C' ℂ) (e : D' ≃ R')
    (f : E' ≃ C') : (A.submatrix e f)ᴴ * A.submatrix e f = (Aᴴ * A).submatrix f f := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)


theorem reindexW_kron {A₀ Hh Mm : Type} [Fintype A₀] [DecidableEq A₀] [Fintype Hh] [DecidableEq Hh]
    [Fintype Mm] [DecidableEq Mm] (Rr : Matrix Mm Mm ℂ) :
    ((1 : Matrix D D ℂ) ⊗ₖ ((1 : Matrix (A₀ × Hh) (A₀ × Hh) ℂ) ⊗ₖ Rr)).submatrix (legEquivW A₀ D Hh Mm)
        (legEquivW A₀ D Hh Mm) = (1 : Matrix A₀ A₀ ℂ) ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ ((1 : Matrix Hh Hh ℂ) ⊗ₖ Rr)) := by
  ext ⟨a, y, h, m⟩ ⟨a', y', h', m'⟩
  simp only [legEquivW, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : y = y' <;> by_cases h3 : h = h' <;> simp [h1, h2, h3]

theorem reindexV_kron {Hh Mm : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
    (Ll : Matrix Hh Hh ℂ) :
    ((1 : Matrix D D ℂ) ⊗ₖ (Ll ⊗ₖ (1 : Matrix (Mm × Hh) (Mm × Hh) ℂ))).submatrix (legEquivV D Hh Mm)
        (legEquivV D Hh Mm) = ((1 : Matrix D D ℂ) ⊗ₖ (Ll ⊗ₖ (1 : Matrix Mm Mm ℂ))) ⊗ₖ (1 : Matrix Hh Hh ℂ) := by
  ext ⟨⟨y, h, m⟩, h₁⟩ ⟨⟨y', h', m'⟩, h₁'⟩
  simp only [legEquivV, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases h1 : y = y' <;> by_cases h2 : m = m' <;> by_cases h3 : h₁ = h₁' <;> simp [h1, h2, h3]

theorem sub_mul_right {R' C' C₃ D' : Type} [Fintype C'] (A : Matrix R' C' ℂ) (B : Matrix C' C₃ ℂ) (e : D' → R') :
    A.submatrix e id * B = (A * B).submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

theorem swap_kron {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀] (Ll : Matrix B₀ B₀ ℂ) :
    ((1 : Matrix A₀ A₀ ℂ) ⊗ₖ Ll).submatrix (Equiv.prodComm B₀ A₀) (Equiv.prodComm B₀ A₀) =
      Ll ⊗ₖ (1 : Matrix A₀ A₀ ℂ) := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Matrix.kroneckerMap_apply]
  exact mul_comm _ _


theorem reindexW_sum {A₀ Hh Mm ι : Type} [Fintype A₀] [DecidableEq A₀] [Fintype Hh] [DecidableEq Hh]
    [Fintype Mm] [DecidableEq Mm] [Fintype ι] (cf : ι → ℂ) (A : ι → Matrix A₀ A₀ ℂ) (B : ι → Matrix Hh Hh ℂ) :
    ((1 : Matrix D D ℂ) ⊗ₖ ((∑ k, cf k • (A k ⊗ₖ B k)) ⊗ₖ (1 : Matrix Mm Mm ℂ))).submatrix (legEquivW A₀ D Hh Mm)
        (legEquivW A₀ D Hh Mm) =
      ∑ k, cf k • (A k ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ (B k ⊗ₖ (1 : Matrix Mm Mm ℂ)))) := by
  ext ⟨a, y, h, m⟩ ⟨a', y', h', m'⟩
  simp only [legEquivW, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem reindexV_sum {Hh Mm ι : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm] [Fintype ι]
    (cf : ι → ℂ) (A : ι → Matrix Mm Mm ℂ) (B : ι → Matrix Hh Hh ℂ) :
    ((1 : Matrix D D ℂ) ⊗ₖ ((1 : Matrix Hh Hh ℂ) ⊗ₖ (∑ k, cf k • (A k ⊗ₖ B k)))).submatrix (legEquivV D Hh Mm)
        (legEquivV D Hh Mm) =
      ∑ k, cf k • (((1 : Matrix D D ℂ) ⊗ₖ ((1 : Matrix Hh Hh ℂ) ⊗ₖ A k)) ⊗ₖ B k) := by
  ext ⟨⟨y, h, m⟩, h₁⟩ ⟨⟨y', h', m'⟩, h₁'⟩
  simp only [legEquivV, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Blk

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc

variable (pc c) in
/-- **The projection `Π` on `X ⊗ H ⊗ M`** (64b). -/
def hostPiFull (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ :=
  blkMat (hostPi pc c s)

variable (pc c) in
/-- **The first leg** `W : X ⊗ M → M ⊗ (X ⊗ H ⊗ M)`. -/
def hostWFull (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Matrix (Gm × (Xo × (Gh × Gm))) (Xo × Gm) ℂ :=
  (blkMat (hostWW pc c s)).submatrix (legEquivW Gm Xo Gh Gm) id

variable (pc c) in
/-- **The second leg** `V : (X ⊗ H ⊗ M) ⊗ H → H ⊗ X`. -/
def hostVFull (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Matrix (Gh × Xo) ((Xo × (Gh × Gm)) × Gh) ℂ :=
  (blkMat (hostVV pc c s)).submatrix (Equiv.prodComm Gh Xo) (legEquivV Xo Gh Gm)



variable (pc c) in
/-- The hypotheses of Lemma 15.43(iv) on the place and the passage through the host. -/
structure HostHyps (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Prop where
  hU : HostUnitary M sort pc s
  hP : HostProduct M sort pc s
  hp : (shoreFamily M).frameProd sort pc pc = pc
  hc : 0 < c
  h : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c : ℂ) • 1
  hQi : Qh * Qh = Qh
  hPi : Pm * Pm = Pm
  hQh : Qhᴴ = Qh
  hPh : Pmᴴ = Pm
  hEh : Eᴴ = E

local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])

/-- The left action of `𝒩` on `X ⊗ H ⊗ M`, on the leg `H`. -/
def lactY (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ :=
  (1 : Matrix Xo Xo ℂ) ⊗ₖ (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ))

/-- The right action of `𝒩` on `X ⊗ H ⊗ M`, on the leg `M`. -/
def ractY (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ :=
  (1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η)

theorem hostPiFull_lact (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    hostPiFull pc c s * lactY (Xo := Xo) η = lactY η * hostPiFull pc c s := by
  rw [hostPiFull, lactY, blkMat_kron_one, one_kron_blkMat]
  exact congrArg blkMat (funext fun y => funext fun x => hostPi_left η y x)

theorem hostPiFull_ract (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    hostPiFull pc c s * ractY (Xo := Xo) η = ractY η * hostPiFull pc c s := by
  rw [hostPiFull, ractY, blkMat_kron_one, one_kron_blkMat]
  exact congrArg blkMat (funext fun y => funext fun x => hostPi_right η y x)

theorem lactY_isLeft : IsLeftActionOf sort (lactY (M := M) (Xo := Xo)) :=
  (isLeftActionOf_adjLeft (Y := strType q [false])).wrap

theorem ractY_isRight : IsRightActionOf sort (ractY (M := M) (Xo := Xo)) :=
  (isRightActionOf_adjRight _).wrap

theorem lactY_ractY (η η' : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    lactY (Xo := Xo) η * ractY η' = ractY η' * lactY η := by
  simp only [lactY, ractY, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem lactY_adj (η η' : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (h : (listLeft (shoreFamily M) sort η)ᴴ = listLeft (shoreFamily M) sort η') :
    (lactY (Xo := Xo) η)ᴴ = lactY η' := by
  rw [lactY, lactY, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
    adjLeft_respects sort η η' h]

theorem ractY_adj (η η' : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (h : (listLeft (shoreFamily M) sort η)ᴴ = listLeft (shoreFamily M) sort η') :
    (ractY (Xo := Xo) η)ᴴ = ractY η' := by
  rw [ractY, ractY, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
    adjRight_respects sort _ η η' (listRight_adj_of_listLeft_adj (shoreFamily M) sort η η' h)]

variable (pc c) in
/-- **The bimodule `X^♮`** on the range of an isometry onto the range of `Π`. -/
def liftBimod {L : Type} [Fintype L] [DecidableEq L] (s : Matrix (Eh × Xo) (Xo × Eh) ℂ)
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) :
    BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L :=
  rangeBimod i hi lactY ractY lactY_isLeft ractY_isRight lactY_ractY lactY_adj ractY_adj
    (fun η => by rw [hii]; exact hostPiFull_lact η) (fun η => by rw [hii]; exact hostPiFull_ract η)

section Laws

variable (H : HostHyps pc c s)
include H

theorem hostPiFull_adj_mul : (hostPiFull pc c s)ᴴ * hostPiFull pc c s = hostPiFull pc c s := by
  have e : (fun y x => ∑ z, (hostPi pc c s z y)ᴴ * hostPi pc c s z x) = hostPi pc c s :=
    funext fun y => funext fun x => hostPi_adj_mul H.hU H.hP H.hp H.hc H.h H.hQi H.hPi H.hQh H.hPh H.hEh y x
  rw [hostPiFull, blkMat_conjTranspose, blkMat_mul, e]

theorem hostPiFull_herm : (hostPiFull pc c s)ᴴ = hostPiFull pc c s := by
  have e := hostPiFull_adj_mul H
  rw [← e, conjTranspose_mul, conjTranspose_conjTranspose]

theorem hostPiFull_idem : hostPiFull pc c s * hostPiFull pc c s = hostPiFull pc c s := by
  have hh := hostPiFull_herm H
  rw [show hostPiFull pc c s * hostPiFull pc c s = (hostPiFull pc c s)ᴴ * hostPiFull pc c s by rw [hh]]
  exact hostPiFull_adj_mul H

theorem hostWFull_gram : (hostWFull pc c s)ᴴ * hostWFull pc c s = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
  have e : (fun x x' => ∑ z, (hostWW pc c s z x)ᴴ * hostWW pc c s z x') = fun x x' => if x = x' then Pm else 0 :=
    funext fun x => funext fun x' => hostWW_gram H.hU H.hp H.hc H.h H.hQi H.hPi H.hQh H.hPh H.hEh x x'
  rw [hostWFull, sub_equiv_adj_mul, blkMat_conjTranspose, blkMat_mul, e, blkMat_diag]

theorem hostWFull_mul_adj : hostWFull pc c s * (hostWFull pc c s)ᴴ =
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiFull pc c s) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((εEᴴ * E) * (εEᴴ * E)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ))).submatrix
        (legEquivW Gm Xo Gh Gm) (legEquivW Gm Xo Gh Gm) := by
  rw [hostWFull, sub_equiv_mul_adj, blkMat_conjTranspose, blkMat_mul]
  have e : (blkMat fun y x => ∑ z, hostWW pc c s y z * (hostWW pc c s x z)ᴴ) =
      (blkMat fun y y' => ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPi pc c s y y').submatrix (Equiv.prodAssoc Gm Gh Gm)
        (Equiv.prodAssoc Gm Gh Gm)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((εEᴴ * E) * (εEᴴ * E)ᴴ) ⊗ₖ
          (1 : Matrix Gm Gm ℂ))) := by
    rw [blkMat_kron_one]
    exact congrArg blkMat (funext fun y => funext fun x => hostWW_mixed H.hU H.hP H.hp H.hQi H.hPi H.hQh H.hPh H.hEh y x)
  rw [e, ← Matrix.submatrix_mul_equiv _ _ _ (legEquivW Gm Xo Gh Gm), blkMat_reindexW]
  rfl

theorem hostVFull_mul_adj : hostVFull pc c s * (hostVFull pc c s)ᴴ = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  rw [hostVFull, sub2_mul_adj, blkMat_conjTranspose, blkMat_mul]
  have e : (blkMat fun y x => ∑ z, hostVV pc c s y z * (hostVV pc c s x z)ᴴ) = (1 : Matrix Xo Xo ℂ) ⊗ₖ Qh := by
    rw [← blkMat_diag]
    exact congrArg blkMat (funext fun y => funext fun x => hostVV_gram H.hU H.hp H.hc H.h H.hQi H.hPi H.hEh y x)
  rw [e]
  ext ⟨h₁, a⟩ ⟨h₂, b⟩
  simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Matrix.kroneckerMap_apply]
  exact mul_comm _ _

theorem hostVFull_adj_mul : (hostVFull pc c s)ᴴ * hostVFull pc c s =
    (hostPiFull pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((εEᴴ * E) * (εEᴴ * E)ᴴ))).submatrix
        (legEquivV Xo Gh Gm) (legEquivV Xo Gh Gm) := by
  rw [hostVFull, sub2_adj_mul, blkMat_conjTranspose, blkMat_mul]
  have e : (blkMat fun y x => ∑ z, (hostVV pc c s z y)ᴴ * hostVV pc c s z x) =
      (blkMat fun x x' => (hostPi pc c s x x' ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gh Gm Gh).symm
        (Equiv.prodAssoc Gh Gm Gh).symm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ
          ((εEᴴ * E) * (εEᴴ * E)ᴴ))) := by
    rw [blkMat_kron_one]
    exact congrArg blkMat (funext fun x => funext fun x' => hostVV_mixed H.hU H.hP H.hp H.hQi H.hPi H.hQh H.hEh x x')
  rw [e, ← Matrix.submatrix_mul_equiv _ _ _ (legEquivV Xo Gh Gm), blkMat_reindexV]
  rfl

theorem hostWFull_cut : ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiFull pc c s) * hostWFull pc c s = hostWFull pc c s := by
  have hg := hostWFull_gram H
  have hP1 : hostWFull pc c s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = hostWFull pc c s :=
    mul_eq_of_adj_mul _ _ (by rw [conjTranspose_kronecker, conjTranspose_one, H.hPh])
      (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, H.hPi]) hg
  have h1 : hostWFull pc c s * (hostWFull pc c s)ᴴ * hostWFull pc c s = hostWFull pc c s := by
    rw [Matrix.mul_assoc, hg, hP1]
  have hPP : ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiFull pc c s) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiFull pc c s) =
      (1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiFull pc c s := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hostPiFull_idem H]
  conv_lhs => rw [← h1, hostWFull_mul_adj H, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP,
    ← hostWFull_mul_adj H]
  exact h1

theorem hostVFull_cut : hostVFull pc c s * (hostPiFull pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ)) = hostVFull pc c s := by
  have hg := hostVFull_mul_adj H
  have hQ1 : (hostVFull pc c s)ᴴ * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) = (hostVFull pc c s)ᴴ :=
    mul_eq_of_adj_mul _ _ (by rw [conjTranspose_kronecker, conjTranspose_one, H.hQh])
      (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, H.hQi]) (by rw [conjTranspose_conjTranspose, hg])
  have h1 : (hostVFull pc c s)ᴴ * hostVFull pc c s * (hostVFull pc c s)ᴴ = (hostVFull pc c s)ᴴ := by
    rw [Matrix.mul_assoc, hg, hQ1]
  have hPP : (hostPiFull pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (hostPiFull pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      hostPiFull pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hostPiFull_idem H]
  have h2 : (hostPiFull pc c s ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (hostVFull pc c s)ᴴ = (hostVFull pc c s)ᴴ := by
    conv_lhs => rw [← h1, hostVFull_adj_mul H, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP,
      ← hostVFull_adj_mul H]
    exact h1
  have h3 := congrArg conjTranspose h2
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    hostPiFull_herm H] at h3

theorem hostWFull_right (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    hostWFull pc c s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM η) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ ractY η) * hostWFull pc c s := by
  have e : (fun y x => hostWW pc c s y x * rM η) = fun y x =>
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ rM η) * hostWW pc c s y x :=
    funext fun y => funext fun x => hostWW_right η y x
  rw [hostWFull, ractY, ← reindexW_kron, sub_mul_right, Matrix.submatrix_mul_equiv, blkMat_kron_one, one_kron_blkMat, e]

theorem hostVFull_left (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    hostVFull pc c s * (lactY η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * hostVFull pc c s := by
  have e : (fun y x => hostVV pc c s y x * (lH η ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ))) = fun y x =>
      lH η * hostVV pc c s y x := funext fun y => funext fun x => hostVV_left η y x
  rw [hostVFull, lactY, ← reindexV_kron, ← swap_kron (A₀ := Xo) (lH η), Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, blkMat_kron_one, one_kron_blkMat, e]

theorem hostPiFull_Qcut : ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ))) * hostPiFull pc c s =
    hostPiFull pc c s := by
  rw [hostPiFull, one_kron_blkMat]
  exact congrArg blkMat (funext fun y => funext fun x => hostPi_Qcut H.hU H.hp H.hQi H.hPi H.hEh y x)

theorem hostPiFull_Mcut : ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) * hostPiFull pc c s =
    hostPiFull pc c s := by
  rw [hostPiFull, one_kron_blkMat]
  exact congrArg blkMat (funext fun y => funext fun x => hostPi_Mcut H.hQi H.hPi H.hQh H.hPh y x)

theorem host_balance_expand : (εEᴴ * E) * (εEᴴ * E)ᴴ =
    ∑ p : CodeFamily.Tup (shoreFamily M) sort × CodeFamily.Tup (shoreFamily M) sort,
      coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        ((rM (Pi.single p.1 1) * Pm) ⊗ₖ (lH (Pi.single p.2 1) * Qh)) := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  rw [conjTranspose_mul, conjTranspose_conjTranspose, H.hEh, Matrix.mul_assoc, ← Matrix.mul_assoc E E, hEE,
    ← Matrix.mul_assoc, host_mh, balanceWith, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul]

end Laws

section Fields

variable (pc c) in
/-- **`φ = (M ⊗ i^*) W : X ⊗ M → M ⊗ X^♮`**. -/
def liftPhi {L : Type} [Fintype L] (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (i : Matrix (Xo × (Gh × Gm)) L ℂ) :
    Matrix (Gm × L) (Xo × Gm) ℂ :=
  ((1 : Matrix Gm Gm ℂ) ⊗ₖ iᴴ) * hostWFull pc c s

variable (pc c) in
/-- **`ψ = V (i ⊗ H) : X^♮ ⊗ H → H ⊗ X`**. -/
def liftPsi {L : Type} [Fintype L] (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (i : Matrix (Xo × (Gh × Gm)) L ℂ) :
    Matrix (Gh × Xo) (L × Gh) ℂ :=
  hostVFull pc c s * (i ⊗ₖ (1 : Matrix Gh Gh ℂ))

theorem liftPhi_source (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hii : i * iᴴ = hostPiFull pc c s) :
    (liftPhi pc c s i)ᴴ * liftPhi pc c s i = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
  rw [liftPhi, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ i), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hii, hostWFull_cut H, hostWFull_gram H]

theorem liftPsi_range (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hii : i * iᴴ = hostPiFull pc c s) :
    liftPsi pc c s i * (liftPsi pc c s i)ᴴ = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  rw [liftPsi, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (i ⊗ₖ (1 : Matrix Gh Gh ℂ)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hii,
    ← Matrix.mul_assoc, hostVFull_cut H, hostVFull_mul_adj H]

theorem liftPhi_right (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s)
    (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    liftPhi pc c s i * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM η) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ (liftBimod pc c s i hi hii).r η) * liftPhi pc c s i := by
  change _ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ (iᴴ * ractY η * i)) * liftPhi pc c s i
  have hW : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (i * iᴴ)) * hostWFull pc c s = hostWFull pc c s := by
    rw [hii]; exact hostWFull_cut H
  calc liftPhi pc c s i * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM η)
      = ((1 : Matrix Gm Gm ℂ) ⊗ₖ iᴴ) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ ractY η) * hostWFull pc c s) := by
        rw [liftPhi, Matrix.mul_assoc, hostWFull_right H η]
    _ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ (iᴴ * ractY η)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (i * iᴴ)) * hostWFull pc c s) := by
        rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ (iᴴ * ractY η * i)) * liftPhi pc c s i := by
        rw [liftPhi, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul]
        simp only [Matrix.mul_assoc]

theorem liftPsi_left (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s)
    (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    liftPsi pc c s i * ((liftBimod pc c s i hi hii).l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * liftPsi pc c s i := by
  change liftPsi pc c s i * ((iᴴ * lactY η * i) ⊗ₖ (1 : Matrix Gh Gh ℂ)) = _
  have hsl : i * (iᴴ * lactY η * i) = lactY η * i := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, range_slide hi (by rw [hii]; exact hostPiFull_lact η)]
  rw [liftPsi, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hsl,
    show (lactY η * i) ⊗ₖ (1 : Matrix Gh Gh ℂ) = (lactY η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (i ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hostVFull_left H η, Matrix.mul_assoc]

theorem lift_i_fix {L : Type} [Fintype L] [DecidableEq L] (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc c s) {A : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ}
    (hA : A * hostPiFull pc c s = hostPiFull pc c s) : A * i = i := by
  have hPii : hostPiFull pc c s * i = i := by rw [← hii, Matrix.mul_assoc, hi, Matrix.mul_one]
  rw [← hPii, ← Matrix.mul_assoc, hA]

theorem liftPhi_range (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) :
    liftPhi pc c s i * (liftPhi pc c s i)ᴴ =
      (Pm ⊗ₖ (1 : Matrix L L ℂ)) * balanceWith sort rM (liftBimod pc c s i hi hii).l := by
  have hiPi : iᴴ * hostPiFull pc c s = iᴴ := by rw [← hii, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  have hQ : ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ))) * i = i := lift_i_fix i hi hii (hostPiFull_Qcut H)
  rw [liftPhi, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (hostWFull pc c s), hostWFull_mul_adj H, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hiPi, host_balance_expand H, reindexW_sum,
    Matrix.mul_sum, Matrix.sum_mul, balanceWith, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hl : (liftBimod pc c s i hi hii).l (Pi.single p.2 1) = iᴴ * lactY (Pi.single p.2 1) * i := rfl
  have hZ : iᴴ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ))) * i =
      iᴴ * lactY (Pi.single p.2 1) * i := by
    rw [show (1 : Matrix Xo Xo ℂ) ⊗ₖ ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
        lactY (Pi.single p.2 1) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ))) by
          rw [lactY, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      Matrix.mul_assoc, Matrix.mul_assoc, hQ, ← Matrix.mul_assoc]
  have hc : Pm * rM (Pi.single p.1 1) = rM (Pi.single p.1 1) * Pm := adjLeft_adjRight_comm _ sort _ pc _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hZ, hl, hc]

theorem liftPsi_source (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) :
    (liftPsi pc c s i)ᴴ * liftPsi pc c s i =
      balanceWith sort (liftBimod pc c s i hi hii).r lH * ((1 : Matrix L L ℂ) ⊗ₖ Qh) := by
  have hiPi : iᴴ * hostPiFull pc c s = iᴴ := by rw [← hii, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  have hP : ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) * i = i := lift_i_fix i hi hii (hostPiFull_Mcut H)
  rw [liftPsi, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (hostVFull pc c s)ᴴ, hostVFull_adj_mul H, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hiPi, host_balance_expand H, reindexV_sum, Matrix.mul_sum,
    Matrix.sum_mul, balanceWith, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hr : (liftBimod pc c s i hi hii).r (Pi.single p.1 1) = iᴴ * ractY (Pi.single p.1 1) * i := rfl
  have hR : iᴴ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm))) * i =
      iᴴ * ractY (Pi.single p.1 1) * i := by
    rw [show (1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm)) =
        ractY (Pi.single p.1 1) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) by
          rw [ractY, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul],
      Matrix.mul_assoc, Matrix.mul_assoc, hP, ← Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hR, hr]

end Fields

end Shores

end SymPlGH.Paper.Section15Steps
