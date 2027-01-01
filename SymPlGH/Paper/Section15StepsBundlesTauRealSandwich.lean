module

public import SymPlGH.Paper.Section15StepsBundlesTauRealLists
public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable
public import SymPlGH.Paper.Section15StepsLiftsMoritaAssembly
public import SymPlGH.Paper.Section15StepsLiftsEncodingMorita
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutPlace
public import SymPlGH.Paper.Section15StepsLiftsPaddingsRealisable

/-!
# Section 15.11, Lemma 15.56: the lift on the range of `Π`, read on `H ⊗ X ⊗ M`

For the lift `X^♮` of an object at the place on the range of an isometry `i` with `i i^* = Π` (Lemma 15.43(iv)), the
encoding `A = (ψ ⊗ 1_M)(1 ⊗ Ω)` of the lift in `H ⊗ X ⊗ M` is `V̂ i` with `V̂` built from the passage of `X` through
the host. Read in the planar order `H ⊗ X ⊗ M`, both `V̂` and `Π` are planar composites of a contraction
`Z : H ⊗ (M ⊗ H) → H`, the passage `D_host` of `X` through the host and an insertion `M → M ⊗ (H ⊗ M)`.

* `genSandwich`, `genSandwich_realisable`: the composite `(Z ⊗ 1)(1_H ⊗ D ⊗ 1_M)(1_{HX} ⊗ ι)` on `H ⊗ X ⊗ M`, realisable
  when `Z`, `D` and `ι` are.
* `omegaIns`: the insertion `m ↦ m ⊗ Ω`.
* `hostVV_eq_capConN`: `V(y, x) = Z (1 ⊗ D_host(y, x))`.
* `encodingHat`, `liftEncodingR_eq_encodingHat`: `A = V̂ i`.
* `encodingHat_reindex`, `hostPiFull_reindex`: `V̂` and `Π` on `H ⊗ X ⊗ M` as composites `genSandwich`.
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
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open WordChart
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The composite of a contraction, a passage and an insertion -/

section Generic

variable {Hh Xo Mm : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Xo] [DecidableEq Xo] [Fintype Mm] [DecidableEq Mm]

/-- **The composite `(Z ⊗ 1)(1_H ⊗ D ⊗ 1_M)(1_{HX} ⊗ ι)` on `H ⊗ X ⊗ M`**: `ι` inserts a pair `H M` after `M`, `D` passes
`X` through the first `M` and the new `H`, and `Z` contracts the first `H` with the pair `M H` it meets. -/
def genSandwich (Z : Matrix Hh (Hh × (Mm × Hh)) ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ)
    (ι : Matrix (Mm × (Hh × Mm)) Mm ℂ) : Matrix (Hh × (Xo × Mm)) (Hh × (Xo × Mm)) ℂ :=
  Matrix.of fun o i => ∑ m₃ : Mm, ∑ h₃ : Hh, ∑ m₄ : Mm, ∑ h₄ : Hh,
    Z o.1 (i.1, (m₃, h₃)) * Dm ((m₃, h₃), o.2.1) (i.2.1, (m₄, h₄)) * ι (m₄, (h₄, o.2.2)) i.2.2

theorem genSandwich_smul_left (a : ℂ) (Z : Matrix Hh (Hh × (Mm × Hh)) ℂ)
    (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ) (ι : Matrix (Mm × (Hh × Mm)) Mm ℂ) :
    genSandwich (a • Z) Dm ι = a • genSandwich Z Dm ι := by
  ext o i
  simp only [genSandwich, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem genSandwich_smul_right (a : ℂ) (Z : Matrix Hh (Hh × (Mm × Hh)) ℂ)
    (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ) (ι : Matrix (Mm × (Hh × Mm)) Mm ℂ) :
    genSandwich Z Dm (a • ι) = a • genSandwich Z Dm ι := by
  ext o i
  simp only [genSandwich, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **A block of the composite**: at the letters `x`, `y` of `X`, `(Z ⊗ 1)(1 ⊗ (D(x, y) ⊗ 1) ι)`. -/
theorem genSandwich_block (Z : Matrix Hh (Hh × (Mm × Hh)) ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ)
    (ι : Matrix (Mm × (Hh × Mm)) Mm ℂ) (h h₂ : Hh) (x y : Xo) (m m₂ : Mm) :
    genSandwich Z Dm ι (h, (x, m)) (h₂, (y, m₂)) =
      ((Z ⊗ₖ (1 : Matrix Mm Mm ℂ)).submatrix id (Equiv.prodAssoc Hh (Mm × Hh) Mm).symm *
        ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((passageBlock Dm x y ⊗ₖ (1 : Matrix Mm Mm ℂ)) *
          ι.submatrix (Equiv.prodAssoc Mm Hh Mm) id))) (h, m) (h₂, m₂) := by
  simp only [genSandwich, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, passageBlock, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id,
    mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel, Finset.mul_sum, mul_assoc]

/-- **A contraction after a map on its second input**, beside a wire. -/
theorem contract_after_kron {U' T' : Type} [Fintype U'] [DecidableEq U'] [Fintype T'] [DecidableEq T']
    (Zc : Matrix Hh (Hh × U') ℂ) (A : Matrix U' T' ℂ) (W : Matrix (T' × Mm) Mm ℂ) :
    ((Zc * ((1 : Matrix Hh Hh ℂ) ⊗ₖ A)) ⊗ₖ (1 : Matrix Mm Mm ℂ)).submatrix id (Equiv.prodAssoc Hh T' Mm).symm *
        ((1 : Matrix Hh Hh ℂ) ⊗ₖ W) =
      (Zc ⊗ₖ (1 : Matrix Mm Mm ℂ)).submatrix id (Equiv.prodAssoc Hh U' Mm).symm *
        ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((A ⊗ₖ (1 : Matrix Mm Mm ℂ)) * W)) := by
  ext ⟨h, m⟩ ⟨h₂, m₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

local notation "LP" => FramedCyclicPresentation.localPalette D period

/-- The first two of six sums moved last. -/
theorem sum_two_four {A B C' D' E F' : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype D'] [Fintype E]
    [Fintype F'] (g : A → B → C' → D' → E → F' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, g a b c d e f = ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, g a b c d e f := by
  rw [sum_swap_blocks (fun a b c d => ∑ e, ∑ f, g a b c d e f)]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    sum_swap_blocks (fun a b e f => g a b c d e f)

/-- **The composite is realisable** when the contraction, the passage and the insertion are. -/
theorem genSandwich_realisable {Hc : WordChart LP Hh} {Xc : WordChart LP Xo} {Mc : WordChart LP Mm}
    (hH : Hc.Realisable Hc 1) (hX : Xc.Realisable Xc 1) (hM : Mc.Realisable Mc 1)
    (Z : Matrix Hh (Hh × (Mm × Hh)) ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ)
    (ι : Matrix (Mm × (Hh × Mm)) Mm ℂ)
    (hZ : (Hc.tensor (Mc.tensor Hc)).Realisable Hc Z)
    (hD : (Xc.tensor (Mc.tensor Hc)).Realisable ((Mc.tensor Hc).tensor Xc) Dm)
    (hι : Mc.Realisable (Mc.tensor (Hc.tensor Mc)) ι) :
    (Hc.tensor (Xc.tensor Mc)).Realisable (Hc.tensor (Xc.tensor Mc)) (genSandwich Z Dm ι) := by
  have hXM := Realisable.tensor_one hX hM
  have hMH := Realisable.tensor_one hM hH
  have hHM := Realisable.tensor_one hH hM
  have s1 := hH.tensor (hX.tensor hι)
  have s2 := hH.tensor (hX.tensor (Realisable.assocL hM hH hM))
  have s3 := hH.tensor (Realisable.assocL hX hMH hM)
  have s4 := hH.tensor (hD.tensor hM)
  have s5 := hH.tensor (Realisable.assocR hMH hX hM)
  have s6 := Realisable.assocL hH hMH hXM
  have s7 := hZ.tensor hXM
  refine ((((((s1.comp s2).comp s3).comp s4).comp s5).comp s6).comp s7).of_eq ?_
  ext ⟨h, ξ, m⟩ ⟨h₀, ξ₀, m₀⟩
  simp only [genSandwich, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  simp only [Finset.mul_sum, mul_assoc]

end Generic

/-! ### The lift on the range of `Π`, read on `H ⊗ X ⊗ M` -/


section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

variable (M sort pc) in
/-- **The insertion `M → M ⊗ (H ⊗ M)`, `m ↦ m ⊗ Ω`.** -/
def omegaIns : Matrix (Gm × (Gh × Gm)) Gm ℂ :=
  Matrix.of fun p m₂ => if p.1 = m₂ then capVec M sort pc p.2 else 0

/-- **`V(y, x) = Z (1 ⊗ D_host(y, x))`**: the second leg is the contraction after the passage through the host. -/
theorem hostVV_eq_capConN (H : HostHyps pc c (cX [])) (y x : Xo) :
    hostVV pc c (cX []) y x =
      capConN M sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock (liftHostPass (M := M) (sort := sort) cX) y x) := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  have hcut := hostBlock_cut_right H.hU H.hEh hEE y x
  unfold hostVV hostV
  rw [capCon_eq, liftHostPass, passageBlock_sandwich, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    H.hEh, ← Matrix.mul_assoc (passageBlock (cX []) y x), hcut, ← Matrix.mul_assoc]
  rfl

variable (pc c) in
/-- **The encoding before the isometry**: `V̂ = (V ⊗ 1_M)(1 ⊗ Ω)`, from `X ⊗ H ⊗ M` to `H ⊗ X ⊗ M`. -/
def encodingHat (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Matrix (Gh × (Xo × Gm)) (Xo × (Gh × Gm)) ℂ :=
  Matrix.of fun a w => ∑ h : Gh, hostVFull pc c s (a.1, a.2.1) (w, h) * capVec M sort pc (h, a.2.2)

/-- The entries of `V (i ⊗ 1)`. -/
theorem mul_kron_one_entry {R W L Hx : Type} [Fintype W] [Fintype Hx] [DecidableEq Hx]
    (V : Matrix R (W × Hx) ℂ) (i : Matrix W L ℂ) (r : R) (l : L) (h : Hx) :
    (V * (i ⊗ₖ (1 : Matrix Hx Hx ℂ))) r (l, h) = ∑ w, V r (w, h) * i w l := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The second encoding of the lift on the range of `i` is `V̂ i`.** -/
theorem liftEncodingR_eq_encodingHat (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (i : Matrix (Xo × (Gh × Gm)) Y.Λ.L ℂ) (hψ : Y.Λ.ψ = liftPsi pc c (cX []) i) :
    liftEncodingR Y = encodingHat pc c (cX []) * i := by
  ext a l
  simp only [liftEncodingR, encodingHat, hψ, liftPsi, Matrix.of_apply]
  simp only [mul_kron_one_entry]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **`V̂` read on `H ⊗ X ⊗ M` is the composite of `Z`, the passage through the host and the insertion of `Ω`.** -/
theorem encodingHat_reindex (H : HostHyps pc c (cX [])) :
    (encodingHat pc c (cX [])).submatrix id (hxmEquiv Xo Gh Gm).symm =
      genSandwich (capConN M sort pc c) (liftHostPass (M := M) (sort := sort) cX) (omegaIns M sort pc) := by
  ext ⟨h, x, m⟩ ⟨h₂, y, m₂⟩
  simp only [encodingHat, Matrix.submatrix_apply, Matrix.of_apply, id, hxmEquiv, Equiv.coe_fn_symm_mk, hostVFull,
    blkMat, Equiv.prodComm_apply, Prod.swap_prod_mk, legEquivV, Equiv.coe_fn_mk]
  simp only [hostVV_eq_capConN H]
  simp only [genSandwich, omegaIns, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, passageBlock, mul_ite, ite_mul, one_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel, Finset.sum_mul]
  exact sum_two_four _

/-- **`Π(x, y)` as the contraction after the passage through the host and the insertion of the cup.** -/
theorem hostPi_eq_capConN (x y : Xo) :
    hostPi pc c (cX []) x y =
      (capConN M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh (Gm × Gh) Gm).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((passageBlock (liftHostPass (M := M) (sort := sort) cX) x y ⊗ₖ
          (1 : Matrix Gm Gm ℂ)) * (cupInsN M sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id)) := by
  unfold hostPi hostInsW cupIns
  rw [capCon_eq, contract_after_kron, liftHostPass, passageBlock_sandwich, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rfl

/-- **`Π` read on `H ⊗ X ⊗ M` is the composite of `Z`, the passage through the host and the insertion `ι`** of the
normalised cup. -/
theorem hostPiFull_reindex :
    (hostPiFull pc c (cX [])).submatrix (hxmEquiv Xo Gh Gm).symm (hxmEquiv Xo Gh Gm).symm =
      genSandwich (capConN M sort pc c) (liftHostPass (M := M) (sort := sort) cX) (cupInsN M sort pc c) := by
  ext ⟨h, x, m⟩ ⟨h₂, y, m₂⟩
  simp only [hostPiFull, blkMat, Matrix.submatrix_apply, Matrix.of_apply, id, hxmEquiv, Equiv.coe_fn_symm_mk]
  rw [hostPi_eq_capConN, genSandwich_block]

end Shores

/-! ### The pieces are realisable -/

section Charged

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
  (positive : 0 < q) {n : ℕ} (sort : Fin (n + 2) → Bool) {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "G0" => CodeFamily.Tup (shoreFamily M) sort × strType q []

/-- A matrix after a relabelling of its inputs. -/
theorem mul_coordRelabel' {A B B' : Type} [Fintype B] [Fintype B'] [DecidableEq B] [DecidableEq B'] (Mx : Matrix A B ℂ) (e : B ≃ B') :
    Mx * coordRelabel e = Mx.submatrix id e.symm := by
  ext a b
  simp only [Matrix.mul_apply, coordRelabel_apply, mul_ite, mul_one, mul_zero, Matrix.submatrix_apply, id]
  rw [Finset.sum_eq_single (e.symm b) (fun x _ hx => by
    simp [show e x ≠ b from fun h => hx (by rw [← h, Equiv.symm_apply_apply])]) (by simp)]
  simp

variable (pc) in
/-- The cap of the leg, onto `𝒩 ⊗ ∅`. -/
abbrev legCapN : Matrix G0 (Gh × Gm) ℂ := (legCap (K) sort pc).submatrix Prod.fst id

include xfer roots conj keep positive in
/-- **The cap of the leg is realisable** at a place, from `H ⊗ M` onto `𝒩 ⊗ ∅`. -/
theorem legCapN_realisable (hpc : IsPlace M sort pc) :
    (((LC).tensor (Ls [false])).tensor ((LC).tensor (Ls [true]))).Realisable ((LC).tensor (Ls []))
      (legCapN M sort pc) := by
  have hper : 0 < period := Nat.pos_of_ne_zero (NeZero.ne period)
  have s2 := (legHs_realisable M xfer roots conj keep sort positive hpc).tensor
    (legMs_realisable M xfer roots conj keep sort positive hpc)
  have s3 : (((LC).tensor (Ls [false])).tensor ((LC).tensor (Ls [true]))).Realisable ((LC).tensor (Ls [false, true]))
      (strConcatTo (K) sort [false] [true] [false, true] rfl) :=
    concatsRealisable_kinds M xfer roots conj keep sort positive [false] [true]
  have s4 : ((LC).tensor (Ls [false, true])).Realisable ((LC).tensor (Ls (realPow (wordLen ([] : List FineLetter)))))
      (nilCap (M := M) sort) := (capRealisable (M := M) sort hl hr xfer positive hper conj keep).1
  refine ((s2.comp s3).comp s4).of_eq ?_
  ext z p
  show ((cupMap (shoreFamily M) (q := q) sort)ᴴ * (strConcatTo (K) sort [false] [true] [false, true] rfl *
    (legHs (K) sort pc ⊗ₖ legMs (q := q) sort pc))) z.1 p = legCap (K) sort pc z.1 p
  unfold legCap
  rw [Matrix.mul_assoc]

variable (pc) in
/-- The contraction `Z` without its normalisation. -/
abbrev capConZ : Matrix Gh (Gh × (Gm × Gh)) ℂ :=
  leftConc M sort * (legCapN M sort pc ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Gh Gm Gh).symm

theorem capConN_eq_smul (c : ℝ) : capConN M sort pc c = ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • capConZ M sort pc := by
  ext a b
  simp only [capConN, capConZ, normCapN, legCapN, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

include xfer roots conj keep positive in
/-- **The contraction `Z : H ⊗ (M ⊗ H) → H` is realisable** at a place, without its normalisation. -/
theorem capConZ_realisable (hpc : IsPlace M sort pc) :
    (((LC).tensor (Ls [false])).tensor (((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls [false])))).Realisable
      ((LC).tensor (Ls [false])) (capConZ M sort pc) := by
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have s1 := Realisable.assocL hH hM hH
  have s2 := (legCapN_realisable M xfer roots conj keep positive sort hpc).tensor hH
  have s3 : (((LC).tensor (Ls [])).tensor ((LC).tensor (Ls [false]))).Realisable ((LC).tensor (Ls [false]))
      (leftConc M sort) := concatsRealisable_kinds M xfer roots conj keep sort positive [] [false]
  refine ((s1.comp s2).comp s3).of_eq ?_
  rw [mul_coordRelabel']

variable (pc) in
/-- The insertion of the cup without its normalisation, `M → M ⊗ (H ⊗ M)`. -/
abbrev cupInsZ : Matrix (Gm × (Gh × Gm)) Gm ℂ :=
  ((1 : Matrix Gm Gm ℂ) ⊗ₖ (legCapN M sort pc)ᴴ) * (rightConc M sort)ᴴ

theorem cupInsN_eq_smul (c : ℝ) : cupInsN M sort pc c = ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • cupInsZ M sort pc := by
  ext a b
  simp only [cupInsN, cupInsZ, normCapN, legCapN, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => by ring

include xfer roots conj keep positive in
/-- **The insertion of the cup is realisable** at a place, without its normalisation. -/
theorem cupInsZ_realisable (hpc : IsPlace M sort pc) :
    ((LC).tensor (Ls [true])).Realisable (((LC).tensor (Ls [true])).tensor
      (((LC).tensor (Ls [false])).tensor ((LC).tensor (Ls [true])))) (cupInsZ M sort pc) := by
  have hLC := listChart_wire (M := M) xfer positive sort
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have s1 : ((LC).tensor (Ls [true])).Realisable (((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls [])))
      (rightConc M sort)ᴴ :=
    (concatsRealisable_kinds M xfer roots conj keep sort positive [true] []).adjoint C conj keep
  have s2 := hM.tensor ((legCapN_realisable M xfer roots conj keep positive sort hpc).adjoint C conj keep)
  exact (s1.comp s2).of_eq rfl

include xfer roots conj keep positive in
/-- **The insertion of `Ω` is realisable** at a place. -/
theorem omegaIns_realisable (hpc : IsPlace M sort pc) :
    ((LC).tensor (Ls [true])).Realisable (((LC).tensor (Ls [true])).tensor
      (((LC).tensor (Ls [false])).tensor ((LC).tensor (Ls [true])))) (omegaIns M sort pc) := by
  have hLC := listChart_wire (M := M) xfer positive sort
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hΩ := capVec_realisable M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive pc
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
  have s1 := hM.unitRight C conj keep
  have s2 := hM.tensor hΩ
  refine (s1.comp s2).of_eq ?_
  ext ⟨m₄, h₄, m⟩ m₂
  simp only [omegaIns, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodPUnit_apply, Fintype.univ_punit, Finset.sum_singleton,
    mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

end Charged

end SymPlGH.Paper.Section15Steps
