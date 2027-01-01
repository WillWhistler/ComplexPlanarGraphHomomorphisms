module

public import SymPlGH.Core.CarrierSquareSupport
public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# Carrier powers on a magic array of supports

The zeroth power of a carrier block is its own Gram projection.
Orthogonal resolutions give the power of a weighted row or column sum.
A periodic source and one fixed original colour then fix the seam.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped ComplexOrder Classical Matrix Kronecker

section OrthogonalCorners

variable {ι A : Type} [Fintype ι] [Semiring A]

private theorem sum_mul_corner (P M : ι → A) (j : ι)
    (different : ∀ i, i ≠ j → P i * P j = 0) (right : ∀ i, M i * P i = M i) :
    (∑ i, M i) * P j = M j := by
  rw [Finset.sum_mul,Finset.sum_eq_single j]
  · exact right j
  · intro i _ off
    rw [← right i, mul_assoc, different i off, mul_zero]
  · simp

/-- Orthogonal corners distribute even the zeroth power, where
each term contributes its own corner identity. -/
theorem sum_pow_of_orthogonalCorners (P M : ι → A) (n : ℕ)
    (different : ∀ i j, i ≠ j → P i * P j = 0)
    (left : ∀ i, P i * M i = M i) (right : ∀ i, M i * P i = M i)
    (total : ∑ i, P i = 1) : (∑ i, M i)^n = ∑ j, (M j)^n * P j := by
  let S := ∑ i, M i
  have powers (j : ι) (k : ℕ) : S^k * P j = (M j)^k * P j := by
    induction k with
    | zero => simp
    | succ k step =>
      have read : S * P j = M j := sum_mul_corner P M j (fun i off => different i j off) right
      calc
        _ = S^k * (S * P j) := by rw [pow_succ,mul_assoc]
        _ = S^k * (P j * M j) := by rw [read,left]
        _ = (M j)^k * (M j * P j) := by first | rw [← mul_assoc,step,mul_assoc,left,right] | (rw [← mul_assoc, step]; dsimp only; rw [mul_assoc, left, right])
        _ = _ := by rw [pow_succ,mul_assoc]
  calc
    _ = S^n * ∑ j, P j := by rw [total,mul_one]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => powers j n)

end OrthogonalCorners

variable {D X : Type} [Fintype D] [DecidableEq D]

private theorem fixes_ownGram (M : Matrix D D ℂ)
    (normal : Mᴴ * M = M * Mᴴ) (idem : IsIdempotentElem (Mᴴ * M)) :
    let E := Mᴴ * M
    E*M = M ∧ M*E = M := by
  let E := Mᴴ * M
  have proj : E*E = E := idem
  have vanish : M*(1-E) = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Mᴴ,
      Matrix.mul_sub,Matrix.mul_one,show Mᴴ*M = E from rfl,proj,sub_self,Matrix.mul_zero])
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at vanish
  refine ⟨?_,vanish.symm⟩
  calc
    E*M = (M*Mᴴ)*M := congrArg (· * M) normal
    _ = M*E := Matrix.mul_assoc _ _ _
    _ = M := vanish.symm

/-- Power each carrier block in its own support corner. -/
def supportedCarrierPower (M : Matrix D D ℂ) (n : ℕ) : Matrix D D ℂ :=
  M^n * (Mᴴ * M)

/-- The zeroth carrier power of a block is its support projection `M* M`. -/
@[simp] theorem supportedCarrierPower_zero (M : Matrix D D ℂ) :
    supportedCarrierPower M 0 = Mᴴ * M := by simp [supportedCarrierPower]

/-- For a normal partial isometry, the first carrier power is the block itself. -/
theorem supportedCarrierPower_one (M : Matrix D D ℂ)
    (normal : Mᴴ * M = M * Mᴴ) (idem : IsIdempotentElem (Mᴴ * M)) :
    supportedCarrierPower M 1 = M := by
  simpa only [supportedCarrierPower,pow_one] using (fixes_ownGram M normal idem).2

/-- Addition of powers uses the original support identity. -/
theorem supportedCarrierPower_add (M : Matrix D D ℂ)
    (normal : Mᴴ * M = M * Mᴴ) (idem : IsIdempotentElem (Mᴴ * M)) (n m : ℕ) :
    supportedCarrierPower M n * supportedCarrierPower M m = supportedCarrierPower M (n+m) := by
  let E := Mᴴ * M
  have fix := fixes_ownGram M normal idem
  have commute : Commute E M := fix.1.trans fix.2.symm
  have powCommute : E * M^m = M^m * E := (commute.pow_right m).eq
  have proj : E*E = E := idem
  unfold supportedCarrierPower
  change (M^n*E)*(M^m*E) = M^(n+m)*E
  calc
    _ = M^n*((E*M^m)*E) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [powCommute, Matrix.mul_assoc (M^m),proj,← Matrix.mul_assoc,← pow_add]

variable [Fintype X] [DecidableEq X]
  (T : Matrix (X × D) (D × X) ℂ)

local notation "B" => carrierCodePassageBlock T
local notation "E" => fun a b => (B a b)ᴴ * B a b

/-- The coefficient powers of a row of a magic array can be
read by powering a single weighted operator on the code. -/
theorem weightedRow_supportedCarrierPower
    (normal : ∀ a b, (B a b)ᴴ * B a b = B a b * (B a b)ᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage B))
    (a : X) (h : X → ℂ) (n : ℕ) :
    (∑ b, h b • B a b)^n = ∑ b, h b ^ n • supportedCarrierPower (B a b) n := by
  have different (i j : X) (off : i ≠ j) : E a i * E a j = 0 :=
    (magic.rowProduct a i j).trans (ite_eq_right off)
  have fix (b : X) := fixes_ownGram (B a b) (normal a b) (magic.idempotent a b)
  have read := sum_pow_of_orthogonalCorners (E a) (fun b => h b • B a b) n different
    (fun b => by rw [Matrix.mul_smul,(fix b).1]) (fun b => by rw [Matrix.smul_mul,(fix b).2])
    (magic.rowSum a)
  simpa only [smul_pow,Matrix.smul_mul,supportedCarrierPower] using read

/-- The same power calculation applies to a whole column. -/
theorem weightedColumn_supportedCarrierPower
    (normal : ∀ a b, (B a b)ᴴ * B a b = B a b * (B a b)ᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage B))
    (b : X) (h : X → ℂ) (n : ℕ) :
    (∑ a, h a • B a b)^n = ∑ a, h a ^ n • supportedCarrierPower (B a b) n := by
  have different (i j : X) (off : i ≠ j) : E i b * E j b = 0 :=
    (magic.columnProduct b i j).trans (ite_eq_right off)
  have fix (a : X) := fixes_ownGram (B a b) (normal a b) (magic.idempotent a b)
  have read := sum_pow_of_orthogonalCorners (fun a => E a b) (fun a => h a • B a b) n different
    (fun a => by rw [Matrix.mul_smul,(fix a).1]) (fun a => by rw [Matrix.smul_mul,(fix a).2])
    (magic.columnSum b)
  simpa only [smul_pow,Matrix.smul_mul,supportedCarrierPower] using read

omit [Fintype X] [DecidableEq X] in
/-- The original colour cuts carry their coefficient powers in order. -/
def carrierPowerPassage (n : ℕ) : Matrix (X × D) (D × X) ℂ :=
  Matrix.of fun y x => supportedCarrierPower (carrierCodePassageBlock T y.1 x.2) n y.2 x.1

omit [Fintype X] [DecidableEq X] in
/-- The blocks of the `n`-th carrier power passage are the `n`-th carrier powers of the blocks. -/
@[simp] theorem carrierPowerPassage_block (n : ℕ) (a b : X) :
    carrierCodePassageBlock (carrierPowerPassage T n) a b = supportedCarrierPower (B a b) n :=
  rfl

section Source

variable {Y : Type} [Fintype Y] [DecidableEq Y]
  (L : Matrix (Y × D) (D × Y) ℂ) (H : Matrix Y X ℂ)

omit [DecidableEq X] [DecidableEq Y] in
/-- Read a source square as a weighted identity on the original
row and column of coefficient operators. -/
theorem carrierPassage_source_iff_weightedSums :
    L * ((1 : Matrix D D ℂ) ⊗ₖ H) = (H ⊗ₖ (1 : Matrix D D ℂ)) * T ↔
      ∀ a b, (∑ y, H y b • carrierCodePassageBlock L a y) =
        ∑ x, H a x • B x b := by
  rw [matrixCarrierNaturality_iff_block]
  constructor
  · intro h a b
    ext j i
    simpa only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,passageBlock,
      carrierCodePassageBlock,Matrix.submatrix_apply,mul_comm] using
      congrFun (congrFun (h j i) a) b
  · intro h j i
    ext a b
    simpa only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,passageBlock,
      carrierCodePassageBlock,Matrix.submatrix_apply,mul_comm] using
      congrFun (congrFun (h a b) j) i

/-- Power the source square at the original carrier addresses. -/
theorem carrierPowerPassage_source
    (rNormal : ∀ a b, (B a b)ᴴ * B a b = B a b * (B a b)ᴴ)
    (rMagic : CheckerboardBlockProjections (carrierSupportPassage B))
    (lNormal : ∀ a b, (carrierCodePassageBlock L a b)ᴴ * carrierCodePassageBlock L a b =
      carrierCodePassageBlock L a b * (carrierCodePassageBlock L a b)ᴴ)
    (lMagic : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock L)))
    (source : L * ((1 : Matrix D D ℂ) ⊗ₖ H) = (H ⊗ₖ (1 : Matrix D D ℂ)) * T) (n : ℕ) :
    let Hn := H.map (fun h => h^n)
    carrierPowerPassage L n * ((1 : Matrix D D ℂ) ⊗ₖ Hn) =
      (Hn ⊗ₖ (1 : Matrix D D ℂ)) * carrierPowerPassage T n := by
  intro Hn
  apply (carrierPassage_source_iff_weightedSums (carrierPowerPassage T n) (carrierPowerPassage L n) Hn).2
  intro a b
  have equality := congrArg (fun M : Matrix D D ℂ => M^n)
    ((carrierPassage_source_iff_weightedSums T L H).mp source a b)
  rw [weightedRow_supportedCarrierPower L lNormal lMagic,
    weightedColumn_supportedCarrierPower T rNormal rMagic] at equality
  simpa only [Hn,Matrix.map_apply,carrierPowerPassage_block] using equality

/-- At a common entry period, the use of one transparent original
colour makes every block return to its own Gram projection. -/
theorem carrierPowerPassage_periodSeam
    (rNormal : ∀ a b, (B a b)ᴴ * B a b = B a b * (B a b)ᴴ)
    (rMagic : CheckerboardBlockProjections (carrierSupportPassage B))
    (lNormal : ∀ a b, (carrierCodePassageBlock L a b)ᴴ * carrierCodePassageBlock L a b =
      carrierCodePassageBlock L a b * (carrierCodePassageBlock L a b)ᴴ)
    (lMagic : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock L)))
    (source : L * ((1 : Matrix D D ℂ) ⊗ₖ H) = (H ⊗ₖ (1 : Matrix D D ℂ)) * T)
    (n : ℕ) (periodic : ∀ a b, H a b ^ n = 1)
    (a₀ : X) (b₀ : Y) (anchor : ∀ a, B a a₀ = if a = a₀ then 1 else 0) :
    carrierPowerPassage T n = carrierPowerPassage T 0 ∧
      carrierPowerPassage L n = carrierPowerPassage L 0 := by
  let A := carrierCodePassageBlock L
  let Rn (x y : X) := supportedCarrierPower (B x y) n
  let Ln (x y : Y) := supportedCarrierPower (A x y) n
  have equality (a : Y) (b : X) : (∑ y, Ln a y) = ∑ x, Rn x b := by
    have powered := carrierPowerPassage_source T L H rNormal rMagic lNormal lMagic source n
    have read := (carrierPassage_source_iff_weightedSums (carrierPowerPassage T n)
      (carrierPowerPassage L n) (H.map (· ^ n))).mp powered a b
    simpa only [Ln,Rn,carrierPowerPassage_block,Matrix.map_apply,periodic,one_smul] using read
  have anchorPower (a : X) : Rn a a₀ = if a = a₀ then 1 else 0 := by
    change supportedCarrierPower (B a a₀) n = _
    rw [anchor a]
    by_cases same : a = a₀ <;> simp [supportedCarrierPower,same]
  have anchorSum : ∑ x, Rn x a₀ = 1 := by simp [anchorPower]
  have rowSum (a : Y) : ∑ y, Ln a y = 1 := (equality a a₀).trans anchorSum
  have colSum (b : X) : ∑ x, Rn x b = 1 := (equality b₀ b).symm.trans (rowSum b₀)
  have leftFix (a b : Y) : Ln a b = (A a b)ᴴ * A a b := by
    let P (y : Y) := (A a y)ᴴ * A a y
    have orthogonal (y : Y) (off : y ≠ b) : P y * P b = 0 :=
      (lMagic.rowProduct a y b).trans (ite_eq_right off)
    have fix (y : Y) : Ln a y * P y = Ln a y := by
      change (_ * P y) * P y = _ * P y
      rw [Matrix.mul_assoc,show P y * P y = P y from lMagic.idempotent a y]
    have read := sum_mul_corner P (Ln a) b orthogonal fix
    rw [rowSum a,one_mul] at read
    exact read.symm
  have rightFix (a b : X) : Rn a b = (B a b)ᴴ * B a b := by
    let P (x : X) := (B x b)ᴴ * B x b
    have orthogonal (x : X) (off : x ≠ a) : P x * P a = 0 :=
      (rMagic.columnProduct b x a).trans (ite_eq_right off)
    have fix (x : X) : Rn x b * P x = Rn x b := by
      change (_ * P x) * P x = _ * P x
      rw [Matrix.mul_assoc,show P x * P x = P x from rMagic.idempotent x b]
    have read := sum_mul_corner P (fun x => Rn x b) a orthogonal fix
    rw [colSum b,one_mul] at read
    exact read.symm
  constructor
  · ext ⟨a,j⟩ ⟨i,b⟩
    exact congrFun (congrFun ((rightFix a b).trans (supportedCarrierPower_zero _).symm) j) i
  · ext ⟨a,j⟩ ⟨i,b⟩
    exact congrFun (congrFun ((leftFix a b).trans (supportedCarrierPower_zero _).symm) j) i

end Source

end SymPlGH.CopyPartition
