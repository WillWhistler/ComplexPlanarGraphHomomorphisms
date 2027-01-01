module

public import SymPlGH.Paper.Section14LeafF8ColumnAlgebra
public import SymPlGH.Evaluation.Odd.Record.TypedTwist
public import SymPlGH.Evaluation.Odd.Record.PermittedPath
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftAdjoint

/-!
# The column of a coupon of a record datum read in `ℂ`

The value at the unit of a coupon at a right lift, with a list `g`, is the component of the conjugate of its matrix on
the line of `g` read through the twist of the coupon (`unitL_coupon`). Read in `ℂ` through the complex embedding, it
is the complex component `cTwPart` of the embedded product, slot action, twist and conjugate (`embMat_twPart`), and the
left multiplication by an element is the complex left multiplication (`embMat_leftMul`). So, when the regular range
has a basis of points in which the slot action and the twist move the basis (`PointBasis`), a coupon has a nonzero
column at the first matrix unit of a block whose unit is the basis vector `b_c` exactly when the conjugate of its
matrix, applied to `b_c`, has a nonzero component on `b_(act (tw c))` (`twColumnNonzero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Column

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- A vector over the record field read in `ℂ`. -/
def embVec {m : Type} (v : m → L.K) : m → ℂ := fun i => L.complexEmbedding (v i)

theorem embMat_leftMul (z : R.Reg → L.K) : embMat (R.leftMul z) = cLeftMul (embMat R.mul) (embVec z) := by
  ext i j
  simp [embMat, embVec, RecordDatum.leftMul, cLeftMul]

theorem embMat_pi (g : R.Perms) : embMat (R.pi g) = cPi (embMat R.mul) (embMat (R.slotAction g)) := by
  ext i ab
  simp [embMat, RecordDatum.pi, cPi]

include laws in
theorem embMat_resolution (g : R.Perms) :
    embMat (R.resolution g) = cRes (embMat R.mul) (embMat (R.slotAction g)) := by
  unfold RecordDatum.resolution cRes
  rw [embMat_mul, embMat_adj R laws, embMat_pi]

include laws in
theorem embMat_conjResolution (B : Matrix R.Reg R.Reg L.K) (g : R.Perms) :
    embMat (R.conjResolution B g) = cConjRes (embMat R.mul) (embMat (R.slotAction g)) (embMat B) := by
  unfold RecordDatum.conjResolution cConjRes
  rw [embMat_mul, embMat_mul, embMat_adj R laws, embMat_kronecker, embMat_one, embMat_resolution laws]

variable {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]

theorem embMat_twPart (B : Matrix R.Reg R.Reg L.K) (g : R.Perms) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    embMat (RecordDatum.twPart laws B g X) =
      cTwPart (embMat R.mul) (embVec R.unit) (embMat (R.slotAction g)) (embMat B) (embMat X) := by
  unfold RecordDatum.twPart cTwPart
  have h1 : ∀ Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K,
      embMat (atUnit (R.regAlgebra laws) Z) = cAtUnit (embVec R.unit) (embMat Z) := by
    intro Z; ext p q; simp [embMat, embVec, atUnit, cAtUnit, RecordDatum.regAlgebra]
  have h2 : embMat (leftExtend (R.regAlgebra laws) X) = cLeftExtend (embMat R.mul) (embMat X) := by
    ext p q; simp [embMat, leftExtend, cLeftExtend, RecordDatum.regAlgebra]
  rw [h1]
  unfold Expr.resolve
  rw [embMat_mul, embMat_kronecker, embMat_one, embMat_conjResolution laws, h2]

theorem embMat_ne_zero_iff {m n : Type} (M : Matrix m n L.K) : M ≠ 0 ↔ embMat M ≠ 0 := by
  constructor
  · intro h h0; apply h; apply embMat_injective; rw [h0]; ext; simp [embMat]
  · intro h h0; apply h; rw [h0]; ext; simp [embMat]

/-- The coefficient on `b_s` of the image of a conjugate, at a coordinate `v` of `V`, is the inner product of the
passage of `b_s ⊗ e_v` with the vector the conjugate passes back. -/
theorem coef_adj_mulVec {ι : Type} [Fintype ι] (b : ι → R.Reg → ℂ) (s : ι) (c : Matrix (V × R.Reg) (R.Reg × V) ℂ)
    (w : V × R.Reg → ℂ) (v : V) :
    coef b s (fun t => (cᴴ *ᵥ w) (t, v)) = star (c *ᵥ ev (b s) v) ⬝ᵥ w := by
  rw [star_mulVec_dot]
  unfold coef ev
  simp only [dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single v (fun j _ hj => by simp [hj]) (by simp)]
  simp

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (M : MoritaLines R laws)

/-- **The column criterion of a coupon** read in a basis of points of the regular range: the coupon `k` at the right
lift `ρ` with the list `g` has a nonzero column at the first matrix unit of the block `c`, whose unit is the basis vector
`b_q`, exactly when for some coordinates `y` of the input and `v` of the output the passage of the output word carries
`b_s ⊗ e_v`, `s = act (tw q)`, to a vector with a nonzero inner product with the matrix of the coupon applied to the
passage of the input word at `b_q ⊗ e_y`; `act` is the move of the basis by the slot action of `g` and `tw` the move by
the twist of the coupon. -/
theorem twColumnNonzero_iff (k : Fin S.coupons) (ρ : H) (g : R.Perms) (c : Fin M.blocks) {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : ι → R.Reg → ℂ) (pb : PointBasis (embMat R.mul) (embVec R.unit) b) {act : ι → ι} {ζ : ι → ℂ}
    (hα : ∀ τ, embMat (R.slotAction g) *ᵥ b τ = ζ τ • b (act τ)) (hζ : ∀ τ, star (ζ τ) * ζ τ = 1)
    (hact : Function.Injective act) {tw : ι → ι} {ξ : ι → ℂ}
    (hB : ∀ τ, embMat (A (nodeTwist T.σ (S.input k) (S.output k) ρ)) *ᵥ b τ = ξ τ • b (tw τ))
    (hξ : ∀ τ, star (ξ τ) * ξ τ = 1) (htw : Function.Injective tw) (q : ι)
    (hu : embVec (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) = b q) :
    twColumnNonzero R laws T mat A readers (T.liftedReader readers hreaders) M k ρ g c ↔
      ∃ y v, star (embMat (wordPassageAt T.σ (T.passage laws) (S.output k) (leftLift T.σ (S.output k) ρ)).c *ᵥ
          ev (b (act (tw q))) v) ⬝ᵥ
        (embMat ((mat k) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *ᵥ
          (embMat (wordPassageAt T.σ (T.passage laws) (S.input k) (leftLift T.σ (S.input k) ρ)).c *ᵥ
            ev (b q) y)) ≠ 0 := by
  unfold twColumnNonzero
  rw [T.twX_eq_unitL mat A readers hreaders, T.unitL_coupon, embMat_ne_zero_iff, embMat_mul, embMat_kronecker,
    embMat_one, embMat_leftMul, hu, embMat_twPart laws]
  rw [cTwPart_column_ne_zero_iff pb hα hζ hact hB hξ htw]
  unfold SymPlGH.Evaluation.Odd.Record.conjugate
  rw [embMat_mul, embMat_mul, T.wordPassageAt_cinv_eq_adj laws, embMat_adj R laws]
  refine exists_congr fun y => exists_congr fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, coef_adj_mulVec]

end SymPlGH.Paper.LeafF8.Column
