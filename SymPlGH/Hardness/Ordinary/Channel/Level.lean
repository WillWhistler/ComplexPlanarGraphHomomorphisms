module

public import SymPlGH.Hardness.Ordinary.Channel.NestedBlocks
public import SymPlGH.Hardness.Ordinary.Channel.WordBridge
public import SymPlGH.Hardness.Ordinary.Channel.DiamondFacts
public import SymPlGH.Hardness.Ordinary.Channel.Supports
public import SymPlGH.Hardness.Ordinary.Channel.CorrelationBound
public import SymPlGH.Hardness.Ordinary.DiamondPump
public import SymPlGH.Problem.NonnegativeTensorTwinQuotient
public import SymPlGH.Problem.OppositeDiamondSupportDualTwins
public import SymPlGH.Problem.OppositeDiamondSupportBound
public import SymPlGH.Problem.OppositeDiamondTwinBound

@[expose] public section

attribute [local simp] Function.swap

/-!
# A level of the triangle channel

Section 33. A level
is a symmetric complex Hadamard matrix `H` with unit diagonal (the even
problem `Pl-GH^ev(H)` of T61) together with a class `Av` of available real
even binaries and the consequences of nonhardness of that even problem used
by T66–T69:

* closure of `Av` under the positive path `B₂` (Theorem 33.4), the alternating
  diamond (Lemma 33.5), parallel and series composition, positive scalars, support
  indicators and twin indicators (Theorem 33.4, Lemmas 31.2 and 31.3);
* `supportTrans`, `kernel` (Theorem 33.4, Section 33: the consequences of the theorem of
  Liu and Meng used here: for an available nonnegative positive semidefinite
  binary with constant positive diagonal, the support is transitive and the
  kernel annihilates the twin-class sums, the twin quotient being nonsingular);
* `rowUnary` (T65 at the pendant of an even binary) and `oddUnary` (T65 at
  the even unary of the odd path `Hᴴ (H∘T) (H∘T)ᴴ H`, Lemma 32.7);
* `lattice` (T66(b): the zero-one theorem of Liu and Meng);
* `crossed` (the crossed nonnegative tests of Lemma 32.7).

The universal case of T69 is the property `ChannelLevel.Universal`, asked of the
levels of a channel model.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical

/-- The 0-1 indicator of a relation. -/
def indicator {ι : Type} (X : Setoid ι) : Matrix ι ι ℝ := Matrix.of fun a b => if X.r a b then 1 else 0

/-- The support indicator `[A(a,b) ≠ 0]`. -/
def supportInd {ι : Type} (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => if A a b = 0 then 0 else 1

/-- The twin indicator `[A(a,b) = c]` at the diagonal value `c`. -/
def twinInd {ι : Type} (A : Matrix ι ι ℝ) (c : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => if A a b = c then 1 else 0

/-- The real positive path `B₂`. -/
def bTwoRe {ι : Type} [Fintype ι] (H : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => (bTwo H a b).re

/-- **A level of the triangle channel** (see the module docstring). -/
structure ChannelLevel (ι : Type) [Fintype ι] [DecidableEq ι] where
  H : Matrix ι ι ℂ
  hadamard : H.IsHadamard
  symm : ∀ i j, H i j = H j i
  diag : ∀ i, H i i = 1
  Av : Matrix ι ι ℝ → Prop
  bTwo_mem : Av (bTwoRe H)
  diamond_mem : ∀ {A}, Av A → A.IsSymm → Av (realOppositeDiamond H A)
  schur_mem : ∀ {A B}, Av A → Av B → Av (A ⊙ B)
  mul_mem : ∀ {A B}, Av A → Av B → Av (A * B)
  smul_mem : ∀ {A} {c : ℚ}, Av A → 0 < c → Av ((c : ℝ) • A)
  support_mem : ∀ {A}, Av A → (∀ a b, 0 ≤ A a b) → Av (supportInd A)
  twin_mem : ∀ {A} {c : ℝ}, Av A → (∀ a b, 0 ≤ A a b) → A.PosSemidef → (∀ a, A a a = c) →
    0 < c → Av (twinInd A c)
  supportTrans : ∀ {A} {c : ℝ}, Av A → (∀ a b, 0 ≤ A a b) → A.PosSemidef → (∀ a, A a a = c) →
    0 < c → ∀ a b d, A a b ≠ 0 → A b d ≠ 0 → A a d ≠ 0
  kernel : ∀ {A} {c : ℝ}, Av A → (∀ a b, 0 ≤ A a b) → A.PosSemidef → (∀ a, A a a = c) → 0 < c →
    ∀ z : ι → ℂ, A.map Complex.ofRealHom *ᵥ z = 0 → ∀ a, ∑ b, (if A a = A b then z b else 0) = 0
  rowUnary : ∀ {A}, Av A → (∀ a b, 0 ≤ A a b) → (∀ a, 0 < ∑ b, A a b) →
    ∀ a a', ∑ b, A a b = ∑ b, A a' b
  oddUnary : ∀ {T}, Av T → T.IsSymm → T.PosSemidef → (∀ a b, 0 ≤ T a b) →
    (∀ z, 0 < nestedUnary H T z) → ∀ z z', nestedUnary H T z = nestedUnary H T z'
  lattice : ∀ {X Y : Setoid ι} {a b c : ℕ}, Av (indicator X) → Av (indicator Y) →
    ClassAverageWidth X a → ClassAverageWidth Y b → ClassAverageWidth (X ⊓ Y) c →
    ∃ j, ClassAverageWidth (X ⊔ Y) j ∧ j * c = a * b
  crossed : ∀ (X : Setoid ι) (a e : ℕ) (T : Matrix ι ι ℝ), Av (matrixClassAverage X) →
    Av (matrixClassAverage (hadamardColumnDual H hadamard X)) → ClassAverageWidth X a →
    ClassAverageWidth (hadamardColumnDual H hadamard X) e → a * e = Fintype.card ι →
    X ≤ hadamardColumnDual H hadamard X → Av T → T.IsSymm → T.PosSemidef →
    (∀ i j, 0 ≤ T i j) → (∀ y y', ¬ X.r y y' → T y y' = 0) →
    (∀ y₀, LocalRankOne (nestedNorm H X T y₀)) ∧ LocalRankOne (nestedProfile H X T)

namespace ChannelLevel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Lv : ChannelLevel ι)

/-- **The universal case of Theorem 33.4 at a level** (Lemma 31.7): at every
available binary as in the universal case, `B₂ ≡ 1`. -/
def Universal : Prop :=
  ∀ {R}, Lv.Av R → R.IsSymm → RealPosDef R → (∀ a b, 0 < R a b) →
    (∃ d, ∀ a, R a a = d) → ∀ a b, bTwo Lv.H a b = 1

/-- The word matrix is conjugate symmetric. -/
theorem bWord_symm (a b : ι) : bWord Lv.H b a = star (bWord Lv.H a b) := by
  simp only [bWord, star_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [star_mul', star_star, mul_comm]

/-- The positive path `B₂` is conjugate symmetric. -/
theorem bTwo_symm (a b : ι) : bTwo Lv.H b a = star (bTwo Lv.H a b) := by
  rw [bTwo, bTwo, bWord_symm, star_mul']
  congr 1
  simp [star_pow]

/-- The real channel binary, viewed as a complex matrix, is the channel binary. -/
theorem bTwoRe_coe (a b : ι) : ((bTwoRe Lv.H a b : ℝ) : ℂ) = bTwo Lv.H a b :=
  bTwo_re Lv.hadamard Lv.symm Lv.diag a b

/-- Every entry of the real channel binary is positive. -/
theorem bTwoRe_pos (a b : ι) : 0 < bTwoRe Lv.H a b := by
  obtain ⟨r, hr, h⟩ := bTwo_pos_general Lv.hadamard Lv.symm Lv.diag a b
  simp only [bTwoRe, Matrix.of_apply, h, Complex.ofReal_re]; exact hr

/-- The real channel binary has unit diagonal. -/
theorem bTwoRe_self (a : ι) : bTwoRe Lv.H a a = 1 := by
  simp [bTwoRe, bTwo_self_general Lv.hadamard Lv.symm Lv.diag a]

/-- The real channel binary is symmetric. -/
theorem bTwoRe_symm : (bTwoRe Lv.H).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, bTwoRe, Matrix.of_apply, Lv.bTwo_symm b a,
    Complex.star_def, Complex.conj_re]

/-- The real channel binary is positive semidefinite. -/
theorem bTwoRe_posSemidef : (bTwoRe Lv.H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact Lv.bTwoRe_symm
  · have h := bTwo_quad_nonneg Lv.H v
    have e : star v ⬝ᵥ (bTwoRe Lv.H *ᵥ v) = (∑ a, ∑ b, (v a : ℂ) * bTwo Lv.H a b * v b).re := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Lv.bTwoRe_coe a b]
      rw [show (v a : ℂ) * (bTwoRe Lv.H a b : ℂ) * (v b : ℂ) = ((v a * bTwoRe Lv.H a b * v b : ℝ) : ℂ)
        by push_cast; ring, Complex.ofReal_re]
      ring
    rw [e]; exact h

/-- Every entry of the real channel binary is at most one. -/
theorem bTwoRe_le_one (a b : ι) : bTwoRe Lv.H a b ≤ 1 := by
  have h := psd_entry_sq_le Lv.bTwoRe_posSemidef a b
  rw [Lv.bTwoRe_self, Lv.bTwoRe_self, mul_one] at h
  nlinarith [Lv.bTwoRe_pos a b]

end ChannelLevel

end SymPlGH.Hardness.Ordinary.Channel
