module

public import SymPlGH.Paper.Section15LoopsSwapCross
public import SymPlGH.Paper.Section15GradeZeroSwapProjection
public import SymPlGH.Paper.Section15LoopsEndCutForm
public import SymPlGH.Paper.Section15PairsOfLoopsProduct

@[expose] public section

/-!
# Section 15.12, Lemma 15.67: the projections of the two orders of the doubled wire are conjugate

With `U = c_{R,L} : T → F` (`loopSwap`), the exchange of the two letters carries the part of grade zero of `T` to
that of `F`, and with the conjugacy of the product and of the passage (`loopSwap_mul`, `loopSwap_loopCross`) it
carries the cup, the map `B` and the projection `Λ` of the loops of `T` to those of `F`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Abstract

variable {P P' : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']

/-- The map `B x = Σ 𝔴₁ ⊗ M(𝔴₂ ⊗ x)` of a cup `𝔴` and a map `M`. -/
def loopCupRight (w : Matrix (P × P) Unit ℂ) (M : Matrix P (P × P) ℂ) : Matrix (P × P) P ℂ :=
  Matrix.of fun k x => ∑ y, w (k.1, y) () * M k.2 (y, x)

/-- **The map `B` is carried along a unitary**: `B' = (V ⊗ V) B V*` when `𝔴' = (V ⊗ V) 𝔴` and `M' = V M (V ⊗ V)*`. -/
theorem loopCupRight_conj (V : Matrix P' P ℂ) (hV : Vᴴ * V = 1) (w : Matrix (P × P) Unit ℂ) (M : Matrix P (P × P) ℂ) :
    loopCupRight ((V ⊗ₖ V) * w) (V * M * (V ⊗ₖ V)ᴴ) = (V ⊗ₖ V) * loopCupRight w M * Vᴴ := by
  ext k x
  simp only [loopCupRight, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, star_mul', Finset.mul_sum, Finset.sum_mul]
  have hδ : ∀ e b, ∑ y, V y b * star (V y e) = if e = b then 1 else 0 := by
    intro e b
    have h := congrFun (congrFun hV e) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  calc _ = ∑ y, ∑ e, ∑ f, ∑ c, ∑ a, ∑ b, (V y b * star (V y e)) * (V k.1 a * w (a, b) () * V k.2 c * M c (e, f) * star (V x f)) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ e, ∑ f, ∑ c, ∑ a, ∑ b, ∑ y, (V y b * star (V y e)) * (V k.1 a * w (a, b) () * V k.2 c * M c (e, f) * star (V x f)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ e, ∑ f, ∑ c, ∑ a, (V k.1 a * w (a, e) () * V k.2 c * M c (e, f) * star (V x f)) := by
        simp only [← Finset.sum_mul, hδ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ f, ∑ c, ∑ a, ∑ e, (V k.1 a * w (a, e) () * V k.2 c * M c (e, f) * star (V x f)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring

end Abstract

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The exchange carries the part of grade zero of `F_R F_L` to that of `F_L F_R`**: `U Q_T = Q_F U`. -/
theorem loopSwap_gradeZeroProj :
    loopSwap d * gradeZeroProj d (loopWord true) = gradeZeroProj d (loopWord false) * loopSwap d := by
  have h : (loopSwap d)ᴴ * gradeZeroProj d (loopWord false) * loopSwap d = gradeZeroProj d (loopWord true) := by
    have := swap_gradeZeroProj (d := d) false false [] []
    rw [letterSwapAt_eq_loopSwap, Matrix.conjTranspose_conjTranspose] at this
    exact this
  rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, loopSwap_coiso, Matrix.one_mul]

theorem loopSwap_gradeZeroProj_conj :
    loopSwap d * gradeZeroProj d (loopWord true) * (loopSwap d)ᴴ = gradeZeroProj d (loopWord false) := by
  rw [loopSwap_gradeZeroProj, Matrix.mul_assoc, loopSwap_coiso, Matrix.mul_one]

theorem loopSwap_loopOnes : loopSwap d * loopOnes d true = loopOnes d false := by
  ext z ⟨⟩
  have h := congrFun (loopSwap_ones d) z
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, loopOnes] using h

theorem loopSwap_adj_loopOnes : (loopSwap d)ᴴ * loopOnes d false = loopOnes d true := by
  rw [← loopSwap_loopOnes, ← Matrix.mul_assoc, loopSwap_iso, Matrix.one_mul]

theorem loopSwap_kron_unitary :
    (loopSwap d ⊗ₖ loopSwap d)ᴴ * (loopSwap d ⊗ₖ loopSwap d) = 1 ∧
      (loopSwap d ⊗ₖ loopSwap d) * (loopSwap d ⊗ₖ loopSwap d)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, loopSwap_iso,
    loopSwap_coiso]
  exact ⟨Matrix.one_kronecker_one, Matrix.one_kronecker_one⟩

/-- `c_F = (U ⊗ U) c_T (U ⊗ U)*`. -/
theorem loopCross_false_eq :
    loopCross d false = (loopSwap d ⊗ₖ loopSwap d) * loopCross d true * (loopSwap d ⊗ₖ loopSwap d)ᴴ := by
  rw [loopSwap_loopCross, Matrix.mul_assoc, (loopSwap_kron_unitary d).2, Matrix.mul_one]

/-- **The product after the passage is carried along `U`**: `m_F c_F = U m_T c_T (U ⊗ U)*`. -/
theorem loopRightMul_false_eq :
    loopRightMul d false = loopSwap d * loopRightMul d true * (loopSwap d ⊗ₖ loopSwap d)ᴴ := by
  rw [loopRightMul, loopRightMul, loopMul_false_eq, loopCross_false_eq]
  have h := (loopSwap_kron_unitary d).1
  calc loopSwap d * loopMul d true * (loopSwap d ⊗ₖ loopSwap d)ᴴ *
        ((loopSwap d ⊗ₖ loopSwap d) * loopCross d true * (loopSwap d ⊗ₖ loopSwap d)ᴴ)
      = loopSwap d * loopMul d true * ((loopSwap d ⊗ₖ loopSwap d)ᴴ * (loopSwap d ⊗ₖ loopSwap d)) *
          loopCross d true * (loopSwap d ⊗ₖ loopSwap d)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc (loopSwap d)]


/-- The cup of the grade-zero algebra as a column, `𝔴 = (Q ⊗ Q) m* 𝟙`. -/
abbrev loopCupCol (b : Bool) : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b)) Unit ℂ :=
  (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)) * (loopMul d b)ᴴ * loopOnes d b

theorem loopRight_eq_cupRight (b : Bool) : loopRight d b = loopCupRight (loopCupCol d b) (loopRightMul d b) := by
  ext k x
  simp only [loopRight, loopCupRight, Matrix.of_apply, loopCup_eq]

/-- **The cup is carried along `U`**: `𝔴_F = (U ⊗ U) 𝔴_T`. -/
theorem loopSwap_loopCupCol : loopCupCol d false = (loopSwap d ⊗ₖ loopSwap d) * loopCupCol d true := by
  have hm : (loopMul d false)ᴴ = (loopSwap d ⊗ₖ loopSwap d) * (loopMul d true)ᴴ * (loopSwap d)ᴴ := by
    rw [loopMul_false_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hQ : (gradeZeroProj d (loopWord false) ⊗ₖ gradeZeroProj d (loopWord false)) * (loopSwap d ⊗ₖ loopSwap d) =
      (loopSwap d ⊗ₖ loopSwap d) * (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, loopSwap_gradeZeroProj]
  show (gradeZeroProj d (loopWord false) ⊗ₖ gradeZeroProj d (loopWord false)) * (loopMul d false)ᴴ * loopOnes d false =
    (loopSwap d ⊗ₖ loopSwap d) *
      ((gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)) * (loopMul d true)ᴴ * loopOnes d true)
  rw [hm, ← loopSwap_adj_loopOnes]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (loopSwap d ⊗ₖ loopSwap d), hQ]
  simp only [Matrix.mul_assoc]

/-- **The map `B` is carried along `U`**: `B_F = (U ⊗ U) B_T U*`. -/
theorem loopRight_false_eq :
    loopRight d false = (loopSwap d ⊗ₖ loopSwap d) * loopRight d true * (loopSwap d)ᴴ := by
  rw [loopRight_eq_cupRight, loopRight_eq_cupRight, loopSwap_loopCupCol, loopRightMul_false_eq]
  exact loopCupRight_conj (loopSwap d) (loopSwap_iso d) _ _

theorem gradingOrder_swap : gradingOrder d false = gradingOrder d true := Nat.mul_comm _ _

/-- **The projection of the loops is carried along `U`**: `Λ_F = U Λ_T U*`. -/
theorem loopSwap_loopProj : loopProj d false = loopSwap d * loopProj d true * (loopSwap d)ᴴ := by
  rw [loopProj_printed, loopProj_printed, gradingOrder_swap, loopMul_false_eq, loopRight_false_eq]
  have h := (loopSwap_kron_unitary d).1
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc loopSwap d * loopMul d true * (loopSwap d ⊗ₖ loopSwap d)ᴴ *
        ((loopSwap d ⊗ₖ loopSwap d) * loopRight d true * (loopSwap d)ᴴ)
      = loopSwap d * loopMul d true * ((loopSwap d ⊗ₖ loopSwap d)ᴴ * (loopSwap d ⊗ₖ loopSwap d)) *
          loopRight d true * (loopSwap d)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem loopSwap_loopProj_comm : loopSwap d * loopProj d true = loopProj d false * loopSwap d := by
  rw [loopSwap_loopProj, Matrix.mul_assoc, Matrix.mul_assoc, loopSwap_iso, Matrix.mul_one]


/-! ### The string `𝖢 𝖢` of the pairs -/

/-- **`U ⊗ U` on the string of the pairs**, `T T → F F`. -/
def loopPairSwap : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord true)) ℂ :=
  (loopSwap d ⊗ₖ loopSwap d).submatrix (pairSplit d false) (pairSplit d true)

theorem loopPairSwap_iso : (loopPairSwap d)ᴴ * loopPairSwap d = 1 := by
  rw [loopPairSwap, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, (loopSwap_kron_unitary d).1,
    Matrix.submatrix_one_equiv]

theorem loopPairSwap_coiso : loopPairSwap d * (loopPairSwap d)ᴴ = 1 := by
  rw [loopPairSwap, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, (loopSwap_kron_unitary d).2,
    Matrix.submatrix_one_equiv]

/-- **The product of the two projections of the loops is carried along `U ⊗ U`.** -/
theorem loopPairSwap_loopPairProj : loopPairProj d false = loopPairSwap d * loopPairProj d true * (loopPairSwap d)ᴴ := by
  rw [loopPairProj, loopPairProj, loopPairSwap, Matrix.conjTranspose_submatrix]
  change _ = (loopSwap d ⊗ₖ loopSwap d).submatrix (pairSplit d false) (pairSplit d true) *
    (loopProj d true ⊗ₖ loopProj d true).submatrix (pairSplit d true) (pairSplit d true) *
    ((loopSwap d ⊗ₖ loopSwap d)ᴴ).submatrix (pairSplit d true) (pairSplit d false)
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← loopSwap_loopProj]
  rfl

/-- The exchange `F → T` of the two letters of the doubled wire. -/
def loopLetterSwap : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord false)) ℂ :=
  letterSwapAt d false false [] []

theorem loopLetterSwap_eq : loopLetterSwap d = (loopSwap d)ᴴ := letterSwapAt_eq_loopSwap d

/-- The exchange `F F → T F` of the first two letters. -/
def pairSwapFirst : Matrix (stringWire d (loopWord true ++ loopWord false)) (stringWire d (pairWord false)) ℂ :=
  letterSwapAt d false false (loopWord false) []

/-- The exchange `T F → T T` of the last two letters. -/
def pairSwapSecond : Matrix (stringWire d (pairWord true)) (stringWire d (loopWord true ++ loopWord false)) ℂ :=
  letterSwapAt d false false [] (loopWord true)

theorem letterSwap_pair_first :
    pairSwapFirst d =
      (loopLetterSwap d ⊗ₖ
        (1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ)).submatrix
        (stringAppendEquiv d (loopWord true) (loopWord false)) (pairSplit d false) := by
  ext ⟨a₁, a₂, a₃, a₄, ⟨⟩⟩ ⟨b₁, b₂, b₃, b₄, ⟨⟩⟩
  show finePass d false true (a₁, a₂) (b₁, b₂) *
      (1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ) (a₃, a₄, ()) (b₃, b₄, ()) =
    finePass d false true (a₁, a₂) (b₁, b₂) * (1 : Matrix (stringWire d []) (stringWire d []) ℂ) () () *
      (1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ) (a₃, a₄, ()) (b₃, b₄, ())
  rw [Matrix.one_apply_eq, mul_one]

theorem letterSwap_pair_second :
    pairSwapSecond d =
      ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ
        loopLetterSwap d).submatrix
        (pairSplit d true) (stringAppendEquiv d (loopWord true) (loopWord false)) := by
  ext ⟨a₁, a₂, a₃, a₄, ⟨⟩⟩ ⟨b₁, b₂, b₃, b₄, ⟨⟩⟩
  show (1 : Matrix (fineWire d true) (fineWire d true) ℂ) a₁ b₁ * ((1 : Matrix (fineWire d false) (fineWire d false) ℂ)
      a₂ b₂ * (finePass d false true (a₃, a₄) (b₃, b₄) * (1 : Matrix (stringWire d []) (stringWire d []) ℂ) () ())) =
    (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) (a₁, a₂, ()) (b₁, b₂, ()) *
      (finePass d false true (a₃, a₄) (b₃, b₄) * (1 : Matrix (stringWire d []) (stringWire d []) ℂ) () ())
  rw [Matrix.one_apply_eq, mul_one, ← mul_assoc]
  congr 1
  by_cases h₁ : a₁ = b₁
  · by_cases h₂ : a₂ = b₂
    · subst h₁; subst h₂; simp only [Matrix.one_apply_eq, mul_one]
    · have hne : ((a₁, a₂, ()) : stringWire d (loopWord true)) ≠ (b₁, b₂, ()) :=
        fun h => h₂ (congrArg (fun p : stringWire d (loopWord true) => p.2.1) h)
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne h₂, mul_zero]
  · have hne : ((a₁, a₂, ()) : stringWire d (loopWord true)) ≠ (b₁, b₂, ()) :=
      fun h => h₁ (congrArg (fun p : stringWire d (loopWord true) => p.1) h)
    rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne h₁, zero_mul]

/-- **The two exchanges of letters from `F F` to `T T` compose to `(U ⊗ U)*`.** -/
theorem letterSwap_pair : pairSwapSecond d * pairSwapFirst d = (loopPairSwap d)ᴴ := by
  rw [letterSwap_pair_first, letterSwap_pair_second, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, loopLetterSwap_eq, loopPairSwap, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker]

/-- **The part of grade zero of `𝖢 𝖢` is carried along `U ⊗ U`**: `Q_{FF} = (U ⊗ U) Q_{TT} (U ⊗ U)*`. -/
theorem loopPairSwap_gradeZeroProj :
    gradeZeroProj d (pairWord false) = loopPairSwap d * gradeZeroProj d (pairWord true) * (loopPairSwap d)ᴴ := by
  have h1 : pairSwapFirst d * gradeZeroProj d (pairWord false) * (pairSwapFirst d)ᴴ =
      gradeZeroProj d (loopWord true ++ loopWord false) :=
    swap_gradeZeroProj (d := d) false false (loopWord false) []
  have h2 : pairSwapSecond d * gradeZeroProj d (loopWord true ++ loopWord false) * (pairSwapSecond d)ᴴ =
      gradeZeroProj d (pairWord true) :=
    swap_gradeZeroProj (d := d) false false [] (loopWord true)
  rw [← h1] at h2
  have h3 : (loopPairSwap d)ᴴ * gradeZeroProj d (pairWord false) * loopPairSwap d = gradeZeroProj d (pairWord true) := by
    have hp : loopPairSwap d = (pairSwapSecond d * pairSwapFirst d)ᴴ := by
      rw [letterSwap_pair, Matrix.conjTranspose_conjTranspose]
    rw [← h2, hp, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [← h3]
  simp only [← Matrix.mul_assoc]
  rw [loopPairSwap_coiso, Matrix.one_mul, Matrix.mul_assoc, loopPairSwap_coiso, Matrix.mul_one]

/-- **The projection of the pairs of loops is carried along `U ⊗ U`**: `E_{J′} = (U ⊗ U) E_J (U ⊗ U)*`. -/
theorem loopPairSwap_pairLoopsProj :
    pairLoopsProj d false = loopPairSwap d * pairLoopsProj d true * (loopPairSwap d)ᴴ := by
  rw [pairLoopsProj, pairLoopsProj, loopPairSwap_gradeZeroProj, loopPairSwap_loopPairProj]
  calc loopPairSwap d * gradeZeroProj d (pairWord true) * (loopPairSwap d)ᴴ *
        (loopPairSwap d * loopPairProj d true * (loopPairSwap d)ᴴ)
      = loopPairSwap d * gradeZeroProj d (pairWord true) * ((loopPairSwap d)ᴴ * loopPairSwap d) * loopPairProj d true *
          (loopPairSwap d)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [loopPairSwap_iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]


/-- **Naturality of the passage through a string in the passing string of the pairs**:
`(1 ⊗ V) C(T T, Z) = C(F F, Z) (V ⊗ 1)`. -/
theorem loopPairSwap_cross_left (Z : List FineLetter) :
    ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ loopPairSwap d) * stringCross d (pairWord true) Z =
      stringCross d (pairWord false) Z * (loopPairSwap d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) := by
  set W := stringWireA d Z
  have hW := stringWireA_bothSides d Z
  have n1 : stringCross d (loopWord true ++ loopWord false) Z *
        (pairSwapFirst d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) =
      ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ pairSwapFirst d) * stringCross d (pairWord false) Z :=
    letterSwapAt_natural false false (loopWord false) W.pass (fun i => (W.pass_blocks i).hermitian)
      (hW.1 false true (by decide)) []
  have n2 : stringCross d (pairWord true) Z *
        (pairSwapSecond d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) =
      ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ pairSwapSecond d) *
        stringCross d (loopWord true ++ loopWord false) Z :=
    letterSwapAt_natural false false [] W.pass (fun i => (W.pass_blocks i).hermitian)
      (hW.1 false true (by decide)) (loopWord true)
  have n : stringCross d (pairWord true) Z * ((loopPairSwap d)ᴴ ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) =
      ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ (loopPairSwap d)ᴴ) * stringCross d (pairWord false) Z := by
    rw [← letterSwap_pair]
    have e1 : (pairSwapSecond d * pairSwapFirst d) ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) =
        (pairSwapSecond d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) *
          (pairSwapFirst d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have e2 : (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ (pairSwapSecond d * pairSwapFirst d) =
        ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ pairSwapSecond d) *
          ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ pairSwapFirst d) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [e1, e2, ← Matrix.mul_assoc, n2, Matrix.mul_assoc, n1, Matrix.mul_assoc]
  exact kron_conj_cancel (loopPairSwap d) (loopPairSwap_iso d) (loopPairSwap_coiso d) _ _ n

end SymPlGH.Paper.Section15Steps
