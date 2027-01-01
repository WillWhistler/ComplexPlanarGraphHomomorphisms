module

public import SymPlGH.Paper.Section15GradeLabelColumns
public import SymPlGH.Paper.Section15StepsSymmetryCDualGrade
public import SymPlGH.Paper.Section15PairsOfLoopsProduct
public import SymPlGH.Paper.Section15GradeZeroExchange
public import SymPlGH.Paper.Section15GradeZeroSortedStrings
public import SymPlGH.Evaluation.Odd.Record.FineCutLetterBend

@[expose] public section

/-!
# Lemma 15.66: the part of grade zero of two letters of a side, from the minimal projections

The part of grade zero `P₂` of the string `F F` of two letters of a side is `Σ_y P_yᵀ ⊗ P_y`, the transpose on the
first letter, `P_y` the minimal projections of `𝒜`. With the numbering adjoined at a component `c`, `p = V Vᴴ`,
`E = p ⊗ 1`, the parts `Q_h = E Θ_h` of the first letter and the numbers `D_{g,y}` carried across it give the
projections `A_y = Σ_h D_{-h,y} Q_h` with `A_y A_z = [y = z] A_y` and `Σ_y A_y = E`, and
`p ⊗ P₂ = Σ_y A_y ⊗ P_y`. Summing at the cup gives `E = Σ_y A_y (1 ⊗ P_yᵀ)`, hence `A_y = p ⊗ P_yᵀ`.

* `sideTwoProj_eq_kron`: **`P₂ = Σ_y P_yᵀ ⊗ (P_y ⊗ 1)`**;
* `sideTwoProj_apply_labels`, `sideTwoProj_eq_labels`, `sideTwoProj_eq_atoms`: the same, entrywise and on pairs.

On the string `𝖢 𝖢 = R L R L` of pairs the exchange of the middle letters `L R` carries the part of grade zero to that
of the sorted string `R R L L`, the product of the parts of `R R` and `L L`, and the exchange is the adjoint of the
middle exchange `W` of the twist. Hence:

* `gradeZeroProj_pairWord_twist`: **`P_{𝖢 𝖢} = Wᴴ (P_R ⊗ P_L) W`**;
* `gradeZeroProj_pairWord_eq`: **the part of grade zero of `𝖢 𝖢` is the total-zero projection on the carriers** of a
  fine cut.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.Evaluation.Odd SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.Paper.StepsFamilyNumbering
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

theorem liftY_kron {K Z Tt : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype Tt]
    [DecidableEq Tt] (W : Matrix K K ℂ) (A : Matrix Z Z ℂ) (Y : Matrix Tt Tt ℂ) :
    liftY (W ⊗ₖ A) Y = W ⊗ₖ (A ⊗ₖ Y) := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [liftY, Matrix.of_apply, kroneckerMap_apply]
  ring

theorem st_comm3 {W : Type} [Fintype W] [DecidableEq W] {D E Θ : Matrix W W ℂ} (hE : D * E = E * D)
    (hΘ : Θ * D = D * Θ) : D * (E * Θ) = E * Θ * D := by
  rw [← Matrix.mul_assoc, hE, Matrix.mul_assoc, ← hΘ, Matrix.mul_assoc]

theorem st_mul4 {W : Type} [Fintype W] [DecidableEq W] {D₁ D₂ Q₁ Q₂ : Matrix W W ℂ} (h : D₂ * Q₁ = Q₁ * D₂) :
    D₁ * Q₁ * (D₂ * Q₂) = D₁ * D₂ * (Q₁ * Q₂) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₁, ← h, Matrix.mul_assoc, Matrix.mul_assoc]

theorem st_mul3 {W : Type} [Fintype W] [DecidableEq W] {E D Θ : Matrix W W ℂ} (h : D * E = E * D) :
    E * (D * Θ) = D * (E * Θ) := by
  rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc]

section Cut

variable (c : FineCut d) (b : Bool)

/-- The part of the first letter at the number `h` on the component. -/
abbrev stQ (h : CutNum c b) : Matrix (Fin c.k × fineWire d b) (Fin c.k × fineWire d b) ℂ :=
  cutP₁ c b * letterTheta c b false h

/-- The projection `A_y = Σ_h D_{-h,y} Q_h`. -/
abbrev stA (y : Fin (fineCount d b)) : Matrix (Fin c.k × fineWire d b) (Fin c.k × fineWire d b) ℂ :=
  ∑ h : CutNum c b, cutD c b false (0 - h) y * stQ c b h

theorem stQ_mul (h k : CutNum c b) : stQ c b h * stQ c b k = if h = k then stQ c b h else 0 := by
  have hc := (cutParts_letter c b).comm h
  calc stQ c b h * stQ c b k
      = cutP₁ c b * (letterTheta c b false h * cutP₁ c b) * letterTheta c b false k := by
        simp only [stQ, Matrix.mul_assoc]
    _ = cutP₁ c b * (letterTheta c b false h * letterTheta c b false k) := by
        rw [← hc, ← Matrix.mul_assoc, cutP₁_idem]
        simp only [Matrix.mul_assoc]
    _ = _ := (cutParts_letter c b).orth h k

theorem stQ_sum : ∑ h : CutNum c b, stQ c b h = cutP₁ c b := by
  rw [← Matrix.mul_sum, cutP₁_sum_letterTheta_false]

theorem cutD_comm_E (g : CutNum c b) (y : Fin (fineCount d b)) :
    cutD c b false g y * cutP₁ c b = cutP₁ c b * cutD c b false g y :=
  cutD_p c b false (passV_false c b) g y

theorem cutD_comm_stQ (g h : CutNum c b) (y : Fin (fineCount d b)) :
    cutD c b false g y * stQ c b h = stQ c b h * cutD c b false g y := by
  have e := theta_comm_D c b h g y
  rw [← letterTheta_false] at e
  exact st_comm3 (cutD_comm_E c b g y) e

theorem cutD_mul (g : CutNum c b) (y z : Fin (fineCount d b)) :
    cutD c b false g y * cutD c b false g z = if y = z then cutD c b false g y else 0 := by
  have hu := letterPn_unitary c b false
  simp only [cutD, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (letterPn c b false) (letterPn c b false)ᴴ, hu.2, Matrix.one_mul,
    ← Matrix.mul_assoc ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b g y), ← mul_kronecker_mul,
    Matrix.one_mul, cutΓ_mul]
  split_ifs
  · rfl
  · rw [Matrix.kronecker_zero, Matrix.zero_mul, Matrix.mul_zero]

theorem stA_term_mul (y z : Fin (fineCount d b)) (h k : CutNum c b) :
    cutD c b false (0 - h) y * stQ c b h * (cutD c b false (0 - k) z * stQ c b k) =
      if h = k then (if y = z then cutD c b false (0 - h) y * stQ c b h else 0) else 0 := by
  calc cutD c b false (0 - h) y * stQ c b h * (cutD c b false (0 - k) z * stQ c b k)
      = cutD c b false (0 - h) y * cutD c b false (0 - k) z * (stQ c b h * stQ c b k) :=
        st_mul4 (cutD_comm_stQ c b (0 - k) h z)
    _ = _ := by
        rw [stQ_mul]
        by_cases hk : h = k
        · subst hk
          rw [if_pos rfl, if_pos rfl, cutD_mul]
          by_cases hyz : y = z
          · rw [if_pos hyz, if_pos hyz]
          · rw [if_neg hyz, if_neg hyz, Matrix.zero_mul]
        · rw [if_neg hk, if_neg hk, Matrix.mul_zero]

theorem stA_mul (y z : Fin (fineCount d b)) : stA c b y * stA c b z = if y = z then stA c b y else 0 := by
  show (∑ h : CutNum c b, cutD c b false (0 - h) y * stQ c b h) *
      (∑ k : CutNum c b, cutD c b false (0 - k) z * stQ c b k) = _
  rw [Finset.sum_mul]
  have e : ∀ h : CutNum c b, cutD c b false (0 - h) y * stQ c b h *
      (∑ k : CutNum c b, cutD c b false (0 - k) z * stQ c b k) =
      if y = z then cutD c b false (0 - h) y * stQ c b h else 0 := fun h => by
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k _ => stA_term_mul c b y z h k]
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl fun h _ => e h]
  by_cases hyz : y = z
  · simp only [if_pos hyz]
  · simp only [if_neg hyz, Finset.sum_const_zero]

theorem stA_sum : ∑ y, stA c b y = cutP₁ c b := by
  show ∑ y, ∑ h : CutNum c b, cutD c b false (0 - h) y * stQ c b h = _
  rw [Finset.sum_comm]
  have e : ∀ h : CutNum c b, ∑ y, cutD c b false (0 - h) y * stQ c b h = stQ c b h := fun h => by
    rw [← Finset.sum_mul, cutD_sum, Matrix.one_mul]
  rw [Finset.sum_congr rfl fun h _ => e h]
  exact stQ_sum c b

/-- The numbered part of the second letter carried across the first. -/
theorem glCarried_eq_sum (g : CutNum c b) :
    glCarried c b g = ∑ y, liftY (cutD c b false g y) (fineLabel d b y ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  have hR : ∀ x, letterRead d (b, false) b x = fineLabel d b x := fun x => by
    have e := letterRead_self d (b, false) x
    simpa using e
  rw [glCarried_eq]
  unfold glThetaOne
  rw [letterTheta_eq]
  simp only [hR]
  rw [liftTail_sum', carryAcross_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [liftTail_kron, carryAcross_kron]

/-- **The part of grade zero of two letters on the component**: `p ⊗ P₂ = Σ_y A_y ⊗ P_y`. -/
theorem cut_twoSide_stA :
    (c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b =
      ∑ y, liftY (stA c b y) (fineLabel d b y ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  rw [← cut_twoSide]
  have e : ∀ h : CutNum c b, glCutThree c b * (glCarried c b (0 - h) * glTheta c b h) =
      ∑ y, liftY (cutD c b false (0 - h) y * stQ c b h) (fineLabel d b y ⊗ₖ (1 : Matrix Unit Unit ℂ)) := fun h => by
    rw [glCarried_eq_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold glCutThree glTheta
    rw [liftY_mul, liftY_mul, Matrix.one_mul, Matrix.mul_one]
    exact congrArg (fun M => liftY M (fineLabel d b y ⊗ₖ (1 : Matrix Unit Unit ℂ))) (st_mul3 (cutD_comm_E c b _ y))
  rw [Finset.mul_sum, Finset.sum_congr rfl fun h _ => e h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact liftY_sum _ _ _

/-- **The cup**, for any family with `p ⊗ P₂ = Σ_y A_y ⊗ P_y`: `E = Σ_y A_y (1 ⊗ P_yᵀ)`. -/
theorem cup_of_twoSide (A : Fin (fineCount d b) → Matrix (Fin c.k × fineWire d b) (Fin c.k × fineWire d b) ℂ)
    (hA : (c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b = ∑ y, liftY (A y) (fineLabel d b y ⊗ₖ (1 : Matrix Unit Unit ℂ))) :
    cutP₁ c b = ∑ y, A y * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (fineLabel d b y)ᵀ) := by
  ext ⟨i, x⟩ ⟨j, r⟩
  have hcup := congrFun (congrFun (twoSide_fixes_cup (d := d) b) (x, (r, ()))) ()
  rw [Matrix.mul_apply, letterCupCol_apply] at hcup
  simp only [letterCupCol_apply, Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hcup
  have key := fun x' : fineWire d b => congrFun (congrFun hA (i, (x, (r, ())))) (j, (x', (x', ())))
  simp only [kroneckerMap_apply, Matrix.sum_apply, liftY, Matrix.of_apply, Matrix.one_apply_eq, mul_one] at key
  have hs := Finset.sum_congr rfl fun x' (_ : x' ∈ Finset.univ) => key x'
  rw [← Finset.mul_sum, hcup, Finset.sum_comm] at hs
  simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    transpose_apply]
  refine Eq.trans ?_ (hs.trans ?_)
  · by_cases hxr : x = r
    · simp [hxr, Matrix.mul_apply]
    · simp [hxr]
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp [ite_mul]

theorem stA_cup :
    cutP₁ c b = ∑ y, stA c b y * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (fineLabel d b y)ᵀ) :=
  cup_of_twoSide c b (stA c b) (cut_twoSide_stA c b)

theorem stA_fix (z : Fin (fineCount d b)) :
    stA c b z * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (fineLabel d b z)ᵀ) = stA c b z := by
  have h1 : stA c b z * cutP₁ c b = stA c b z := by
    rw [← stA_sum, Matrix.mul_sum]
    simp only [stA_mul]
    rw [Finset.sum_ite_eq]
    simp
  conv_rhs => rw [← h1, stA_cup, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, stA_mul]
  simp only [ite_mul, Matrix.zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- **`A_y = p ⊗ P_yᵀ`.** -/
theorem stA_eq (z : Fin (fineCount d b)) :
    stA c b z = (c.V * c.Vᴴ) ⊗ₖ (fineLabel d b z)ᵀ := by
  have hmul := (fine_projection d b).2.2.2.2.2.1
  have e1 : cutP₁ c b * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (fineLabel d b z)ᵀ) =
      (c.V * c.Vᴴ) ⊗ₖ (fineLabel d b z)ᵀ := by
    rw [cutP₁, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [← e1, ← stA_sum, Matrix.sum_mul]
  have t : ∀ y, stA c b y * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (fineLabel d b z)ᵀ) =
      if y = z then stA c b z else 0 := fun y => by
    conv_lhs => rw [← stA_fix c b y]
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.transpose_mul, hmul]
    by_cases hyz : y = z
    · subst hyz
      rw [if_pos rfl, if_pos rfl, stA_fix]
    · rw [if_neg (Ne.symm hyz), if_neg hyz, Matrix.transpose_zero, Matrix.kronecker_zero, Matrix.mul_zero]
  simp only [t]
  rw [Finset.sum_ite_eq']
  simp

end Cut

/-- **The part of grade zero of two letters of a side** is `Σ_y P_yᵀ ⊗ P_y`, the transpose on the first letter. -/
theorem sideTwoProj_eq_kron (b : Bool) :
    sideTwoProj d b = ∑ y, (fineLabel d b y)ᵀ ⊗ₖ (fineLabel d b y ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  refine gl_kron_cancel_left (gl_cutP_ne_zero c) ?_
  rw [cut_twoSide_stA, sum_kronecker_right']
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [stA_eq, liftY_kron]

/-- **The part of grade zero of two letters, entrywise**: `(P₂)_{(x,r),(x',r')} = Σ_y (P_y)_{x'x} (P_y)_{rr'}`. -/
theorem sideTwoProj_apply_labels (b : Bool) (x r x' r' : fineWire d b) (u u' : Unit) :
    sideTwoProj d b (x, (r, u)) (x', (r', u')) = ∑ y, fineLabel d b y x' x * fineLabel d b y r r' := by
  rw [sideTwoProj_eq_kron, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases u; cases u'
  simp only [kroneckerMap_apply, transpose_apply, Matrix.one_apply_eq, mul_one]

/-- **The part of grade zero of two letters on pairs** is `Σ_y P_yᵀ ⊗ P_y`. -/
theorem sideTwoProj_eq_labels (b : Bool) :
    (sideTwoProj d b).submatrix (labelPairEquiv d b).symm (labelPairEquiv d b).symm =
      ∑ y, (fineLabel d b y)ᵀ ⊗ₖ fineLabel d b y := by
  ext ⟨x, r⟩ ⟨x', r'⟩
  rw [Matrix.submatrix_apply, Matrix.sum_apply]
  exact (sideTwoProj_apply_labels b x r x' r' () ()).trans
    (Finset.sum_congr rfl fun y _ => by simp only [kroneckerMap_apply, transpose_apply])

/-- **The part of grade zero of two letters on pairs**, in the atoms of the code of the side. -/
theorem sideTwoProj_eq_atoms (b : Bool) :
    (sideTwoProj d b).submatrix (labelPairEquiv d b).symm (labelPairEquiv d b).symm =
      ∑ y, ((d.D b).codeAtom y)ᵀ ⊗ₖ (d.D b).codeAtom y :=
  sideTwoProj_eq_labels b

/-! ### The part of grade zero of the string of pairs -/

variable (d) in
/-- The coordinates of the string `𝖢 𝖢 = R L R L` as pairs of host labels. -/
def pairHostEquiv : stringWire d (pairWord true) ≃
    (fineWire d true × fineWire d false) × (fineWire d true × fineWire d false) :=
  (pairSplit d true).trans ((loopPair d true).prodCongr (loopPair d true))

theorem pairHostEquiv_apply (a a' : fineWire d true) (l l' : fineWire d false) (u : Unit) :
    pairHostEquiv d (a, (l, (a', (l', u)))) = ((a, l), (a', l')) := rfl

variable (d) in
/-- The coordinates of the sorted string `R R L L` as pairs of pairs. -/
def sortedEquiv : stringWire d ([(true, false), (true, false)] ++ [(false, false), (false, false)]) ≃
    (fineWire d true × fineWire d true) × (fineWire d false × fineWire d false) :=
  (appendSplit d _ _).trans ((labelPairEquiv d true).prodCongr (labelPairEquiv d false))

theorem sortedEquiv_apply (a a' : fineWire d true) (l l' : fineWire d false) (u : Unit) :
    sortedEquiv d (a, (a', (l, (l', u)))) = ((a, a'), (l, l')) := rfl

variable (d) in
/-- The exchange of the middle letters `L R` of `R L R L`. -/
abbrev pairExch : Matrix (stringWire d (pairWord true))
    (stringWire d ([(true, false), (true, false)] ++ [(false, false), (false, false)])) ℂ :=
  (((1 : Matrix (stringWire d [(true, false)]) (stringWire d [(true, false)]) ℂ) ⊗ₖ
    ((strPass d true false ⊗ₖ (1 : Matrix (stringWire d [(false, false)]) (stringWire d [(false, false)]) ℂ)).submatrix
      (stringAppendEquiv d [(false, false), (true, false)] [(false, false)])
      (stringAppendEquiv d [(true, false), (false, false)] [(false, false)]))).submatrix
    (stringAppendEquiv d [(true, false)] ([(false, false), (true, false)] ++ [(false, false)]))
    (stringAppendEquiv d [(true, false)] ([(true, false), (false, false)] ++ [(false, false)])) :
    Matrix (stringWire d ([(true, false)] ++ (false, false) :: (true, false) :: [(false, false)]))
      (stringWire d ([(true, false)] ++ (true, false) :: (false, false) :: [(false, false)])) ℂ)

theorem pairExch_eq : pairExch d = ((twistMid (d.exch false true))ᴴ).submatrix (pairHostEquiv d) (sortedEquiv d) := by
  ext ⟨a, l, r, l₂, u⟩ ⟨a', r', l', l₂', u'⟩
  have hb := congrFun (congrFun d.back (l, r)) (r', l')
  simp only [Matrix.conjTranspose_apply] at hb
  cases u; cases u'
  simp only [pairExch, twistMid, twistRegroupR, twistRegroupH, Equiv.coe_fn_mk]
  show (1 : Matrix (fineWire d true × Unit) (fineWire d true × Unit) ℂ) (a, ()) (a', ()) *
      (strPass d true false (l, (r, ())) (r', (l', ())) *
        (1 : Matrix (fineWire d false × Unit) (fineWire d false × Unit) ℂ) (l₂, ()) (l₂', ())) =
    star ((1 : Matrix (fineWire d true) (fineWire d true) ℂ) a' a *
      (d.exch false true (r', l') (l, r) * (1 : Matrix (fineWire d false) (fineWire d false) ℂ) l₂' l₂))
  have hs : strPass d true false (l, (r, ())) (r', (l', ())) = finePass d true false (l, r) (r', l') := rfl
  rw [hs]
  simp only [finePass, Matrix.one_apply, Prod.mk.injEq, and_true, star_mul', apply_ite star, star_one, star_zero]
  rw [hb]
  by_cases h1 : a = a' <;> by_cases h2 : l₂ = l₂' <;> simp [h1, h2, eq_comm]

/-- The part of grade zero of a side of two letters, as a matrix of pairs. -/
abbrev sideAtomProj (b : Bool) : Matrix (fineWire d b × fineWire d b) (fineWire d b × fineWire d b) ℂ :=
  ∑ y, ((d.D b).codeAtom y)ᵀ ⊗ₖ (d.D b).codeAtom y

theorem sideTwoProj_apply_pair (b : Bool) (x r x' r' : fineWire d b) (u u' : Unit) :
    sideTwoProj d b (x, (r, u)) (x', (r', u')) = sideAtomProj (d := d) b (x, r) (x', r') := by
  cases u; cases u'
  exact congrFun (congrFun (sideTwoProj_eq_atoms (d := d) b) (x, r)) (x', r')

/-- **The part of grade zero of the sorted string `R R L L`** is `P_R ⊗ P_L`. -/
theorem gradeZeroProj_sortedPair :
    gradeZeroProj d ([(true, false), (true, false)] ++ [(false, false), (false, false)]) =
      (sideAtomProj (d := d) true ⊗ₖ sideAtomProj (d := d) false).submatrix (sortedEquiv d) (sortedEquiv d) := by
  rw [gradeZeroProj_sorted _ _ (by simp) (by simp), gradeZeroProj_eq_side d true _ (by simp),
    gradeZeroProj_eq_side d false _ (by simp)]
  ext ⟨a, a', l, l', u⟩ ⟨b, b', k, k', u'⟩
  cases u; cases u'
  exact congrArg₂ (· * ·) (sideTwoProj_apply_pair true a a' b b' () ()) (sideTwoProj_apply_pair false l l' k k' () ())

/-- **The part of grade zero of the string of pairs** `𝖢 𝖢 = R L R L` is `Wᴴ (P_R ⊗ P_L) W`, `W` the middle exchange
of the twist `d.exch false true`. -/
theorem gradeZeroProj_pairWord_twist :
    gradeZeroProj d (pairWord true) =
      ((twistMid (d.exch false true))ᴴ * ((∑ x, ((d.D true).codeAtom x)ᵀ ⊗ₖ (d.D true).codeAtom x) ⊗ₖ
        (∑ y, ((d.D false).codeAtom y)ᵀ ⊗ₖ (d.D false).codeAtom y)) * twistMid (d.exch false true)).submatrix
        (pairHostEquiv d) (pairHostEquiv d) := by
  have hx : gradeZeroProj d (pairWord true) * pairExch d =
      pairExch d * gradeZeroProj d ([(true, false), (true, false)] ++ [(false, false), (false, false)]) :=
    gradeZeroProj_exchange (d := d) [(true, false)] [(false, false)] true false (by decide)
  have hW := twistMid_unitary (d.exch false true) (d.F.exchange false true).iso (d.F.exchange false true).coiso
  have hS : pairExch d * (pairExch d)ᴴ = 1 := by
    rw [pairExch_eq, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose, Matrix.submatrix_mul_equiv,
      hW.1, Matrix.submatrix_one_equiv]
  rw [pairExch_eq, gradeZeroProj_sortedPair] at hx
  calc gradeZeroProj d (pairWord true)
      = gradeZeroProj d (pairWord true) * ((twistMid (d.exch false true))ᴴ).submatrix (pairHostEquiv d) (sortedEquiv d) *
          (((twistMid (d.exch false true))ᴴ).submatrix (pairHostEquiv d) (sortedEquiv d))ᴴ := by
        rw [← pairExch_eq, Matrix.mul_assoc, hS, Matrix.mul_one]
    _ = _ := by
        rw [hx, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_mul_equiv]

/-- **The part of grade zero of the string of pairs is the total-zero projection on the carriers** of a fine cut. -/
theorem gradeZeroProj_pairWord_eq (c : FineCut d) :
    gradeZeroProj d (pairWord true) =
      (PassedCarrier.mat c.cTotalZero).submatrix (pairHostEquiv d) (pairHostEquiv d) := by
  rw [FineCut.cTotalZero_mat]
  exact gradeZeroProj_pairWord_twist

end SymPlGH.Paper.Section15Steps
