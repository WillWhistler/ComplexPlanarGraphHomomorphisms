module

public import SymPlGH.Evaluation.Frames.CodeOpeningFamily
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndAction
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry

/-!
# The left square of the masked passage (Lemma 15.16)

Lemma 15.16 (the composition square of `ĉ` at `e_λ ⊗ j_L(e_κ) ⊗ |y⟩⟨w|` gives
`c(I ⊗ act) = (act ⊗ I)(I ⊗ c)(R_L ⊗ I)` for `act(d ⊗ y) = j_L(d) y`; the range invariance
`ĉ(I ⊗ P_L) = (P_L ⊗ I) ĉ`).

Let `c` be a passage of `D` through `Y` whose blocks form a magic array of projections, `ĉ` its cable
through `End(Y) = Y ⊗ Yᵛ` with the genuine mate (`reverseEndPassage (checkerboardMatePassage c)`),
`J : D' → End(Y)` an isometry whose range projection passes `ĉ` (the range invariance), and
`R := (Jᴴ ⊗ I) ĉ (I ⊗ J)` the compression. For the action `act(d' ⊗ y) = J(d') y`:
`c (I ⊗ act) = (act ⊗ I)(I ⊗ c)(R ⊗ I)` (`leftSquare_apply`). Only the column orthogonality and the row
sums of the blocks of `c` enter, besides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker ComplexOrder

variable {Y D D' : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] [Fintype D']
  [DecidableEq D']

/-- Moving an outer sum inside two others. -/
theorem sum_rotate3 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (f : ι → κ → μ → ℂ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- The contraction of two blocks of a magic passage through a common input label. -/
theorem magic_contract {c : Matrix (Y × D) (D × Y) ℂ} (hc : CheckerboardBlockProjections c)
    (q t : Y) (h z : D) :
    ∑ a, ∑ x, c (q, h) (a, x) * c (x, z) (a, t) = if h = z ∧ q = t then 1 else 0 := by
  have e : ∀ a, ∑ x, c (q, h) (a, x) * c (x, z) (a, t) =
      (passageBlock c h a * passageBlock c z a) q t := fun a => by
    simp only [Matrix.mul_apply, passageBlock]
  simp only [e, hc.columnProduct]
  by_cases hz : h = z
  · subst hz
    simp only [ite_true, true_and]
    rw [← Matrix.sum_apply, hc.rowSum, Matrix.one_apply]
  · simp [hz]

/-- **A unitary compression keeps the range**: if `T` is an isometry and its compression
`(Jᴴ ⊗ I) T (I ⊗ J)` by an isometry `J` is an isometry, every block of `T` maps the range of `J` into itself
(the range invariance of Lemma 15.16). -/
theorem keep_of_restrict_isometry {X P : Type} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    (T : Matrix (X × P) (P × X) ℂ) (J : Matrix X D' ℂ) (hJ : Jᴴ * J = 1) (hT : Tᴴ * T = 1)
    (hR : (restrictProbePassage J T)ᴴ * restrictProbePassage J T = 1) (a b : P) :
    passageBlock T a b * J = J * (Jᴴ * passageBlock T a b * J) := by
  set Xm := T * ((1 : Matrix P P ℂ) ⊗ₖ J) with hX
  set Pc := (1 : Matrix (X × P) (X × P) ℂ) - (J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ) with hPc
  have hR' : restrictProbePassage J T = (Jᴴ ⊗ₖ (1 : Matrix P P ℂ)) * Xm := by
    rw [restrictProbePassage_eq_mul, hX, Matrix.mul_assoc]
  have hXX : Xmᴴ * Xm = 1 := by
    rw [hX, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hT, Matrix.one_mul,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hJ, one_kronecker_one]
  have hPcIdem : Pcᴴ * Pc = Pc := by
    have hP : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
    have hPk : ((J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ)) * ((J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ)) =
        (J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ) := by rw [← mul_kronecker_mul, hP, Matrix.one_mul]
    have hPh : ((J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ))ᴴ = (J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one]
    rw [hPc, conjTranspose_sub, conjTranspose_one, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPk]
    abel
  have zero : (Pc * Xm)ᴴ * (Pc * Xm) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pcᴴ, hPcIdem, hPc, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, hXX]
    have hk : (Jᴴ ⊗ₖ (1 : Matrix P P ℂ))ᴴ * (Jᴴ ⊗ₖ (1 : Matrix P P ℂ)) = (J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one, ← mul_kronecker_mul,
        Matrix.one_mul]
    have e' : (restrictProbePassage J T)ᴴ * restrictProbePassage J T =
        Xmᴴ * ((J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ) * Xm) := by
      rw [hR', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Xm, hk]
    have e := e'.symm
    rw [e, hR, sub_self]
  have hzero : Pc * Xm = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp zero
  have full : T * ((1 : Matrix P P ℂ) ⊗ₖ J) = ((J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ)) * (T * ((1 : Matrix P P ℂ) ⊗ₖ J)) := by
    have := hzero
    rw [hPc, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    exact this
  have blk : ∀ (Q : Matrix X X ℂ), (fun x d' => ((Q ⊗ₖ (1 : Matrix P P ℂ)) * (T * ((1 : Matrix P P ℂ) ⊗ₖ J)))
      (x, a) (b, d')) = Q * (passageBlock T a b * J) := by
    intro Q
    ext x d'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, passageBlock,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  have e : passageBlock T a b * J = (J * Jᴴ) * (passageBlock T a b * J) := by
    have h1 := blk 1
    have h2 := blk (J * Jᴴ)
    simp only [one_kronecker_one, Matrix.one_mul] at h1
    rw [← h2, ← h1, ← full]
  rw [e]
  simp only [Matrix.mul_assoc]

/-- **The left square of the masked passage**, in entries: for the action `act(d' ⊗ y) = J(d') y`,
`c (I ⊗ act) = (act ⊗ I)(I ⊗ c)(R ⊗ I)` with `R` the compression of the cable of `c` by `J`. -/
theorem leftSquare_apply {c : Matrix (Y × D) (D × Y) ℂ} (hc : CheckerboardBlockProjections c)
    (J : Matrix (Y × Y) D' ℂ)
    (keep : ∀ a b, passageBlock (reverseEndPassage (checkerboardMatePassage c)) a b * J =
      J * (Jᴴ * passageBlock (reverseEndPassage (checkerboardMatePassage c)) a b * J))
    (x : Y) (z d : D) (l : D') (t : Y) :
    ∑ s, c (x, z) (d, s) * J (s, t) l =
      ∑ i, ∑ a, ∑ x', J (x, x') i * c (x', z) (a, t) *
        restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)) (i, a) (d, l) := by
  set T := reverseEndPassage (checkerboardMatePassage c) with hT
  -- the compressed block, after the range invariance
  have blockJ : ∀ a (x' : Y), ∑ i, J (x, x') i * restrictProbePassage J T (i, a) (d, l) =
      (passageBlock T a d * J) (x, x') l := by
    intro a x'
    have e : (J * (Jᴴ * passageBlock T a d * J)) = passageBlock T a d * J := (keep a d).symm
    rw [← e, Matrix.mul_apply]
    rfl
  have entryT : ∀ a (x' : Y), (passageBlock T a d * J) (x, x') l =
      ∑ p, ∑ q, ∑ h, c (x, h) (d, p) * c (q, h) (a, x') * J (p, q) l := by
    intro a x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    change T ((x, x'), a) (d, (p, q)) * J (p, q) l = _
    rw [hT, reverseEndPassage, checkerboardMatePassage_mate, successiveCarrierPassage_apply,
      Finset.sum_mul]
    rfl
  calc ∑ s, c (x, z) (d, s) * J (s, t) l
      = ∑ p, ∑ q, ∑ h, c (x, h) (d, p) * J (p, q) l * (if h = z ∧ q = t then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [mul_ite, mul_one, mul_zero, ite_and]
        rw [Finset.sum_eq_single t]
        · simp only [ite_true, Finset.sum_ite_eq', Finset.mem_univ]
        · intro q _ hq
          exact Finset.sum_eq_zero fun h _ => by split_ifs <;> simp_all
        · simp
    _ = ∑ p, ∑ q, ∑ h, c (x, h) (d, p) * J (p, q) l * ∑ a, ∑ x', c (q, h) (a, x') * c (x', z) (a, t) := by
        simp only [magic_contract hc]
    _ = ∑ a, ∑ x', (∑ p, ∑ q, ∑ h, c (x, h) (d, p) * c (q, h) (a, x') * J (p, q) l) * c (x', z) (a, t) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, p, 2, q]; rw [sum_rotate3]
        conv_lhs => enter [2, p]; rw [sum_rotate3]
        rw [sum_rotate3]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x' _ => ?_
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        refine Finset.sum_congr rfl fun h _ => ?_
        ring
    _ = ∑ i, ∑ a, ∑ x', J (x, x') i * c (x', z) (a, t) * restrictProbePassage J T (i, a) (d, l) := by
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [← entryT, ← blockJ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- **The left square from the unitarity of the compressed cable** (Lemma 15.16): when `c` is magic,
`J` an isometry and `R = (Jᴴ ⊗ I) ĉ (I ⊗ J)` unitary, the range invariance holds and so does the left
square. -/
theorem leftSquare_of_restrict_isometry {c : Matrix (Y × D) (D × Y) ℂ}
    (hc : CheckerboardBlockProjections c) (J : Matrix (Y × Y) D' ℂ) (hJ : Jᴴ * J = 1)
    (hR : (restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)))ᴴ *
      restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)) = 1)
    (x : Y) (z d : D) (l : D') (t : Y) :
    ∑ s, c (x, z) (d, s) * J (s, t) l =
      ∑ i, ∑ a, ∑ x', J (x, x') i * c (x', z) (a, t) *
        restrictProbePassage J (reverseEndPassage (checkerboardMatePassage c)) (i, a) (d, l) :=
  leftSquare_apply hc J (keep_of_restrict_isometry _ J hJ
    (reverseEndPassage_blocks hc.matePassage).unitary.1 hR) x z d l t

end SymPlGH.CopyPartition
