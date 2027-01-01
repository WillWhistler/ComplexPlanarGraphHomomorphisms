module

public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Odd.Fine.GradedMatrix

/-!
# The matching-cut algebra of a graded standard Frobenius algebra in its regular reading
(Lemmas 15.16 and 15.17)

Lemma 15.16 (every grade an invertible bimodule over the vacuum, with
coisometric products), Lemma 15.17, Section 15 (the standardness lemma).

A special dagger Frobenius matrix algebra `(m, η)` on `X` whose unit has squared norm `|X|` acts on
`X` by its left multiplications `L_a`. Its counit is the trace of this action (`std_of_unitNorm`, from
`frobeniusUnitValue_eq_leftTrace`), so `a ↦ L_a` is isometric for the trace form,
`Tr(L_aᴴ L_b) = aᴴ b` (`trace_leftAction_inner`). For `Σ_k a_k a_kᴴ = P`,
`m (1 ⊗ P) mᴴ η = Σ_k L_{a_k}ᴴ a_k` (`column_unit`, from `R_{a}ᴴ = R_{a♯}` in the standard form).

For a grading of `X` by orthogonal projections `P_g` compatible with the product, with the column
identity `m (1 ⊗ P_g) mᴴ = σ 1` (`GradedFrobenius`) and one common unit component
(`GradedFrobeniusCut`):

* the left multiplications by the vectors of grade `g` form the grade `g` of the cut
  (`GradedFrobenius.part`); products add grades (`P_leftAction_P`, `grade_mul`) and point adjoints
  negate them (`pointAdjoint_mem_grade`);
* a Parseval frame `L_{a_k}` of a grade has `Σ a_k a_kᴴ = P_g` (`frame_sum`), hence
  `Σ L_{a_k}ᴴ L_{a_k} = σ 1` (`gram_sum`), the coisometric products of Lemma 15.16;
* `GradedFrobenius.toMatchingCutAlgebra`: these grades form a `MatchingCutAlgebra` on `X` with
  Gram scalar `σ`; on one common unit component a central element in its vacuum is a scalar
  (`GradedFrobeniusCut.toMatchingCutAlgebra_factor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

section Regular

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

/-- Inserting the left unit is additive. -/
theorem insertLeftUnit_add (a b : Matrix X Unit ℂ) :
    insertLeftUnit (a + b) = insertLeftUnit a + insertLeftUnit b := by
  ext p q
  simp only [insertLeftUnit, submatrix_apply, kroneckerMap_apply, Matrix.add_apply, add_mul]

/-- Inserting the left unit commutes with scalar multiplication. -/
theorem insertLeftUnit_smul' (c : ℂ) (a : Matrix X Unit ℂ) :
    insertLeftUnit (c • a) = c • insertLeftUnit a := by
  ext p q
  simp only [insertLeftUnit, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    mul_assoc]

/-- The Frobenius left action is additive. -/
theorem leftAction_add (a b : Matrix X Unit ℂ) :
    frobeniusLeftAction m (a + b) = frobeniusLeftAction m a + frobeniusLeftAction m b := by
  rw [frobeniusLeftAction, insertLeftUnit_add, Matrix.mul_add]
  rfl

/-- The Frobenius left action is homogeneous. -/
theorem leftAction_smul (c : ℂ) (a : Matrix X Unit ℂ) :
    frobeniusLeftAction m (c • a) = c • frobeniusLeftAction m a := by
  rw [frobeniusLeftAction, insertLeftUnit_smul', Matrix.mul_smul]
  rfl

/-- The Frobenius left action of zero is zero. -/
theorem leftAction_zero : frobeniusLeftAction m (0 : Matrix X Unit ℂ) = 0 := by
  have h := leftAction_smul (m := m) 0 (0 : Matrix X Unit ℂ)
  rw [zero_smul, zero_smul] at h
  exact h

/-- The left Frobenius action is additive over finite sums. -/
theorem leftAction_sum {κ : Type} (s : Finset κ) (a : κ → Matrix X Unit ℂ) :
    frobeniusLeftAction m (∑ k ∈ s, a k) = ∑ k ∈ s, frobeniusLeftAction m (a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact leftAction_zero
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, leftAction_add, ih]

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)

include laws in
/-- The Frobenius left action of the unit is the identity. -/
theorem leftAction_unit_one : frobeniusLeftAction m η = 1 := laws.leftUnit

include laws in
/-- **The standard form**: if the unit has squared norm `|X|`, the counit is the trace of the left
regular action (Section 15). -/
theorem std_of_unitNorm (unitNorm : (ηᴴ * η) () () = Fintype.card X) (a : Matrix X Unit ℂ) :
    (ηᴴ * a) () () = (frobeniusLeftAction m a).trace := by
  refine frobeniusUnitValue_eq_leftTrace laws conjTranspose_one (Matrix.one_mul m)
    (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])
    (Matrix.one_mul η) ?_ a (Matrix.one_mul a)
  rw [unitNorm, trace_one]

variable (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)

include laws std in
/-- **The left multiplications are isometric for the trace form**: `Tr(L_aᴴ L_b) = aᴴ b`. -/
theorem trace_leftAction_inner (a b : Matrix X Unit ℂ) :
    ((frobeniusLeftAction m a)ᴴ * frobeniusLeftAction m b).trace = (aᴴ * b) () () := by
  have e : (frobeniusLeftAction m a)ᴴ * frobeniusLeftAction m b =
      frobeniusLeftAction m ((frobeniusLeftAction m a)ᴴ * b) := by
    rw [leftAction_conjTranspose laws, ← leftAction_leftAction laws, ← leftAction_conjTranspose laws]
  rw [e, ← std, ← Matrix.mul_assoc, ← conjTranspose_mul, leftAction_unit laws]

/-- `R_b x = L_x b`. -/
theorem frobRight_mul_eq (b x : Matrix X Unit ℂ) :
    frobRight m b * x = frobeniusLeftAction m x * b :=
  (leftAction_mul_eq_frobRight_mul x b).symm

/-- `m (1 ⊗ b bᴴ) mᴴ = R_b R_bᴴ`. -/
theorem mul_kron_mul_frobRight (b : Matrix X Unit ℂ) :
    m * ((1 : Matrix X X ℂ) ⊗ₖ (b * bᴴ)) * mᴴ = frobRight m b * (frobRight m b)ᴴ := by
  ext i i'
  have hK : ∀ p q : X × X, ((1 : Matrix X X ℂ) ⊗ₖ (b * bᴴ)) p q =
      (if p.1 = q.1 then 1 else 0) * (b p.2 () * star (b q.2 ())) := by
    intro p q
    simp [kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply, conjTranspose_apply]
  have hmK : ∀ x x1 : X, (m * ((1 : Matrix X X ℂ) ⊗ₖ (b * bᴴ))) i (x, x1) =
      (∑ x3, m i (x, x3) * b x3 ()) * star (b x1 ()) := by
    intro x x1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hK, Finset.sum_mul]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun x3 _ => ?_
      simp only [ite_true]
      ring
    · intro x2 _ hx2
      refine Finset.sum_eq_zero fun x3 _ => ?_
      simp [hx2]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hmK, Matrix.mul_apply, conjTranspose_apply, frobRight, Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [star_mul']
  ring

/-- **The column sum of the right multiplications**: for `Σ_k a_k a_kᴴ = P`,
`m (1 ⊗ P) mᴴ = Σ_k R_{a_k} R_{a_k}ᴴ`. -/
theorem mul_kron_mul_eq_sum_frobRight (P : Matrix X X ℂ) {κ : Type} [Fintype κ]
    (a : κ → Matrix X Unit ℂ) (hP : ∑ k, a k * (a k)ᴴ = P) :
    m * ((1 : Matrix X X ℂ) ⊗ₖ P) * mᴴ = ∑ k, frobRight m (a k) * (frobRight m (a k))ᴴ := by
  subst hP
  have hsum : (1 : Matrix X X ℂ) ⊗ₖ (∑ k, a k * (a k)ᴴ) =
      ∑ k, (1 : Matrix X X ℂ) ⊗ₖ (a k * (a k)ᴴ) := by
    ext p q
    simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hsum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => mul_kron_mul_frobRight (a k)

include laws std in
/-- **The column applied to the unit** (Lemma 15.16): for `Σ_k a_k a_kᴴ = P`,
`m (1 ⊗ P) mᴴ η = Σ_k L_{a_k}ᴴ a_k`. -/
theorem column_unit (P : Matrix X X ℂ) {κ : Type} [Fintype κ] (a : κ → Matrix X Unit ℂ)
    (hP : ∑ k, a k * (a k)ᴴ = P) :
    m * ((1 : Matrix X X ℂ) ⊗ₖ P) * mᴴ * η = ∑ k, (frobeniusLeftAction m (a k))ᴴ * a k := by
  rw [mul_kron_mul_eq_sum_frobRight P a hP, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [frobRight_conjTranspose laws std, Matrix.mul_assoc,
    frobRight_mul_eq (frobeniusPointAdjoint m η (a k)) η, leftAction_unit_one laws, Matrix.one_mul,
    frobRight_mul_eq (a k), ← leftAction_conjTranspose laws]

end Regular

/-! ### The graded algebra on one common unit component -/

/-- **A graded standard special dagger Frobenius matrix algebra** (Lemmas 15.16 and 15.17): the unit
has squared norm `|X|`; the grades are orthogonal projections summing to `1`, multiplied by the product
(`fusion`), with the unit in grade `0`; and the column identity `m (1 ⊗ P_g) mᴴ = σ 1` with `σ > 0`. -/
structure GradedFrobenius (X G : Type) [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G]
    [DecidableEq G] where
  m : Matrix X (X × X) ℂ
  η : Matrix X Unit ℂ
  laws : SpecialDaggerFrobeniusMatrix m η 1
  unitNorm : (ηᴴ * η) () () = Fintype.card X
  P : G → Matrix X X ℂ
  P_herm : ∀ g, (P g)ᴴ = P g
  P_mul : ∀ g h, P g * P h = if g = h then P g else 0
  P_sum : ∑ g, P g = 1
  fusion : ∀ g h, P (g + h) * m * (P g ⊗ₖ P h) = m * (P g ⊗ₖ P h)
  unit_zero : P 0 * η = η
  σ : ℝ
  σ_pos : 0 < σ
  column : ∀ g, m * ((1 : Matrix X X ℂ) ⊗ₖ P g) * mᴴ = (σ : ℂ) • 1

/-- **A graded standard special dagger Frobenius matrix algebra on one common unit component**
(Lemma 15.17): a vacuum element whose left multiplication commutes with all others is a multiple of the
unit. -/
structure GradedFrobeniusCut (X G : Type) [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G]
    [DecidableEq G] extends GradedFrobenius X G where
  factor : ∀ z : Matrix X Unit ℂ, P 0 * z = z →
    (∀ a, frobeniusLeftAction m z * frobeniusLeftAction m a =
      frobeniusLeftAction m a * frobeniusLeftAction m z) → ∃ t : ℂ, z = t • η

namespace GradedFrobenius

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [DecidableEq G]
  (F : GradedFrobenius X G)

/-- The pairing with the unit is the trace of the left action. -/
theorem std (a : Matrix X Unit ℂ) : (F.ηᴴ * a) () () = (frobeniusLeftAction F.m a).trace :=
  std_of_unitNorm F.laws F.unitNorm a

/-- The grade projections are idempotent. -/
theorem P_idem (g : G) : F.P g * F.P g = F.P g := by rw [F.P_mul, ite_eq_left rfl]

/-- Grade projections for distinct grades are orthogonal. -/
theorem P_orth {g h : G} (hgh : g ≠ h) : F.P g * F.P h = 0 := by rw [F.P_mul, ite_eq_right hgh]

/-- The grade `g` of `X`: the vectors fixed by `P_g`. -/
def grade (g : G) : Submodule ℂ (Matrix X Unit ℂ) where
  carrier := {a | F.P g * a = a}
  add_mem' {a b} ha hb := by
    change F.P g * (a + b) = a + b
    rw [Matrix.mul_add, ha, hb]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_zero]
  smul_mem' c a ha := by
    change F.P g * (c • a) = c • a
    rw [Matrix.mul_smul, ha]

/-- A column lies in the grade `g` exactly when the grade projection fixes it. -/
theorem mem_grade {g : G} {a : Matrix X Unit ℂ} : a ∈ F.grade g ↔ F.P g * a = a := Iff.rfl

/-- The left multiplication as a linear map. -/
def leftLin : Matrix X Unit ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun := frobeniusLeftAction F.m
  map_add' := leftAction_add
  map_smul' := leftAction_smul

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- If `Q` fixes `a`, inserting the left unit `a` after `R` is `(Q ⊗ₖ R)` after the insertion. -/
theorem insertLeftUnit_mul_eq {Q R : Matrix X X ℂ} {a : Matrix X Unit ℂ} (ha : Q * a = a) :
    insertLeftUnit a * R = (Q ⊗ₖ R) * insertLeftUnit a := by
  ext ⟨x, y⟩ z
  have hx : ∑ x', Q x x' * a x' () = a x () := by
    have := congrFun (congrFun ha x) ()
    rwa [Matrix.mul_apply] at this
  simp only [insertLeftUnit, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id_eq]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hx, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  ring

/-- **The product moves grades**: for `a` of grade `g`, `P_{g+h} L_a P_h = L_a P_h`. -/
theorem P_leftAction_P {g : G} (h : G) {a : Matrix X Unit ℂ} (ha : a ∈ F.grade g) :
    F.P (g + h) * frobeniusLeftAction F.m a * F.P h = frobeniusLeftAction F.m a * F.P h := by
  simp only [frobeniusLeftAction, Matrix.mul_assoc]
  rw [insertLeftUnit_mul_eq (R := F.P h) (F.mem_grade.mp ha), ← Matrix.mul_assoc F.m,
    ← Matrix.mul_assoc (F.P (g + h)), ← Matrix.mul_assoc (F.P (g + h)), F.fusion]

/-- The left action of an element of grade `g` sends grade `h` into grade `g + h`. -/
theorem grade_mul {g h : G} {a b : Matrix X Unit ℂ} (ha : a ∈ F.grade g) (hb : b ∈ F.grade h) :
    frobeniusLeftAction F.m a * b ∈ F.grade (g + h) := by
  change F.P (g + h) * (frobeniusLeftAction F.m a * b) = frobeniusLeftAction F.m a * b
  conv_lhs => rw [← (F.mem_grade.mp hb)]
  conv_rhs => rw [← (F.mem_grade.mp hb)]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.P_leftAction_P h ha]

/-- The Frobenius unit has grade zero. -/
theorem unit_mem_grade : F.η ∈ F.grade 0 := F.unit_zero

/-- **The point adjoint moves the grade to its negative.** -/
theorem pointAdjoint_mem_grade {g : G} {a : Matrix X Unit ℂ} (ha : a ∈ F.grade g) :
    frobeniusPointAdjoint F.m F.η a ∈ F.grade (-g) := by
  change F.P (-g) * ((frobeniusLeftAction F.m a)ᴴ * F.η) = (frobeniusLeftAction F.m a)ᴴ * F.η
  have zero (h : G) (hh : h ≠ -g) : F.P h * ((frobeniusLeftAction F.m a)ᴴ * F.η) = 0 := by
    have hgh : g + h ≠ 0 := fun e => hh (eq_neg_of_add_eq_zero_right e)
    have e1 : F.ηᴴ * frobeniusLeftAction F.m a * F.P h = 0 := by
      rw [Matrix.mul_assoc, ← F.P_leftAction_P h ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have e2 : F.ηᴴ * F.P (g + h) = 0 := by
        rw [← F.unit_zero, conjTranspose_mul, F.P_herm, Matrix.mul_assoc, F.P_orth (Ne.symm hgh),
          Matrix.mul_zero]
      rw [e2, Matrix.zero_mul, Matrix.zero_mul]
    have e3 := congrArg conjTranspose e1
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, F.P_herm,
      conjTranspose_zero] at e3
    exact e3
  calc F.P (-g) * ((frobeniusLeftAction F.m a)ᴴ * F.η)
      = ∑ h, F.P h * ((frobeniusLeftAction F.m a)ᴴ * F.η) := by
        rw [Finset.sum_eq_single (-g)]
        · intro h _ hh; exact zero h hh
        · intro hn; exact absurd (Finset.mem_univ _) hn
    _ = (frobeniusLeftAction F.m a)ᴴ * F.η := by
        rw [← Matrix.sum_mul, F.P_sum, Matrix.one_mul]

/-! ### The matching-cut algebra -/

/-- The grade `g` of the cut: the left multiplications by the vectors of grade `g`. -/
def part (g : G) : Submodule ℂ (Matrix X X ℂ) := (F.grade g).map F.leftLin

/-- A matrix lies in the graded part `g` exactly when it is the left action of an element of grade
    `g`. -/
theorem mem_part {g : G} {M : Matrix X X ℂ} :
    M ∈ F.part g ↔ ∃ a ∈ F.grade g, frobeniusLeftAction F.m a = M :=
  Submodule.mem_map

/-- The left action of an element of grade `g` lies in the part of grade `g`. -/
theorem leftAction_mem_part {g : G} {a : Matrix X Unit ℂ} (ha : a ∈ F.grade g) :
    frobeniusLeftAction F.m a ∈ F.part g :=
  F.mem_part.mpr ⟨a, ha, rfl⟩

/-- The adjoint left action of `a` times the left action of `b` is the left action of `(left action
    of a)ᴴ b`. -/
theorem leftAction_conjTranspose_mul (a b : Matrix X Unit ℂ) :
    (frobeniusLeftAction F.m a)ᴴ * frobeniusLeftAction F.m b =
      frobeniusLeftAction F.m ((frobeniusLeftAction F.m a)ᴴ * b) := by
  rw [leftAction_conjTranspose F.laws, ← leftAction_leftAction F.laws,
    ← leftAction_conjTranspose F.laws]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- Multiplying a column by a one-by-one matrix is scalar multiplication by its entry. -/
theorem col_mul_scalar (u : Matrix X Unit ℂ) (c : Matrix Unit Unit ℂ) : u * c = c () () • u := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- Two square matrices that agree on every column are equal. -/
theorem matrix_ext_of_mul_col {M N : Matrix X X ℂ} (h : ∀ v : Matrix X Unit ℂ, M * v = N * v) :
    M = N := by
  ext i j
  have e := congrFun (congrFun (h (Matrix.of fun k _ => if k = j then 1 else 0)) i) ()
  simpa [Matrix.mul_apply] using e

/-- **A Parseval frame of a grade of the cut is a Parseval frame of the grade of `X`**:
`Σ_k a_k a_kᴴ = P_g` for `b_k = L_{a_k}`. -/
theorem frame_sum {g : G} {κ : Type} [Fintype κ] {b : κ → Matrix X X ℂ}
    (hb : IsGradeFrame (F.part g) b) (a : κ → Matrix X Unit ℂ) (ha : ∀ k, a k ∈ F.grade g)
    (hab : ∀ k, frobeniusLeftAction F.m (a k) = b k) :
    ∑ k, a k * (a k)ᴴ = F.P g := by
  apply matrix_ext_of_mul_col
  intro v
  set c := F.P g * v with hc
  have hcg : c ∈ F.grade g := by
    change F.P g * (F.P g * v) = F.P g * v
    rw [← Matrix.mul_assoc, F.P_idem]
  have hframe := hb.2 _ (F.leftAction_mem_part hcg)
  simp only [← hab, trace_leftAction_inner F.laws F.std] at hframe
  have hc' : c = ∑ k, ((a k)ᴴ * c) () () • a k := by
    have e := congrArg (· * F.η) hframe
    simp only [leftAction_unit F.laws, Matrix.sum_mul, Matrix.smul_mul] at e
    exact e
  have hak (k : κ) : (a k)ᴴ * v = (a k)ᴴ * c := by
    rw [hc, ← Matrix.mul_assoc, ← F.P_herm g, ← conjTranspose_mul, (ha k)]
  rw [Matrix.sum_mul, hc', hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc, hak, col_mul_scalar]

/-- **The Gram identity of a grade** (Lemma 15.16): for a Parseval frame `b_k = L_{a_k}` of the
grade `g`, `Σ_k b_kᴴ b_k = σ 1`. -/
theorem gram_sum {g : G} {κ : Type} [Fintype κ] {b : κ → Matrix X X ℂ}
    (hb : IsGradeFrame (F.part g) b) : ∑ k, (b k)ᴴ * b k = (F.σ : ℂ) • 1 := by
  have hex : ∀ k, ∃ a ∈ F.grade g, frobeniusLeftAction F.m a = b k :=
    fun k => F.mem_part.mp (hb.1 k)
  choose a ha hab using hex
  have hP := F.frame_sum hb a ha hab
  have hcol := column_unit F.laws F.std (F.P g) a hP
  rw [F.column g, Matrix.smul_mul, Matrix.one_mul] at hcol
  calc ∑ k, (b k)ᴴ * b k
      = ∑ k, frobeniusLeftAction F.m ((frobeniusLeftAction F.m (a k))ᴴ * a k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hab, F.leftAction_conjTranspose_mul]
    _ = frobeniusLeftAction F.m ((F.σ : ℂ) • F.η) := by rw [← leftAction_sum, hcol]
    _ = (F.σ : ℂ) • 1 := by rw [leftAction_smul, leftAction_unit_one F.laws]

/-- **The matching-cut algebra of a graded standard Frobenius algebra in its regular reading**
(Lemmas 15.16 and 15.17). -/
def toMatchingCutAlgebra : MatchingCutAlgebra where
  ι := X
  G := G
  part := F.part
  mul_mem {g h a b} ha hb := by
    obtain ⟨a', ha', rfl⟩ := F.mem_part.mp ha
    obtain ⟨b', hb', rfl⟩ := F.mem_part.mp hb
    rw [← leftAction_leftAction F.laws]
    exact F.leftAction_mem_part (F.grade_mul ha' hb')
  one_mem := by
    rw [← leftAction_unit_one F.laws]
    exact F.leftAction_mem_part F.unit_mem_grade
  star_mem {g a} ha := by
    obtain ⟨a', ha', rfl⟩ := F.mem_part.mp ha
    rw [leftAction_conjTranspose F.laws]
    exact F.leftAction_mem_part (F.pointAdjoint_mem_grade ha')
  orthogonal {g h a b} hgh ha hb := by
    obtain ⟨a', ha', rfl⟩ := F.mem_part.mp ha
    obtain ⟨b', hb', rfl⟩ := F.mem_part.mp hb
    rw [trace_leftAction_inner F.laws F.std, ← F.mem_grade.mp ha', ← F.mem_grade.mp hb',
      conjTranspose_mul, F.P_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (F.P g), F.P_orth hgh,
      Matrix.zero_mul, Matrix.mul_zero]
    rfl
  gramScalar := F.σ
  gramScalar_pos := F.σ_pos
  gram g := by
    obtain ⟨κ, hκ, b, hb⟩ := exists_gradeFrame (F.part g)
    exact ⟨κ, hκ, b, hb.1, hb.2, F.gram_sum hb⟩
/-- The graded parts of the associated matching-cut algebra are the graded parts. -/
theorem toMatchingCutAlgebra_part (g : G) : F.toMatchingCutAlgebra.part g = F.part g := rfl

end GradedFrobenius

namespace GradedFrobeniusCut

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [DecidableEq G]
  (F : GradedFrobeniusCut X G)

/-- **The matching-cut algebra of a graded standard Frobenius algebra on one common unit component**
(Lemmas 15.16 and 15.17). -/
abbrev toMatchingCutAlgebra : MatchingCutAlgebra := F.toGradedFrobenius.toMatchingCutAlgebra

/-- The graded parts of the associated matching-cut algebra are the graded parts. -/
theorem toMatchingCutAlgebra_part (g : G) : F.toMatchingCutAlgebra.part g = F.part g := rfl

end GradedFrobeniusCut

end SymPlGH.Evaluation.Odd.Fine
