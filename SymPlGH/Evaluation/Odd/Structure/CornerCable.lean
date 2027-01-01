module

public import SymPlGH.Evaluation.Odd.Structure.FineTransposedPassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cable of the corner passage on two generating subalgebras (Lemma 15.16)

Lemma 15.16 (`c^S` equals the cable of `c`, transported by `U`: both are natural for composition, both are `R_L`
on `j_L(D_L)` and the restriction of `S` to the functions on `S` on the diagonal `G_L(η ⊗ C^S)`, and these two maximal
abelian subalgebras of `End(Y)` generate `End(Y)`).

For the label-transposed masked passage `c~` and its cable `ĉ~` through `End(Y)`:

* `blockSum_mul_blockSum`: for a magic passage, `∑_(h,y') c(x,h)(a,y') c(y',h)(b,y) = [a = b][x = y]`;
* `cable_family_of_leftSquare`: a left square of a magic passage with action `J` and twist `R` gives the
  cable on the family `J`: `ĉ(a ⊗ J(l)) = ∑ R(i,b)(a,l) J(i) ⊗ e_b`;
* `MaskedDoubleHadamardForm.cable_diagonal`: on the diagonal matrix units, the cable of a charged fine
  crossing with a unimodular state is the source crossing of the reference block (no phase);
* `SupportFinePalette.cornerCable_family`: at the fine palette of a support pair, the cable of `c~` on
  the transposed fine end inclusion `j_L(l)ᵀ` is `R_L`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {Y D D' : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] [Fintype D']
  [DecidableEq D'] {c : Matrix (Y × D) (D × Y) ℂ}

/-- The contraction of two blocks of a magic passage through a common output label. -/
theorem blockSum_mul_blockSum (hc : CheckerboardBlockProjections c) (x y : Y) (a b : D) :
    ∑ h, ∑ y', c (x, h) (a, y') * c (y', h) (b, y) = if a = b ∧ x = y then 1 else 0 := by
  have e : ∀ h, ∑ y', c (x, h) (a, y') * c (y', h) (b, y) =
      (passageBlock c h a * passageBlock c h b) x y := fun h => by
    simp only [Matrix.mul_apply, passageBlock]
  simp only [e, hc.rowProduct]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, true_and]
    rw [← Matrix.sum_apply, hc.columnSum, Matrix.one_apply]
  · simp [hab]

/-- **The cable on the family of a left square** (Lemma 15.16): if a magic passage `c` satisfies
`c (I ⊗ act) = (act ⊗ I)(I ⊗ c)(R ⊗ I)` for `act(l ⊗ y) = J(l) y`, its cable through `End(Y)` maps
`a ⊗ J(l)` to `∑_(i,b) R(i,b)(a,l) J(i) ⊗ e_b`. -/
theorem cable_family_of_leftSquare (hc : CheckerboardBlockProjections c) (J : Matrix (Y × Y) D' ℂ)
    (R : Matrix (D' × D) (D × D') ℂ)
    (hL : ∀ (x : Y) (z d : D) (l : D') (t : Y), ∑ s, c (x, z) (d, s) * J (s, t) l =
      ∑ i, ∑ a, ∑ x', J (x, x') i * c (x', z) (a, t) * R (i, a) (d, l))
    (x y : Y) (b a : D) (l : D') :
    ∑ x', ∑ y', reverseEndPassage (checkerboardMatePassage c) ((x, y), b) (a, (x', y')) * J (x', y') l =
      ∑ i, J (x, y) i * R (i, b) (a, l) := by
  let Jm : D' → Matrix Y Y ℂ := fun l => Matrix.of fun s t => J (s, t) l
  have hLm : ∀ z d l, passageBlock c z d * Jm l =
      ∑ i, ∑ a', R (i, a') (d, l) • (Jm i * passageBlock c z a') := by
    intro z d l
    ext x t
    have h := hL x z d l t
    simp only [Matrix.mul_apply, passageBlock, Jm, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul] at h ⊢
    rw [h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have lhs : ∑ x', ∑ y', reverseEndPassage (checkerboardMatePassage c) ((x, y), b) (a, (x', y')) *
      J (x', y') l = (∑ h, passageBlock c h a * Jm l * passageBlock c h b) x y := by
    simp only [endCable_apply, Matrix.sum_apply, Matrix.mul_apply, passageBlock, Jm, Matrix.of_apply,
      Finset.sum_mul]
    refine Finset.sum_comm.trans ?_
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have mid : ∑ h, passageBlock c h a * Jm l * passageBlock c h b = ∑ i, R (i, b) (a, l) • Jm i := by
    simp only [hLm, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc, hc.rowProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b]
    · rw [← Finset.smul_sum, ← Matrix.mul_sum]
      simp only [ite_true, hc.columnSum, Matrix.mul_one]
    · intro a' _ ha
      exact Finset.sum_eq_zero fun h _ => by simp [ha]
    · simp
  rw [lhs, mid]
  simp [Jm, Matrix.sum_apply, mul_comm]

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

/-- **The cable of a charged fine crossing on the diagonal matrix units** (Lemma 15.16): for a unimodular state, the
cable maps the
diagonal unit `E_ss` to the diagonal with entries the source crossing of the reference block; the
phases of the state cancel. -/
theorem MaskedDoubleHadamardForm.cable_diagonal {C : MaskedHadamardClassNumbering H S}
    (F : MaskedDoubleHadamardForm C) (w : S → ℂ) (unit : ∀ s, star (w s) * w s = 1) (u v : S) (j k s : S) :
    ∑ h, F.chargedFineCrossing w (u, h) (k, s) * F.chargedFineCrossing w (s, h) (j, v) =
      if u = v then checkerboardSourceCrossing (F.columnFactor C.referenceClass)ᵀ (u, j) (k, s) else 0 := by
  set A := F.columnFactor C.referenceClass with hAdef
  have hA := F.columnHadamard C.referenceClass
  have um : ∀ x y, A x y * star (A x y) = 1 := fun x y => Unitary.mul_star_self_of_mem (hA.apply_mem x y)
  have orth := hA.conjTranspose_mul
  have col : ∀ u v : S, ∑ h, star (A h u) * A h v = if u = v then (Fintype.card S : ℂ) else 0 := by
    intro u v
    have e := congrFun (congrFun orth u) v
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] at e
    exact e
  have hn : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨u⟩).ne'
  simp only [F.chargedFineCrossing_entry, checkerboardSourceCrossing, Matrix.of_apply,
    checkerboardEncoderPhase_apply, transpose_apply, ← hAdef]
  have term : ∀ h, w u * ((Fintype.card S : ℂ)⁻¹ * (A k u * star (A k s)) * star (A h u * star (A h s))) *
      star (w s) * (w s * ((Fintype.card S : ℂ)⁻¹ * (A j s * star (A j v)) * star (A h s * star (A h v))) *
      star (w v)) = ((Fintype.card S : ℂ)⁻¹ * (Fintype.card S : ℂ)⁻¹ * (w u * star (w v)) *
        (A k u * star (A k s) * (A j s * star (A j v)))) * (star (A h u) * A h v) := by
    intro h
    have e1 := um h s
    have e2 := unit s
    simp only [star_mul', star_star]
    linear_combination ((Fintype.card S : ℂ)⁻¹ * (Fintype.card S : ℂ)⁻¹ * (w u * star (w v)) *
      (A k u * star (A k s) * (A j s * star (A j v))) * (star (A h u) * A h v) *
      (A h s * star (A h s))) * e2 +
      ((Fintype.card S : ℂ)⁻¹ * (Fintype.card S : ℂ)⁻¹ * (w u * star (w v)) *
      (A k u * star (A k s) * (A j s * star (A j v))) * (star (A h u) * A h v)) * e1
  rw [Finset.sum_congr rfl fun h _ => term h, ← Finset.mul_sum, col]
  by_cases huv : u = v
  · subst huv
    have eu : w u * star (w u) = 1 := by rw [mul_comm]; exact unit u
    simp only [ite_true, eu, star_mul', star_star]
    field_simp
  · simp [huv]

/-- **The cable of the corner passage on the transposed fine algebra is `R_L`** (Lemma 15.16): at the fine palette of a
support pair, the cable of
`c~ = chargedFineCrossing (star w)` maps `a ⊗ j_L(l)ᵀ` to `∑_(i,b) R_L(i,b)(a,l) j_L(i)ᵀ ⊗ e_b`. -/
theorem SupportFinePalette.cornerCable_family {T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let ct := FR.chargedFineCrossing (star w)
    let V := FR.referenceSourceEndInclusion
    let RL := restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c))
    ∀ (x y : S) (b a l : S), ∑ x', ∑ y', reverseEndPassage (checkerboardMatePassage ct) ((x, y), b) (a, (x', y')) *
        familyTranspose V (x', y') l = ∑ i, familyTranspose V (x, y) i * RL (i, b) (a, l) := by
  intro w c ct V RL x y b a l
  have flat (s : S) : star ((star w) s) * (star w) s = 1 := by
    have h : star (w s) * w s = 1 := by
      apply X.unitR
      apply (CR.maskClass _).mp
      rw [Equiv.apply_symm_apply]
    simp only [Pi.star_apply, star_star]
    rw [mul_comm]; exact h
  exact cable_family_of_leftSquare (FR.chargedFineCrossing_blocks (star w) flat) (familyTranspose V) RL
    (X.transposedSquares CR FR).2 x y b a l

end SymPlGH.TwoSorted
