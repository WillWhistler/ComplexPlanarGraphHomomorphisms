module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradeGauge
public import SymPlGH.Evaluation.Ordinary.Record.Coherence

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Kronecker coordinates in a gauge given on the letters

The frames are chosen separately at each pair of labels, by choosing an orthonormal block basis
(Lemma 17.27). A gauge given on the letters (`FibreGauge.ofLetters`) is the identity on the words of lists of letters,
so the tensor structure of the gauged fibre is the old one after the gauge of the first letter. The Kronecker
embedding of a list in the gauged fibre is the old one followed by the Kronecker product of the gauges of its
letters, each read on the total fibre of its letter (`totV`, `wordV`, `kron_ofLetters`, `kronAt_ofLetters`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Matrix Kronecker BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader)
  (V : ∀ (x : L) (a b : J₀), Matrix (R.Idx (.letter x) a b) (R.Idx (.letter x) a b) ℂ)
  (hV : ∀ x a b, (V x a b)ᴴ * V x a b = 1 ∧ V x a b * (V x a b)ᴴ = 1)
  {n : ℕ} (σ : Fin n → L)

/-- **The gauge of a letter on its total fibre**: the gauges at all pairs of labels, read on the coordinates of the
letter. -/
def totV (x : Fin n) : Matrix (Fin (pdim P.fibre σ x)) (Fin (pdim P.fibre σ x)) ℂ :=
  (BD fun a b => V (σ x) a b).submatrix (totEquiv P.fibre σ x).symm (totEquiv P.fibre σ x).symm

/-- **The gauge of a list of letters in Kronecker coordinates**: the Kronecker product of the gauges of its
letters. -/
def wordV : ∀ w : List (Fin n), Matrix (WordIdx (pdim P.fibre σ) w) (WordIdx (pdim P.fibre σ) w) ℂ
  | [] => 1
  | x :: w => totV P V σ x ⊗ₖ wordV w

/-- The gauge given on the letters is the identity on the word of a list. -/
theorem letterU_ofList (w : List (Fin n)) (a b : J₀) : letterU R V (ofList σ w) a b = 1 := by
  cases w <;> rfl

/-- The gauge of a letter on its total fibre, at a coordinate and a letter column. -/
theorem totV_letterCol (x : Fin n) (a b : J₀) (p : TotW P.fibre (.letter (σ x)))
    (i : R.Idx (.letter (σ x)) a b) :
    ∑ i₁, letterCol P.fibre σ x a b (totEquiv P.fibre σ x p) i₁ * V (σ x) a b i₁ i =
      totV P V σ x (totEquiv P.fibre σ x p) (totEquiv P.fibre σ x ⟨(a, b), i⟩) := by
  classical
  obtain ⟨⟨a', b'⟩, i'⟩ := p
  simp only [totV, Matrix.submatrix_apply, Equiv.symm_apply_apply, letterCol, ite_mul, one_mul, zero_mul]
  by_cases h : (a', b') = (a, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [Finset.sum_eq_single i']
    · simp [BD, blockDiagonal'_apply_eq]
    · intro i₁ _ hi
      exact ite_eq_right fun e =>
        hi (eq_of_heq (Sigma.mk.inj_iff.mp ((totEquiv P.fibre σ x).injective e)).2).symm
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [BD]
      rw [blockDiagonal'_apply_ne _ _ _ h]
    · intro i₁ _
      exact ite_eq_right fun e => h (Sigma.mk.inj_iff.mp ((totEquiv P.fibre σ x).injective e)).1

/-- The relative columns of a list in the gauged fibre, after the gauge of the relative tensor product, are the
old relative columns after the gauge of the first letter and the gauge of the rest. -/
theorem kronRel_ofLetters (x : Fin n) (w : List (Fin n))
    (ih : kron (P.gauge (FibreGauge.ofLetters R V hV)).fibre σ w = wordV P V σ w * kron P.fibre σ w) :
    kronRel (P.gauge (FibreGauge.ofLetters R V hV)).fibre σ x w *
        BD (fun a c => (FibreGauge.ofLetters R V hV).sum (.letter (σ x)) (ofList σ w) a c) =
      (totV P V σ x ⊗ₖ wordV P V σ w) * kronRel P.fibre σ x w := by
  classical
  have hU : ∀ (W : Word L) (a b : J₀), (FibreGauge.ofLetters R V hV).U W a b = letterU R V W a b :=
    fun _ _ _ => rfl
  have hR : ∀ (p : TotW P.fibre (.letter (σ x))) (s : WordIdx (pdim P.fibre σ) w) (a c b : J₀)
      (i : R.Idx (.letter (σ x)) a b) (y : R.Idx (ofList σ w) b c),
      ((totV P V σ x ⊗ₖ wordV P V σ w) * kronRel P.fibre σ x w) (totEquiv P.fibre σ x p, s)
        ⟨(a, c), b, i, y⟩ = totV P V σ x (totEquiv P.fibre σ x p) (totEquiv P.fibre σ x ⟨(a, b), i⟩) *
          (wordV P V σ w * kron P.fibre σ w) s ⟨(b, c), y⟩ := by
    intro p s a c b i y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [kroneckerMap_apply, kronRel, Matrix.of_apply, letterCol, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (totEquiv P.fibre σ x ⟨(a, b), i⟩)]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  ext ⟨t, s⟩ ⟨⟨a, c⟩, b, i, y⟩
  obtain ⟨p, rfl⟩ := (totEquiv P.fibre σ x).surjective t
  refine Eq.trans ?_ (hR p s a c b i y).symm
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (a, c)]
  rotate_left
  · intro q _ hq
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [BD]
    rw [blockDiagonal'_apply_ne _ _ _ hq, mul_zero]
  · simp
  simp only [BD, blockDiagonal'_apply_eq, FibreGauge.sum]
  rw [Fintype.sum_sigma, Finset.sum_eq_single b]
  rotate_left
  · intro b' _ hb
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [blockDiagonal'_apply_ne _ _ _ hb, mul_zero]
  · simp
  simp only [blockDiagonal'_apply_eq, Fintype.sum_prod_type, kroneckerMap_apply, kronRel, Matrix.of_apply, hU,
    letterU_ofList, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [ih, ← totV_letterCol P V σ x a b p i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  show letterCol P.fibre σ x a b (totEquiv P.fibre σ x p) i₁ * (wordV P V σ w * kron P.fibre σ w) s ⟨(b, c), y⟩ *
    V (σ x) a b i₁ i = _
  ring

/-- **The Kronecker embedding of a list in a gauge given on the letters** is the old one followed by the Kronecker
product of the gauges of the letters. -/
theorem kron_ofLetters : ∀ w : List (Fin n),
    kron (P.gauge (FibreGauge.ofLetters R V hV)).fibre σ w = wordV P V σ w * kron P.fibre σ w
  | [] => (Matrix.one_mul _).symm
  | x :: w => by
    have hJ : (BD fun a c => (P.gauge (FibreGauge.ofLetters R V hV)).fibre.J (.letter (σ x)) (ofList σ w) a c)ᴴ =
        BD (fun a c => (FibreGauge.ofLetters R V hV).sum (.letter (σ x)) (ofList σ w) a c) *
          (BD fun a c => P.fibre.J (.letter (σ x)) (ofList σ w) a c)ᴴ := by
      simp only [BD]
      rw [blockDiagonal'_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
      congr 1
      funext q
      show (letterU R V (.tensor (.letter (σ x)) (ofList σ w)) q.1 q.2 * R.J _ _ q.1 q.2 *
        ((FibreGauge.ofLetters R V hV).sum _ _ q.1 q.2)ᴴ)ᴴ = _
      simp [letterU, Matrix.conjTranspose_mul]
    rw [kron_cons, kron_cons, hJ, ← Matrix.mul_assoc, kronRel_ofLetters P V hV σ x w (kron_ofLetters w)]
    exact Matrix.mul_assoc _ _ _

/-- **The Kronecker embedding at fixed labels in a gauge given on the letters.** -/
theorem kronAt_ofLetters (w : List (Fin n)) (a c : J₀) :
    kronAt (P.gauge (FibreGauge.ofLetters R V hV)).fibre σ w a c = wordV P V σ w * kronAt P.fibre σ w a c := by
  ext s y
  show kron (P.gauge (FibreGauge.ofLetters R V hV)).fibre σ w s ⟨(a, c), y⟩ = _
  rw [kron_ofLetters P V hV σ w]
  rfl

/-- **A row of the gauge of a letter on its total fibre** is the row of its gauge at the labels of the row. -/
theorem sum_totV_mul (y : Fin n) (a b : J₀) (j : R.Idx (.letter (σ y)) a b) (f : Fin (pdim P.fibre σ y) → ℂ) :
    ∑ t, totV P V σ y (totEquiv P.fibre σ y ⟨(a, b), j⟩) t * f t =
      ∑ i, V (σ y) a b j i * f (totEquiv P.fibre σ y ⟨(a, b), i⟩) := by
  classical
  rw [← Equiv.sum_comp (totEquiv P.fibre σ y)]
  simp only [totV, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (a, b)]
  · simp only [BD, blockDiagonal'_apply_eq]
  · intro q _ hq
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [BD]
    rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hq), zero_mul]
  · simp

/-- **A matrix conjugated by the gauges of two letters on their total fibres**, at coordinates at given labels, is
its block at these labels conjugated by the gauges there. -/
theorem totV_conj_apply (y y' : Fin n) (K : Matrix (Fin (pdim P.fibre σ y)) (Fin (pdim P.fibre σ y')) ℂ)
    (a b a' b' : J₀) (j : R.Idx (.letter (σ y)) a b) (j' : R.Idx (.letter (σ y')) a' b') :
    (totV P V σ y * K * (totV P V σ y')ᵀ) (totEquiv P.fibre σ y ⟨(a, b), j⟩) (totEquiv P.fibre σ y' ⟨(a', b'), j'⟩) =
      (V (σ y) a b * Matrix.of (fun i i' => K (totEquiv P.fibre σ y ⟨(a, b), i⟩)
        (totEquiv P.fibre σ y' ⟨(a', b'), i'⟩)) * (V (σ y') a' b')ᵀ) j j' := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp_rw [mul_comm _ (totV P V σ y' _ _)]
  rw [sum_totV_mul P V σ y' a' b' j']
  simp_rw [mul_comm _ (V (σ y') a' b' j' _)]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [sum_totV_mul P V σ y a b j]

end SymPlGH.Evaluation.Ordinary.TypedRecord
