module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameBridge

/-!
# The frame relation of a one-letter atom on the fibre of its letter

A reader is a single controlled tensor with columns given by these operators (Lemma 17.27), with the unit
constraints of `J` (Lemma 17.16).

The fibre of the one-letter word `[x]` at `(a, c)` is identified with the fibre of the letter `x` at
`(a, c)` through `J` and the unit point (`oneIso`, a unitary). Read through this identification, the
frame of the word along the path `(a, c)` on its fibre is the frame of the letter composed with the
Kronecker column of the letter (`wordFrame_one`). The frame relation of an atom with one input and
one output letter then reduces to an identity on the fibre of the letter: the letter kernel applied
to the frame of the letter is the frame applied to the block read on the letter, where the law
admits the pair of labels, and zero otherwise (`frame_one_of_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Odd.Record
open Matrix

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)


/-- **The fibre of a one-letter word is the fibre of its letter**: `J` composed with the unit point at
the right label. -/
def oneRel (x : Fin n) (a c : J₀) :
    Matrix (RelIdx Φ (.letter (σ x)) .empty a c) (Φ.Idx (.letter (σ x)) a c) ℂ :=
  relMat Φ (X := .letter (σ x)) (Y := .empty) (a := a) (c := c) c (fun _ => (1 : ℂ))

/-- The matrix identifying the fibre of the one-letter word with the fibre of its letter. -/
def oneIso (x : Fin n) (a c : J₀) : Matrix (Φ.Idx (ofList σ [x]) a c) (Φ.Idx (.letter (σ x)) a c) ℂ :=
  Φ.J (.letter (σ x)) .empty a c * oneRel Φ σ x a c

variable {dS : Fin n → ℕ} {W : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (pdim Φ σ x)) ℂ}

/-- The frame relation of a one-letter atom, entrywise. -/
theorem oneRel_apply (x : Fin n) (a b c : J₀) (i₀ : Φ.Idx (.letter (σ x)) a b) (e : Φ.Idx .empty b c)
    (i : Φ.Idx (.letter (σ x)) a c) :
    oneRel Φ σ x a c (⟨b, i₀, e⟩ : RelIdx Φ (.letter (σ x)) .empty a c) i =
      if h : b = c then (if h ▸ i₀ = i then 1 else 0) else 0 := rfl

/-- The frame relation of a one-letter atom on the diagonal. -/
theorem oneRel_apply_self (x : Fin n) (a c : J₀) (i₀ i : Φ.Idx (.letter (σ x)) a c) (e : Φ.Idx .empty c c) :
    oneRel Φ σ x a c (⟨c, i₀, e⟩ : RelIdx Φ (.letter (σ x)) .empty a c) i = if i₀ = i then 1 else 0 := by
  simp [oneRel, relMat]

/-- The Kronecker columns of a one-letter word are the letter columns read through `oneRel`. -/
theorem kronRel_one (x : Fin n) (a c : J₀) :
    (Matrix.of fun s (r : RelIdx Φ (.letter (σ x)) (ofList σ []) a c) => kronRel Φ σ x [] s ⟨(a, c), r⟩) =
      Matrix.of fun (s : Fin (pdim Φ σ x) × Unit) r => (letterCol Φ σ x a c * (oneRel Φ σ x a c)ᴴ) s.1 r := by
  classical
  ext s ⟨b, i₀, e⟩
  obtain rfl : b = c := unit_eq_of_idx Φ e
  simp only [Matrix.of_apply, kronRel, Matrix.mul_apply, Matrix.conjTranspose_apply, oneRel_apply_self]
  rw [Finset.sum_eq_single i₀]
  · simp [kron]
  · intro i _ hi
    simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- **The frame of a one-letter word along a path, on the fibre of the word**, is the frame of the
letter on its Kronecker columns, read through `oneIso`. -/
theorem wordFrame_one (x : Fin n) (p : Path J₀ [x]) :
    wordFrame W [x] p * kronAt Φ σ [x] (p 0) (p (Fin.last 1)) =
      Matrix.of fun (j : Fin (dS x) × Unit) y =>
        ((W x (p 0) (p (Fin.last 1)) * letterCol Φ σ x (p 0) (p (Fin.last 1))) *
          (oneIso Φ σ x (p 0) (p (Fin.last 1)))ᴴ) j.1 y := by
  classical
  rw [kronAt_cons, kronRel_one, oneIso, Matrix.conjTranspose_mul]
  have hw : ∀ (j : Fin (dS x) × Unit) (t : Fin (pdim Φ σ x)) (u : Unit), wordFrame W [x] p j (t, u) =
      W x (p 0) (p (Fin.last 1)) j.1 t := by
    intro j t u
    show W x (p 0) (p (Fin.succ 0)) j.1 t * (1 : Matrix Unit Unit ℂ) j.2 u = _
    simp
  have h1 : wordFrame W [x] p * (Matrix.of fun (s : Fin (pdim Φ σ x) × Unit) r =>
      (letterCol Φ σ x (p 0) (p (Fin.last 1)) * (oneRel Φ σ x (p 0) (p (Fin.last 1)))ᴴ) s.1 r) =
      Matrix.of fun (j : Fin (dS x) × Unit) r => (W x (p 0) (p (Fin.last 1)) *
        (letterCol Φ σ x (p 0) (p (Fin.last 1)) * (oneRel Φ σ x (p 0) (p (Fin.last 1)))ᴴ)) j.1 r := by
    ext j r
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique, hw]
  have h2 : ∀ {R Y : Type} [Fintype R] (M : Matrix (Fin (dS x)) R ℂ) (N : Matrix R Y ℂ),
      (Matrix.of fun (j : Fin (dS x) × Unit) r => M j.1 r) * N = Matrix.of fun j y => (M * N) j.1 y := by
    intro R Y _ M N
    ext j y
    simp [Matrix.mul_apply]
  rw [← Matrix.mul_assoc, h1, h2]
  simp only [Matrix.mul_assoc]

/-- The frame relation of a one-letter atom is a coisometry. -/
theorem oneRel_mul_conjTranspose (x : Fin n) (a c : J₀) :
    oneRel Φ σ x a c * (oneRel Φ σ x a c)ᴴ = 1 := by
  classical
  ext ⟨b, i₀, e⟩ ⟨b', i₀', e'⟩
  obtain rfl : b = c := unit_eq_of_idx Φ e
  obtain rfl : b' = b := unit_eq_of_idx Φ e'
  have he : e' = e := (unit_subsingleton Φ b' b').elim _ _
  subst he
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, oneRel_apply_self, Matrix.one_apply]
  by_cases h : i₀ = i₀'
  · subst h
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [Ne.symm hi]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · have hne : (⟨b', i₀, e'⟩ : RelIdx Φ (.letter (σ x)) .empty a b') ≠ ⟨b', i₀', e'⟩ := by
      intro hq
      exact h (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : i₀ = i
    · subst h1; simp [show ¬ i₀' = i₀ from fun e => h e.symm]
    · simp [h1]

/-- **The identification of the fibre of a one-letter word with the fibre of its letter is a
co-isometry.** -/
theorem oneIso_mul_conjTranspose (x : Fin n) (a c : J₀) : oneIso Φ σ x a c * (oneIso Φ σ x a c)ᴴ = 1 := by
  rw [oneIso, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (oneRel Φ σ x a c),
    oneRel_mul_conjTranspose, Matrix.one_mul]
  exact (Φ.j_unitary _ _ a c).2

/-- On a one-letter word the Kronecker embedding at the labels of a path is onto the tuples fitting
the path. -/
theorem kronAt_one_mul_conjTranspose (x : Fin n) (p : Path J₀ [x]) :
    kronAt Φ σ [x] (p 0) (p (Fin.last 1)) * (kronAt Φ σ [x] (p 0) (p (Fin.last 1)))ᴴ = fitDiag Φ σ [x] p := by
  classical
  rw [kronAt_mul_conjTranspose, fitDiag]
  congr 1
  funext s
  have hiff : (∃ p' : Path J₀ [x], p' 0 = p 0 ∧ p' (Fin.last _) = p (Fin.last 1) ∧ LabelsFit Φ σ [x] p' s) ↔
      LabelsFit Φ σ [x] p s := by
    constructor
    · rintro ⟨p', h0, h1, hf⟩
      have : p' = p := by
        funext i
        fin_cases i
        · exact h0
        · exact h1
      exact this ▸ hf
    · intro h; exact ⟨p, rfl, rfl, h⟩
  simp only [hiff]

/-- The component of the path of a one-letter word is the whole fibre. -/
theorem pathComponent_one (x : Fin n) (p : Path J₀ [x]) :
    (kronAt Φ σ [x] (p 0) (p (Fin.last 1)))ᴴ * fitDiag Φ σ [x] p * kronAt Φ σ [x] (p 0) (p (Fin.last 1)) = 1 := by
  rw [← kronAt_one_mul_conjTranspose]
  have hg := kronAt_gram Φ σ [x] (p 0) (p (Fin.last 1))
  calc _ = ((kronAt Φ σ [x] (p 0) (p (Fin.last 1)))ᴴ * kronAt Φ σ [x] (p 0) (p (Fin.last 1))) *
        ((kronAt Φ σ [x] (p 0) (p (Fin.last 1)))ᴴ * kronAt Φ σ [x] (p 0) (p (Fin.last 1))) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [hg]
    _ = 1 := Matrix.mul_one 1

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
