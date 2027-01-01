module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.SlotParTotal
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronLetterGauge

/-!
# The parity operator of a word in Kronecker coordinates

See Lemmas 17.16 and 17.27 (every generated map is even and the tensor maps multiply the signs).

A parity of the coordinates of the letters whose parity operators, read through the letter columns, are those of a
grading of the fibres of the letters, gives on the Kronecker coordinates of a list the operator by position whose
fibre blocks are the parity operators of a grading of the fibres of the words, when the tensor maps join the gradings
of a letter and of the rest of the list to that of the whole list (`kronAt_conj_gradFam`). In a gauge given on the
letters they do so when the tensor maps of the fibre are even for the product grading and the gauge of each letter
carries its grading to the given one (`ofLetters_J_grading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix BigOperators Kronecker

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

section Words

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}

/-- **The parity operator by position of the coordinates of a list, on the fibre at a pair of outer labels, is the
parity operator of a grading of the fibre of its word**, when the parity operators of the letters read through the
letter columns are those of a grading of the fibres of the letters (`hΓ`), the tensor maps join the grading of a letter
and that of the word of the rest of a list to that of the word of the list (`hJ`) and the empty word is even. -/
theorem kronAt_conj_gradFam (Γ : ∀ x : Fin n, Fin (pdim Φ σ x) → ZMod 2)
    (pL : ∀ (x : Fin n) (a b : J₀), Φ.Idx (.letter (σ x)) a b → ZMod 2)
    (pW : ∀ (W : Word L) (a b : J₀), Φ.Idx W a b → ZMod 2)
    (hΓ : ∀ x a b, (letterCol Φ σ x a b)ᴴ * gradingOp (Γ x) * letterCol Φ σ x a b = gradingOp (pL x a b))
    (hJ : ∀ (x : Fin n) (u : List (Fin n)) (a c : J₀),
      Φ.J (.letter (σ x)) (ofList σ u) a c *
          relKron Φ (fun a b => gradingOp (pL x a b)) (fun b c => gradingOp (pW (ofList σ u) b c)) a c *
          (Φ.J (.letter (σ x)) (ofList σ u) a c)ᴴ =
        gradingOp (pW (ofList σ (x :: u)) a c))
    (hE : ∀ a c s, pW .empty a c s = 0) :
    ∀ (u : List (Fin n)) (a c : J₀),
      (kronAt Φ σ u a c)ᴴ * posOp u (gradFam Γ) * kronAt Φ σ u a c = gradingOp (pW (ofList σ u) a c) := by
  intro u
  induction u with
  | nil =>
    intro a c
    show (kronAt Φ σ [] a c)ᴴ * (1 : Matrix (WordIdx (pdim Φ σ) []) (WordIdx (pdim Φ σ) []) ℂ) *
      kronAt Φ σ [] a c = gradingOp (pW .empty a c)
    rw [Matrix.mul_one, LabelProp.kronAt_gram]
    have h0 : pW .empty a c = fun _ => 0 := funext (hE a c)
    rw [h0]
    simp only [gradingOp, SymPlGH.Algebra.Super.sgn_zero, Matrix.diagonal_one]
  | cons x u ih =>
    intro a c
    have hR : ∀ s s', gradingOp (Γ x) s s' ≠ 0 →
        LabelProp.coordLabels Φ σ x s = LabelProp.coordLabels Φ σ x s' := by
      intro s s' h
      by_cases e : s = s'
      · rw [e]
      · exact absurd (Matrix.diagonal_apply_ne _ e) h
    show (kronAt Φ σ (x :: u) a c)ᴴ * (gradingOp (Γ x) ⊗ₖ posOp u (gradFam Γ)) * kronAt Φ σ (x :: u) a c = _
    rw [kronAt_cons_conj Φ σ x u _ hR _ a c]
    have e1 : (fun a b => (letterCol Φ σ x a b)ᴴ * gradingOp (Γ x) * letterCol Φ σ x a b) =
        fun a b => gradingOp (pL x a b) := funext fun a => funext fun b => hΓ x a b
    have e2 : (fun b c => (kronAt Φ σ u b c)ᴴ * posOp u (gradFam Γ) * kronAt Φ σ u b c) =
        fun b c => gradingOp (pW (ofList σ u) b c) := funext fun b => funext fun c => ih b c
    rw [e1, e2]
    exact hJ x u a c

end Words

section Gauge

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader)
  (V : ∀ (x : L) (a b : J₀), Matrix (R.Idx (.letter x) a b) (R.Idx (.letter x) a b) ℂ)
  (hV : ∀ x a b, (V x a b)ᴴ * V x a b = 1 ∧ V x a b * (V x a b)ᴴ = 1)
  {n : ℕ} (σ : Fin n → L)

/-- **In a gauge given on the letters the tensor maps join the grading of a letter carried by its gauge and the
grading of the word of a list to the grading of the word of the longer list**, when the tensor maps of the fibre are
even for the product grading. -/
theorem ofLetters_J_grading (p : ∀ (W : Word L) (a b : J₀), R.Idx W a b → ZMod 2)
    (pL : ∀ (x : Fin n) (a b : J₀), R.Idx (.letter (σ x)) a b → ZMod 2)
    (hpj : ∀ (X Y : Word L) (a c : J₀),
      R.J X Y a c * gradingOp (sumPar R p X Y a c) = gradingOp (p (.tensor X Y) a c) * R.J X Y a c)
    (hVp : ∀ x a b, V (σ x) a b * gradingOp (p (.letter (σ x)) a b) * (V (σ x) a b)ᴴ = gradingOp (pL x a b))
    (x : Fin n) (u : List (Fin n)) (a c : J₀) :
    (P.gauge (FibreGauge.ofLetters R V hV)).fibre.J (.letter (σ x)) (ofList σ u) a c *
        relKron (P.gauge (FibreGauge.ofLetters R V hV)).fibre (fun a b => gradingOp (pL x a b))
          (fun b c => gradingOp (p (ofList σ u) b c)) a c *
        ((P.gauge (FibreGauge.ofLetters R V hV)).fibre.J (.letter (σ x)) (ofList σ u) a c)ᴴ =
      gradingOp (p (ofList σ (x :: u)) a c) := by
  have hL : ∀ b, (V (σ x) a b)ᴴ * gradingOp (pL x a b) * V (σ x) a b = gradingOp (p (.letter (σ x)) a b) := by
    intro b
    rw [← hVp x a b]
    simp only [Matrix.mul_assoc]
    rw [(hV (σ x) a b).1, Matrix.mul_one, ← Matrix.mul_assoc, (hV (σ x) a b).1, Matrix.one_mul]
  have hsum : (FibreGauge.sum (FibreGauge.ofLetters R V hV) (.letter (σ x)) (ofList σ u) a c)ᴴ *
      relKron (P.gauge (FibreGauge.ofLetters R V hV)).fibre (fun a b => gradingOp (pL x a b))
        (fun b c => gradingOp (p (ofList σ u) b c)) a c *
      FibreGauge.sum (FibreGauge.ofLetters R V hV) (.letter (σ x)) (ofList σ u) a c =
        gradingOp (sumPar R p (.letter (σ x)) (ofList σ u) a c) := by
    rw [gradingOp_sumPar, FibreGauge.sum_conjTranspose]
    unfold FibreGauge.sum relKron
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    congr 1
    funext b
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    show ((V (σ x) a b)ᴴ * gradingOp (pL x a b) * V (σ x) a b) ⊗ₖ
        ((letterU R V (ofList σ u) b c)ᴴ * gradingOp (p (ofList σ u) b c) * letterU R V (ofList σ u) b c) = _
    rw [letterU_ofList V σ u b c, hL b, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hJ : (P.gauge (FibreGauge.ofLetters R V hV)).fibre.J (.letter (σ x)) (ofList σ u) a c =
      R.J (.letter (σ x)) (ofList σ u) a c *
        (FibreGauge.sum (FibreGauge.ofLetters R V hV) (.letter (σ x)) (ofList σ u) a c)ᴴ := by
    show (FibreGauge.ofLetters R V hV).U (.tensor (.letter (σ x)) (ofList σ u)) a c *
        R.J (.letter (σ x)) (ofList σ u) a c *
        (FibreGauge.sum (FibreGauge.ofLetters R V hV) (.letter (σ x)) (ofList σ u) a c)ᴴ = _
    rw [show (FibreGauge.ofLetters R V hV).U (.tensor (.letter (σ x)) (ofList σ u)) a c = 1 from rfl,
      Matrix.one_mul]
  rw [hJ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc R.J (.letter (σ x)) (ofList σ u) a c *
        (FibreGauge.sum (FibreGauge.ofLetters R V hV) (.letter (σ x)) (ofList σ u) a c)ᴴ *
        relKron (P.gauge (FibreGauge.ofLetters R V hV)).fibre (fun a b => gradingOp (pL x a b))
          (fun b c => gradingOp (p (ofList σ u) b c)) a c *
        (FibreGauge.sum (FibreGauge.ofLetters R V hV) (.letter (σ x)) (ofList σ u) a c *
          (R.J (.letter (σ x)) (ofList σ u) a c)ᴴ) =
      R.J (.letter (σ x)) (ofList σ u) a c *
        ((FibreGauge.sum (FibreGauge.ofLetters R V hV) (.letter (σ x)) (ofList σ u) a c)ᴴ *
        relKron (P.gauge (FibreGauge.ofLetters R V hV)).fibre (fun a b => gradingOp (pL x a b))
          (fun b c => gradingOp (p (ofList σ u) b c)) a c *
        FibreGauge.sum (FibreGauge.ofLetters R V hV) (.letter (σ x)) (ofList σ u) a c) *
        (R.J (.letter (σ x)) (ofList σ u) a c)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = gradingOp (p (ofList σ (x :: u)) a c) := by
        rw [hsum, hpj, Matrix.mul_assoc, (R.j_unitary _ _ a c).2, Matrix.mul_one]

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
