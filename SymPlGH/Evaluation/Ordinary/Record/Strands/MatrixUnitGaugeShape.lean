module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LegPositions
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreGauge

/-!
# Operators at a position of a word in a gauge of the fibre

See Lemma 17.27. In a gauge of the regular fibre the tensor maps are
conjugated by the unitaries of the tensor words and the blockwise products of the unitaries of the factors, so the
relative tensor product of conjugated blocks, conjugated back by the latter, is the relative tensor product of the
blocks (`sum_conj_relKron`). Hence the operator at a position of a word with blocks conjugated by the unitaries of the
letters is, in the gauge, the operator in the fibre conjugated by the unitary of the word (`shapeAt_gauge`), and a
fibre map commuting with operators at positions, or acting alike with two of them on one side, does so in the gauge
after its conjugation by the unitaries of its words (`shapeAt_comm_gauge`, `shapeAt_out_gauge`,
`shapeAt_in_gauge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary LabelProp
open scoped Kronecker BigOperators

section GaugeShape

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

/-- **Blocks conjugated by the unitaries of the factors, read back through the gauge of the relative tensor
product**, are the blocks. -/
theorem sum_conj_relKron {X Y : Word L} (A : ∀ a b, Matrix (R.Idx X a b) (R.Idx X a b) ℂ)
    (B : ∀ a b, Matrix (R.Idx Y a b) (R.Idx Y a b) ℂ) (a c : J₀) :
    (gg.sum X Y a c)ᴴ * relKron P.fibre (fun a b => gg.U X a b * A a b * (gg.U X a b)ᴴ)
        (fun a b => gg.U Y a b * B a b * (gg.U Y a b)ᴴ) a c * gg.sum X Y a c = relKron P.fibre A B a c := by
  rw [FibreGauge.sum_conjTranspose]
  unfold relKron FibreGauge.sum
  rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
  congr 1
  funext b
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  have hX : (gg.U X a b)ᴴ * (gg.U X a b * A a b * (gg.U X a b)ᴴ) * gg.U X a b = A a b := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gg.U X a b)ᴴ, (gg.U_unitary X a b).1, Matrix.one_mul, Matrix.mul_one]
  have hY : (gg.U Y b c)ᴴ * (gg.U Y b c * B b c * (gg.U Y b c)ᴴ) * gg.U Y b c = B b c := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gg.U Y b c)ᴴ, (gg.U_unitary Y b c).1, Matrix.one_mul, Matrix.mul_one]
  rw [hX, hY]

variable {n : ℕ} (σ : Fin n → L)

/-- **The operator at a position of a word in a gauge**, its blocks on the letter conjugated by the unitaries of the
letter, is the operator in the fibre conjugated by the unitary of the word. -/
theorem shapeAt_gauge (H : ∀ x : Fin n, ∀ a b : J₀, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) :
    ∀ (u : List (Fin n)) (m : ℕ) (a c : J₀),
      shapeAt (P.gauge gg).fibre σ
          (fun x a b => gg.U (.letter (σ x)) a b * H x a b * (gg.U (.letter (σ x)) a b)ᴴ) u m a c =
        gg.U (ofList σ u) a c * shapeAt P.fibre σ H u m a c * (gg.U (ofList σ u) a c)ᴴ
  | [], _, a, c => by
    show (1 : Matrix (R.Idx .empty a c) (R.Idx .empty a c) ℂ) = gg.U .empty a c * 1 * (gg.U .empty a c)ᴴ
    simp [gg.U_empty]
  | x :: u, 0, a, c => by
    have hone : (fun a b => (1 : Matrix (R.Idx (ofList σ u) a b) (R.Idx (ofList σ u) a b) ℂ)) =
        fun a b => gg.U (ofList σ u) a b * 1 * (gg.U (ofList σ u) a b)ᴴ := by
      funext a b
      rw [Matrix.mul_one, (gg.U_unitary (ofList σ u) a b).2]
    show gg.U (.tensor (.letter (σ x)) (ofList σ u)) a c * R.J (.letter (σ x)) (ofList σ u) a c *
          (gg.sum (.letter (σ x)) (ofList σ u) a c)ᴴ *
        relKron P.fibre (fun a b => gg.U (.letter (σ x)) a b * H x a b * (gg.U (.letter (σ x)) a b)ᴴ)
          (fun a b => (1 : Matrix (R.Idx (ofList σ u) a b) (R.Idx (ofList σ u) a b) ℂ)) a c *
        (gg.U (.tensor (.letter (σ x)) (ofList σ u)) a c * R.J (.letter (σ x)) (ofList σ u) a c *
          (gg.sum (.letter (σ x)) (ofList σ u) a c)ᴴ)ᴴ =
      gg.U (.tensor (.letter (σ x)) (ofList σ u)) a c *
        (R.J (.letter (σ x)) (ofList σ u) a c * relKron P.fibre (H x)
          (fun a b => (1 : Matrix (R.Idx (ofList σ u) a b) (R.Idx (ofList σ u) a b) ℂ)) a c *
          (R.J (.letter (σ x)) (ofList σ u) a c)ᴴ) *
        (gg.U (.tensor (.letter (σ x)) (ofList σ u)) a c)ᴴ
    rw [← sum_conj_relKron P gg (H x) (fun _ _ => 1) a c, hone]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  | x :: u, m + 1, a, c => by
    have hone : (fun a b => (1 : Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)) =
        fun a b => gg.U (.letter (σ x)) a b * 1 * (gg.U (.letter (σ x)) a b)ᴴ := by
      funext a b
      rw [Matrix.mul_one, (gg.U_unitary (.letter (σ x)) a b).2]
    have ih : shapeAt (P.gauge gg).fibre σ
        (fun x a b => gg.U (.letter (σ x)) a b * H x a b * (gg.U (.letter (σ x)) a b)ᴴ) u m =
        fun a c => gg.U (ofList σ u) a c * shapeAt P.fibre σ H u m a c * (gg.U (ofList σ u) a c)ᴴ := by
      funext a c
      exact shapeAt_gauge H u m a c
    show gg.U (.tensor (.letter (σ x)) (ofList σ u)) a c * R.J (.letter (σ x)) (ofList σ u) a c *
          (gg.sum (.letter (σ x)) (ofList σ u) a c)ᴴ *
        relKron P.fibre (fun a b => (1 : Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ))
          (shapeAt (P.gauge gg).fibre σ
            (fun x a b => gg.U (.letter (σ x)) a b * H x a b * (gg.U (.letter (σ x)) a b)ᴴ) u m) a c *
        (gg.U (.tensor (.letter (σ x)) (ofList σ u)) a c * R.J (.letter (σ x)) (ofList σ u) a c *
          (gg.sum (.letter (σ x)) (ofList σ u) a c)ᴴ)ᴴ =
      gg.U (.tensor (.letter (σ x)) (ofList σ u)) a c *
        (R.J (.letter (σ x)) (ofList σ u) a c *
          relKron P.fibre (fun a b => (1 : Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ))
            (shapeAt P.fibre σ H u m) a c * (R.J (.letter (σ x)) (ofList σ u) a c)ᴴ) *
        (gg.U (.tensor (.letter (σ x)) (ofList σ u)) a c)ᴴ
    rw [ih, ← sum_conj_relKron P gg (fun _ _ => 1) (shapeAt P.fibre σ H u m) a c, hone]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

variable {wo wi : List (Fin n)} (a c : J₀)
  (H H' : ∀ x : Fin n, ∀ a b : J₀, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
  (Ψ : Matrix (R.Idx (ofList σ wo) a c) (R.Idx (ofList σ wi) a c) ℂ)

/-- **A fibre map commuting with operators at positions commutes in the gauge** with the conjugated operators, after
its conjugation by the unitaries of its words. -/
theorem shapeAt_comm_gauge (m m' : ℕ)
    (h : shapeAt P.fibre σ H wo m a c * Ψ = Ψ * shapeAt P.fibre σ H' wi m' a c) :
    shapeAt (P.gauge gg).fibre σ (fun x a b => gg.U (.letter (σ x)) a b * H x a b * (gg.U (.letter (σ x)) a b)ᴴ)
        wo m a c * (gg.U (ofList σ wo) a c * Ψ * (gg.U (ofList σ wi) a c)ᴴ) =
      (gg.U (ofList σ wo) a c * Ψ * (gg.U (ofList σ wi) a c)ᴴ) *
        shapeAt (P.gauge gg).fibre σ (fun x a b => gg.U (.letter (σ x)) a b * H' x a b * (gg.U (.letter (σ x)) a b)ᴴ)
          wi m' a c := by
  rw [shapeAt_gauge P gg σ H, shapeAt_gauge P gg σ H']
  calc gg.U (ofList σ wo) a c * shapeAt P.fibre σ H wo m a c * (gg.U (ofList σ wo) a c)ᴴ *
        (gg.U (ofList σ wo) a c * Ψ * (gg.U (ofList σ wi) a c)ᴴ) =
      gg.U (ofList σ wo) a c * (shapeAt P.fibre σ H wo m a c * Ψ) * (gg.U (ofList σ wi) a c)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (gg.U (ofList σ wo) a c)ᴴ, (gg.U_unitary (ofList σ wo) a c).1, Matrix.one_mul]
    _ = gg.U (ofList σ wo) a c * (Ψ * shapeAt P.fibre σ H' wi m' a c) * (gg.U (ofList σ wi) a c)ᴴ := by rw [h]
    _ = (gg.U (ofList σ wo) a c * Ψ * (gg.U (ofList σ wi) a c)ᴴ) *
        (gg.U (ofList σ wi) a c * shapeAt P.fibre σ H' wi m' a c * (gg.U (ofList σ wi) a c)ᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (gg.U (ofList σ wi) a c)ᴴ, (gg.U_unitary (ofList σ wi) a c).1, Matrix.one_mul]

/-- **Two operators at positions of the output acting alike on a fibre map act alike in the gauge** on its
conjugation by the unitaries of its words. -/
theorem shapeAt_out_gauge (m m' : ℕ)
    (h : shapeAt P.fibre σ H wo m a c * Ψ = shapeAt P.fibre σ H' wo m' a c * Ψ) :
    shapeAt (P.gauge gg).fibre σ (fun x a b => gg.U (.letter (σ x)) a b * H x a b * (gg.U (.letter (σ x)) a b)ᴴ)
        wo m a c * (gg.U (ofList σ wo) a c * Ψ * (gg.U (ofList σ wi) a c)ᴴ) =
      shapeAt (P.gauge gg).fibre σ (fun x a b => gg.U (.letter (σ x)) a b * H' x a b * (gg.U (.letter (σ x)) a b)ᴴ)
        wo m' a c * (gg.U (ofList σ wo) a c * Ψ * (gg.U (ofList σ wi) a c)ᴴ) := by
  rw [shapeAt_gauge P gg σ H, shapeAt_gauge P gg σ H']
  have key : ∀ S : Matrix (R.Idx (ofList σ wo) a c) (R.Idx (ofList σ wo) a c) ℂ,
      gg.U (ofList σ wo) a c * S * (gg.U (ofList σ wo) a c)ᴴ *
          (gg.U (ofList σ wo) a c * Ψ * (gg.U (ofList σ wi) a c)ᴴ) =
        gg.U (ofList σ wo) a c * (S * Ψ) * (gg.U (ofList σ wi) a c)ᴴ := fun S => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gg.U (ofList σ wo) a c)ᴴ, (gg.U_unitary (ofList σ wo) a c).1, Matrix.one_mul]
  rw [key, key, h]

/-- **Two operators at positions of the input acting alike after a fibre map act alike in the gauge** after its
conjugation by the unitaries of its words. -/
theorem shapeAt_in_gauge (m m' : ℕ)
    (h : Ψ * shapeAt P.fibre σ H wi m a c = Ψ * shapeAt P.fibre σ H' wi m' a c) :
    (gg.U (ofList σ wo) a c * Ψ * (gg.U (ofList σ wi) a c)ᴴ) *
        shapeAt (P.gauge gg).fibre σ (fun x a b => gg.U (.letter (σ x)) a b * H x a b * (gg.U (.letter (σ x)) a b)ᴴ)
          wi m a c =
      (gg.U (ofList σ wo) a c * Ψ * (gg.U (ofList σ wi) a c)ᴴ) *
        shapeAt (P.gauge gg).fibre σ (fun x a b => gg.U (.letter (σ x)) a b * H' x a b * (gg.U (.letter (σ x)) a b)ᴴ)
          wi m' a c := by
  rw [shapeAt_gauge P gg σ H, shapeAt_gauge P gg σ H']
  have key : ∀ S : Matrix (R.Idx (ofList σ wi) a c) (R.Idx (ofList σ wi) a c) ℂ,
      (gg.U (ofList σ wo) a c * Ψ * (gg.U (ofList σ wi) a c)ᴴ) *
          (gg.U (ofList σ wi) a c * S * (gg.U (ofList σ wi) a c)ᴴ) =
        gg.U (ofList σ wo) a c * (Ψ * S) * (gg.U (ofList σ wi) a c)ᴴ := fun S => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gg.U (ofList σ wi) a c)ᴴ, (gg.U_unitary (ofList σ wi) a c).1, Matrix.one_mul]
  rw [key, key, h]

end GaugeShape

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
