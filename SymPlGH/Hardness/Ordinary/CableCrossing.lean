module

public import SymPlGH.Hardness.Ordinary.MomentModulusApprox
public import SymPlGH.Hardness.Ordinary.MomentReader
public import SymPlGH.Problem.CableAtoms

/-!
# The crossing of a base wire with an outer wire

Lemma 37.2: compressing the
two physical legs by J_E, or by J_F, gives the literal crossing
[b = b'] [l = l'] of an E-wire, or of an F-wire, with an O-wire.

The four-cycle `H(c₀, c₁) H̄(c₁, c₂) H(c₂, c₃) H̄(c₃, c₀)` with its corners
`c₁`, `c₃` led to outer classes by the code `O` and its corners `c₀`, `c₂` led
by binaries `A`, `A'` that do not see the hidden label of the corner
(`crossForm`) is `N h [l = l'] Σ_β A(·, β) A'(·, β)` over the bases `β`, with
`N = |colours| · h s 2^e` (`crossForm_eq`): the shift of Lemma 35.11 summed over
the hidden labels of both base corners (`readerCrossing_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The code `O` as a binary. -/
def oCode (u v : Fin L.order) : ℂ := if (C.label u).1 = (C.label v).1 then 1 else 0

/-- The constant of the passage: the number of colours times `h s 2^e`. -/
def crossConst : ℂ := (L.order : ℂ) * (C.h * C.s * 2 ^ C.e)

/-- **The crossing**, in the nesting of `squareGadget`: corners `c₀ … c₃`,
cycle `H(c₀, c₁) H̄(c₁, c₂) H(c₂, c₃) H̄(c₀, c₃)`, spokes `A, O, A', O`. -/
def crossForm (A A' : Fin L.order → Fin L.order → ℂ) (x : Fin 4 → Fin L.order) : ℂ :=
  ∑ c₃ : Fin L.order, (∑ c₂ : Fin L.order, (∑ c₁ : Fin L.order, (∑ c₀ : Fin L.order,
    conj (L.core c₀ c₃) * L.core c₂ c₃ * conj (L.core c₁ c₂) * L.core c₀ c₁ * A (x 0) c₀) *
      oCode C (x 1) c₁) * A' (x 2) c₂) * oCode C (x 3) c₃

/-- A binary that does not see the hidden label of its second colour. -/
def HiddenBlind (A : Fin L.order → Fin L.order → ℂ) : Prop :=
  ∀ u i p y a a', A u (colour C i p y a) = A u (colour C i p y a')

/-- A fixed hidden label. -/
def hidden0 : Fin C.h := ⟨0, by have := C.two_le_h; omega⟩

/-- The crossing form splits into the two binaries against the crossing constant times the reader
    cycle. -/
theorem crossForm_split (A A' : Fin L.order → Fin L.order → ℂ) (x : Fin 4 → Fin L.order) :
    crossForm C A A' x = ∑ c₀, ∑ c₂, A (x 0) c₀ * A' (x 2) c₂ *
      (crossConst C * readerCycle C c₀ c₂ (C.label (x 1)).1 (C.label (x 3)).1) := by
  unfold crossForm crossConst
  simp only [Finset.sum_mul]
  rw [SymPlGH.Drawn.sum4_perm]
  refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₂ _ => ?_
  rw [← sum_modCycle C c₀ c₂ (x 1) (x 3), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₃ _ => ?_
  simp only [codeO, oCode, modCycle, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    core_symm' c₃ c₀]
  by_cases h1 : (C.label (x 1)).1 = (C.label c₁).1
  · by_cases h3 : (C.label (x 3)).1 = (C.label c₃).1
    · simp only [h1, h3, ite_true]; ring
    · simp only [h3, ite_false, mul_zero, zero_mul]
  · simp only [h1, ite_false, mul_zero, zero_mul]

/-- **The crossing value**: the code `O` across, the binaries `A`, `A'`
joined through a common base. -/
theorem crossForm_eq (A A' : Fin L.order → Fin L.order → ℂ) (hA : HiddenBlind C A)
    (hA' : HiddenBlind C A') (x : Fin 4 → Fin L.order) :
    crossForm C A A' x = crossConst C * C.h * oCode C (x 1) (x 3) *
      ∑ i, ∑ p, ∑ y, A (x 0) (colour C i p y (hidden0 C)) * A' (x 2) (colour C i p y (hidden0 C)) := by
  rw [crossForm_split]
  have hc : ∀ c₀ c₂ : Fin L.order, A (x 0) c₀ * A' (x 2) c₂ *
      (crossConst C * readerCycle C c₀ c₂ (C.label (x 1)).1 (C.label (x 3)).1) =
      crossConst C * (A (x 0) c₀ * A' (x 2) c₂ * readerCycle C c₀ c₂ (C.label (x 1)).1 (C.label (x 3)).1) :=
    fun _ _ => by ring
  simp only [hc, ← Finset.mul_sum]
  rw [mul_assoc, mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have e : ∀ G : Fin L.order → Fin L.order → ℂ, ∑ c₀, ∑ c₂, G c₀ c₂ =
      ∑ i, ∑ p, ∑ y, ∑ a, ∑ i', ∑ p', ∑ y', ∑ a', G (colour C i p y a) (colour C i' p' y' a') := by
    intro G
    rw [sum_label C]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    rw [sum_label C]
  rw [e]
  -- pull the base-blind factors out of the hidden sums
  have blind : ∀ i p y a i' p' y' a', A (x 0) (colour C i p y a) * A' (x 2) (colour C i' p' y' a') *
      readerCycle C (colour C i p y a) (colour C i' p' y' a') (C.label (x 1)).1 (C.label (x 3)).1 =
      A (x 0) (colour C i p y (hidden0 C)) * A' (x 2) (colour C i' p' y' (hidden0 C)) *
        readerCycle C (colour C i p y a) (colour C i' p' y' a') (C.label (x 1)).1 (C.label (x 3)).1 := by
    intro i p y a i' p' y' a'
    rw [hA _ i p y a (hidden0 C), hA' _ i' p' y' a' (hidden0 C)]
  simp only [blind]
  have inner : ∀ i p y, ∑ a, ∑ i', ∑ p', ∑ y', ∑ a',
      A (x 0) (colour C i p y (hidden0 C)) * A' (x 2) (colour C i' p' y' (hidden0 C)) *
        readerCycle C (colour C i p y a) (colour C i' p' y' a') (C.label (x 1)).1 (C.label (x 3)).1 =
      C.h * oCode C (x 1) (x 3) * (A (x 0) (colour C i p y (hidden0 C)) * A' (x 2) (colour C i p y (hidden0 C))) := by
    intro i p y
    have swap : ∑ a, ∑ i', ∑ p', ∑ y', ∑ a',
        A (x 0) (colour C i p y (hidden0 C)) * A' (x 2) (colour C i' p' y' (hidden0 C)) *
          readerCycle C (colour C i p y a) (colour C i' p' y' a') (C.label (x 1)).1 (C.label (x 3)).1 =
        ∑ i', ∑ p', ∑ y', A (x 0) (colour C i p y (hidden0 C)) * A' (x 2) (colour C i' p' y' (hidden0 C)) *
          (C.h * readerCrossing C i p y i' p' y' (C.label (x 1)).1 (C.label (x 3)).1) := by
      unfold readerCrossing
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [← mul_assoc (C.h : ℂ), mul_inv_cancel₀ (h_ne_zero C), one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    rw [swap]
    simp only [readerCrossing_eq]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single p, Finset.sum_eq_single y]
    · simp only [true_and, oCode]
      split_ifs <;> ring
    · intro y' _ hy; simp [Ne.symm hy]
    · simp
    · intro p' _ hp
      refine Finset.sum_eq_zero fun y' _ => ?_
      simp [Ne.symm hp]
    · simp
    · intro i' _ hi
      refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun y' _ => ?_
      simp [Ne.symm hi]
    · simp
  have reorg : (∑ i, ∑ p, ∑ y, ∑ a, ∑ i', ∑ p', ∑ y', ∑ a',
      A (x 0) (colour C i p y (hidden0 C)) * A' (x 2) (colour C i' p' y' (hidden0 C)) *
        readerCycle C (colour C i p y a) (colour C i' p' y' a') (C.label (x 1)).1 (C.label (x 3)).1) =
      ∑ i, ∑ p, ∑ y, C.h * oCode C (x 1) (x 3) *
        (A (x 0) (colour C i p y (hidden0 C)) * A' (x 2) (colour C i p y (hidden0 C))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => inner i p y
  rw [reorg]
  simp only [← Finset.mul_sum]
  ring

end SymPlGH.Hardness.Ordinary.Moments
