module

public import SymPlGH.Hardness.Sorted.PolynomialsNet
public import SymPlGH.Hardness.Sorted.CyclesQP

/-!
# (Lemma 27.14): the value of a network with one constraint

Lemma 27.14, the pairing of `Q` with a frame drawing (for a member `D_j` of the
sequence of frame drawings tending to `P` of Lemma 27.13, the same gluing to its conjugate mirror is used). In a
network with one constraint `A`, the condition at the variables is bit by bit, so the value at any
parameters `y` is the pairing of `A` with the tied product of the one-bit partition functions of the
frame (`frameFn`): for a set `S` of legs, the sum over one-bit labellings of the links with leg bits
`S` and even parity at every variable of the product of the parameters of the labelled links
(`eval_Z_unit`). With the scalar consequence, a normalized constraint and its product form have the
same pairing with these tied products (`pairing_frameFn`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open MvPolynomial
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {e : ℕ} {G : Type} {group : Fin e → G}
variable {Lk V : Type} [Fintype Lk]

/-- An `if` with a true condition takes its first branch. -/
theorem ite_pos_of {α : Type} {p : Prop} {_ : Decidable p} (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

/-- An `if` with a false condition takes its second branch. -/
theorem ite_neg_of {α : Type} {p : Prop} {_ : Decidable p} (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

namespace Net

variable (N : Net Lk Unit V)

/-- Even parity at every variable of a one-bit labelling. -/
def BitOK (ε : Lk → Bool) : Prop :=
  ∀ v : V, Even (∑ a, N.endCount v a * (if ε a then 1 else 0))

/-- **The one-bit partition function of the frame** of a network with one
constraint, with leg bits `S`, at the parameters of group `g`. -/
def frameFn (y : Lk × G → ℂ) (g : G) (S : Finset (Fin (N.ar ()))) : ℂ :=
  ∑ ε : Lk → Bool, if (∀ k, ε (N.leg () k) = decide (k ∈ S)) ∧ N.BitOK ε then
    ∏ a, (if ε a then y (a, g) else 1) else 0

/-- A labelling is admissible exactly when each of its bit layers is. -/
theorem varOK_iff_bitOK (η : Lk → Cube e) : N.VarOK η ↔ ∀ i, N.BitOK fun a => η a i := by
  unfold VarOK BitOK
  exact forall_comm

/-- **The value of a one-constraint network** is the pairing of the
constraint with the tied product of the one-bit frame functions. -/
theorem eval_Z_unit (A : (Fin (N.ar ()) → Cube e) → ℂ) (y : Lk × G → ℂ) :
    eval y (N.Z group fun _ => A) =
      ∑ α, A α * ∏ i, N.frameFn y (group i) (legSet α i) := by
  -- the right side, expanded over one-bit labellings of every bit
  have hR : ∀ α : Fin (N.ar ()) → Cube e, A α * ∏ i, N.frameFn y (group i) (legSet α i) =
      ∑ E : Fin e → Lk → Bool, if (∀ i, (∀ k, E i (N.leg () k) = α k i) ∧ N.BitOK (E i)) then
        A α * ∏ i, ∏ a, (if E i a then y (a, group i) else 1) else 0 := by
    intro α
    simp only [frameFn]
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    have hleg : ∀ i, (∀ k, E i (N.leg () k) = decide (k ∈ legSet α i)) ↔
        (∀ k, E i (N.leg () k) = α k i) := fun i => by
      simp [legSet]
    by_cases h : ∀ i, (∀ k, E i (N.leg () k) = α k i) ∧ N.BitOK (E i)
    · rw [ite_pos_of h]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ite_pos_of ⟨(hleg i).mpr (h i).1, (h i).2⟩]
    · rw [ite_neg_of h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      exact ite_neg_of (fun hc => hi ((hleg i).mp hc.1) hc.2) _ _
  simp only [hR]
  rw [Finset.sum_comm]
  -- the left side over labellings
  unfold Z
  rw [map_sum]
  simp only [eval_monomial_deg]
  refine Finset.sum_nbij' (fun η i a => η a i) (fun E a i => E i a)
    (fun _ _ => by convert Finset.mem_univ _) (fun _ _ => by convert Finset.mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) fun η _ => ?_
  rw [Finset.sum_eq_single (fun k => η (N.leg () k))]
  · simp only [wt, varOK_iff_bitOK, Fintype.prod_unique]
    by_cases h : ∀ i, N.BitOK fun a => η a i
    · rw [ite_pos_of h, ite_pos_of fun i => ⟨fun _ => trivial, h i⟩, Finset.prod_comm]
      rfl
    · rw [ite_neg_of h, ite_neg_of fun h' => h fun i => (h' i).2, zero_mul]
  · intro α _ hα
    exact ite_neg_of (fun h => hα (funext fun k => funext fun i => ((h i).1 k).symm)) _ _
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **(Lemma 27.14), the pairing with a frame.** If a one-constraint network
over a normalized constraint factorizes, the constraint and its product
form have the same pairing with the tied product of the one-bit frame
functions, at all parameters. -/
theorem pairing_frameFn [Fintype V] {A : (Fin (N.ar ()) → Cube e) → ℂ} (hA : NormalFn group (N.ar ()) A)
    (F : N.Factorization group fun _ => A)
    (F₁ : (oneNet (N.ar ())).Factorization group fun _ => A) (y : Lk × G → ℂ) :
    ∑ α, A α * tiedProd group (fun g => N.frameFn y g.1) α =
      ∑ α, prodFn F₁ α * tiedProd group (fun g => N.frameFn y g.1) α := by
  have h := congrArg (eval y) (F.Z_eq_prodFn (fun _ => hA) (fun _ => F₁))
  rw [eval_Z_unit] at h
  have h2 := N.eval_Z_unit (group := group) (prodFn F₁) y
  exact h.trans h2

end Net

end SymPlGH.Hardness.Sorted.Cycles
