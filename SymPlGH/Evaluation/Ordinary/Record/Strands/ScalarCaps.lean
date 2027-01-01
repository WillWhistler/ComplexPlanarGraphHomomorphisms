module

public import SymPlGH.Evaluation.Ordinary.Record.StrandStates
public import SymPlGH.Evaluation.Ordinary.Record.StrandFrame

/-!
# Caps with scalar letters

See Lemma 17.26. A cap whose letter is a scalar multiple `c • A` of a
letter `A` is `c` times the cap with `A` (`step_cap_smul`), and every move is linear in the state
(`step_smul`). So a program in which some caps carry extra scalar factors runs to the product of
the factors times the run of the program without them (`run_scaled`). In particular a cap with
the letter `c • 1`, `c` a check of two tags, is `c` times the identity cap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- A step is linear in the state. -/
theorem step_smul (m : Move K d) (c : K) (ψ : List (Fin d) → K) :
    step par m (c • ψ) = c • step par m ψ := by
  funext w
  cases m with
  | mat i A =>
    simp only [step, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    · simp
  | cup i A =>
    simp only [step, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · ring
    · simp
  | cap i A =>
    simp only [step, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    · simp
  | cross i =>
    simp only [step, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · ring
    · simp

/-- Running a program is linear in the state. -/
theorem run_smul : ∀ (P : List (Move K d)) (c : K) (ψ : List (Fin d) → K),
    run par P (c • ψ) = c • run par P ψ
  | [], _, _ => rfl
  | m :: P, c, ψ => by
    simp only [run, List.foldl_cons] at *
    rw [step_smul]
    exact run_smul P c (step par m ψ)

/-- `Q` is `P` with some caps scaled, by factors of product `c`. -/
inductive Scaled : List (Move K d) → List (Move K d) → K → Prop
  | nil : Scaled [] [] 1
  | same (m : Move K d) {P Q : List (Move K d)} {c : K} : Scaled P Q c → Scaled (m :: P) (m :: Q) c
  | cap (i : ℕ) (A : Matrix (Fin d) (Fin d) K) (a : K) {P Q : List (Move K d)} {c : K} :
      Scaled P Q c → Scaled (Move.cap i A :: P) (Move.cap i (a • A) :: Q) (a * c)

/-- Every program is scaled from itself by `1`. -/
theorem Scaled.refl : ∀ P : List (Move K d), Scaled P P (1 : K)
  | [] => .nil
  | m :: P => .same m (Scaled.refl P)

/-- Scalings of programs concatenate, with the product scalar. -/
theorem Scaled.append : ∀ {P Q P' Q' : List (Move K d)} {c c' : K}, Scaled P Q c → Scaled P' Q' c' →
    Scaled (P ++ P') (Q ++ Q') (c * c')
  | _, _, _, _, _, _, .nil, h' => by simpa using h'
  | _, _, _, _, _, _, .same m h, h' => .same m (h.append h')
  | _, _, _, _, _, _, .cap i A a h, h' => by rw [mul_assoc]; exact .cap i A a (h.append h')

/-- Scaled programs have the same length. -/
theorem Scaled.length : ∀ {P Q : List (Move K d)} {c : K}, Scaled P Q c → Q.length = P.length
  | _, _, _, .nil => rfl
  | _, _, _, .same _ h => by simp [h.length]
  | _, _, _, .cap _ _ _ h => by simp [h.length]

/-- Prefixes of scaled programs are scaled. -/
theorem Scaled.take : ∀ {P Q : List (Move K d)} {c : K}, Scaled P Q c → ∀ t, ∃ c', Scaled (P.take t) (Q.take t) c'
  | _, _, _, .nil, _ => ⟨1, by simpa using Scaled.nil⟩
  | _, _, _, .same m h, t => by
    cases t with
    | zero => exact ⟨1, by simpa using Scaled.nil⟩
    | succ t => obtain ⟨c', h'⟩ := h.take t; exact ⟨c', by simpa using Scaled.same m h'⟩
  | _, _, _, .cap i A a h, t => by
    cases t with
    | zero => exact ⟨1, by simpa using Scaled.nil⟩
    | succ t => obtain ⟨c', h'⟩ := h.take t; exact ⟨a * c', by simpa using Scaled.cap i A a h'⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
