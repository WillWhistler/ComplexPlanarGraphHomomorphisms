module

public import SymPlGH.Core.FiveRailControl

/-!
# The nested cup for two probe types

The ordered five-strand crossing applies the original exchange
on the first two rails and its genuine adjoint on the last
two. Reflection and unitarity transport the nested cup to the
reversed probe order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {P Q X : Type*} [DecidableEq P] [DecidableEq Q] [DecidableEq X]

omit [DecidableEq P] [DecidableEq Q] in
/-- The two exterior crossings of the five-rail word. -/
def fiveRailSwitch (C : Matrix (Q×P) (P×Q) ℂ) :
    Matrix (FiveRail Q P X) (FiveRail P Q X) ℂ :=
  C ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ)

omit [DecidableEq P] [DecidableEq Q] in
/-- The five-rail switch at `(a, b)` is `C a.1 b.1` times `star (C b.2.2 a.2.2)` when the middle
    rails of `a` and `b` agree, and `0` otherwise. -/
theorem fiveRailSwitch_apply (C : Matrix (Q×P) (P×Q) ℂ)
    (a : FiveRail Q P X) (b : FiveRail P Q X) :
    fiveRailSwitch C a b =
      C a.1 b.1 * ((if a.2.1 = b.2.1 then 1 else 0) * star (C b.2.2 a.2.2)) := by
  obtain ⟨⟨a₁,a₂⟩,a₃,a₄⟩ := a
  obtain ⟨⟨b₁,b₂⟩,b₃,b₄⟩ := b
  rfl

omit [DecidableEq P] [DecidableEq Q] in
/-- Turning the outer crossing gives the same two adjoint
crossings in the reversed typed order. -/
theorem fiveRailSwitch_adjoint (C : Matrix (Q×P) (P×Q) ℂ) :
    (fiveRailSwitch (X := X) C)ᴴ = fiveRailSwitch Cᴴ := by
  simp only [fiveRailSwitch,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose]

omit [DecidableEq X] in
/-- The nested probe cups place the same two labels in reversed
order on the far side of the host point. -/
def fiveRailCup (ξ : X → ℂ) : FiveRail P Q X → ℂ :=
  fun a => if a.2.2 = a.1.swap then ξ a.2.1 else 0

omit [DecidableEq X] in
/-- The five-rail cup of a nonzero vector is nonzero. -/
theorem fiveRailCup_ne_zero [Nonempty P] [Nonempty Q] (ξ : X → ℂ) (live : ξ ≠ 0) :
    fiveRailCup (P := P) (Q := Q) ξ ≠ 0 := by
  intro h
  apply live
  funext x
  let p : P := Classical.choice inferInstance
  let q : Q := Classical.choice inferInstance
  simpa only [fiveRailCup,Prod.swap_prod_mk,ite_true,Pi.zero_apply] using congrFun h ((p,q),(x,(q,p)))

variable [Fintype P] [Fintype Q] [Fintype X]

/-- The whole five-rail exchange is a unitary between the two
ordered contours. -/
theorem fiveRailSwitch_unitary (C : Matrix (Q×P) (P×Q) ℂ)
    (iso : Cᴴ*C=1) (coiso : C*Cᴴ=1) :
    (fiveRailSwitch (X := X) C)ᴴ * fiveRailSwitch (X := X) C = 1 ∧
      fiveRailSwitch (X := X) C * (fiveRailSwitch (X := X) C)ᴴ = 1 := by
  rw [fiveRailSwitch_adjoint]
  simp only [fiveRailSwitch,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_kronecker_mul,iso,coiso,Matrix.one_mul,Matrix.one_kronecker_one,and_self]

omit [DecidableEq X] in
/-- The anchored controlled projection fixes the nested cup
with that same transparent point. -/
theorem fiveRailControl_fixes_cup (S : Matrix (X×Q) (Q×X) ℂ)
    (ξ : X → ℂ) (transparent : ∀ a, passageBlock S a a *ᵥ ξ = ξ) :
    fiveRailControl (P := P) S *ᵥ fiveRailCup ξ = fiveRailCup ξ := by
  funext ⟨p,x,q⟩
  let B : Matrix (FiveRail P Q X) Unit ℂ := Matrix.of fun a _ => fiveRailCup ξ a
  change (fiveRailControl (P := P) S * B) (p,x,q) () = _
  rw [fiveRailControl_mul_apply]
  by_cases same : q = p.swap
  · subst q
    simp only [B,Matrix.of_apply,fiveRailCup,ite_true]
    exact congrFun (transparent p.2) x
  · simp only [B,Matrix.of_apply,fiveRailCup,same,ite_false,mul_zero,Finset.sum_const_zero]

/-- The exchange of the outer probe pairs transports the
nested cup by reflection and the unitary row resolution. -/
theorem fiveRailSwitch_fixes_cup (C : Matrix (Q×P) (P×Q) ℂ)
    (coiso : C*Cᴴ=1) (reflect : ∀ (p : Q×P) (q : P×Q), C p q = C q.swap p.swap)
    (ξ : X → ℂ) :
    fiveRailSwitch C *ᵥ fiveRailCup ξ = fiveRailCup ξ := by
  funext ⟨p,x,q⟩
  have h : ∑ a : P×Q, C p a * star (C q.swap a) = if p = q.swap then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
      using congrFun (congrFun coiso p) q.swap
  calc
    _ = ∑ a : P×Q, C p a * (star (C a.swap q) * ξ x) := by
      rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type,Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single a.swap]
        · simp only [fiveRailSwitch_apply,fiveRailCup,ite_true,one_mul]
          ring
        · intro b _ off
          simp only [fiveRailCup,off,ite_false,mul_zero]
        · simp
      · intro y _ off
        apply Finset.sum_eq_zero
        intro b _
        simp only [fiveRailSwitch_apply,Ne.symm off,ite_false,zero_mul,mul_zero]
      · simp
    _ = (if p = q.swap then 1 else 0) * ξ x := by
      have move (a : P×Q) : C a.swap q = C q.swap a := by
        rw [reflect a.swap q,Prod.swap_swap]
      simp only [move,← mul_assoc,← Finset.sum_mul,h]
    _ = _ := by
      have swap : p = q.swap ↔ q = p.swap := by
        constructor <;> intro equal
        · rw [equal,Prod.swap_swap]
        · rw [equal,Prod.swap_swap]
      rw [fiveRailCup]
      simp only [swap,ite_mul,one_mul,zero_mul]

end SymPlGH.CopyPartition
