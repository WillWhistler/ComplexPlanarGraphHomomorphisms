module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterHyps

/-!
# The algebra of the top labels at the lifts (Section 14.10; proof of Lemma 14.23)

The top label of a compressed expression at a right lift (`topCL`) multiplies the labels of its occurrences, each moved
by the twists of the nodes it passes. When the lifts act on the labels by automorphisms (`act 1 = id`, `act t 1 = 1`,
`act t` multiplicative, `act (s t) = act s ∘ act t`):

* an expression with no occurrence has the top label `1` (`topCL_occFree`);
* a node whose input and output have the same permutation has the twist `1` (`permTwist_self`), so the top label of a
  composite or a tensor product with an arm free of occurrences is that of the other arm, at its lift
  (`topCL_comp_free_left`, `topCL_comp_free_right`, `topCL_tensor_free_left`, `topCL_tensor_free_right`);
* the top label of a tensor product is associative (`topCL_tensor_assoc`), when the permutation of a tensor product is
  the product of those of its arms in the order of `wordPerm` (`s(UV) = s(V) s(U)`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)

/-- **An expression free of occurrences.** -/
def OccFree : CExpr S → Bool
  | .occ _ => false
  | .comp f g => OccFree f && OccFree g
  | .tensor f g => OccFree f && OccFree g
  | _ => true

theorem topCL_comp_eq (f g : CExpr S) (y : List (Fin d)) (ρ : H) :
    topCL code act inProgram outP (.comp f g) y ρ = topCL code act inProgram outP g (y.drop (nVars f)) ρ *
      act (permTwist (outP f) (outP g) ρ) (topCL code act inProgram outP f (y.take (nVars f)) ρ) := rfl

theorem topCL_tensor_eq (f g : CExpr S) (y : List (Fin d)) (ρ : H) :
    topCL code act inProgram outP (.tensor f g) y ρ =
      topCL code act inProgram outP f (y.take (nVars f)) (permLift (outP g) ρ) *
        act (permTwist (inProgram f) (outP f) (permLift (outP g) ρ)) (topCL code act inProgram outP g (y.drop (nVars f)) ρ) :=
  rfl

theorem permTwist_self (p ρ : H) : permTwist p p ρ = 1 := by
  simp [permTwist]

/-- **An expression free of occurrences has the top label `1`.** -/
theorem topCL_occFree (hactOne : ∀ t, act t 1 = 1) :
    ∀ (c : CExpr S), OccFree c = true → ∀ (y : List (Fin d)) (ρ : H), topCL code act inProgram outP c y ρ = 1
  | .occ _, h, _, _ => by simp [OccFree] at h
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .table _ _ _, _, _, _ => rfl
  | .comp f g, h, y, ρ => by
      simp only [OccFree, Bool.and_eq_true] at h
      simp only [topCL]
      rw [topCL_occFree hactOne f h.1, topCL_occFree hactOne g h.2, hactOne, one_mul]
  | .tensor f g, h, y, ρ => by
      simp only [OccFree, Bool.and_eq_true] at h
      simp only [topCL]
      rw [topCL_occFree hactOne f h.1, topCL_occFree hactOne g h.2, hactOne, one_mul]

variable (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1)

include hactOne in
/-- A composite whose first arm has no occurrence has the top label of its second arm. -/
theorem topCL_comp_free_left (f g : CExpr S) (hf : OccFree f = true) (y : List (Fin d)) (ρ : H) :
    topCL code act inProgram outP (.comp f g) y ρ = topCL code act inProgram outP g (y.drop (nVars f)) ρ := by
  simp only [topCL]
  rw [topCL_occFree code act inProgram outP hactOne f hf, hactOne, mul_one]

include hact1 hactOne in
/-- A composite whose second arm has no occurrence and keeps the permutation has the top label of its first arm. -/
theorem topCL_comp_free_right (f g : CExpr S) (hg : OccFree g = true) (hp : outP f = outP g) (y : List (Fin d))
    (ρ : H) : topCL code act inProgram outP (.comp f g) y ρ = topCL code act inProgram outP f (y.take (nVars f)) ρ := by
  simp only [topCL]
  rw [topCL_occFree code act inProgram outP hactOne g hg, hp, permTwist_self, hact1, one_mul]

include hactOne in
/-- A tensor product whose second arm has no occurrence has the top label of its first arm at its lift. -/
theorem topCL_tensor_free_right (f g : CExpr S) (hg : OccFree g = true) (y : List (Fin d)) (ρ : H) :
    topCL code act inProgram outP (.tensor f g) y ρ = topCL code act inProgram outP f (y.take (nVars f)) (permLift (outP g) ρ) := by
  simp only [topCL]
  rw [topCL_occFree code act inProgram outP hactOne g hg, hactOne, mul_one]

include hact1 hactOne in
/-- A tensor product whose first arm has no occurrence and keeps the permutation has the top label of its second
arm. -/
theorem topCL_tensor_free_left (f g : CExpr S) (hf : OccFree f = true) (hp : inProgram f = outP f) (y : List (Fin d))
    (ρ : H) : topCL code act inProgram outP (.tensor f g) y ρ = topCL code act inProgram outP g (y.drop (nVars f)) ρ := by
  simp only [topCL]
  rw [topCL_occFree code act inProgram outP hactOne f hf, hp, permTwist_self, hact1, one_mul]

omit hact1 hactOne in
theorem permLift_mul (p q ρ : H) : permLift p (permLift q ρ) = permLift (q * p) ρ := by
  simp [permLift, mul_inv_rev, mul_assoc]

omit hact1 hactOne in
/-- **The top label of a tensor product is associative**, when the lifts act by automorphisms and the permutations of
the tensor products are the products of those of their arms. -/
theorem topCL_tensor_assoc (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
    (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
    (a b c : CExpr S) (hin : inProgram (.tensor a b) = inProgram b * inProgram a) (hout : outP (.tensor a b) = outP b * outP a)
    (hout' : outP (.tensor b c) = outP c * outP b) (y : List (Fin d)) (ρ : H) :
    topCL code act inProgram outP (.tensor (.tensor a b) c) y ρ = topCL code act inProgram outP (.tensor a (.tensor b c)) y ρ := by
  simp only [topCL, EvenProg.nVars_tensor]
  have e1 : (y.take (nVars a + nVars b)).take (nVars a) = y.take (nVars a) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have e2 : (y.take (nVars a + nVars b)).drop (nVars a) = (y.drop (nVars a)).take (nVars b) := by
    rw [List.drop_take]; congr 1; omega
  have e3 : y.drop (nVars a + nVars b) = (y.drop (nVars a)).drop (nVars b) := by
    rw [List.drop_drop]
  rw [e1, e2, e3, hout', permLift_mul, mul_assoc, hactMul]
  congr 2
  rw [← hactComp, hin, hout]
  congr 1
  simp only [permTwist, permLift, mul_inv_rev, inv_inv, mul_assoc]
  group

end SymPlGH.Paper.Section14Record
