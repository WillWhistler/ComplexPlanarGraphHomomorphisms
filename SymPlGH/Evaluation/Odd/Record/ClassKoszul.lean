module

public import SymPlGH.Evaluation.Odd.Record.ClassGeneration

/-!
# The Koszul sign of a class-even permutation of a tuple constant on classes

See Section 15.

For degrees `d` of the positions constant on the classes of a class map, the Koszul exponent
`κ(σ) = ∑_{a < b, σ b < σ a} d_a d_b` is additive on the permutations preserving the classes (the Koszul
cocycle `koszulExp_mul`, the degrees being invariant under such a permutation, `degKoszul_mul`). A class
three-cycle has order three, so `κ(g) = κ(g³) = κ(1) = 0`; the class three-cycles generate the
permutations even on every class (`classEven_induction`). Hence the Koszul sign of a class-even
permutation of a tuple whose degrees are constant on the classes is `+1` (`koszulExp_classEven`). This
replaces the text's reduction to the permutation of the odd positions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Equiv
open scoped BigOperators

namespace VerificationData

variable {n : ℕ} {C : Type} [DecidableEq C] (cls : Fin n → C)

/-- The Koszul exponent of a permutation for degrees `d` of the positions. -/
def degKoszul (σ : Perm (Fin n)) (d : Fin n → ZMod 2) : ZMod 2 :=
  ∑ a, ∑ b, if a < b ∧ σ b < σ a then d a * d b else 0

/-- The degree Koszul sign is the Koszul exponent. -/
theorem degKoszul_eq_koszulExp (σ : Perm (Fin n)) (d : Fin n → ZMod 2) :
    degKoszul σ d = koszulExp (fun _ : Fin 1 => ZMod 2) (fun _ z => z) (fun _ => 0) σ d := rfl

/-- **The Koszul cocycle for degrees**: `κ(τ σ, d) = κ(σ, d) + κ(τ, d ∘ σ⁻¹)`. -/
theorem degKoszul_mul_cocycle (σ τ : Perm (Fin n)) (d : Fin n → ZMod 2) :
    degKoszul (τ * σ) d = degKoszul σ d + degKoszul τ (fun i => d (σ⁻¹ i)) := by
  rw [degKoszul_eq_koszulExp, degKoszul_eq_koszulExp, degKoszul_eq_koszulExp,
    koszulExp_mul (fun _ : Fin 1 => ZMod 2) (fun _ z => z) (fun _ => 0) (fun _ => 0) σ τ (fun _ => rfl) d]
  rfl

/-- The degree Koszul sign of the identity is `0`. -/
theorem degKoszul_one (d : Fin n → ZMod 2) : degKoszul 1 d = 0 := by
  unfold degKoszul
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · exact absurd (h.1.trans h.2) (lt_irrefl a)
  · rfl

/-- **The Koszul exponent is additive** on the permutations keeping the degrees. -/
theorem degKoszul_mul (σ τ : Perm (Fin n)) (d : Fin n → ZMod 2) (hσ : ∀ i, d (σ⁻¹ i) = d i) :
    degKoszul (τ * σ) d = degKoszul σ d + degKoszul τ d := by
  rw [degKoszul_mul_cocycle]
  congr 1
  exact congrArg (degKoszul τ) (funext hσ)

/-- **A permutation of order three keeping the degrees has Koszul exponent zero.** -/
theorem degKoszul_of_cube (g : Perm (Fin n)) (d : Fin n → ZMod 2) (hg : ∀ i, d (g⁻¹ i) = d i)
    (h3 : g ^ 3 = 1) : degKoszul g d = 0 := by
  have e : degKoszul (g * g * g) d = degKoszul g d + degKoszul g d + degKoszul g d := by
    rw [degKoszul_mul g (g * g) d hg, degKoszul_mul g g d hg]
    ring
  have h1 : g * g * g = 1 := (pow_three' g).symm.trans h3
  rw [h1, degKoszul_one] at e
  have h2 : (3 : ZMod 2) = 1 := by decide
  calc degKoszul g d = 3 * degKoszul g d := by rw [h2, one_mul]
    _ = degKoszul g d + degKoszul g d + degKoszul g d := by ring
    _ = 0 := e.symm

/-- **The Koszul exponent of a permutation even on every class vanishes** for degrees constant on the
classes. -/
theorem degKoszul_classEven [Fintype C] (d : Fin n → ZMod 2) (hd : ∀ a b, cls a = cls b → d a = d b)
    (σ : Perm (Fin n)) (hσ : ClassEven cls σ) : degKoszul σ d = 0 := by
  have key : (∀ i, cls (σ i) = cls i) ∧ degKoszul σ d = 0 := by
    refine classEven_induction cls (fun σ => (∀ i, cls (σ i) = cls i) ∧ degKoszul σ d = 0)
      ⟨fun i => rfl, degKoszul_one d⟩ ?_ ?_ σ hσ
    · intro g hg
      have hcls : ∀ i, cls (g i) = cls i := by
        intro i
        by_cases hi : g i = i
        · rw [hi]
        · exact hg.2 i hi
      have hinv : ∀ i, d (g⁻¹ i) = d i := by
        intro i
        refine hd _ _ ?_
        have := hcls (g⁻¹ i)
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
        exact this.symm
      exact ⟨hcls, degKoszul_of_cube g d hinv (hg.1.orderOf ▸ pow_orderOf_eq_one g)⟩
    · rintro g h ⟨hg, hg0⟩ ⟨hh, hh0⟩
      have hinv : ∀ i, d (h⁻¹ i) = d i := by
        intro i
        refine hd _ _ ?_
        have := hh (h⁻¹ i)
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
        exact this.symm
      refine ⟨fun i => by rw [Perm.mul_apply, hg, hh], ?_⟩
      rw [degKoszul_mul h g d hinv, hg0, hh0, add_zero]
  exact key.2

end VerificationData

/-- **The Koszul sign of a class-even permutation of a tuple with degrees constant on the classes is
`+1`** (Lemma 15.24: `ω(D)` fixes `e_x`). -/
theorem koszulExp_classEven {m n : ℕ} (X : Fin m → Type) [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)]
    (deg : ∀ t, X t → ZMod 2) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin n → C)
    (w : Fin n → Fin m) (x : PosIdx X w) (hx : ∀ a b, cls a = cls b → deg _ (x a) = deg _ (x b))
    (σ : Perm (Fin n)) (hσ : VerificationData.ClassEven cls σ) : koszulExp X deg w σ x = 0 :=
  VerificationData.degKoszul_classEven cls (fun a => deg _ (x a)) hx σ hσ

end SymPlGH.Evaluation.Odd.Record
