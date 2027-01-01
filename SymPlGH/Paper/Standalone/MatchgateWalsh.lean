module

public import SymPlGH.Statement.Defs
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePivotIdentity
public import PlanarHom.Boolean

/-!
# Walsh transforms of signatures on a cube

Theorem 27.1. The colours of a signature are the points of the cube `F_2^e`, labelled
by an equivalence `cube : Fin d ≃ Cube e`. The unnormalized Walsh transform of a signature `f`
of arity `n` is
`f̂(a_1, …, a_n) = ∑_x f(x) ∏_j (-1)^{a_j · x_j}`.
A signature has **tied matchgate Walsh form** for the tie classes `group : Fin e → G` when
`f̂ = c ⊗_g ψ_g^{⊗ m_g}` with every `ψ_g` a Boolean matchgate signature in the given order of the
legs (Cycles (1)): `f̂(a) = c ∏_i ψ_{group i}(S_i(a))`, where `S_i(a)` is the set of legs whose
character has the bit `i`.

Inverting the Walsh transform bit by bit (`table_eq_prod_hadamardTable`) writes such a signature
in the standard basis as a product over the bits of Boolean tables `hadamardTable ψ_{group i}`,
the Boolean Walsh transform of `ψ_{group i}`, read on the `i`-th bits of the colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement SymPlGH.Bridge

/-- The sign `(-1)^b` of a bit. -/
def boolSign {K : Type} [Ring K] (b : Bool) : K := if b then -1 else 1

/-- The character `x ↦ (-1)^{a · x}` of `F_2^n`. -/
def character {K : Type} [CommRing K] {n : ℕ} (a x : Fin n → Bool) : K :=
  ∏ i, boolSign (a i && x i)

theorem prod_ite_eq_fun {α K : Type} [DecidableEq α] [CommSemiring K] {n : ℕ}
    (u v : Fin n → α) (c : K) :
    (∏ j, if u j = v j then c else 0) = if u = v then c ^ n else 0 := by
  by_cases h : u = v
  · subst h
    simp
  · simp only [h, ite_false]
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := by
      by_contra hne
      push Not at hne
      exact h (funext hne)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Orthogonality of the characters of `F_2^n`. -/
theorem sum_character_mul_character {K : Type} [CommRing K] {n : ℕ} (u v : Fin n → Bool) :
    ∑ a : Fin n → Bool, character (K := K) a u * character a v =
      if u = v then (2 : K) ^ n else 0 := by
  have hbit (s t : Bool) :
      (∑ b : Bool, boolSign (K := K) (b && s) * boolSign (b && t)) = if s = t then 2 else 0 := by
    cases s <;> cases t <;> norm_num [boolSign]
  calc
    _ = ∑ a : Fin n → Bool, ∏ i, boolSign (K := K) (a i && u i) * boolSign (a i && v i) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [character, character, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, boolSign (K := K) (b && u i) * boolSign (b && v i) :=
      (Fintype.prod_sum (fun i b => boolSign (K := K) (b && u i) * boolSign (b && v i))).symm
    _ = ∏ i, if u i = v i then (2 : K) else 0 := by
      refine Finset.prod_congr rfl fun i _ => hbit _ _
    _ = _ := prod_ite_eq_fun u v 2

/-- The **unnormalized Walsh transform** of a signature on the cube `F_2^e`, whose colours are
labelled by `cube`, at the characters `a`: `∑_x f(x) ∏_j (-1)^{a_j · x_j}` (Theorem 27.1). -/
def walsh {K : Type} [CommRing K] {d e : ℕ} (cube : Fin d ≃ Cube e) (s : Signature K d)
    (a : Fin s.arity → Cube e) : K :=
  ∑ x : Fin s.arity → Fin d, s.table x * ∏ j, character (a j) (cube (x j))

/-- The legs whose character has the bit `i`. -/
def bitLegs {e n : ℕ} (a : Fin n → Cube e) (i : Fin e) : Finset (Fin n) :=
  Finset.univ.filter fun j => a j i = true

/-- **Tied matchgate Walsh form** (Cycles (1)): `f̂ = c ⊗_g ψ_g^{⊗ m_g}`, where the bits are
grouped into tie classes by `group` and every `ψ_g` satisfies the ordered matchgate identities in
the given order of the legs. -/
def HasTiedMatchgateWalshForm {K : Type} [Field K] {d e : ℕ} {G : Type} (group : Fin e → G)
    (cube : Fin d ≃ Cube e) (s : Signature K d) : Prop :=
  ∃ (c : K) (ψ : G → Finset (Fin s.arity) → K), (∀ g, CaiFuMatchgateIdentities (ψ g)) ∧
    ∀ a : Fin s.arity → Cube e, walsh cube s a = c * ∏ i, ψ (group i) (bitLegs a i)

/-- The equality signature of its arity: one on the constant assignments, zero elsewhere. -/
def IsEqualitySignature {K : Type} [Zero K] [One K] {d : ℕ} (s : Signature K d) : Prop :=
  ∀ x : Fin s.arity → Fin d, s.table x = if ∀ j k, x j = x k then 1 else 0

/-- The Boolean Walsh transform of a set function `ψ` on the legs, read on a Boolean word `v`:
`∑_S ψ(S) (-1)^{|S ∩ v|}`. Its own Walsh transform is `2^n ψ`. -/
def hadamardTable {K : Type} [CommRing K] {n : ℕ} (ψ : Finset (Fin n) → K) (v : Fin n → Bool) :
    K :=
  ∑ w : Fin n → Bool, ψ (Finset.univ.filter fun j => w j = true) * character w v

/-- **Walsh inversion** on `(F_2^e)^n`. -/
theorem sum_walsh_mul_character {K : Type} [CommRing K] {d e : ℕ} (cube : Fin d ≃ Cube e)
    (s : Signature K d) (x : Fin s.arity → Fin d) :
    ∑ a : Fin s.arity → Cube e, walsh cube s a * ∏ j, character (a j) (cube (x j)) =
      (2 : K) ^ (e * s.arity) * s.table x := by
  unfold walsh
  calc
    _ = ∑ y : Fin s.arity → Fin d, s.table y *
          ∑ a : Fin s.arity → Cube e, ∏ j, character (K := K) (a j) (cube (y j)) *
            character (a j) (cube (x j)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
    _ = ∑ y : Fin s.arity → Fin d, s.table y *
          ∏ j, if y j = x j then (2 : K) ^ e else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Fintype.prod_sum (fun j (b : Cube e) =>
        character (K := K) b (cube (y j)) * character b (cube (x j)))]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [sum_character_mul_character]
      simp only [cube.apply_eq_iff_eq]
    _ = _ := by
      simp_rw [prod_ite_eq_fun]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← pow_mul, mul_comm]

/-- **Cycles, the converse direction, first step**: a signature of tied matchgate Walsh form is,
in the standard basis, a product over the bits of the Boolean Walsh transforms of the `ψ_g`,
with the scalar `c` and the normalization `2^{e n}`. -/
theorem table_eq_prod_hadamardTable {K : Type} [Field K] {d e : ℕ} {G : Type}
    (group : Fin e → G) (cube : Fin d ≃ Cube e) (s : Signature K d) (c : K)
    (ψ : G → Finset (Fin s.arity) → K)
    (form : ∀ a : Fin s.arity → Cube e, walsh cube s a = c * ∏ i, ψ (group i) (bitLegs a i))
    (x : Fin s.arity → Fin d) :
    (2 : K) ^ (e * s.arity) * s.table x =
      c * ∏ i, hadamardTable (ψ (group i)) (fun j => cube (x j) i) := by
  rw [← sum_walsh_mul_character cube]
  simp_rw [form]
  let T : Fin e → (Fin s.arity → Bool) → K := fun i w =>
    ψ (group i) (Finset.univ.filter fun j => w j = true) *
      ∏ j, boolSign (w j && cube (x j) i)
  have hterm (a : Fin s.arity → Cube e) :
      c * (∏ i, ψ (group i) (bitLegs a i)) * ∏ j, character (K := K) (a j) (cube (x j)) =
        c * ∏ i, T i (Equiv.piComm (fun _ _ => Bool) a i) := by
    rw [mul_assoc]
    congr 1
    simp only [character, T]
    rw [Finset.prod_comm (f := fun j i => boolSign (K := K) (a j i && cube (x j) i)),
      ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_equiv (Equiv.piComm (fun _ _ => Bool)) _ (fun A => ∏ i, T i (A i))
    (fun _ => rfl)]
  rw [← Fintype.prod_sum T]
  rfl

end SymPlGH.Paper.Standalone
