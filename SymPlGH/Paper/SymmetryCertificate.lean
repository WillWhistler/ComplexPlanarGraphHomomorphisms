module

public import SymPlGH.Paper.Statement.Defs
public import SymPlGH.Decision.Mixed.Replica
public import SymPlGH.Paper.ZModTwo

/-!
# Certificates by a symmetry

Let `D` be a matrix with entries in `ℚ(ζ_N)`, `N` even, and let `λ = (λ_0, …, λ_p)` be exponents
whose head test detects torsion (`DetectsTorsion`: for `X, Y` in the field,
`∏_{i<p} σ_{λ_i}(X) σ_{λ_p}(Y) = ∏_{i<p} σ_{λ_i}(Y) σ_{λ_p}(X)` exactly when `X Y = 0` or `X / Y` is
a root of unity; `λ = (1,1,1,3)` when `3 ∤ N`). The *synchronised power* of `D` has as colours the
`(p+1)`-tuples of colours and the entries `∏_i σ_{λ_i}(D(u_i, v_i))` (`syncPower`). A gadget has,
over the power, the value `∏_i σ_{λ_i}(f(x_i))` at a tuple `(x_0, …, x_p)` of colourings of its
terminals, where `f` is its value over `D` (`gadgetValue_syncPower`).

Let `s` be a permutation of the tuples that fixes every entry of the power and carries every head
`(x, …, x, y)` to the tail `(y, …, y, x)`. Summing over all colourings, a gadget value of the power
is unchanged when `s` is applied at every terminal (`gadgetValue_perm`); so the value at the head
equals the value at the tail, which by the head test says that every two entries of every gadget
value of `D` are zero or differ by a root of unity (`gadgetValue_torsion_of_symmetry`). Repeating
terminals keeps this (`identifyTerminals_torsion`). Planarity of the gadget is not used. The
certificate is sound, not complete.

Two instances: the Hadamard matrix `H₂`, with the transvection `a ↦ a + (a·u) u`, `u = (1,1,1,1)`
(`hadamardTwo_torsion`).
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica
open SymPlGH.BooleanCurrent (bitSign bitSign_zero bitSign_one bitSign_add)

/-- Two entries of a function are zero or differ by a root of unity: a *torsion value*. -/
def IsTorsionValue {X K : Type} [Field K] (f : X → K) : Prop :=
  ∀ x y, f x = 0 ∨ f y = 0 ∨ IsOfFinOrder (f x / f y)

section Power

variable {N : ℕ} {C : Type} [Fintype C] {d : ℕ}

/-- **The synchronised power** of a matrix at the exponents `λ`: colours are `d`-tuples of colours,
and the entry at `(u, v)` is `∏_i σ_{λ_i}(D(u_i, v_i))`. -/
noncomputable def syncPower (lam : Fin d → ℕ) (D : Matrix C C (cycField N)) :
    Matrix (Fin d → C) (Fin d → C) (cycField N) :=
  fun u v => ∏ i, cycTwist N (lam i) (D (u i) (v i))

open scoped Classical in
/-- **The value of a gadget over the synchronised power** is the product of the twisted values over
the matrix, one for each place of the tuple. -/
theorem gadgetValue_syncPower (lam : Fin d → ℕ) (D : Matrix C C (cycField N)) {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (w : Fin n → Fin d → C) :
    gadgetValue (syncPower lam D) G w = ∏ i, cycTwist N (lam i)
      (gadgetValue D G fun t => w t i) := by
  simp only [gadgetValue, syncPower, map_sum, map_prod]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun (_ : V) (_ : Fin d) => C) _ _ fun σ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
  have hs : ∀ x, Sum.elim w σ x i = Sum.elim (fun t => w t i)
    (Equiv.piComm (fun _ _ => C) σ i) x := by
    rintro (x | x) <;> rfl
  rw [hs, hs]

open scoped Classical in
/-- A permutation of the colours that fixes every entry fixes every gadget value, applied at every
terminal. -/
theorem gadgetValue_perm {K Y : Type} [CommRing K] [Fintype Y] (P : Matrix Y Y K) (s : Y ≃ Y)
    (hs : ∀ u v, P (s u) (s v) = P u v) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (w : Fin n → Y) :
    gadgetValue P G (fun t => s (w t)) = gadgetValue P G w := by
  unfold gadgetValue
  symm
  refine Fintype.sum_equiv ((Equiv.refl V).arrowCongr s) _ _ fun σ => ?_
  refine Finset.prod_congr rfl fun e _ => ?_
  have h : ∀ x, Sum.elim (fun t => s (w t)) ((Equiv.refl V).arrowCongr s σ) x =
    s (Sum.elim w σ x) := by
    rintro (x | x) <;> rfl
  rw [h, h, hs]

omit [Fintype C] in
theorem replicaHead_comp {p m : ℕ} (x y : Fin m → C) (i : Fin (p + 1)) :
    (fun t => replicaHead p (x t) (y t) i) = replicaHead p x y i := by
  funext t
  unfold replicaHead
  split_ifs <;> rfl

omit [Fintype C] in
theorem prod_replicaHead {p m : ℕ} (lam : Fin (p + 1) → ℕ) (g : (Fin m → C) → cycField N)
    (x y : Fin m → C) :
    ∏ i, cycTwist N (lam i) (g (replicaHead p x y i)) = mixedHead N lam (g x) (g y) := by
  rw [Fin.prod_univ_castSucc]
  simp [replicaHead, mixedHead]

/-- **Certificates by a symmetry are sound.** If a permutation `s` of the tuples fixes every entry
of the synchronised power and carries every head `(x, …, x, y)` to the tail `(y, …, y, x)`, then
every gadget value of `D` is a torsion value: two of its entries are zero or differ by a root of
unity. -/
theorem gadgetValue_torsion_of_symmetry {p : ℕ} {lam : Fin (p + 1) → ℕ}
    (hlam : DetectsTorsion N lam)
    (D : Matrix C C (cycField N)) (s : (Fin (p + 1) → C) ≃ (Fin (p + 1) → C))
    (hfix : ∀ u v, syncPower lam D (s u) (s v) = syncPower lam D u v)
    (hswap : ∀ x y : C, s (replicaHead p x y) = replicaTail p x y)
    {m : ℕ} {f : (Fin m → C) → cycField N} (hf : f ∈ gadgetValues D m) : IsTorsionValue f := by
  obtain ⟨V, E, _, _, G, -, rfl⟩ := hf
  intro x y
  have key := gadgetValue_perm (syncPower lam D) s hfix G (fun t => replicaHead p (x t) (y t))
  simp only [hswap, replicaTail] at key
  rw [gadgetValue_syncPower, gadgetValue_syncPower] at key
  simp only [replicaHead_comp, prod_replicaHead] at key
  exact (hlam _ _).1 key.symm

/-- The value of a gadget with repeated terminals is zero or a value of the gadget. -/
theorem identifyTerminals_eq_zero_or {K D : Type} [CommRing K] [Fintype D] {n m : ℕ}
    {occ : Fin n → Fin m} (hocc : Function.Surjective occ) (T : (Fin m → D) → K) (x : Fin n → D) :
    identifyTerminals occ T x = 0 ∨ ∃ z, identifyTerminals occ T x = T z := by
  classical
  unfold identifyTerminals
  by_cases h : ∃ z : Fin m → D, ∀ i, x i = z (occ i)
  · obtain ⟨z, hz⟩ := h
    right
    refine ⟨z, ?_⟩
    rw [Finset.sum_eq_single z]
    · rw [Finset.prod_eq_one fun i _ => ite_eq_left (hz i), mul_one]
    · intro y _ hyz
      obtain ⟨j, hj⟩ : ∃ j, y j ≠ z j := by
        by_contra hn
        push Not at hn
        exact hyz (funext hn)
      obtain ⟨i, rfl⟩ := hocc j
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (by
          rw [hz i]; exact Ne.symm hj)), mul_zero]
    · intro hz'
      exact absurd (Finset.mem_univ z) hz'
  · left
    refine Finset.sum_eq_zero fun y _ => ?_
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y (occ i) := by
      by_contra hn
      push Not at hn
      exact h ⟨y, hn⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

/-- Repeating terminals keeps torsion values. -/
theorem identifyTerminals_torsion {K D : Type} [Field K] [Fintype D] {n m : ℕ} {occ : Fin n → Fin m}
    (hocc : Function.Surjective occ) {T : (Fin m → D) → K} (hT : IsTorsionValue T) :
    IsTorsionValue (identifyTerminals occ T) := by
  intro x y
  rcases identifyTerminals_eq_zero_or hocc T x with hx | ⟨z, hx⟩
  · exact .inl hx
  rcases identifyTerminals_eq_zero_or hocc T y with hy | ⟨w, hy⟩
  · exact .inr (.inl hy)
  rw [hx, hy]
  exact hT z w

/-- **Certificates by a symmetry, at every boundary**: under the hypotheses of
`gadgetValue_torsion_of_symmetry`, every gadget value with terminals possibly repeated is a torsion
value. -/
theorem torsion_of_symmetry {p : ℕ} {lam : Fin (p + 1) → ℕ} (hlam : DetectsTorsion N lam)
    (D : Matrix C C (cycField N)) (s : (Fin (p + 1) → C) ≃ (Fin (p + 1) → C))
    (hfix : ∀ u v, syncPower lam D (s u) (s v) = syncPower lam D u v)
    (hswap : ∀ x y : C, s (replicaHead p x y) = replicaTail p x y)
    {n m : ℕ} (occ : Fin n → Fin m) (hocc : Function.Surjective occ) :
    ∀ T ∈ identifyTerminals occ '' gadgetValues D m, IsTorsionValue T := by
  rintro _ ⟨f, hf, rfl⟩
  exact identifyTerminals_torsion hocc (gadgetValue_torsion_of_symmetry hlam D s hfix hswap hf)

end Power

/-! ### The Hadamard matrix of order two -/

section HadamardTwo

variable {N : ℕ}

theorem cycTwist_bitSign (k : ℕ) (a : ZMod 2) : cycTwist N k (bitSign a) = bitSign a := by
  unfold bitSign
  split_ifs <;> simp

/-- **The Hadamard matrix of order two**, `H₂(a, b) = (-1)^{ab}`, over `ℚ(ζ_N)`. -/
noncomputable def hadamardTwo : Matrix (ZMod 2) (ZMod 2) (cycField N) := fun a b => bitSign (a * b)

/-- The dot product of two tuples over `𝔽₂`. -/
def dot4 (u v : Fin 4 → ZMod 2) : ZMod 2 := ∑ i, u i * v i

theorem syncPower_hadamardTwo (lam : Fin 4 → ℕ) (u v : Fin 4 → ZMod 2) :
    syncPower lam (hadamardTwo (N := N)) u v = bitSign (dot4 u v) := by
  simp only [syncPower, hadamardTwo, cycTwist_bitSign, dot4, Fin.prod_univ_four, Fin.sum_univ_four,
    bitSign_add]

/-- The transvection `a ↦ a + (a·u) u` with `u = (1,1,1,1)`: it adds `u` to the tuples of odd
weight. -/
def transvection4 (a : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := fun i => a i + ∑ j, a j

theorem two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := rfl

theorem transvection4_involutive : Function.Involutive transvection4 := by
  intro a
  funext i
  simp only [transvection4, Fin.sum_univ_four]
  linear_combination (a 0 + a 1 + a 2 + a 3) * (1 + 2) * two_eq_zero_zmod2

theorem dot4_transvection4 (u v : Fin 4 → ZMod 2) :
    dot4 (transvection4 u) (transvection4 v) = dot4 u v := by
  simp only [dot4, transvection4, Fin.sum_univ_four]
  linear_combination 3 * (u 0 + u 1 + u 2 + u 3) * (v 0 + v 1 + v 2 + v 3) * two_eq_zero_zmod2

theorem transvection4_replicaHead (x y : ZMod 2) :
    transvection4 (replicaHead 3 x y) = replicaTail 3 x y := by
  fin_cases x <;> fin_cases y <;> funext i <;> fin_cases i <;> decide

/-- **Every gadget value of `H₂` is a torsion value**, at every boundary with terminals possibly
repeated: the transvection is a certificate by a symmetry for the exponents `(1,1,1,3)`. -/
theorem hadamardTwo_torsion {n m : ℕ} (occ : Fin n → Fin m) (hocc : Function.Surjective occ) :
    ∀ T ∈ identifyTerminals occ '' gadgetValues (hadamardTwo (N := 2)) m, IsTorsionValue T :=
  torsion_of_symmetry (detectsTorsion_three (by norm_num) even_two (by norm_num)) hadamardTwo
    transvection4_involutive.toPerm
    (fun u v => by
      show syncPower _ _ (transvection4 u) (transvection4 v) = _
      rw [syncPower_hadamardTwo, syncPower_hadamardTwo, dot4_transvection4])
    transvection4_replicaHead occ hocc

end HadamardTwo

end SymPlGH.Paper
