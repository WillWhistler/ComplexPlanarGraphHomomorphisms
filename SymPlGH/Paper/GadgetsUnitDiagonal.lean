module

public import SymPlGH.Paper.GadgetsPresentation
public import SymPlGH.Paper.GadgetsBundles
public import SymPlGH.Problem.Ordered.OrderedBoundaryLoop

/-!
# Unit diagonal; even and odd terminals

For a twinned Hadamard matrix of the nonbipartite kind (the symmetric form
`TwinnedHadamard`) choose roots of unity `ζ_a` with `ζ_a ^ 2 = H(a, a)` and
change the presentation by them: the new Hadamard factor has the diagonal one,
and if `ℓ` is a period of the old presentation then `2 ℓ` is one of the new
(`exists_unitDiagonal`). Which moments vanish does not change
(`moment_shift_eq_zero_iff`). (Section 6.)

In a presentation with unit diagonal a loop at a terminal multiplies the value
on twin classes by `H(a, a) = 1` and adds `2` to the degree
(`classValue_withLoop`). Hence the set of values on twin classes of the plane
gadgets with `n` terminals of degrees `d_1, …, d_n` modulo a period depends on
the `d_i` modulo `2` only (`classValuesAt_eq_of_parity`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar}

/-! ### The presentation with unit diagonal -/

/-- **A presentation with unit diagonal**: there are roots of
unity `ζ_a` such that after the change of presentation by them every diagonal
entry of the Hadamard factor is one; twice a period of the old presentation is
a period of the new one. -/
theorem exists_unitDiagonal (T : TwinnedHadamard M) :
    ∃ (ζ : Fin T.order → Qbar) (hζ : ∀ a, IsRootOfUnity (ζ a)),
      (∀ a, (T.shift ζ hζ).core a a = 1) ∧
      ∀ ℓ, T.IsPeriod ℓ → (T.shift ζ hζ).IsPeriod (2 * ℓ) := by
  choose ζ hζ using fun a => IsAlgClosed.exists_pow_nat_eq (T.core a a) two_pos
  have root : ∀ a, IsRootOfUnity (ζ a) := fun a => by
    obtain ⟨k, hk, hpow⟩ := T.core_hadamard.1 a a
    exact ⟨2 * k, Nat.mul_pos two_pos hk, by rw [pow_mul, hζ, hpow]⟩
  have hdiag : ∀ a : Fin T.order, T.core a a / (ζ a * ζ a) = 1 := fun a => by
    rw [← sq, hζ, div_self (T.core_ne_zero a a)]
  have hper : ∀ ℓ, T.IsPeriod ℓ → (T.shift ζ root).IsPeriod (2 * ℓ) := by
    intro ℓ hℓ
    have h2 : ∀ c, ζ c ^ (2 * ℓ) = 1 := fun c => by rw [pow_mul, hζ, hℓ.core_pow]
    have hph : ∀ x, (ζ (T.twinClass x) * T.phase x) ^ (2 * ℓ) = 1 := fun x => by
      rw [mul_pow, h2, mul_comm 2 ℓ, pow_mul, hℓ.phase_pow, one_pow, one_mul]
    have hco : ∀ a b : Fin T.order, (T.core a b / (ζ a * ζ b)) ^ (2 * ℓ) = 1 := fun a b => by
      rw [div_pow, mul_pow, h2, h2, mul_comm 2 ℓ, pow_mul, hℓ.core_pow, one_pow, one_mul, div_one]
    exact ⟨Nat.mul_pos two_pos hℓ.pos, even_two_mul ℓ, hph, hco⟩
  exact ⟨ζ, root, hdiag, hper⟩

/-! ### Loops at terminals -/

/-- The gadget with one more loop at the terminal `i`. -/
def withLoop {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E) (i : Fin n) :
    MultiGraph (Fin n ⊕ V) (E ⊕ Unit) :=
  ofLibGraph ((toLibGraph G).withEdge (.inl i) (.inl i))

theorem withLoop_drawing {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E)
    (hG : Nonempty (TerminalDrawing G)) (i : Fin n) : Nonempty
    (TerminalDrawing (withLoop G i)) := by
  obtain ⟨d⟩ := hG
  obtain ⟨D⟩ := SymPlGH.OrderedBoundaryDrawing.exists_addBoundaryLoop d.toOrdered i
  exact ⟨TerminalDrawing.ofOrdered D⟩

open scoped Classical in
theorem vertexDegree_withLoop {n : ℕ} {V E : Type} [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (i : Fin n) (w : Fin n ⊕ V) :
    vertexDegree (withLoop G i) w = vertexDegree G w + if w = .inl i then 2 else 0 := by
  classical
  simp only [vertexDegree_eq_sum, withLoop, ofLibGraph, toLibGraph, PlanarHom.MultiGraph.withEdge,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  by_cases h : w = .inl i
  · subst h
    simp
    rfl
  · simp [h, Ne.symm h]
    rfl

open scoped Classical in
/-- **A loop at a terminal** multiplies the value on twin classes by the
diagonal entry `H(a, a)` at the class of the terminal. -/
theorem classValue_withLoop (T : TwinnedHadamard M) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (i : Fin n) (α : Fin n → Fin T.order) :
    T.classValue (withLoop G i) α = T.classValue G α * T.core (α i) (α i) := by
  unfold classValue
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [vertexDegree_withLoop, reduceCtorEq, ↓reduceIte, add_zero]
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  simp only [withLoop, ofLibGraph, toLibGraph, PlanarHom.MultiGraph.withEdge, Sum.elim_inl,
    Sum.elim_inr]
  ring

/-- A function on twin classes is the value on twin classes of a plane gadget
with `n` terminals of the given exact degrees. -/
def RealisedAt (T : TwinnedHadamard M) (n : ℕ) (deg : Fin n → ℕ)
    (z : (Fin n → Fin T.order) → Qbar) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ (∀ i, vertexDegree G (.inl i) = deg i) ∧ z = T.classValue G

open scoped Classical in
/-- Loops at the terminals of a set `s`, `k i` at the terminal `i`, keep the
value on twin classes in a presentation with unit diagonal. -/
theorem RealisedAt.addLoops {T : TwinnedHadamard M} (unit : ∀ a, T.core a a = 1) {n : ℕ}
    {deg : Fin n → ℕ} {z : (Fin n → Fin T.order) → Qbar} (h : T.RealisedAt n deg z)
    (k : Fin n → ℕ) (s : Finset (Fin n)) :
    T.RealisedAt n (fun i => deg i + if i ∈ s then 2 * k i else 0) z := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    obtain ⟨V, E, _, _, G, hG, hdeg, rfl⟩ := ih
    have one : ∀ m : ℕ, T.RealisedAt n
        (fun i => (deg i + if i ∈ s then 2 * k i else 0) + if i = a then 2 * m else 0)
        (T.classValue G) := by
      intro m
      induction m with
      | zero => exact ⟨V, E, _, _, G, hG, fun i => by simp [hdeg i], rfl⟩
      | succ m ihm =>
        obtain ⟨V', E', _, _, G', hG', hdeg', hz⟩ := ihm
        refine ⟨V', E' ⊕ Unit, inferInstance, inferInstance, withLoop G' a,
          withLoop_drawing G' hG' a, fun i => ?_, ?_⟩
        · rw [vertexDegree_withLoop, hdeg' i]
          by_cases hi : i = a
          · subst hi
            simp
            ring
          · simp [hi]
        · rw [hz]
          funext α
          rw [T.classValue_withLoop, unit, mul_one]
    refine (one (k a)).imp fun V => ?_
    refine fun ⟨E, iV, iE, G', hG', hdeg', hz⟩ => ⟨E, iV, iE, G', hG', fun i => ?_, hz⟩
    rw [hdeg' i]
    by_cases hi : i = a
    · subst hi
      simp [ha]
    · simp [hi]

/-- **The values on twin classes at given degrees modulo a period**: the
values on twin classes of the plane gadgets with `n` terminals whose degrees
are congruent to `d_1, …, d_n` modulo `ℓ`. -/
def classValuesAt (T : TwinnedHadamard M) (n : ℕ) (ℓ : ℕ) (d : Fin n → ℕ) :
    Set ((Fin n → Fin T.order) → Qbar) :=
  {z | ∃ deg : Fin n → ℕ, (∀ i, deg i ≡ d i [MOD ℓ]) ∧ T.RealisedAt n deg z}

theorem classValuesAt_subset_of_parity {T : TwinnedHadamard M} (unit : ∀ a, T.core a a = 1)
    {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) {n : ℕ} {d d' : Fin n → ℕ} (parity : ∀ i, d i % 2 = d' i % 2) :
    T.classValuesAt n ℓ d ⊆ T.classValuesAt n ℓ d' := by
  classical
  rintro z ⟨deg, hdeg, hz⟩
  obtain ⟨c, hc⟩ := hℓ.even
  -- `deg i` and `d' i` have one parity, since `ℓ` is even
  have hpar : ∀ i, deg i % 2 = d' i % 2 := fun i => by
    rw [← parity i]
    have := hdeg i
    rw [hc, ← two_mul] at this
    exact (Nat.ModEq.of_mul_right c this : deg i ≡ d i [MOD 2])
  let k : Fin n → ℕ := fun i => (2 * (c * deg i) + d' i - deg i) / 2
  have hk : ∀ i, deg i + 2 * k i = ℓ * deg i + d' i := fun i => by
    have hY : deg i ≤ c * deg i := Nat.le_mul_of_pos_left _ (by have := hℓ.pos; omega)
    have hl : ℓ * deg i = 2 * (c * deg i) := by rw [hc]; ring
    have := hpar i
    simp only [k]
    omega
  refine ⟨fun i => deg i + if i ∈ Finset.univ then 2 * k i else 0, fun i => ?_,
    hz.addLoops unit k Finset.univ⟩
  simp only [Finset.mem_univ, ite_true, hk]
  change (ℓ * deg i + d' i) % ℓ = d' i % ℓ
  simp [Nat.add_mod]

/-- **Even and odd terminals**: in a presentation with unit
diagonal, the set of values on twin classes of the plane gadgets with `n`
terminals of degrees `d_1, …, d_n` (modulo a period) depends on the `d_i`
modulo `2` only. -/
theorem classValuesAt_eq_of_parity {T : TwinnedHadamard M} (unit : ∀ a, T.core a a = 1)
    {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) {n : ℕ} {d d' : Fin n → ℕ} (parity : ∀ i, d i % 2 = d' i % 2) :
    T.classValuesAt n ℓ d = T.classValuesAt n ℓ d' :=
  (classValuesAt_subset_of_parity unit hℓ parity).antisymm
    (classValuesAt_subset_of_parity unit hℓ fun i => (parity i).symm)

end TwinnedHadamard

end SymPlGH.Paper
