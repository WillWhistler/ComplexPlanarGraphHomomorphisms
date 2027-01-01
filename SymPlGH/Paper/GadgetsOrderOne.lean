module

public import SymPlGH.Paper.GadgetsNeutral
public import SymPlGH.Paper.Statement.Lettered

/-!
# Order one

A twinned Hadamard matrix whose Hadamard factor has order one has finite type,
and its problem is in FP (Lemma 6.4). At order one every gadget value is a scalar times the
product `∏ θ (x i) ^ deg i` of the phases of the terminals
(`gadgetValue_of_order_eq_one`), and this product depends on the degrees only
modulo a period, so at every boundary the values lie on finitely many lines
(`finiteType_of_order_eq_one`). Theorem C then gives FP
(`hasPolynomialTimeAlgorithm_of_order_eq_one`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar}

/-- Every presentation has a period: twice the product of the orders of the
phases and of the entries of the Hadamard factor. -/
theorem exists_period (T : TwinnedHadamard M) : ∃ ℓ, T.IsPeriod ℓ := by
  choose n hn hpow using T.phase_root
  choose k hk hkpow using T.core_hadamard.1
  have hpos : 0 < (∏ x, n x) * ∏ a, ∏ b, k a b :=
    Nat.mul_pos (Finset.prod_pos fun x _ => hn x)
      (Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => hk a b)
  refine ⟨2 * ((∏ x, n x) * ∏ a, ∏ b, k a b), ⟨Nat.mul_pos two_pos hpos, even_two_mul _,
    fun x => ?_, fun a b => ?_⟩⟩
  · obtain ⟨r, hr⟩ : n x ∣ 2 * ((∏ x, n x) * ∏ a, ∏ b, k a b) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ x)) _) _
    rw [hr, pow_mul, hpow, one_pow]
  · obtain ⟨r, hr⟩ : k a b ∣ 2 * ((∏ x, n x) * ∏ a, ∏ b, k a b) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem _ (Finset.mem_univ b)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ b, k a b) (Finset.mem_univ a))) _) _
    rw [hr, pow_mul, hkpow, one_pow]

open scoped Classical in
theorem identifyTerminals_smul {D : Type} [Fintype D] {n m : ℕ} (occ : Fin n → Fin m)
    (s : Qbar) (T : (Fin m → D) → Qbar) :
    identifyTerminals occ (fun y => s * T y) = fun x => s * identifyTerminals occ T x := by
  funext x
  simp only [identifyTerminals, Finset.mul_sum, mul_assoc]

/-- **Finite type at order one.** -/
theorem finiteType_of_order_eq_one (T : TwinnedHadamard M) (h : T.order = 1) :
    FiniteType (Matrix.of M) := by
  obtain ⟨ℓ, hℓ⟩ := T.exists_period
  have a : Fin T.order := ⟨0, T.order_pos⟩
  intro n m occ _
  let g : (Fin m → Fin ℓ) → (Fin m → Fin q) → Qbar := fun e y => ∏ j, T.phase (y j) ^ (e j : ℕ)
  have values : ∀ f ∈ gadgetValues (Matrix.of M) m, ∃ s : Qbar, ∃ e, f = fun y => s * g e y := by
    rintro f ⟨V, E, _, _, G, -, rfl⟩
    refine ⟨(T.scale * T.core a a) ^ Fintype.card E * ∏ v, T.moment a (vertexDegree G (.inr v)),
      fun j => ⟨vertexDegree G (.inl j) % ℓ, Nat.mod_lt _ hℓ.pos⟩, funext fun y => ?_⟩
    rw [T.gadgetValue_of_order_eq_one h a]
    simp only [g]
    rw [Finset.prod_congr rfl fun j _ => hℓ.phase_pow_mod (y j) (vertexDegree G (.inl j))]
    ring
  refine (((Set.finite_range fun e => Submodule.span Qbar {identifyTerminals occ (g e)}).insert
    ⊥)).subset ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  obtain ⟨s, e, rfl⟩ := values f hf
  rw [identifyTerminals_smul]
  by_cases hs : s = 0
  · left
    simp only [hs, zero_mul]
    exact Submodule.span_singleton_eq_bot.mpr rfl
  · right
    refine ⟨e, ?_⟩
    change _ = Submodule.span Qbar {s • identifyTerminals occ (g e)}
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs)]

/-- **At order one the problem is in FP**: if the matrix of a presentation is
a twinned Hadamard matrix whose Hadamard factor has order one, the problem has
a polynomial-time algorithm. -/
theorem hasPolynomialTimeAlgorithm_of_order_eq_one {q : ℕ} (P : Presentation q)
    (T : TwinnedHadamard P.denotation.table) (h : T.order = 1) : HasPolynomialTimeAlgorithm P := by
  refine (twinned_hadamard_dichotomy.1 q P ⟨T⟩).1 ?_
  have hQ := T.finiteType_of_order_eq_one h
  rw [finiteType_iff_ordinaryFRT] at hQ
  unfold HasFiniteType
  rw [finiteType_iff_ordinaryFRT, ← SymPlGH.FiniteType.ordinaryFRT_map_iff _ P.field.intoQbar]
  exact hQ

end TwinnedHadamard

end SymPlGH.Paper
