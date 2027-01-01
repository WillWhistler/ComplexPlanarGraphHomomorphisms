module

public import SymPlGH.Paper.TypeGivesConditionF
public import SymPlGH.Paper.LegsEncodingSided
public import SymPlGH.FiniteType.SheetAlgebra

/-!
# Gadgets with neutral terminals are constant on twin classes (Lemma 6.5(ii))

In either kind, the value of a gadget with any number of terminals, all of them neutral (degrees
divisible by a period of the choice), is constant on twin classes: at colours `x_1, …, x_n` of
the terminals, of indices `a_1, …, a_n`, it is `c^{|E|} z_D(Γ)(a_1, …, a_n)`, with `z_D(Γ)` the
value on twin classes. This is Lemma 6.1(ii) with the phases of the terminals to multiples of
the period, which are one.

* `TwinnedHadamardBlock.blockGadgetValue_eq_sidedClassValue_of_neutral`: the bipartite kind.
* `ordinary_value_eq_classValue_of_neutral`: the nonbipartite kind.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

variable {l r : ℕ} {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B)

/-- **Lemma 6.5(ii), bipartite kind.** Let `N` be a period of the choice `T`. The value of a gadget
with sides with `n` terminals, all of them neutral (degrees divisible by `N`), at colours `x` of
the terminals on their declared sides is `c^{|E|}` times the value on twin classes at the indices
of `x`. -/
theorem blockGadgetValue_eq_sidedClassValue_of_neutral {N : ℕ} (hN : T.IsPeriod N) {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
    (neutral : ∀ i, N ∣ vertexDegree G (.inl i)) (x : Fin n → Fin l ⊕ Fin r)
    (fits : ∀ i, shoreOf (x i) = sort (.inl i)) :
    blockGadgetValue (Matrix.of B) G sort x =
      T.scale ^ Fintype.card E * T.sidedClassValue G sort (T.colourClass ∘ x) := by
  rw [T.blockGadgetValue_eq_sidedClassValue G sort x fits]
  have h1 : (∏ i, T.colourPhase (x i) ^ vertexDegree G (.inl i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    obtain ⟨k, hk⟩ := neutral i
    rw [hk, pow_mul, T.colourPhase_pow_period hN, one_pow]
  rw [h1, mul_one]

end TwinnedHadamardBlock

end SymPlGH.Paper

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators Classical

variable {q : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **Lemma 6.5(ii), nonbipartite kind.** Let every phase of the choice `L` be an `N`th root of
unity. The value of a gadget with `n` terminals, all of them neutral (degrees divisible by `N`),
at colours `x` of the terminals is `c^{|E|}` times the value on twin classes at the indices of
`x`. -/
theorem ordinary_value_eq_classValue_of_neutral {N : ℕ} (hN : ∀ x, L.rowPhase x ^ N = 1) {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (neutral : ∀ i, N ∣ G.degree (.inl i)) (x : Fin n → Fin q) :
    ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) x) =
      L.scale ^ Fintype.card E * ordinaryClassValue ι L G (L.rowClass ∘ x) := by
  rw [ordinary_phase_factorization ι L G x]
  have h1 : (∏ i, L.rowPhase (x i) ^ G.degree (.inl i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    obtain ⟨k, hk⟩ := neutral i
    rw [hk, pow_mul, hN, one_pow]
  rw [h1, mul_one]

end SymPlGH.FiniteType
