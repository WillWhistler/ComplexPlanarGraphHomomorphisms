module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandLeaf

/-!
# The root step of the island comparison (Lemma 14.37, Section 14.10)

At the root of an island the unit of the enlarged COPY (the two rails passing, the unit of COPY on the strand) is
followed by the enlarged tree; in the expansion `D⁺` the equality tensor of one leg is followed by the tree, between the
identities of the two colour wires, then the rail of the string. When the enlarged tree matches the tree read through
the identification inside a rail of the value `R`, and the public rail is plain of the value `R`, the two have the same
half (`halfU_root_rail`): the unit of COPY read through the identification is the equality tensor of one leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n}

section RootRail

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

/-- **The root step of the island comparison**: the unit of the enlarged COPY followed by an enlarged tree matching the
tree `F` inside a rail of the value `R` has the half of the equality tensor of one leg followed by `F`, between the
identities of the colour wires, followed by a plain rail `J` of the value `R`. -/
theorem halfU_root_rail (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (aV a : Fin n) {U : List (Fin n)} (F : Expr S [a] U) {pF : List ℕ} {yF : List (Fin d)}
    (bF : ∀ p ∈ pF, p < Expr.arity F) (lF : yF.length = pF.length)
    (Eb : Expr S [aV, aV, a] U) {pb : List ℕ} {yb : List (Fin d)}
    (cu : Expr S [aV, a] [aV, aV, a]) (one : Expr S [] [a]) (cp : Expr S [aV] [a])
    {J : Expr S ([aV] ++ (U ++ [a])) U} (hJ : PlainAt dim σ P mat J)
    (R : WordIdx dim U → WordIdx dim ([aV] ++ (U ++ [a])) → 𝕜) (hR : ∀ o x, Expr.value dim mat J o x = R o x)
    (u : WordIdx dim [aV] → 𝕜)
    (hcu : ∀ m z, Expr.value dim mat cu m z =
      (if railLegV aV a m = (appendEquiv dim [aV] [a] z).1 ∧ railLegA aV a m = (appendEquiv dim [aV] [a] z).2
        then 1 else 0) * u (railLegC aV a m))
    (hone : ∀ c, ∑ c', Expr.value dim mat cp c c' * u c' = Expr.value dim mat one c ())
    (hI : ∀ ρ, halfU A dim σ P mat Pi readers Θ code hr ρ Eb pb yb =
      railHalf σ P aV a R (Expr.value dim mat cp) ρ (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) F pF yF))
    (ρ : H) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp cu Eb) (nilCompMarks pb cu) yb =
      halfU A dim σ P mat Pi readers Θ code hr ρ
        (Expr.comp (Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp one F) (Expr.id [a]))) J)
        (compM (whiskerMarks (nilCompMarks pF one) [aV] (Expr.comp one F)) []
          (Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp one F) (Expr.id [a])))) yF := by
  have bO : ∀ p ∈ nilCompMarks pF one, p < Expr.arity (Expr.comp one F) := by
    intro p hp
    simp only [nilCompMarks, List.map_nil, List.nil_append, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have := bF q hq
    simp only [Expr.arity]
    omega
  have lO : yF.length = (nilCompMarks pF one).length := by simp [nilCompMarks, lF]
  ext ⟨i, o⟩ ⟨z, j⟩
  rw [compM, whiskerMarks, halfU_wrap complete readers_complete ρ [aV] [a] (Expr.comp one F) hJ yF bO lO]
  rw [nilCompMarks, halfU_comp_nil_left complete readers_complete, mul_kron_one_apply_sum, hI]
  simp only [nilCompMarks, halfU_comp_nil_left complete readers_complete, mul_kron_one_apply_sum, railHalf,
    Matrix.of_apply, hR, hcu]
  rw [sum_enl aV aV a]
  simp only [railLegV, railLegC, railLegA, triMk, Equiv.apply_symm_apply, ite_and, mul_ite, ite_mul, one_mul,
    zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [← hone, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [sum_rot5]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  have hz : ∀ w : WordIdx dim ([aV] ++ (([] : List (Fin n)) ++ [a])),
      appendEquiv dim [aV] (([] : List (Fin n)) ++ [a]) w = appendEquiv dim [aV] [a] w := fun _ => rfl
  have hz' : ∀ w : WordIdx dim (([] : List (Fin n)) ++ [a]), appendEquiv dim ([] : List (Fin n)) [a] w = ((), w) :=
    fun _ => rfl
  simp only [triL, triM, triR, hz, hz']
  ring

end RootRail

end SymPlGH.Paper.Section14Record
