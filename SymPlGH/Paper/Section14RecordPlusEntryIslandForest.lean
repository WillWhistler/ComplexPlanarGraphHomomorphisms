module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandRootRail

/-!
# The forests of the island comparison (Lemma 14.37, Section 14.10)

The expansion `D⁺` writes the further legs of an equality tensor nested on the left (the equality tensor of three legs
followed by the rest of the forest beside the first tree), the island core nested on the right (`cforestG` reverses the
forest). The two bracketings have the same half, the equality tensor of three legs being coassociative
(`halfU_dup_assoc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n}

theorem sum_wordPair {K : Type} [AddCommMonoid K] (b : Fin n) {dim : Fin n → ℕ} (f : WordIdx dim [b, b] → K) :
    ∑ m, f m = ∑ x, ∑ y, f ((appendEquiv dim [b] [b]).symm (x, y)) :=
  sum_app2 [b] [b] f

section Forest

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

/-- **The two bracketings of a forest of three trees have the same half**, the map `dup` being coassociative. -/
theorem halfU_dup_assoc (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (a : Fin n) (dup : Expr S [a] [a, a]) {vA vB vC : List (Fin n)} (FA : Expr S [a] vA) (FB : Expr S [a] vB)
    (FC : Expr S [a] vC) {pA pB pC : List ℕ} {yA yB yC : List (Fin d)}
    (bA : ∀ p ∈ pA, p < Expr.arity FA) (bB : ∀ p ∈ pB, p < Expr.arity FB)
    (lA : yA.length = pA.length) (lB : yB.length = pB.length)
    (hco : ∀ (x₁ x₂ x₃ : WordIdx dim [a]) (c : WordIdx dim [a]),
      ∑ c₁, Expr.value dim mat dup ((appendEquiv dim [a] [a]).symm (x₁, x₂)) c₁ *
          Expr.value dim mat dup ((appendEquiv dim [a] [a]).symm (c₁, x₃)) c =
        ∑ c₂, Expr.value dim mat dup ((appendEquiv dim [a] [a]).symm (x₂, x₃)) c₂ *
          Expr.value dim mat dup ((appendEquiv dim [a] [a]).symm (x₁, c₂)) c)
    (ρ : H) (i : Λ) (oA : WordIdx dim vA) (oB : WordIdx dim vB) (oC : WordIdx dim vC) (c : WordIdx dim [a]) (j : Λ) :
    halfU A dim σ P mat Pi readers Θ code hr ρ
        (Expr.comp dup (Expr.tensor (Expr.comp dup (Expr.tensor FA FB)) FC))
        (nilCompMarks (compM (nilCompMarks (compM pA pB FA) dup) pC (Expr.comp dup (Expr.tensor FA FB))) dup)
        (yA ++ yB ++ yC)
        (i, (appendEquiv dim (vA ++ vB) vC).symm ((appendEquiv dim vA vB).symm (oA, oB), oC)) (c, j) =
      halfU A dim σ P mat Pi readers Θ code hr ρ
        (Expr.comp dup (Expr.tensor FA (Expr.comp dup (Expr.tensor FB FC))))
        (nilCompMarks (compM pA (nilCompMarks (compM pB pC FB) dup) FA) dup) (yA ++ (yB ++ yC))
        (i, triMk vA vB vC oA oB oC) (c, j) := by
  have bAB : ∀ p ∈ ([] : List ℕ).map (· + 1) ++ (pA.map (· + 1) ++ pB.map (· + (1 + Expr.arity FA))).map
      (· + (1 + Expr.arity dup)), p < Expr.arity (Expr.comp dup (Expr.tensor FA FB)) := by
    intro p hp
    simp only [List.map_nil, List.nil_append, List.mem_map, List.mem_append] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [Expr.arity]
    rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · have := bA r hr; omega
    · have := bB r hr; omega
  have lAB : (yA ++ yB).length = (([] : List ℕ).map (· + 1) ++ (pA.map (· + 1) ++
      pB.map (· + (1 + Expr.arity FA))).map (· + (1 + Expr.arity dup))).length := by simp [lA, lB]
  simp only [nilCompMarks, compM]
  simp only [halfU_comp_nil_left complete readers_complete _ dup, mul_kron_one_apply_sum]
  simp only [halfU_tensor complete _ _ FC _ bAB, halfU_tensor complete _ FA _ _ bA]
  simp only [← lAB, ← lA, List.take_left, List.drop_left]
  simp only [halfU_comp_nil_left complete readers_complete _ dup, mul_kron_one_apply_sum]
  simp only [halfU_tensor complete _ FA FB _ bA, halfU_tensor complete _ FB FC _ bB]
  simp only [← lA, ← lB, List.take_left, List.drop_left]
  simp only [Equiv.apply_symm_apply, leftLift_append]
  simp only [sum_wordPair a, Equiv.apply_symm_apply]
  set hA := fun (s : Λ) (x : WordIdx dim [a]) (t : Λ) =>
    halfU A dim σ P mat Pi readers Θ code hr (leftLift σ vB (leftLift σ vC ρ)) FA pA yA (s, oA) (x, t) with hhA
  set hB := fun (s : Λ) (x : WordIdx dim [a]) (t : Λ) =>
    halfU A dim σ P mat Pi readers Θ code hr (leftLift σ vC ρ) FB pB yB (s, oB) (x, t) with hhB
  set hC := fun (s : Λ) (x : WordIdx dim [a]) (t : Λ) =>
    halfU A dim σ P mat Pi readers Θ code hr ρ FC pC yC (s, oC) (x, t) with hhC
  set dv := fun (x y c' : WordIdx dim [a]) => Expr.value dim mat dup ((appendEquiv dim [a] [a]).symm (x, y)) c' with hdv
  have e1 : ∀ x y c', Expr.value dim mat dup ((appendEquiv dim [a] [a]).symm (x, y)) c' = dv x y c' := fun _ _ _ => rfl
  simp only [e1]
  change (∑ x, ∑ y, (∑ r, (∑ x', ∑ y', (∑ s, hA i x' s * hB s y' r) * dv x' y' x) * hC r y j) * dv x y c) =
    ∑ x, ∑ y, (∑ s, hA i x s * ∑ x', ∑ y', (∑ r, hB s x' r * hC r y' j) * dv x' y' y) * dv x y c
  have hco' : ∀ x₁ x₂ x₃, ∑ c₁, dv x₁ x₂ c₁ * dv c₁ x₃ c = ∑ c₂, dv x₂ x₃ c₂ * dv x₁ c₂ c := fun x₁ x₂ x₃ =>
    hco x₁ x₂ x₃ c
  have L : (∑ x, ∑ y, (∑ r, (∑ x', ∑ y', (∑ s, hA i x' s * hB s y' r) * dv x' y' x) * hC r y j) * dv x y c) =
      ∑ x₁, ∑ x₂, ∑ x₃, ∑ s, ∑ r, hA i x₁ s * hB s x₂ r * hC r x₃ j * ∑ c₁, dv x₁ x₂ c₁ * dv c₁ x₃ c := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      ⟨fun p => (p.2.2.2.1, (p.2.2.2.2.1, (p.2.1, (p.2.2.2.2.2, (p.2.2.1, p.1))))),
       fun q => (q.2.2.2.2.2, (q.2.2.1, (q.2.2.2.2.1, (q.1, (q.2.1, q.2.2.2.1))))),
       fun _ => rfl, fun _ => rfl⟩ _ _ fun p => by simp only [Equiv.coe_fn_mk]; ring
  have R : (∑ x, ∑ y, (∑ s, hA i x s * ∑ x', ∑ y', (∑ r, hB s x' r * hC r y' j) * dv x' y' y) * dv x y c) =
      ∑ x₁, ∑ x₂, ∑ x₃, ∑ s, ∑ r, hA i x₁ s * hB s x₂ r * hC r x₃ j * ∑ c₂, dv x₂ x₃ c₂ * dv x₁ c₂ c := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      ⟨fun p => (p.1, (p.2.2.2.1, (p.2.2.2.2.1, (p.2.2.1, (p.2.2.2.2.2, p.2.1))))),
       fun q => (q.1, (q.2.2.2.2.2, (q.2.2.2.1, (q.2.1, (q.2.2.1, q.2.2.2.2.1))))),
       fun _ => rfl, fun _ => rfl⟩ _ _ fun p => by simp only [Equiv.coe_fn_mk]; ring
  rw [L, R]
  simp only [hco']

end Forest

end SymPlGH.Paper.Section14Record
