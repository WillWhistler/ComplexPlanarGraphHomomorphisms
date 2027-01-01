module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandStripStep

/-!
# The product step of the island comparison at the values of the rails (Lemma 14.37, Section 14.10)

The product step of `halfU_product_step` with the rails given by their values (`railHalf`): the split of the enlarged
COPY after two maps matching their trees read through the identification inside rails of the values `Ra` and `Rb`
matches COPY and the two trees side by side inside the rail of the value `Rab`, when `Rab` is `Ra` and `Rb` joined by
the coevaluation (`halfU_product_rail`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n}

section ProductRail

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

set_option maxHeartbeats 2000000 in
/-- **The product step of the island comparison at the values of the rails.** -/
theorem halfU_product_rail (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (aV a : Fin n) (hσv : σ aV = 1) (hσa : σ a = 1) (e : WordIdx dim [a] ≃ WordIdx dim [aV])
    {Ua Ub : List (Fin n)} (Fa : Expr S [a] Ua) (Fb : Expr S [a] Ub) {pa pb : List ℕ} {ya yb : List (Fin d)}
    (ba : ∀ p ∈ pa, p < Expr.arity Fa) (bb : ∀ p ∈ pb, p < Expr.arity Fb)
    (la : ya.length = pa.length) (lb : yb.length = pb.length)
    (Ea : Expr S [aV, aV, a] Ua) (Eb : Expr S [aV, aV, a] Ub) {pa' pb' : List ℕ} {ya' yb' : List (Fin d)}
    (ba' : ∀ p ∈ pa', p < Expr.arity Ea) (la' : ya'.length = pa'.length)
    (cp : Expr S [aV] [a]) (dup : Expr S [a] [a, a]) (dp : Expr S [aV, aV, a] [aV, aV, a, aV, aV, a])
    (Ra : WordIdx dim Ua → WordIdx dim ([aV] ++ (Ua ++ [a])) → 𝕜)
    (Rb : WordIdx dim Ub → WordIdx dim ([aV] ++ (Ub ++ [a])) → 𝕜)
    (Rab : WordIdx dim (Ua ++ Ub) → WordIdx dim ([aV] ++ ((Ua ++ Ub) ++ [a])) → 𝕜)
    (copy : WordIdx dim [aV] → WordIdx dim [aV] → WordIdx dim [aV] → 𝕜)
    (hdp : ∀ (m : WordIdx dim ([aV, aV, a] ++ [aV, aV, a])) (z : WordIdx dim [aV, aV, a]),
      Expr.value dim mat dp m z =
        (if railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1 = railLegV aV a z ∧
            e (railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1) =
              railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2 ∧
            railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2 = railLegA aV a z then 1 else 0) *
          copy (railLegC aV a z) (railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1)
            (railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2))
    (hcopy : ∀ (b : WordIdx dim ([a] ++ [a])) (c : WordIdx dim [aV]),
      ∑ m₁, ∑ m₂, Expr.value dim mat cp (appendEquiv dim [a] [a] b).1 m₁ *
          Expr.value dim mat cp (appendEquiv dim [a] [a] b).2 m₂ * copy c m₁ m₂ =
        ∑ c', Expr.value dim mat dup b c' * Expr.value dim mat cp c' c)
    (hJ : ∀ (o : WordIdx dim (Ua ++ Ub)) (X : WordIdx dim ([aV] ++ ((Ua ++ Ub) ++ [a]))),
      Rab o X = ∑ x : WordIdx dim ([aV] ++ (Ua ++ [a])), ∑ x' : WordIdx dim ([aV] ++ (Ub ++ [a])),
        Ra (appendEquiv dim Ua Ub o).1 x * Rb (appendEquiv dim Ua Ub o).2 x' *
          (if X = (appendEquiv dim [aV] ((Ua ++ Ub) ++ [a])).symm ((appendEquiv dim [aV] (Ua ++ [a]) x).1,
                (appendEquiv dim (Ua ++ Ub) [a]).symm ((appendEquiv dim Ua Ub).symm
                  ((appendEquiv dim Ua [a] (appendEquiv dim [aV] (Ua ++ [a]) x).2).1,
                    (appendEquiv dim Ub [a] (appendEquiv dim [aV] (Ub ++ [a]) x').2).1),
                  (appendEquiv dim Ub [a] (appendEquiv dim [aV] (Ub ++ [a]) x').2).2)) ∧
              e (appendEquiv dim Ua [a] (appendEquiv dim [aV] (Ua ++ [a]) x).2).2 =
                (appendEquiv dim [aV] (Ub ++ [a]) x').1 then 1 else 0))
    (hbond : ∀ (l : H) (t s₂ : Λ) (k : WordIdx dim [a]) (k' : WordIdx dim [aV]),
      ∑ m, ∑ s, (wordPassageAt σ P [a] l).cinv (t, k) (m, s) * (wordPassageAt σ P [aV] l).cinv (s, k') (e m, s₂) =
        if t = s₂ ∧ e k = k' then 1 else 0)
    (hIa : ∀ ρ, halfU A dim σ P mat Pi readers Θ code hr ρ Ea pa' ya' =
      railHalf σ P aV a Ra (Expr.value dim mat cp) ρ (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) Fa pa ya))
    (hIb : ∀ ρ, halfU A dim σ P mat Pi readers Θ code hr ρ Eb pb' yb' =
      railHalf σ P aV a Rb (Expr.value dim mat cp) ρ (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) Fb pb yb))
    (ρ : H) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp dp (Expr.tensor Ea Eb))
        (([] : List ℕ).map (· + 1) ++ (pa'.map (· + 1) ++ pb'.map (· + (1 + Expr.arity Ea))).map
          (· + (1 + Expr.arity dp))) (ya' ++ yb') =
      railHalf σ P aV a Rab (Expr.value dim mat cp) ρ (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ)
        (Expr.comp dup (Expr.tensor Fa Fb))
        (nilCompMarks (pa.map (· + 1) ++ pb.map (· + (1 + Expr.arity Fa))) dup) (ya ++ yb)) := by
  ext ⟨i, o⟩ ⟨z, j⟩
  rw [halfU_comp_nil_left complete readers_complete]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp only [halfU_tensor complete ρ Ea Eb _ ba']
  rw [← la', List.take_left, List.drop_left, hIa, hIb]
  simp only [railHalf, Matrix.of_apply, nilCompMarks, triL, triM, triR]
  rw [sum_pull_two]
  simp only [hJ]
  rw [sum_pull_ite]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  congr 1
  have hG : ∀ (l : H) {U : List (Fin n)} (F : Expr S [a] U) (pF : List ℕ) (yF : List (Fin d)),
      halfU A dim σ P mat Pi readers Θ code hr l (Expr.comp cp F) (cpMarks cp pF) yF =
        halfU A dim σ P mat Pi readers Θ code hr l F pF yF * (Expr.value dim mat cp ⊗ₖ (1 : Matrix Λ Λ 𝕜)) :=
    fun l U F pF yF => halfU_comp_nil_left complete readers_complete l cp F pF yF
  have hD := fun l : H => halfU_comp_nil_left (A := A) (σ := σ) (mat := mat) (P := P) (Pi := Pi) (Θ := Θ)
    (code := code) (hr := hr) complete readers_complete l dup (Expr.tensor Fa Fb)
    (pa.map (· + 1) ++ pb.map (· + (1 + Expr.arity Fa))) (ya ++ yb)
  simp only [hD, mul_kron_one_apply_sum]
  simp only [halfU_tensor complete _ Fa Fb _ ba]
  rw [← la, List.take_left, List.drop_left]
  have hl1 : ∀ l, leftLift σ [a] l = l := fun l => by simp [leftLift, hσa]
  have hl2 : ∀ l, leftLift σ [aV] l = l := fun l => by simp [leftLift, hσv]
  simp only [leftLift_append, hl1, hl2, Equiv.apply_symm_apply, hdp]
  exact product_core_gen (wordPassageAt σ P [aV] (leftLift σ Ua (leftLift σ Ub ρ))).cinv
    (wordPassageAt σ P [aV] (leftLift σ Ub ρ)).cinv (wordPassageAt σ P [a] ρ).cinv
    (wordPassageAt σ P [a] (leftLift σ Ub ρ)).cinv
    (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ Ub ρ) Fa pa ya)
    (halfU A dim σ P mat Pi readers Θ code hr ρ Fb pb yb) (Expr.value dim mat cp) (Expr.value dim mat dup)
    (fun b => (appendEquiv dim [a] [a] b).1) (fun b => (appendEquiv dim [a] [a] b).2)
    (appendEquiv dim [a] [a]).bijective copy e
    (fun m => railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1)
    (fun m => railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1)
    (fun m => railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2)
    (fun m => railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2)
    (fun m => railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1)
    (fun m => railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2)
    ((appendEquiv dim [aV, aV, a] [aV, aV, a]).trans
      (Equiv.prodCongr ((appendEquiv dim [aV] ([aV] ++ [a])).trans
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim [aV] [a])))
        ((appendEquiv dim [aV] ([aV] ++ [a])).trans
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim [aV] [a]))))).bijective
    (hbond (leftLift σ Ub ρ)) hcopy i _ _ _ _ _ _ _ _ _ j



end ProductRail

end SymPlGH.Paper.Section14Record
