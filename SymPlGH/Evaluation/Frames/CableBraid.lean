module

public import SymPlGH.Evaluation.Odd.Opened.Cable
public import SymPlGH.Core.ProbeHalfBraidRestriction

/-!
# Half-braids of cabled passages

Section 13: crossings extend to words by cabling; interchanging disjoint crossings, the braid relations and
inverse cancellations give the permutation laws, so the single-strand naturalities give naturality for all
these diagrams.

A half-braid `ProbeHalfBraid C R S` says that the crossing `C` of a code `P` through a code `Q`
is natural for the passages `R`, `S` of the two codes through a carrier. Here the code `P` is
replaced by a word of codes: if every letter of the word satisfies the half-braid with `Q`, then
the cabled crossing of the word through `Q` satisfies it with the cabled passage of the word
(`ProbeHalfBraid.cablePass`). The proof is by induction on the word with the joint passage of
two codes (`ProbeHalfBraid.jointPass`) and relabelling (`ProbeHalfBraid.reindexPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Matrix

variable {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]

omit [DecidableEq X] [DecidableEq Q] in
/-- Relabelling the passing code along a bijection preserves the half-braid. -/
theorem ProbeHalfBraid.reindexPass {P P' : Type} [Fintype P] [DecidableEq P] [Fintype P']
    [DecidableEq P'] (e : P' ≃ P) {C : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (X × P) (P × X) ℂ}
    {S : Matrix (X × Q) (Q × X) ℂ} (h : ProbeHalfBraid C R S) :
    ProbeHalfBraid (Odd.Opened.reindexPass e C) (Odd.Opened.reindexPass e R) S := by
  intro p u q v
  have key := h (e p) (e u) q v
  let eL : P' × Q ≃ P × Q := e.prodCongr (Equiv.refl Q)
  let eR : Q × P' ≃ Q × P := (Equiv.refl Q).prodCongr e
  have lhs : (∑ i : P' × Q, Odd.Opened.reindexPass e C (v, u) i •
      (passageBlock (Odd.Opened.reindexPass e R) i.1 p * passageBlock S i.2 q)) =
      ∑ i : P × Q, C (v, e u) i • (passageBlock R i.1 (e p) * passageBlock S i.2 q) :=
    Fintype.sum_equiv eL _ _ (fun _ => rfl)
  have rhs : (∑ j : Q × P', Odd.Opened.reindexPass e C j (p, q) •
      (passageBlock S v j.1 * passageBlock (Odd.Opened.reindexPass e R) u j.2)) =
      ∑ j : Q × P, C j (e p, q) • (passageBlock S v j.1 * passageBlock R (e u) j.2) :=
    Fintype.sum_equiv eR _ _ (fun _ => rfl)
  rw [lhs, rhs]
  exact key

/-- **The half-braid of a joint code.** If two codes satisfy the half-braid with a third code
through a carrier, so does their joint code with the joint crossing. -/
theorem ProbeHalfBraid.jointPass {P₁ P₂ : Type} [Fintype P₁] [DecidableEq P₁] [Fintype P₂]
    [DecidableEq P₂] {C₁ : Matrix (Q × P₁) (P₁ × Q) ℂ} {C₂ : Matrix (Q × P₂) (P₂ × Q) ℂ}
    {R₁ : Matrix (X × P₁) (P₁ × X) ℂ} {R₂ : Matrix (X × P₂) (P₂ × X) ℂ}
    {S : Matrix (X × Q) (Q × X) ℂ} (h₁ : ProbeHalfBraid C₁ R₁ S) (h₂ : ProbeHalfBraid C₂ R₂ S) :
    ProbeHalfBraid (Odd.Opened.jointPass C₁ C₂) (Odd.Opened.jointPass R₁ R₂) S := by
  rintro ⟨p₁, p₂⟩ ⟨u₁, u₂⟩ q v
  -- the common value
  set T : Matrix X X ℂ := ∑ x : (Q × P₂) × (Q × P₁), (C₂ x.1 (p₂, q) * C₁ x.2 (p₁, x.1.1)) •
      (passageBlock S v x.2.1 * passageBlock R₁ u₁ x.2.2 * passageBlock R₂ u₂ x.1.2) with hT
  have lhs : (∑ i : (P₁ × P₂) × Q, Odd.Opened.jointPass C₁ C₂ (v, (u₁, u₂)) i •
      (passageBlock (Odd.Opened.jointPass R₁ R₂) i.1 (p₁, p₂) * passageBlock S i.2 q)) = T := by
    have e1 : (∑ i : (P₁ × P₂) × Q, Odd.Opened.jointPass C₁ C₂ (v, (u₁, u₂)) i •
        (passageBlock (Odd.Opened.jointPass R₁ R₂) i.1 (p₁, p₂) * passageBlock S i.2 q)) =
        ∑ x : ((P₁ × P₂) × Q) × Q, (C₁ (v, u₁) (x.1.1.1, x.2) * C₂ (x.2, u₂) (x.1.1.2, x.1.2)) •
          (passageBlock R₁ x.1.1.1 p₁ * (passageBlock R₂ x.1.1.2 p₂ * passageBlock S x.1.2 q)) := by
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [passageBlock_jointPass, Matrix.mul_assoc]
      change (passageBlock C₁ u₁ i.1.1 * passageBlock C₂ u₂ i.1.2) v i.2 • _ = _
      rw [Matrix.mul_apply, Finset.sum_smul]
      rfl
    let e : ((P₁ × P₂) × Q) × Q ≃ (P₁ × Q) × (P₂ × Q) :=
      { toFun := fun x => ((x.1.1.1, x.2), (x.1.1.2, x.1.2))
        invFun := fun y => (((y.1.1, y.2.1), y.2.2), y.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have e2 : (∑ x : ((P₁ × P₂) × Q) × Q, (C₁ (v, u₁) (x.1.1.1, x.2) * C₂ (x.2, u₂) (x.1.1.2, x.1.2)) •
          (passageBlock R₁ x.1.1.1 p₁ * (passageBlock R₂ x.1.1.2 p₂ * passageBlock S x.1.2 q))) =
        ∑ y : P₁ × Q, C₁ (v, u₁) y • (passageBlock R₁ y.1 p₁ *
          ∑ z : P₂ × Q, C₂ (y.2, u₂) z • (passageBlock R₂ z.1 p₂ * passageBlock S z.2 q)) := by
      refine (Fintype.sum_equiv e _ (fun y => (C₁ (v, u₁) y.1 * C₂ (y.1.2, u₂) y.2) •
          (passageBlock R₁ y.1.1 p₁ * (passageBlock R₂ y.2.1 p₂ * passageBlock S y.2.2 q)))
          (fun _ => rfl)).trans ?_
      rw [← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_smul, smul_smul]
    have e3 : (∑ y : P₁ × Q, C₁ (v, u₁) y • (passageBlock R₁ y.1 p₁ *
          ∑ z : P₂ × Q, C₂ (y.2, u₂) z • (passageBlock R₂ z.1 p₂ * passageBlock S z.2 q))) =
        ∑ j : Q × P₂, C₂ j (p₂, q) • ((∑ y : P₁ × Q, C₁ (v, u₁) y •
          (passageBlock R₁ y.1 p₁ * passageBlock S y.2 j.1)) * passageBlock R₂ u₂ j.2) := by
      simp only [h₂ p₂ u₂ q, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, Matrix.sum_mul,
        Matrix.smul_mul, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_comm, Matrix.mul_assoc]
    have e4 : (∑ j : Q × P₂, C₂ j (p₂, q) • ((∑ y : P₁ × Q, C₁ (v, u₁) y •
          (passageBlock R₁ y.1 p₁ * passageBlock S y.2 j.1)) * passageBlock R₂ u₂ j.2)) = T := by
      simp only [h₁ p₁ u₁ _ v, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
      rw [hT]
      conv_rhs => rw [← Finset.univ_product_univ, Finset.sum_product]
    rw [e1, e2, e3, e4]
  have rhs : (∑ j : Q × (P₁ × P₂), Odd.Opened.jointPass C₁ C₂ j ((p₁, p₂), q) •
      (passageBlock S v j.1 * passageBlock (Odd.Opened.jointPass R₁ R₂) (u₁, u₂) j.2)) = T := by
    have e1 : (∑ j : Q × (P₁ × P₂), Odd.Opened.jointPass C₁ C₂ j ((p₁, p₂), q) •
        (passageBlock S v j.1 * passageBlock (Odd.Opened.jointPass R₁ R₂) (u₁, u₂) j.2)) =
        ∑ m : (Q × (P₁ × P₂)) × Q, (C₁ (m.1.1, m.1.2.1) (p₁, m.2) * C₂ (m.2, m.1.2.2) (p₂, q)) •
          (passageBlock S v m.1.1 * passageBlock R₁ u₁ m.1.2.1 * passageBlock R₂ u₂ m.1.2.2) := by
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [passageBlock_jointPass, ← Matrix.mul_assoc]
      change (passageBlock C₁ m.2.1 p₁ * passageBlock C₂ m.2.2 p₂) m.1 q • _ = _
      rw [Matrix.mul_apply, Finset.sum_smul]
      rfl
    let e : (Q × (P₁ × P₂)) × Q ≃ (Q × P₂) × (Q × P₁) :=
      { toFun := fun m => ((m.2, m.1.2.2), (m.1.1, m.1.2.1))
        invFun := fun x => ((x.2.1, (x.2.2, x.1.2)), x.1.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e1, hT]
    exact Fintype.sum_equiv e _ _ (fun m => by simp only [e, Equiv.coe_fn_mk]; rw [mul_comm])
  rw [lhs, rhs]

/-- **Lemma 13.19, cabling.** If every letter of a word of codes satisfies the half-braid with a
code `Q` through a carrier, the cabled crossing of the word through `Q` satisfies it with the
cabled passage of the word. -/
theorem ProbeHalfBraid.cablePass : ∀ {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (cr : ∀ i, Matrix (Q × C i) (C i × Q) ℂ)
    (pass : ∀ i, Matrix (X × C i) (C i × X) ℂ) (S : Matrix (X × Q) (Q × X) ℂ),
    (∀ i, ProbeHalfBraid (cr i) (pass i) S) →
    ProbeHalfBraid (Odd.Opened.cablePass cr) (Odd.Opened.cablePass pass) S
  | 0, C, _, _, cr, pass, S, _ => by
    have one : ∀ (Z : Type) [Fintype Z] [DecidableEq Z]
        (P : ∀ i : Fin 0, Matrix (Z × C i) (C i × Z) ℂ) (a c : ∀ i : Fin 0, C i),
        passageBlock (Odd.Opened.cablePass P) a c = 1 := by
      intro Z _ _ P a c
      rw [passageBlock_cablePass]
      simp [cableBlocks]
    intro p u q v
    have e1 : ∀ i : (∀ i : Fin 0, C i) × Q, Odd.Opened.cablePass cr (v, u) i =
        (1 : Matrix Q Q ℂ) v i.2 := fun i => by
      have := congrFun (congrFun (one Q cr u i.1) v) i.2
      exact this
    have e2 : ∀ j : Q × (∀ i : Fin 0, C i), Odd.Opened.cablePass cr j (p, q) =
        (1 : Matrix Q Q ℂ) j.1 q := fun j => by
      have := congrFun (congrFun (one Q cr j.2 p) j.1) q
      exact this
    simp only [e1, e2, one X pass, Matrix.one_mul, Matrix.mul_one, Fintype.sum_prod_type,
      Matrix.one_apply, ite_smul, one_smul, zero_smul]
    simp [Finset.sum_const]
  | k + 1, C, _, _, cr, pass, S, h => by
    rw [cablePass_succ cr, cablePass_succ pass]
    apply ProbeHalfBraid.reindexPass
    apply ProbeHalfBraid.jointPass (h 0)
    exact ProbeHalfBraid.cablePass (fun i => cr i.succ) (fun i => pass i.succ) S
      (fun i => h i.succ)

end SymPlGH.Evaluation.Frames
