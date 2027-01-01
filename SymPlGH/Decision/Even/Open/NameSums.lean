module

public import SymPlGH.Decision.Even.Open.TreeNorm

/-!
# Sums over blocks of names

A sum over the names of disjoint blocks of a product of factors, each reading only the names of its own block (and
names outside all the blocks), is the product of the sums over the blocks (`sumVars_prod_blocks`). This is the
factorization of a contraction into independent parts (Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open scoped BigOperators

/-- **A function reads only the names `X` among the names `Y`**: it agrees at two assignments that agree on `X` and
off `Y`. -/
def ReadsIn (F : (ℕ → ℕ) → ℂ) (X Y : List ℕ) : Prop :=
  ∀ ℓ ℓ', (∀ n, n ∈ X ∨ n ∉ Y → ℓ n = ℓ' n) → F ℓ = F ℓ'

/-- A function that reads only the names `X` among `Y` also reads only the names `X` among every
    `Y'` contained in `Y`. -/
theorem ReadsIn.mono {F : (ℕ → ℕ) → ℂ} {X Y Y' : List ℕ} (h : ReadsIn F X Y) (sub : ∀ n ∈ Y', n ∈ Y) :
    ReadsIn F X Y' := fun ℓ ℓ' e => h ℓ ℓ' fun n hn => e n (hn.imp_right fun h' h'' => h' (sub n h''))

/-- **The sum over disjoint blocks of names of a product of factors**, each reading only the names of its block among
the names of all the blocks, is the product of the sums over the blocks. -/
theorem sumVars_prod_blocks (rng : ℕ → ℕ) :
    ∀ (ps : List (List ℕ × ((ℕ → ℕ) → ℂ))), (ps.flatMap Prod.fst).Nodup →
      (∀ p ∈ ps, ReadsIn p.2 p.1 (ps.flatMap Prod.fst)) → ∀ base : ℕ → ℕ,
        sumVars rng (ps.flatMap Prod.fst) (fun ℓ => (ps.map fun p => p.2 ℓ).prod) base =
          (ps.map fun p => sumVars rng p.1 p.2 base).prod
  | [], _, _, base => by simp [sumVars]
  | (b, f) :: ps, hnd, hr, base => by
      simp only [List.flatMap_cons, List.map_cons, List.prod_cons] at hnd ⊢
      have hnd' : (ps.flatMap Prod.fst).Nodup := (List.nodup_append.mp hnd).2.1
      have hdis : ∀ n ∈ ps.flatMap Prod.fst, n ∉ b := fun n hn hb =>
        (List.nodup_append.mp hnd).2.2 n hb n hn rfl
      have hf : ReadsIn f b (b ++ ps.flatMap Prod.fst) := by
        have := hr (b, f) List.mem_cons_self
        simpa only [List.flatMap_cons] using this
      have hps : ∀ p ∈ ps, ReadsIn p.2 p.1 (ps.flatMap Prod.fst) := by
        intro p hp
        have := hr p (List.mem_cons_of_mem _ hp)
        simp only [List.flatMap_cons] at this
        exact this.mono fun n hn => List.mem_append_right _ hn
      rw [sumVars_append]
      -- the factor of the first block leaves the sum over the other blocks
      have e₁ : ∀ ℓ₁ : ℕ → ℕ, sumVars rng (ps.flatMap Prod.fst) (fun ℓ => f ℓ * (ps.map fun p => p.2 ℓ).prod) ℓ₁ =
          f ℓ₁ * (ps.map fun p => sumVars rng p.1 p.2 ℓ₁).prod := by
        intro ℓ₁
        rw [sumVars_factor rng _ f _ ℓ₁ fun ℓ' h' => hf ℓ' ℓ₁ fun n hn => by
          rcases hn with hn | hn
          · exact h' n (hdis n · hn)
          · exact h' n fun h'' => hn (List.mem_append_right _ h'')]
        rw [sumVars_prod_blocks rng ps hnd' hps ℓ₁]
      simp only [e₁]
      -- the sums over the other blocks do not read the first block
      have e₂ : ∀ ℓ₁ : ℕ → ℕ, Visits rng b base ℓ₁ →
          (ps.map fun p => sumVars rng p.1 p.2 ℓ₁).prod = (ps.map fun p => sumVars rng p.1 p.2 base).prod := by
        intro ℓ₁ hv
        congr 1
        refine List.map_congr_left fun p hp => ?_
        have hp' := hr p (List.mem_cons_of_mem _ hp)
        simp only [List.flatMap_cons] at hp'
        refine sumVars_base_congr rng b p.2 (fun ℓ₂ ℓ₃ h => hp' ℓ₂ ℓ₃ fun n hn => ?_) p.1 ℓ₁ base
          (fun n hn hb => hdis n (List.mem_flatMap.mpr ⟨p, hp, hn⟩) hb) (fun n hn => hv.2 n hn)
        rcases hn with hn | hn
        · exact h n fun hb => hdis n (List.mem_flatMap.mpr ⟨p, hp, hn⟩) hb
        · exact h n fun hb => hn (List.mem_append_left _ hb)
      rw [sumVars_congr_on rng b _ (fun ℓ₁ => f ℓ₁ * (ps.map fun p => sumVars rng p.1 p.2 base).prod) base
        fun ℓ₁ hv => by rw [e₂ ℓ₁ hv], sumVars_mul_right]

end SymPlGH.Decision.Even.Open
