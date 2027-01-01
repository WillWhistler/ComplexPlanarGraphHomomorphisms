module

public import SymPlGH.Paper.Section14StepsPermutedParts

/-!
# Strings of wires passed with permutations (Step P (iv), the passage of the list wire)

* `succ_compress`: the successive passage of two compressed passages is the compression of the
  successive passage, when the range projection commutes with the second;
* `succ_exchange`: `(1 ⊗ G') B` after `(1 ⊗ G) A` is `(1 ⊗ G' G)` after `B` after `A`, when `B` slides
  through `G`;
* `tau_mul`: the reorder of the slots for `π' π` is the composite of those for `π` and `π'`;
* `stringPasses_Pn` (**Step P (iv), strings**): the passage of the list wire through the string `Y Y'`
  is the passage through `Y` followed by that through `Y'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPermutedStrings

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
open SymPlGH.Paper.StepsPermuted SymPlGH.Paper.StepsPermutedParts
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Two lemmas on successive passages -/

section Succ

variable {Y Z T Kc : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype T]
  [DecidableEq T] [Fintype Kc] [DecidableEq Kc]

theorem permSum_rev3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem permSum_cycle3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The successive passage of two compressed passages** is the compression of the successive
passage, when the range projection of the coordinates commutes with the second passage. -/
theorem succ_compress (E : Matrix T Kc ℂ) (iso : Eᴴ * E = 1) (c₁ : Matrix (Y × T) (T × Y) ℂ)
    (c₂ : Matrix (Z × T) (T × Z) ℂ)
    (comm : c₂ * ((E * Eᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ (E * Eᴴ)) * c₂) :
    successiveCarrierPassage (((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * c₁ * (E ⊗ₖ (1 : Matrix Y Y ℂ)))
        (((1 : Matrix Z Z ℂ) ⊗ₖ Eᴴ) * c₂ * (E ⊗ₖ (1 : Matrix Z Z ℂ))) =
      ((1 : Matrix (Y × Z) (Y × Z) ℂ) ⊗ₖ Eᴴ) * successiveCarrierPassage c₁ c₂ *
        (E ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) := by
  apply CodeFamily.passage_ext
  intro l' l
  ext ⟨y₁, y₂⟩ ⟨z₁, z₂⟩
  rw [passageBlock_successiveCarrierPassage, PermPasses.passageBlock_conj]
  simp only [passageBlock_successiveCarrierPassage, PermPasses.passageBlock_conj, Matrix.sum_apply,
    Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, Matrix.conjTranspose_apply]
  set bp : T → T → ℂ := fun H C => passageBlock c₁ H C y₁ z₁
  set bq : T → T → ℂ := fun A H => passageBlock c₂ A H y₂ z₂
  have hc : ∀ A H, ∑ H', (E * Eᴴ) H' H * bq A H' = ∑ A', (E * Eᴴ) A A' * bq A' H := by
    intro A H
    have e := congrFun (congrFun ((matrixPassNatural_iff_block _ _ _).mp comm A H) y₂) z₂
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using e
  have hp : ∀ H' H, (E * Eᴴ) H' H = ∑ h, E H' h * star (E H h) := by
    intro H' H
    simp only [Matrix.mul_apply, conjTranspose_apply]
  have proj : ∀ (A' : T) (l' : Kc), ∑ A, star (E A l') * (E * Eᴴ) A A' = star (E A' l') := by
    intro A' l'
    have e : Eᴴ * (E * Eᴴ) = Eᴴ := by rw [← Matrix.mul_assoc, iso, Matrix.one_mul]
    have h := congrFun (congrFun e l') A'
    rw [Matrix.mul_apply] at h
    simpa only [conjTranspose_apply] using h
  change ∑ h, (∑ H, ∑ C, star (E H h) * E C l * bp H C) *
      (∑ A, ∑ H', star (E A l') * E H' h * bq A H') =
    ∑ A, ∑ C, star (E A l') * E C l * ∑ H, bp H C * bq A H
  calc ∑ h, (∑ H, ∑ C, star (E H h) * E C l * bp H C) *
        (∑ A, ∑ H', star (E A l') * E H' h * bq A H')
      = ∑ H, ∑ C, ∑ A, E C l * star (E A l') * bp H C *
          ∑ H', (E * Eᴴ) H' H * bq A H' := by
        simp only [hp]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun H _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun C _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun A _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun H' _ => ?_)
        refine Finset.sum_congr rfl fun h _ => ?_
        ring
    _ = ∑ H, ∑ C, ∑ A, E C l * star (E A l') * bp H C *
          ∑ A', (E * Eᴴ) A A' * bq A' H := by
        simp only [hc]
    _ = ∑ H, ∑ C, ∑ A', E C l * bp H C * bq A' H *
          ∑ A, star (E A l') * (E * Eᴴ) A A' := by
        refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun C _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun A' _ =>
          Finset.sum_congr rfl fun A _ => ?_)
        ring
    _ = ∑ A, ∑ C, star (E A l') * E C l * ∑ H, bp H C * bq A H := by
        simp only [proj]
        simp only [Finset.mul_sum]
        rw [permSum_rev3]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ =>
          Finset.sum_congr rfl fun H _ => ?_
        ring

theorem passageBlock_oneKron_mul (G : Matrix T T ℂ) (M : Matrix (Y × T) (T × Y) ℂ) (h i : T) :
    passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ G) * M) h i = ∑ b, G h b • passageBlock M b i := by
  ext y z
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **Exchanges through a successive passage**: if `B (G ⊗ 1) = (1 ⊗ G) B`, then
`(1 ⊗ G) A` followed by `(1 ⊗ G') B` is `(1 ⊗ G' G)` after `A` followed by `B`. -/
theorem succ_exchange (G G' : Matrix T T ℂ) (A : Matrix (Y × T) (T × Y) ℂ) (B : Matrix (Z × T) (T × Z) ℂ)
    (hB : B * (G ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ G) * B) :
    successiveCarrierPassage (((1 : Matrix Y Y ℂ) ⊗ₖ G) * A) (((1 : Matrix Z Z ℂ) ⊗ₖ G') * B) =
      ((1 : Matrix (Y × Z) (Y × Z) ℂ) ⊗ₖ (G' * G)) * successiveCarrierPassage A B := by
  have hb := (matrixPassNatural_iff_block _ _ _).mp hB
  apply CodeFamily.passage_ext
  intro o i
  ext ⟨y₁, y₂⟩ ⟨z₁, z₂⟩
  rw [passageBlock_successiveCarrierPassage, passageBlock_oneKron_mul]
  simp only [passageBlock_oneKron_mul, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
    Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, Matrix.mul_apply]
  set a : T → ℂ := fun b => passageBlock A b i y₁ z₁
  set bB : T → T → ℂ := fun d h => passageBlock B d h y₂ z₂
  have hb' : ∀ d b, ∑ h, G h b * bB d h = ∑ w, G d w * bB w b := by
    intro d b
    have e := congrFun (congrFun (hb d b) y₂) z₂
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using e
  change ∑ h, (∑ b, G h b * a b) * (∑ d, G' o d * bB d h) =
    ∑ e, (∑ m, G' o m * G m e) * ∑ b, a b * bB e b
  calc ∑ h, (∑ b, G h b * a b) * (∑ d, G' o d * bB d h)
      = ∑ b, ∑ d, G' o d * a b * ∑ h, G h b * bB d h := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine (permSum_rev3 _).trans ?_
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun h _ => by ring
    _ = ∑ b, ∑ d, G' o d * a b * ∑ w, G d w * bB w b := by simp only [hb']
    _ = ∑ e, (∑ m, G' o m * G m e) * ∑ b, a b * bB e b := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine (permSum_cycle3 _).trans ((permSum_cycle3 _).trans ?_)
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

end Succ

/-! ### The passage of the list wire through a string -/

section String

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} (sort : Fin (n + 2) → σ)
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  {π π' : Equiv.Perm σ} {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (K : PermPasses F π Y) (K' : PermPasses F π' Y')
  (eX : ∀ s, F.X s ≃ F.X (π s)) (eX' : ∀ s, F.X s ≃ F.X (π' s)) (eXs : ∀ s, F.X s ≃ F.X ((π' * π) s))

/-- The reorder of the slots for `π' π` is that for `π` followed by that for `π'`. -/
theorem tau_mul : PermPasses.tau sort full eXs = PermPasses.tau sort full eX' * PermPasses.tau sort full eX := by
  refine Equiv.ext fun i => ?_
  simp only [Equiv.Perm.mul_apply, PermPasses.tau, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply (slotSigma sort).injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  generalize slotSigma sort i = p
  rcases p with ⟨s, j⟩
  simp [Equiv.sigmaCongr]
  rfl

/-- **Step P (iv), strings, for the passage of the list wire**: the passage of the list wire through the
string `Y Y'` is the passage through `Y` followed by that through `Y'`. -/
theorem stringPasses_Pn :
    (stringPasses K K').Pn sort R full eXs =
      successiveCarrierPassage (K.Pn sort R full eX) (K'.Pn sort R full eX') := by
  unfold PermPasses.Pn
  rw [succ_compress (PermPasses.listCoords sort R) (PermPasses.E_iso sort R) _ _ (K'.listCable_range sort R full eX')]
  congr 2
  unfold PermPasses.listCable
  rw [succ_exchange _ _ _ _ (K'.cable_exchange n (PermPasses.tau sort full eX)), tau_mul sort full eX eX' eXs,
    map_mul]
  congr 1
  exact orderedCablePassage_successiveCarrierPassage K.fpass K'.fpass (n + 2)

end String

end SymPlGH.Paper.StepsPermutedStrings
