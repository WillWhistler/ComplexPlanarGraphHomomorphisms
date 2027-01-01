module

public import SymPlGH.Paper.Section13StepsCommutativeCode
public import SymPlGH.Paper.Section13StepsBimoduleMaps
public import SymPlGH.Paper.Section14MonoFrameBasis

/-!
# Lemmas 13.18 and 13.26 at one label wire

* `StepsCommutativeCode.commutative_code_full_full`: Lemma 13.18. For a label wire `L_s` with
  `d = n + 2 ≥ 2` labels whose self-passage fixes the copying tensor, the product of its algebra of
  numberings `N` is commutative if and only if the self-passage is the exchange; and then the four
  maps `p`, the product, `γ_i` and `α_g` are given by their formulas in the vectors `e_u` of the list
  wire (`p e_u = e_u` for a numbering `u` and `0` otherwise, `e_u e_v = [u = v] e_u`,
  `γ_i(e_a) = ∑_{u(i) = a} e_u`, `α_g e_u = e_{u ∘ g⁻¹}`), and `N` is the algebra of the functions
  on the `d!` numberings.
* `StepsBimoduleMaps.bimoduleMaps_full`: Lemma 13.26 at the algebra of numberings of one label wire
  with `d = n + 2 ≥ 2` labels whose self-passage fixes the copying tensor, for the wires passed by it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCommutativeCode

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsNumberedAlgebra
open SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsWedderburnExchange
open SymPlGH.Paper.StepsWedderburnFunctions SymPlGH.Paper.MonoFrame
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

/-- With the exchange as self-passage the fused crossing of one label wire is monomial. -/
theorem fusedMono_single (hX : IsExchange (F.cross s s)) : FusedMono (F.single s) := by
  rintro ⟨⟨⟨⟩, a⟩, ⟨⟨⟩, b⟩⟩ ⟨⟨⟨⟩, c⟩, ⟨⟨⟩, d⟩⟩ - hne
  by_contra hq
  apply hne
  simp only [CodeFamily.fusedCross, CodeFamily.fusedBlock]
  rw [dite_eq_left trivial, Matrix.blockDiagonal'_apply, dite_eq_left rfl]
  show F.cross s s (c, d) (a, b) = 0
  refine (hX (c : F.X s) (d : F.X s) (a : F.X s) (b : F.X s)).trans ?_
  split_ifs with h
  · exfalso; apply hq; obtain ⟨rfl, rfl⟩ := h; rfl
  · rfl

/-- A list of the list wire of one label wire is a numbering exactly when it is a regular tuple. -/
theorem isNumbering_iff (t : (F.single s).Tup (codeSort n)) :
    IsNumbering F s n t ↔ IsRegularTup (F.single s) (codeSort n) t := by
  constructor
  · intro h i j e
    exact h (eq_of_heq (Sigma.mk.inj e).2)
  · intro h i j e
    exact h (Sigma.ext rfl (heq_of_eq e))

/-- **Lemma 13.18 (`N` is commutative iff the self-passage is the exchange).** Let `L_s` be a label
wire with `d = n + 2 ≥ 2` labels whose self-passage fixes the copying tensor (a code of the family
`F`), and let `N` be its algebra of numberings in coordinates `R`. (a) The product of `N` is
commutative if and only if the self-passage is the exchange; for this it suffices that `γ_j(e_a)`
and `γ_{j'}(e_b)` commute for two numbers `j ≠ j'` and all labels `a ≠ b`. (b) Then `N` is the
algebra of the functions on the `d!` numberings (products, unit, `γ_j` and renumberings), and the four
maps are given by their formulas in the vectors `e_u` of the list wire: the projection `p = ι ι^*`
fixes `e_u` for a numbering `u` and kills it otherwise; the product of `N` is the pointwise product of
functions on the lists; `γ_j(e_a)` is the sum of the `e_u` over the numberings with `u(j) = a`; and the
renumbering `α_g` sends the vector `e_u` of a numbering `u` to `e_{u ∘ g⁻¹}`. -/
theorem commutative_code_full_full (full : Fintype.card (F.X s) = n + 2) {k : ℕ}
    (R : (F.single s).SlotResolution (codeSort n) k) :
    (((∀ x y : Fin k → ℂ, (famAlg R).mul x y = (famAlg R).mul y x) ↔ IsExchange (F.cross s s)) ∧
    (∀ j j' : Fin ((F.single s).slotCount (codeSort n) ()), j ≠ j' →
      (∀ a b, a ≠ b → (famAlg R).mul ((famWires R (code_full F s n full)).γ () j a)
          ((famWires R (code_full F s n full)).γ () j' b) =
        (famAlg R).mul ((famWires R (code_full F s n full)).γ () j' b)
          ((famWires R (code_full F s n full)).γ () j a)) →
      IsExchange (F.cross s s)) ∧
    (IsExchange (F.cross s s) →
      ∃ Φ : (Numberings (F.single s) (codeSort n) → ℂ) ≃ₗ[ℂ] (Fin k → ℂ),
        (∀ f g, Φ (f * g) = (famAlg R).mul (Φ f) (Φ g)) ∧ Φ 1 = (famAlg R).u ∧
        (∀ j a, Φ (fun x => if x.1 ((F.single s).slotAt (codeSort n) () j) = ⟨(), a⟩ then 1 else 0) =
          (famWires R (code_full F s n full)).γ () j a) ∧
        ∀ (g : SlotPerm ((F.single s).slotCount (codeSort n))) f,
          R.α g *ᵥ Φ f = Φ (f ∘ renNumbering F s n (k := k) g))) ∧
    (IsExchange (F.cross s s) →
      (R.ι * R.ιᴴ = Matrix.diagonal (fun t : (F.single s).Tup (codeSort n) =>
        if IsNumbering F s n t then (1 : ℂ) else 0) ∧
      (∀ x y : Fin k → ℂ, R.ι *ᵥ (famAlg R).mul x y = fun t => (R.ι *ᵥ x) t * (R.ι *ᵥ y) t) ∧
      ∀ j a, R.ι *ᵥ (famWires R (code_full F s n full)).γ () j a = fun t =>
        if IsNumbering F s n t ∧ t ((F.single s).slotAt (codeSort n) () j) = a then 1 else 0) ∧
      (∀ (g : SlotPerm ((F.single s).slotCount (codeSort n))) (u : (F.single s).Tup (codeSort n)),
        IsNumbering F s n u →
          R.ι *ᵥ (R.α g *ᵥ (R.ιᴴ *ᵥ Pi.single u 1)) =
            Pi.single (moveTup (F.single s) (codeSort n) g u) 1) ∧
      ∀ (g : SlotPerm ((F.single s).slotCount (codeSort n))) (u : (F.single s).Tup (codeSort n)),
        tupPlain F s n (moveTup (F.single s) (codeSort n) g u) =
          tupPlain F s n u ∘ (slotPerm (codeSort n) g).symm) := by
  refine ⟨commutative_code_full_core F s n full R, fun hX => ⟨code_listFormulas F s n full R hX,
    fun g u hu => ?_, fun g u => rfl⟩⟩
  have h := fusedMono_single F s hX
  have hr := (isNumbering_iff F s n u).1 hu
  have step : R.α g *ᵥ basisVec (F.single s) (codeSort n) R u =
      basisVec (F.single s) (codeSort n) R (moveTup (F.single s) (codeSort n) g u) := by
    rw [R.α_def, ← mulVec_mulVec, ← mulVec_mulVec, iota_basisVec _ _ R h u hr,
      slotExchange_mulVec_single _ h, basisVec]
  have step' : R.α g *ᵥ (R.ιᴴ *ᵥ Pi.single u 1) =
      basisVec (F.single s) (codeSort n) R (moveTup (F.single s) (codeSort n) g u) := step
  rw [step', iota_basisVec _ _ R h _ (isRegularTup_moveTup _ _ g u hr)]

/-- **Lemma 13.18 (𝒩 is commutative iff the self-passage is the exchange).** The printed statement: `commutative_code_full_full`. -/
alias commutative_code_full := commutative_code_full_full

end SymPlGH.Paper.StepsCommutativeCode

namespace SymPlGH.Paper.StepsBimoduleMaps

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsFamilyTree SymPlGH.Evaluation.Frames
open SymPlGH.Paper.StepsCommutativeCode
open scoped Matrix Kronecker

set_option linter.unusedVariables false in
/-- **Lemma 13.26 (maps with a numbering adjoined).** Let `L_s` be a label wire with `d = n + 2 ≥ 2`
labels whose self-passage fixes the copying tensor (a code of the family `F`), with its algebra of
numberings `N` in coordinates `R`, and let `Y`, `Y'`, `Y''`, `X`, `X'`, `X''` be wires that `L_s`
passes. For maps `T : N ⊗ Y → N ⊗ Y'` and `T' : N ⊗ X → N ⊗ X'` that commute with both actions:
(a) there is one map `T ⊗_N T'` with `(T ⊗_N T')(w ⊗_N v) = T(w) ⊗_N T'(v)`; (b) it commutes with
both actions; (c) the maps that commute with both actions, with the composition, `⊗_N` and the
adjoint, satisfy the identities of matrices; (d) the maps of `N` to itself among them are the
multiplications by the elements of the centre; (e) `1 ⊗ (f ⊗ f') = (1 ⊗ f) ⊗_N (1 ⊗ f')`. -/
theorem bimoduleMaps_full {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)
    (full : Fintype.card (F.X s) = n + 2) {k : ℕ} (R : (F.single s).SlotResolution (codeSort n) k)
    {Y Y' Y'' X X' X'' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype Y''] [DecidableEq Y''] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    [Fintype X''] [DecidableEq X'']
    (P : (F.single s).Carrier Y) (P' : (F.single s).Carrier Y') (P'' : (F.single s).Carrier Y'')
    (Q : (F.single s).Carrier X) (Q' : (F.single s).Carrier X') (Q'' : (F.single s).Carrier X'')
    (T : Matrix (Fin k × Y') (Fin k × Y) ℂ) (T' : Matrix (Fin k × X') (Fin k × X) ℂ)
    (hT : IsBimod (famRegAlg R) (famRefPass R P) (famRefPass R P') T)
    (hT' : IsBimod (famRegAlg R) (famRefPass R Q) (famRefPass R Q') T') :
    -- (a)
    (∃! S : Matrix (Fin k × (Y' × X')) (Fin k × (Y × X)) ℂ,
      ∀ v v', S *ᵥ relTensorP (famRegAlg R) (famRefPass R P) v v' = relTensorP (famRegAlg R) (famRefPass R P') (T *ᵥ v) (T' *ᵥ v')) ∧
    -- (b)
    IsBimod (famRegAlg R) ((famRefPass R P).cable (famRefPass R Q)) ((famRefPass R P').cable (famRefPass R Q')) (bimTensor (famRefPass R P) T T') ∧
    -- (c)
    (∀ (S : Matrix (Fin k × Y'') (Fin k × Y') ℂ) (S' : Matrix (Fin k × X'') (Fin k × X') ℂ),
      IsBimod (famRegAlg R) (famRefPass R P') (famRefPass R P'') S → IsBimod (famRegAlg R) (famRefPass R Q') (famRefPass R Q'') S' →
        bimTensor (famRefPass R P) (S * T) (S' * T') = bimTensor (famRefPass R P') S S' * bimTensor (famRefPass R P) T T') ∧
    bimTensor (famRefPass R P) (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ) (1 : Matrix (Fin k × X) (Fin k × X) ℂ) = 1 ∧
    (∀ (T'' : Matrix (Fin k × Y'') (Fin k × X'') ℂ), IsBimod (famRegAlg R) (famRefPass R Q'') (famRefPass R P'') T'' →
      (bimTensor ((famRefPass R P).cable (famRefPass R Q)) (bimTensor (famRefPass R P) T T') T'').submatrix (reassoc Y' X' Y'')
          (reassoc Y X X'') = bimTensor (famRefPass R P) T (bimTensor (famRefPass R Q) T' T'')) ∧
    IsBimod (famRegAlg R) (famRefPass R P') (famRefPass R P) Tᴴ ∧ IsBimod (famRegAlg R) (famRefPass R Q') (famRefPass R Q) T'ᴴ ∧
    (bimTensor (famRefPass R P) T T')ᴴ = bimTensor (famRefPass R P') Tᴴ T'ᴴ ∧
    -- (d)
    (∀ T₀ : Matrix (Fin k × Unit) (Fin k × Unit) ℂ,
      IsBimod (famRegAlg R) (RefPassage.trivial (Fin k) ℂ) (RefPassage.trivial (Fin k) ℂ) T₀ ↔
        ∃ c : Fin k → ℂ, leftMulR (famRegAlg R) c = rightMulR (famRegAlg R) c ∧ T₀ = leftMulR (famRegAlg R) c ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∧
    -- (e)
    (∀ (f : Matrix Y' Y ℂ) (f' : Matrix X' X ℂ),
      bimTensor (famRefPass R P) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f') =
        (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (f ⊗ₖ f')) :=
  fam_bimoduleMaps R P P' P'' Q Q' Q'' T T' hT hT'

end SymPlGH.Paper.StepsBimoduleMaps
