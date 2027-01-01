module

public import SymPlGH.Evaluation.Odd.Fine.ShoreHostOpen
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Chains.SeedCurry
public import SymPlGH.Evaluation.Odd.Chains.MoritaWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host map on the seed state (Section 15)

Section 15 (the host isometry `s`; the S-host fixes the seed state).

* `EndAlgebra.seedState_eq_unit`: the seed state `|w⟩⟨w|` of `E` is `u ≫ ((w^* w) ▷ Mᵛ)`;
* `comp_unitLeft_eq_comp_unitRight`: on a map out of the unit, the left and right actions of an
  endomorphism of the unit agree;
* `hostMap_seed`: the host map sends the seed state of `E_p = M Mᵛ` (unit `c coev_M`) of the cut seed
  `w = σ ι^*` (`σ` the opening of a natural vector `w₀` of the carrier) to `c` times the `p`-cut opening of
  the host vector `x` with `G x = (w₀ w₀ᴴ ⊗ 1) cup`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : SymPlGH.MonoidalDagger C}

/-- **On a map out of the unit, the left and right actions of an endomorphism of the unit agree.** -/
theorem comp_unitLeft_eq_comp_unitRight (p : 𝟙_ C ⟶ 𝟙_ C) {X : C} (f : 𝟙_ C ⟶ X) :
    f ≫ unitLeft p X = f ≫ unitRight p X := by
  have e1 : (λ_ (𝟙_ C)).inv ≫ (p ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = p := by
    rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  have e2 : (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ p) ≫ (ρ_ (𝟙_ C)).hom = p := by
    rw [← unitors_equal, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  unfold unitLeft unitRight
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [← Category.assoc] at e1 e2 ⊢
  rw [e1, e2]

end Monoidal

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (P : F.Carrier Y) (Q : F.Carrier Y')
  {capM : Matrix Unit (Y' × Y) ℂ} {cupM : Matrix (Y × Y') Unit ℂ}
  (hcap : CodeFamily.Carrier.Hom (Q.tensor P) (CodeFamily.Carrier.unitC F) capM)
  (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) cupM)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
  (pU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ))
  (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι) (V * Vᴴ))
  (pQP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Q.tensor P) sort R.ι) (V * Vᴴ))


variable
  (pUP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor P) sort R.ι) (V * Vᴴ))
  (pPU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pUQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor Q) sort R.ι) (V * Vᴴ))
  (pQU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pPQ_P : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((P.tensor Q).tensor P) sort R.ι) (V * Vᴴ))
  (pP_QP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (Q.tensor P)) sort R.ι) (V * Vᴴ))
  (pQP_Q : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((Q.tensor P).tensor Q) sort R.ι) (V * Vᴴ))
  (pQ_PQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))
  (snakeL : CodeFamily.Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat Y Y' Y)ᴴ * (cupM ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1)
  (snakeR : CodeFamily.Carrier.leftUnitorMat Y' * (capM ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      CodeFamily.Carrier.assocMat Y' Y Y' * ((1 : Matrix Y' Y' ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat Y')ᴴ = 1)
  (hcapG : capM * capMᴴ = (Fintype.card Y : ℂ) • 1)
  (hcupG : cupMᴴ * cupM = (Fintype.card Y : ℂ) • 1)

  {Y'' : Type} [Fintype Y''] [DecidableEq Y''] (H : F.Carrier Y'')
  {g : Matrix (Y × Y') Y'' ℂ} (hG : CodeFamily.Carrier.Hom H (P.tensor Q) g)
  (pH : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass H sort R.ι) (V * Vᴴ))
  (z : cornerAlg hV) (hz : ∀ a, z * a = a * z) (hidem : z * z = z) (hstar : star z = z)


end Resolution

end SymPlGH.Evaluation.Odd
