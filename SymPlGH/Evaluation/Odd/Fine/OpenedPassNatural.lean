module

public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.TensorPassing
public import SymPlGH.Evaluation.Odd.Fine.BalDetector

/-!
# Opened passages natural for opened products and units, in the cabled form (Lemma 13.19)

See Section 15.

The squares `tensorOpened_throughMul` and `tensorOpened_throughUnit` restated with the cable
`cablePass'` of the passages and the unitor composite `ρ λ⁻¹`, the form in which the passages of an
object through the words of the balanced word category are cabled (`wordDetector`). The positions
of a component that passes the carriers are supplied by `passesCarrier_tensor`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {P : F.Carrier X} {Q : F.Carrier Y}
  (pP : CPass R V P) (pQ : CPass R V Q)

/-- **An opened passage is natural for an opened product it is natural for**, with the cabled
passage through the product. -/
theorem tensorOpened_cable_mul {ν : Matrix Y (Y × Y) ℂ} {g : Matrix (Y × X) (X × Y) ℂ}
    (hν : Carrier.Hom (Q.tensor Q) Q ν) (hg : Carrier.Hom (P.tensor Q) (Q.tensor P) g)
    (hmat : g * ((1 : Matrix X X ℂ) ⊗ₖ ν) =
      (ν ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y Y X * ((1 : Matrix Y Y ℂ) ⊗ₖ g) *
        (Carrier.assocMat Y X Y)ᴴ * (g ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat X Y Y) :
    (FO R hV hp P pP ◁ ((carrierTensorIso R Q Q hV hp pQ pQ (passesCarrier_tensor R hV hp Q Q pQ pQ)).hom ≫
        carrierHom R hV hp hν (passesCarrier_tensor R hV hp Q Q pQ pQ) pQ)) ≫
        tensorOpened R hV hp hg pP pQ (passesCarrier_tensor R hV hp P Q pP pQ) pQ pP
          (passesCarrier_tensor R hV hp Q P pQ pP) =
      cablePass' (tensorOpened R hV hp hg pP pQ (passesCarrier_tensor R hV hp P Q pP pQ) pQ pP
          (passesCarrier_tensor R hV hp Q P pQ pP))
        (tensorOpened R hV hp hg pP pQ (passesCarrier_tensor R hV hp P Q pP pQ) pQ pP
          (passesCarrier_tensor R hV hp Q P pQ pP)) ≫
        (((carrierTensorIso R Q Q hV hp pQ pQ (passesCarrier_tensor R hV hp Q Q pQ pQ)).hom ≫
          carrierHom R hV hp hν (passesCarrier_tensor R hV hp Q Q pQ pQ) pQ) ▷ FO R hV hp P pP) := by
  have pt := fun {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (P₁ : F.Carrier X₁) (P₂ : F.Carrier X₂) p₁ p₂ => passesCarrier_tensor R hV hp P₁ P₂ p₁ p₂
  have h := tensorOpened_throughMul (R := R) (hV := hV) (hp := hp) hν hg pP pQ (pt P Q pP pQ)
    (pt Q P pQ pP) (pt Q Q pQ pQ) (pt _ _ pP (pt _ _ pQ pQ)) (pt _ _ (pt _ _ pP pQ) pQ)
    (pt _ _ pQ (pt _ _ pP pQ)) (pt _ _ (pt _ _ pQ pP) pQ) (pt _ _ pQ (pt _ _ pQ pP))
    (pt _ _ (pt _ _ pQ pQ) pP) hmat
  simpa only [cablePass', Category.assoc] using h

/-- **An opened passage is natural for an opened unit it is natural for**, with the unitor
composite as the passage through the unit. -/
theorem tensorOpened_cable_unit {v : Matrix Y Unit ℂ} {g : Matrix (Y × X) (X × Y) ℂ}
    (pU : CPass R V (Carrier.unitC F)) (hv : Carrier.Hom (Carrier.unitC F) Q v)
    (hg : Carrier.Hom (P.tensor Q) (Q.tensor P) g)
    (hmat : g * (((1 : Matrix X X ℂ) ⊗ₖ v) * (Carrier.rightUnitorMat X)ᴴ) =
      (v ⊗ₖ (1 : Matrix X X ℂ)) * (Carrier.leftUnitorMat X)ᴴ) :
    (FO R hV hp P pP ◁ ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pQ)) ≫
        tensorOpened R hV hp hg pP pQ (passesCarrier_tensor R hV hp P Q pP pQ) pQ pP
          (passesCarrier_tensor R hV hp Q P pQ pP) =
      ((ρ_ (FO R hV hp P pP)).hom ≫ (λ_ (FO R hV hp P pP)).inv) ≫
        (((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pQ) ▷ FO R hV hp P pP) := by
  have h := tensorOpened_throughUnit (R := R) (hV := hV) (hp := hp) (pU := pU) hv hg pP pQ
    (passesCarrier_tensor R hV hp P Q pP pQ) (passesCarrier_tensor R hV hp Q P pQ pP)
    (passesCarrier_tensor R hV hp _ P pU pP) (passesCarrier_tensor R hV hp P _ pP pU) hmat
  have h' := congrArg (fun t => (ρ_ (FO R hV hp P pP)).hom ≫ t) h
  simpa only [Iso.hom_inv_id_assoc, Category.assoc] using h'

end SymPlGH.Evaluation.Odd.Fine
