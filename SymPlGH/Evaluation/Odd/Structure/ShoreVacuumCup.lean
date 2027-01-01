module

public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumReal
public import SymPlGH.Evaluation.Odd.Fine.VacuumCupInvariant
public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly

/-!
# The opened vacuum of a shore is invariant for the cup of its opened COPY (Lemmas 15.16 and 15.17)

Lemma 15.17, Lemma 15.16 (the
vacuum `P_0` of each fine strand, the class average, with the normalised coordinate COPY).

`ShoreSide.vacOpen_cupInvariant`: **the opened vacuum `F(P₀)` of the fine carrier of a shore is invariant for the cup
`F(1) F(COPY)^*` of the opened COPY algebra**, since `P₀` is a symmetric idempotent (`ShoreSide.Vacuum.transpose_eq`)
and the COPY cup is the indicator of the diagonal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted
open scoped Kronecker

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

namespace ShoreSide

variable (σ : ShoreSide F e pt q) (ν : σ.Vacuum) (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pD : CPass O.res V σ.D)

/-- **The opened vacuum is invariant for the cup of the opened COPY of `D`** (Lemma 15.17):
`F(1) F(μ)^* (1 ⊗ F(P₀)) = F(1) F(μ)^* (F(P₀) ⊗ F(P₀))`. -/
theorem vacOpen_cupInvariant :
    CupInvariant (((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (hom_onesCol σ.D σ.D_rowUnit) (passesCarrier_unitC O.res hV hp) pD) ≫
        (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
          (openedCarrierProd σ.D (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) pD
            (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD)))
      (σ.vacOpen ν O hV hp pD) := by
  have h := copy_cup_symm ν.P₀ ν.transpose_eq ν.idem
  rw [← Matrix.conjTranspose_conjTranspose (coordinateCopy (C := σ.S))] at h
  exact carrierCup_cupInvariant O.res hV hp (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
    (hom_onesCol σ.D σ.D_rowUnit) ν.hom (passesCarrier_unitC O.res hV hp) pD
    (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD) h

end ShoreSide

end SymPlGH.Evaluation.Odd
