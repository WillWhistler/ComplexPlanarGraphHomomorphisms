module

public import SymPlGH.Evaluation.Odd.Structure.MixedEntrance

/-!
# The blocks of the two charged passages commute (Theorem 15.11 and Lemma 15.16)

Theorem 15.11 (the mixed half-braid with the literal exchange) and
Lemma 15.16 (the joint passage of the two outer codes past a carrier is magic when
the blocks of the two codes commute).

A half-braid whose exchange is the literal exchange of the two codes says exactly that every block
of the first passage commutes with every block of the second:
`P_{u p} Q_{v q} = Q_{v q} P_{u p}` (`ProbeHalfBraid.blocks_commute_of_literal`). At a support pair of a
cyclic datum this holds for the charged passages of `O_R` at grade `n` and of `O_L` at grade
`(N − 1) n` through both carriers (`OddSupportPair.chargedBlocks_commute_of_cyclic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {P Q X : Type*} [Fintype P] [Fintype Q] [Fintype X] [DecidableEq P] [DecidableEq Q]

/-- **The literal half-braid is block commutation.** -/
theorem ProbeHalfBraid.blocks_commute_of_literal {R : Matrix (X × P) (P × X) ℂ}
    {S : Matrix (X × Q) (Q × X) ℂ} (braid : ProbeHalfBraid (coordinateCodeExchange (D := P) (X := Q)) R S) :
    ∀ a c b d, passageBlock R a c * passageBlock S b d = passageBlock S b d * passageBlock R a c := by
  intro a c b d
  have h := braid c a d b
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, id, Fintype.sum_prod_type, Prod.mk.injEq, ite_smul, one_smul, zero_smul] at h
  simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The blocks of the charged passages of the two outer codes commute** at a support pair of a
cyclic datum: through the right carrier and through the left carrier, at every grade `n` of `O_R`
and `(N − 1) n` of `O_L`. -/
theorem OddSupportPair.chargedBlocks_commute_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) (n : ℕ) :
    let P_R := charts.right.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) P_R
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) Q_L
    (∀ a c b d, passageBlock (carrierPowerPassage P_R n) a c *
        passageBlock (carrierPowerPassage Q_R ((period - 1) * n)) b d =
      passageBlock (carrierPowerPassage Q_R ((period - 1) * n)) b d *
        passageBlock (carrierPowerPassage P_R n) a c) ∧
    ∀ a c b d, passageBlock (carrierPowerPassage P_L n) a c *
        passageBlock (carrierPowerPassage Q_L ((period - 1) * n)) b d =
      passageBlock (carrierPowerPassage Q_L ((period - 1) * n)) b d *
        passageBlock (carrierPowerPassage P_L n) a c := by
  intro P_R P_L Q_L Q_R
  obtain ⟨right, left⟩ := pair.mixedBraids_of_cyclic C finite charts
  exact ⟨(right n).blocks_commute_of_literal, (left n).blocks_commute_of_literal⟩

end SymPlGH.Evaluation.Odd
