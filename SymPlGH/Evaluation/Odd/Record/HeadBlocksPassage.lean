module

public import SymPlGH.Evaluation.Odd.Record.HeadWeightColumns
public import SymPlGH.Evaluation.Odd.Codes.FrobPassedReader

/-!
# The joint head block of the passage blocks at the copied points (Lemma 15.17)

Lemma 15.17.

The blocks `B_(r_o p)` of the passage of a COPY old code through the head letter at its copied point are orthogonal
projections (`FrobPassLaws.magic_of_isCopy`), and the blocks of the two old codes commute by the half-braid at the
copied points with the literal exchange of the outer codes (`ResolvedChargedData.headPassBlocks_comm`). So the joint
block `D = B_(r_L p) B_(r_R p')` is a self-adjoint idempotent (`ResolvedChargedData.headPassBlock_herm`,
`ResolvedChargedData.headPassBlock_idem`), and so is its conjugate on the second letter of a pair word,
`1 ⊗ conj D ⊗ 1` (`kron_mapStar_herm`, `kron_mapStar_idem`): the carried head block of the right head weights.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Generic

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

end Generic

section Heads

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

namespace ResolvedChargedData

variable (r : ∀ s, S.outer.X s)

/-- The passage blocks of an old code at its copied point are self-adjoint and idempotent. -/
theorem headPassBlock_proj (o : Bool) (j : Fin 2) (p : ((openedNewCodes Dt L).family.code (Sum.inl o)).H) :
    (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
        (r o) p)ᴴ =
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
        (r o) p ∧
    passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
        (r o) p *
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
        (r o) p =
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
        (r o) p := by
  have hA := FrobPassLaws.magic_of_isCopy
    ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).laws (Sum.inl o))
    ((openedNewCodes Dt L).outer_isCopy o)
  exact ⟨(hA.hermitian (r o) p).eq, hA.idempotent (r o) p⟩

variable (flips : ∀ s, S.outer.PointFlips s (r s))
  (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (r o) =
    if x = r o then 1 else 0)

include flips hflip in
/-- **The passage blocks of the two old codes at their copied points commute** (Lemma 15.17). -/
theorem headPassBlocks_comm (j : Fin 2) (pL : ((openedNewCodes Dt L).family.code (Sum.inl false)).H)
    (pR : ((openedNewCodes Dt L).family.code (Sum.inl true)).H) :
    passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl false))
        (r false) pL *
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl true))
        (r true) pR =
    passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl true))
        (r true) pR *
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl false))
        (r false) pL := by
  have e := refRow_mul_half
    ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).braid (Sum.inl false)
      (Sum.inl true)) (r false) (openedNewCodes_copied_row (L := L) r flips hflip false (Sum.inl true)) pL
      (r true) pR
  simp only [FrobNewCodes.family_T_outer (openedNewCodes Dt L) pL pR, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact e

end ResolvedChargedData

end Heads

end SymPlGH.Evaluation.Odd.Record
