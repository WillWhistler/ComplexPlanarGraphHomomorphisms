module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireReaderCoaction
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedExtended
public import SymPlGH.Evaluation.Odd.Record.PairOneSourceMembers
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint slices of the head actions of the old codes are actual

Section 15 (`c_0^* (I ⊗ p_0)` with `c_0` the passage of the outer code through the
carrier and `p_0` its copied point), Section 15 (actual maps and their adjoints), Lemmas 13.19 and 15.17.

The old code of the shore `o` acts on the pair word `l(s, e) l(s, −e)` of a fused letter by the blocks
`B_p = B_(r_o p)` of its passage through the head letter at its copied point `r_o`, beside the identity on the second
letter (the head action). Its adjoint slices `B_pᴴ ⊗ I` have the coaction `y ↦ Σ_p e_p ⊗ (B_pᴴ ⊗ I) y`, which is
`c_0^* (I ⊗ e_(r_o))` beside the wire of the second letter: a member, since the passage of the code through the head
letter and the state of the copied point are members and the members are closed under adjoints, series and parallel
composition.

* `CodeRanges.letterCoactionAdj_of_point`: the coaction of the adjoint blocks `B_(p, j)ᴴ` of the passage of a code
  through a charged letter at the output of a point is a member when the state of the point is (no Hermitian blocks
  are needed: the coaction is the adjoint `c^* (I ⊗ e_p)` itself).
* `CodeRanges.coactionBeside`: a coaction at a letter beside the wire of a second letter is a coaction at the word of
  the two letters.
* `FrobNewCodes.Placement.headCoactionAdj`: at the extended family placed by ranges, the coaction of the adjoint slices
  of the head action of the old code of a shore on the pair word of a fused letter is a member from the pin chart of
  the pair to the chart of the code and the pin chart of the pair.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

section Coaction

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp Notation.cw Notation.cwi

namespace CodeRanges

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {V W : ℕ → F.Carrier (Fin qP)}
  (Cr : CodeRanges D period F V W)

/-- **The coaction of the adjoint blocks of a passage at the output of a point is actual** (Section 15): at a
family of codes placed by ranges with the identity of the range of every code a member, when the state `e_p` of the
point `p` is a member at the chart of the code, the coaction `y ↦ Σ_j e_j ⊗ B_(p, j)ᴴ y` of the adjoint blocks of the
passage `c` of the code `t` through the carrier of a charged letter is a member from the letter to the code and the
letter: it is `c^* (I ⊗ e_p)`, since `B_(p, j)ᴴ (y, z) = conj c((z, p), (j, y))`. -/
theorem letterCoactionAdj_of_point
    (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
      (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
    (Cp : FramedCyclicPresentation D period) (positive : 0 < qP) (adj : (Lp).AdjointClosed) (t : σ)
    (x : Fin (Charged.dLetters period)) (hx : Charged.IsKeptD period x) (p : (F.code t).H)
    (point : (Matrix.of fun (d : (F.code t).H) (_ : Unit) => if d = p then (1 : ℂ) else 0) ∈
      (Lp).currentCodeMapBank (shores (.empty : Word (Letter (Lp)))) (shores (Cr.amb t))
        (currents (.empty : Word (Letter (Lp)))) (currents (Cr.amb t)) (emptyChart qP) (Cr.codeChart t)) :
    (fun (cy : (F.code t).H × Fin qP) y =>
        (passageBlock ((chargedSel period V W (Charged.chargeOf period x)).pass t) p cy.1)ᴴ cy.2 y) ∈
      (Lp).currentCodeMapBank (shores (chargedLetterWord D period x))
        (Fin.append (shores (Cr.amb t)) (shores (chargedLetterWord D period x)))
        (currents (chargedLetterWord D period x))
        (Fin.append (currents (Cr.amb t)) (currents (chargedLetterWord D period x)))
        (wordPinChart (chargedLetterWord D period x))
        (orderedProductChart (Cr.codeChart t) (wordPinChart (chargedLetterWord D period x))) := by
  have hpass := adj (Cr.chargedPass_mem full Cp positive x hx t)
  have hstate := bank_stateRight (letter_wire Cp positive x) point
  have h := (Lp).currentCodeMapBank_series
    (by
      convert orderedProductChart_isometry (wordPinChart (chargedLetterWord D period x)) (Cr.codeChart t)
        (letter_iso x) (rangeChart_iso (Cr.ambIso t) (Cr.embIso t))) hstate hpass
  have e : ((chargedSel period V W (Charged.chargeOf period x)).pass t)ᴴ *
      ((1 : Matrix (Fin qP) (Fin qP) ℂ) ⊗ₖ (Matrix.of fun (d : (F.code t).H) (_ : Unit) =>
        if d = p then (1 : ℂ) else 0)).submatrix id (fun y => (y, ())) =
      (fun (cy : (F.code t).H × Fin qP) y =>
        (passageBlock ((chargedSel period V W (Charged.chargeOf period x)).pass t) p cy.1)ᴴ cy.2 y :
        Matrix ((F.code t).H × Fin qP) (Fin qP) ℂ) := by
    ext ⟨j, y⟩ z
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  rw [e] at h
  exact h

/-- **A coaction at a letter beside the wire of a second letter is a coaction at the word of the two letters** (two
gadgets side by side form a gadget, Section 13). -/
theorem coactionBeside (Cp : FramedCyclicPresentation D period) (positive : 0 < qP) (t : σ)
    (x₁ x₂ : Fin (Charged.dLetters period)) {T : Matrix ((F.code t).H × Fin qP) (Fin qP) ℂ}
    (hT : T ∈ (Lp).currentCodeMapBank (shores (chargedLetterWord D period x₁))
        (Fin.append (shores (Cr.amb t)) (shores (chargedLetterWord D period x₁)))
        (currents (chargedLetterWord D period x₁))
        (Fin.append (currents (Cr.amb t)) (currents (chargedLetterWord D period x₁)))
        (wordPinChart (chargedLetterWord D period x₁))
        (orderedProductChart (Cr.codeChart t) (wordPinChart (chargedLetterWord D period x₁)))) :
    (fun (cy : (F.code t).H × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) [x₁, x₂]) y =>
        T (cy.1, cy.2.1) y.1 *
          (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => qP) [x₂])
            (WordIdx (fun _ : Fin (Charged.dLetters period) => qP) [x₂]) ℂ) cy.2.2 y.2) ∈
      (Lp).currentCodeMapBank (shores (cw [x₁, x₂])) (Fin.append (shores (Cr.amb t)) (shores (cw [x₁, x₂])))
        (currents (cw [x₁, x₂])) (Fin.append (currents (Cr.amb t)) (currents (cw [x₁, x₂])))
        (chargedWordChart D period [x₁, x₂])
        (orderedProductChart (Cr.codeChart t) (chargedWordChart D period [x₁, x₂])) := by
  have h1 := one_mem_bank_pinChart (thetaData Cp positive) (cw [x₂]) (cwi [x₂]).symm
  have hm := (Lp).currentCodeMapBank_parallel hT h1
  have ha := (Lp).currentCodeMapBank_assocOutputRight hm
  have k := (Lp).currentCodeMapBank_recastCuts ha rfl rfl (shores_tensor _ _).symm
    (congrArg (Fin.append (shores (Cr.amb t))) (shores_tensor _ _).symm) (currents_tensor _ _).symm
    (congrArg (Fin.append (currents (Cr.amb t))) (currents_tensor _ _).symm)
    (Equiv.refl (WordIdx (fun _ : Fin (Charged.dLetters period) => qP) [x₁, x₂]))
    (Equiv.refl ((F.code t).H × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) [x₁, x₂]))
    (A' := chargedWordChart D period [x₁, x₂])
    (B' := orderedProductChart (Cr.codeChart t) (chargedWordChart D period [x₁, x₂]))
    (by ext z ⟨y₁, y₂⟩; rfl) (by ext z ⟨c, y₁, y₂⟩; rfl)
  exact k

end CodeRanges

end Coaction

section Head

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp Notation.cw_2

namespace FrobNewCodes.Placement

variable {N : FrobNewCodes S} (Np : N.Placement) (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- **The adjoint slices of the head action of an old code are actual** (Lemma 15.17): at the
extended family placed by ranges, the coaction `y ↦ Σ_p e_p ⊗ (B_pᴴ ⊗ I) y` of the adjoint blocks
`B_p = B_(r_o, p)` of the passage of the old code of the shore `o` through the head letter of the pair of a fused
letter at its copied point `r_o`, beside the identity on the second letter, is a member from the pin chart of the pair
to the chart of the code and the pin chart of the pair. -/
theorem headCoactionAdj (finite : C.HasFiniteRawType) (o : Bool) (j : Fin 2) :
    (fun (cy : (N.family.code (Sum.inl o)).H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (chargedPair period j)) y =>
      (passageBlock ((chargedSel period N.V' N.W' (Charged.chargeOf period
          (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))).pass
          (Sum.inl o)) (outerCopiedPoint S.charts o) cy.1)ᴴ cy.2.1 y.1 *
        (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
            [Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1)))])
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
            [Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1)))]) ℂ)
          cy.2.2 y.2) ∈
      (Lp).currentCodeMapBank (shores (cw (chargedPair period j)))
        (Fin.append (shores ((Np.familyRanges xfer roots C conj keep).amb (Sum.inl o)))
          (shores (cw (chargedPair period j))))
        (currents (cw (chargedPair period j)))
        (Fin.append (currents ((Np.familyRanges xfer roots C conj keep).amb (Sum.inl o)))
          (currents (cw (chargedPair period j))))
        (pairPinChart D period j)
        (orderedProductChart ((Np.familyRanges xfer roots C conj keep).codeChart (Sum.inl o))
          (pairPinChart D period j)) := by
  have positive : 0 < q := by
    obtain ⟨i, -⟩ := Y.sLive
    exact Fin.pos i
  have point := outerCode_copiedPoint xfer S.charts C finite roots o
  rw [← Np.familyRanges_codeChart_inl xfer roots C conj keep] at point
  have hT := (Np.familyRanges xfer roots C conj keep).letterCoactionAdj_of_point
    (Np.familyRanges_full xfer roots C conj keep) C positive (fun h => local_adjoint C conj keep h) (Sum.inl o)
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))
    (Charged.isKeptD_pairDeg period _) (outerCopiedPoint S.charts o) point
  have hB := (Np.familyRanges xfer roots C conj keep).coactionBeside C positive (Sum.inl o)
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1)))) hT
  exact hB

end FrobNewCodes.Placement

end Head

end SymPlGH.Evaluation.Odd.Record
