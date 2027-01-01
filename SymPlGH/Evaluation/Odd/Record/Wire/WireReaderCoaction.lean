module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePositions
public import SymPlGH.Evaluation.Odd.Record.Member.MemberFrameOps
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coactions of the readers of the charged letters by the old codes are actual

The reader is `ρ := (I ⊗ p_0^*) c_0`, with `c_0` the passage of the outer code through the
carrier and `p_0` its copied point; the copied points and the charged passages are actual, and so are actual maps and
their adjoints (Lemma 13.19, Corollary 15.10, Theorem 15.11, Lemma 15.16).

Every charged letter is read at the copied point of the outer code of its shore: the action of the point `j` is the
block `ρ_j` of the passage `c_0` of the code through the carrier of the letter at the output `p_0` and the input `j`
(`ChargedSupportInputs.reader`, Theorem 15.11). So the reader is `ρ = (I ⊗ p_0^*) c_0`, a composite of actual maps, and
its coaction `y ↦ Σ_j e_j ⊗ ρ_j y` is its adjoint `ρ^* = c_0^* (I ⊗ p_0)`, the blocks being Hermitian:
`ρ_j(y, z) = conj ρ_j(z, y) = conj c_0((z, p_0), (j, y))`.

* `CodeRanges.letterCoactionActual_of_point`: at a family of codes placed by ranges, with the identity of the range of
  every code a member, the coaction of the blocks of the passage of a code through a charged letter at the output of a
  point is actual when the state of the point is a member at the chart of the code and the blocks are Hermitian.
* `FrobNewCodes.Placement.letterCoactionActual`: at the extended family of the new codes of Theorem 13.16 placed by
ranges,
  the coaction of the reader of every charged letter by the old code of its shore is actual; at the two wire letters of
  every shore this is `wireCoactionActual`, and the readers of the charged letters on the lines of the merged frame of a
  resolution are actual (`chargedReaderActual`).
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

open scoped Notation.Lp Notation.cw

namespace CodeRanges

/-- **A state of a code beside a word is a member** (Section 13: two gadgets side by side form a gadget):
`y ↦ y ⊗ e`, from the word to the word followed by the code, when the identity of the word and the state `e` are
members. -/
theorem bank_stateRight {a b : ℕ} {Y X : Type} [Fintype Y] [DecidableEq Y] [Fintype X]
    {u : Fin a → Bool} {p : Fin a → (Lp).PortCurrent} {A : Matrix (Fin a → Fin qP ⊕ Fin qP) Y ℂ}
    {w : Fin b → Bool} {r : Fin b → (Lp).PortCurrent} {J : Matrix (Fin b → Fin qP ⊕ Fin qP) X ℂ}
    {e : Matrix X Unit ℂ} (wire : (1 : Matrix Y Y ℂ) ∈ (Lp).currentCodeMapBank u u p p A A)
    (he : e ∈ (Lp).currentCodeMapBank (shores (.empty : Word (Letter (Lp)))) w
      (currents (.empty : Word (Letter (Lp)))) r (emptyChart qP) J) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ e).submatrix id (fun y => (y, ())) ∈
      (Lp).currentCodeMapBank u (Fin.append u w) p (Fin.append p r) A (orderedProductChart A J) := by
  have h := (Lp).currentCodeMapBank_parallel wire he
  have k := (Lp).currentCodeMapBank_recastCuts (u' := u) (v' := Fin.append u w) (p' := p)
    (q' := Fin.append p r) (A' := A) (B' := orderedProductChart A J) h
    (show a = a + len (.empty : Word (Letter (Lp))) from rfl) rfl
    (funext fun i => Fin.append_left u (shores (.empty : Word (Letter (Lp)))) i) rfl
    (funext fun i => Fin.append_left p (currents (.empty : Word (Letter (Lp)))) i) rfl
    (Equiv.prodPUnit Y).symm (Equiv.refl _)
    (by
      ext z y
      change A _ y * 1 = A z y
      rw [mul_one]
      rfl)
    (by ext; rfl)
  exact k

/-- **A member from a charged letter is a member from the word of the letter** (the word `[x]` of one letter, read on
the coordinates of the letter): the same matrix at the pin chart of the letter and at the chart of the word. -/
theorem bank_letterWord {a : ℕ} {I : Type} [Fintype I] {u : Fin a → Bool} {p : Fin a → (Lp).PortCurrent}
    {A : Matrix (Fin a → Fin qP ⊕ Fin qP) I ℂ} (x : Fin (Charged.dLetters period))
    {T : Matrix (I × Fin qP) (Fin qP) ℂ}
    (h : T ∈ (Lp).currentCodeMapBank (shores (chargedLetterWord D period x))
      (Fin.append u (shores (chargedLetterWord D period x))) (currents (chargedLetterWord D period x))
      (Fin.append p (currents (chargedLetterWord D period x))) (wordPinChart (chargedLetterWord D period x))
      (orderedProductChart A (wordPinChart (chargedLetterWord D period x)))) :
    T ∈ (Lp).currentCodeMapBank (shores (cw [x])) (Fin.append u (shores (cw [x]))) (currents (cw [x]))
      (Fin.append p (currents (cw [x])))
      ((chargedWordChart D period [x]).submatrix id (Equiv.prodPUnit (Fin qP)).symm)
      (orderedProductChart A ((chargedWordChart D period [x]).submatrix id (Equiv.prodPUnit (Fin qP)).symm)) := by
  have hs : shores (cw [x]) = shores (chargedLetterWord D period x) :=
    SlotPlacementData.shores_tensor_empty (chargedLetterWord D period x)
  have hc : currents (cw [x]) = currents (chargedLetterWord D period x) :=
    SlotPlacementData.currents_tensor_empty (chargedLetterWord D period x)
  have hchart : ∀ (z : Fin (len (cw [x])) → Fin qP ⊕ Fin qP) (y : Fin qP),
      ((chargedWordChart D period [x]).submatrix id (Equiv.prodPUnit (Fin qP)).symm) z y =
        wordPinChart (chargedLetterWord D period x) z y := by
    intro z y
    change wordPinChart (chargedLetterWord D period x) (fun i => z (Fin.castAdd 0 i)) y * 1 = _
    rw [mul_one]
    rfl
  have k := (Lp).currentCodeMapBank_recastCuts (u' := shores (cw [x])) (v' := Fin.append u (shores (cw [x])))
    (p' := currents (cw [x])) (q' := Fin.append p (currents (cw [x])))
    (A' := (chargedWordChart D period [x]).submatrix id (Equiv.prodPUnit (Fin qP)).symm)
    (B' := orderedProductChart A ((chargedWordChart D period [x]).submatrix id (Equiv.prodPUnit (Fin qP)).symm))
    h rfl rfl hs.symm (congrArg (Fin.append u) hs).symm hc.symm (congrArg (Fin.append p) hc).symm
    (Equiv.refl (Fin qP)) (Equiv.refl (I × Fin qP)) ?_ ?_
  · exact k
  · ext z y
    exact (hchart z y).symm
  · ext z ⟨i, y⟩
    change A _ i * wordPinChart (chargedLetterWord D period x) _ y = A _ i * _
    rw [hchart]
    rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {V W : ℕ → F.Carrier (Fin qP)}
  (Cr : CodeRanges D period F V W)

/-- **The coaction of the blocks of a passage at the output of a point is actual** (Theorem 15.11: the reader
`ρ := (I ⊗ p^*) c`; Lemma 15.16: actual maps with their adjoints). At a family of codes placed by ranges with the
identity of the range of every code a member, let `ρ_j` be the block of the passage `c` of the code `t` through the
carrier of a charged letter `x` at the output `p` and the input `j`, every `ρ_j` Hermitian, and let the state `e_p` of
the point be a member at the chart of the code. Then the coaction `y ↦ Σ_j e_j ⊗ ρ_j y` is a member from the chart of
the letter to the chart of the code and the letter: it is the adjoint `ρ^* = c^* (I ⊗ e_p)` of the reader, since
`ρ_j(y, z) = conj ρ_j(z, y) = conj c((z, p), (j, y))`. -/
theorem letterCoactionActual_of_point
    (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
      (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
    (Cp : FramedCyclicPresentation D period) (positive : 0 < qP) (adj : (Lp).AdjointClosed) (t : σ)
    (x : Fin (Charged.dLetters period)) (hx : Charged.IsKeptD period x) (p : (F.code t).H)
    (point : (Matrix.of fun (d : (F.code t).H) (_ : Unit) => if d = p then (1 : ℂ) else 0) ∈
      (Lp).currentCodeMapBank (shores (.empty : Word (Letter (Lp)))) (shores (Cr.amb t))
        (currents (.empty : Word (Letter (Lp)))) (currents (Cr.amb t)) (emptyChart qP) (Cr.codeChart t))
    (ρ : (F.code t).H → Matrix (Fin qP) (Fin qP) ℂ)
    (hρ : ∀ j, ρ j = passageBlock ((chargedSel period V W (Charged.chargeOf period x)).pass t) p j)
    (herm : ∀ j, (ρ j).IsHermitian) :
    Cr.LetterCoactionActual t x ρ := by
  have hpass := adj (Cr.chargedPass_mem full Cp positive x hx t)
  have hstate := bank_stateRight (letter_wire Cp positive x) point
  have h := (Lp).currentCodeMapBank_series
    (by
      convert orderedProductChart_isometry (wordPinChart (chargedLetterWord D period x)) (Cr.codeChart t)
        (letter_iso x) (rangeChart_iso (Cr.ambIso t) (Cr.embIso t))) hstate hpass
  have e : ((chargedSel period V W (Charged.chargeOf period x)).pass t)ᴴ *
      ((1 : Matrix (Fin qP) (Fin qP) ℂ) ⊗ₖ (Matrix.of fun (d : (F.code t).H) (_ : Unit) =>
        if d = p then (1 : ℂ) else 0)).submatrix id (fun y => (y, ())) =
      (fun (cy : (F.code t).H × Fin qP) y => ρ cy.1 cy.2 y : Matrix ((F.code t).H × Fin qP) (Fin qP) ℂ) := by
    ext ⟨j, y⟩ z
    have hh := congrFun (congrFun (herm j).eq y) z
    rw [Matrix.conjTranspose_apply, hρ j] at hh
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hρ j]
    rw [← hh]
    rfl
  rw [e] at h
  exact bank_letterWord x h

end CodeRanges

end Coaction

section WireReaders

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}

/-- **The state of the copied point of an outer code is a member at its class chart** (Corollary 15.10): the
reference class of the right numbering on the right shore (`outerCode_pointRight`), of the left numbering on the left
shore (`outerCode_pointLeft`). -/
theorem outerCode_copiedPoint (xfer : FineToLocal D period Y hl hr)
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) (s : Bool) :
    (Matrix.of fun (d : outerClasses (Fin (Fintype.card (Fin q) / pair.leftSupport.card))
        (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) s) (_ : Unit) =>
        if d = outerCopiedPoint charts s then (1 : ℂ) else 0) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
        (shores (outerCodeWord D period s))
        (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
        (currents (outerCodeWord D period s)) (emptyChart q) (outerCodeChart charts s) := by
  cases s
  · exact outerCode_pointLeft xfer charts C finite roots
  · exact outerCode_pointRight xfer charts C finite roots

variable {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S)

/-- **The carrier of a letter of charge `±1` over the extended family passes an old code as the charged carrier of
the support pair** (Lemma 15.17). -/
theorem chargedSel_pass_inl_kept (a : Fin (2 * period)) (ha : Charged.IsKept period a) (s : Bool) :
    (chargedSel period N.V' N.W' a).pass (Sum.inl s) = (chargedCarrier period S.V S.W a).pass s := by
  unfold chargedSel chargedCarrier
  split
  · exact N.V'_pass_inl ⟨_, Charged.isKeptGrade_grade period ha⟩ s
  · exact N.W'_pass_inl ⟨_, Charged.isKeptGrade_val period ha⟩ s

namespace Placement

variable {N} (Np : N.Placement) (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- The chart of an old code in the extended family placed by ranges is its class chart. -/
theorem familyRanges_codeChart_inl (s : Bool) :
    (Np.familyRanges xfer roots C conj keep).codeChart (Sum.inl s) = outerCodeChart S.charts s :=
  Matrix.mul_one _

/-- **The coaction of the reader of every charged letter by the old code of its shore is actual**
(Lemmas 15.16 and 15.17): at the extended family placed by ranges, the letter is read at the copied
point `p_0` of the outer code of
its shore, the action of the point `j` being the block of the passage `c_0` of the code through the carrier of the
letter at the output `p_0` and the input `j` (`ChargedSupportInputs.reader`), a Hermitian projection; the passage
(Theorem 15.11) and the state of the copied point (Corollary 15.10) are members at the class chart of the
code, so the coaction `c_0^* (I ⊗ p_0)` is a member (`CodeRanges.letterCoactionActual_of_point`). -/
theorem letterCoactionActual (finite : C.HasFiniteRawType) (x : Fin (Charged.dLetters period))
    (hx : Charged.IsKeptD period x) :
    (Np.familyRanges xfer roots C conj keep).LetterCoactionActual (N.letterSort (Charged.chargeOf period x)) x
      (S.rd (Charged.chargeOf period x)).proj := by
  have positive : 0 < q := by
    obtain ⟨i, -⟩ := Y.sLive
    exact Fin.pos i
  refine (Np.familyRanges xfer roots C conj keep).letterCoactionActual_of_point
    (Np.familyRanges_full xfer roots C conj keep) C positive (fun h => local_adjoint C conj keep h)
    (N.letterSort (Charged.chargeOf period x)) x hx
    (outerCopiedPoint S.charts (chargedShore period (Charged.chargeOf period x))) ?_
    (S.rd (Charged.chargeOf period x)).proj
    (fun j => (S.reader _ j).trans
      (congrArg
        (fun c => passageBlock c (outerCopiedPoint S.charts (chargedShore period (Charged.chargeOf period x))) j)
        (N.chargedSel_pass_inl_kept _ hx _).symm))
    (S.rd (Charged.chargeOf period x)).herm
  rw [Np.familyRanges_codeChart_inl xfer roots C conj keep]
  exact outerCode_copiedPoint xfer S.charts C finite roots (chargedShore period (Charged.chargeOf period x))

/-- **The coactions of the readers of the two wire letters of a shore are actual** (Theorem 15.11 and Lemma 15.17): the
letters `l(s, d)` at `d = -e` and `d = e`, the wire of the shore and its dual (Lemma 15.17). -/
theorem wireCoactionActual (finite : C.HasFiniteRawType) (s : Bool) :
    ∀ d : Degree period, d = ExpansionTable.pairDegV period s ∨ d = -ExpansionTable.pairDegV period s →
      (Np.familyRanges xfer roots C conj keep).LetterCoactionActual
        (N.letterSort (Charged.chargeOf period (Charged.dletter period s d))) (Charged.dletter period s d)
        (S.rd (Charged.chargeOf period (Charged.dletter period s d))).proj :=
  fun d hd => Np.letterCoactionActual xfer roots C conj keep finite (Charged.dletter period s d) (by
    rcases hd with rfl | rfl
    · exact Charged.isKeptD_pairDegV period s
    · rw [ExpansionTable.neg_pairDegV]
      exact Charged.isKeptD_pairDeg period s)

end Placement

end FrobNewCodes

end WireReaders

end SymPlGH.Evaluation.Odd.Record
