module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterMem
public import SymPlGH.Evaluation.Odd.Record.PinCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.RealizedStructural
public import SymPlGH.Evaluation.Odd.Record.OuterCopyHom

/-!
# Old naturality of the half-passages of a code of the cell at its opened word (Lemma 15.17)

Lemma 15.17 (the
reading of an actual map at the opened words is natural for the outer codes), Section 13.

The half-passage at the opened word through a left letter of charge `±1` is natural for the outer codes
(`letterPassA_left_old`, the field `oldPass` of `CellLetterData`). It is the composite of three natural maps: the split
of the opened word of the word followed by the letter (`oldCarrier_letter_hom`, from the associator, the unitors and
the split of the carriers of a concatenation, `oldWord_split_hom`); the reading of the passage of the word, natural by
the naturality of the readings of actual maps at the opened words (the hypothesis `hold`); and the passage of the pins
past the letter beside the word (`passInMat_hom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_adj ofEquiv_trans)
open scoped Kronecker

/-! ## Permutation forms of the associator and the unitors -/

section Perm

/-- The associator of the tensor product of carriers is a permutation matrix. -/
alias carrierAssocMat_eq_ofEquiv := SymPlGH.Evaluation.Odd.Record.carrier_assocMat_eq

/-- The left unitor is a permutation matrix. -/
theorem leftUnitorMat_eq_ofEquiv (Y : Type) [DecidableEq Y] :
    CodeFamily.Carrier.leftUnitorMat Y = ofEquiv (Equiv.punitProd Y) := by
  ext y ⟨⟨⟩, y'⟩
  simp only [CodeFamily.Carrier.leftUnitorMat, Matrix.of_apply, ofEquiv_apply, Equiv.punitProd_apply]
  exact if_congr eq_comm rfl rfl

/-- The adjoint of the right unitor is a permutation matrix. -/
alias rightUnitorMat_adj_eq_ofEquiv := SymPlGH.Evaluation.Odd.Fine.conjTranspose_rightUnitorMat

end Perm

/-! ## The carriers of a concatenation -/

section Split

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

open scoped RNatCell.Notation.WI

/-- **The carriers of a concatenation of words of charged letters split as the carriers of the two
words** (Lemma 13.19), naturally for the outer codes. -/
theorem oldWord_split_hom : ∀ v w : List (Fin (Charged.dLetters period)),
    CodeFamily.Carrier.Hom ((oldWordCarrier S v).tensor (oldWordCarrier S w)) (oldWordCarrier S (v ++ w))
      (wordSplit q v w)
  | [], w => by
    have e : wordSplit q [] w = CodeFamily.Carrier.leftUnitorMat (WI w) := by
      rw [leftUnitorMat_eq_ofEquiv]
      rfl
    rw [e]
    exact CodeFamily.Carrier.hom_unitor _
  | a :: v, w => by
    have h := (CodeFamily.Carrier.Hom.assoc (chargedDCarrier period S.V S.W a) (oldWordCarrier S v)
      (oldWordCarrier S w)).adjoint.comp
        ((CodeFamily.Carrier.Hom.id (chargedDCarrier period S.V S.W a)).kron (oldWord_split_hom v w))
    have e : wordSplit q (a :: v) w = ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ wordSplit q v w) *
        (CodeFamily.Carrier.assocMat (Fin q) (WI v) (WI w))ᴴ := by
      rw [carrierAssocMat_eq_ofEquiv, ofEquiv_adj, wordSplit, wordSplit, ofEquiv_oneKron, ofEquiv_trans]
      rfl
    rw [e]
    exact h

/-- **The carrier of the opened word of `k ++ [l]` is that of the opened word of `k` beside the letter**, naturally
for the outer codes. -/
theorem oldCarrier_letter_hom (k : List (Fin (Charged.dLetters period))) (l : Fin (Charged.dLetters period)) :
    CodeFamily.Carrier.Hom ((oldCarrier S k).tensor (chargedDCarrier period S.V S.W l)) (oldCarrier S (k ++ [l]))
      (ofEquiv (openedLetterEquiv q S k l)) := by
  have hr := (CodeFamily.Carrier.hom_rightUnitor (chargedDCarrier period S.V S.W l)).adjoint
  have h2 := ((CodeFamily.Carrier.Hom.id (oldWordCarrier S k)).kron hr).comp (oldWord_split_hom S k [l])
  have h3 := (CodeFamily.Carrier.Hom.assoc (pinCarrier S) (oldWordCarrier S k)
    (chargedDCarrier period S.V S.W l)).adjoint.comp ((CodeFamily.Carrier.Hom.id (pinCarrier S)).kron h2)
  have e : ofEquiv (openedLetterEquiv q S k l) = ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
      (wordSplit q k [l] * ((1 : Matrix (WI k) (WI k) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (Fin q))ᴴ))) *
        (CodeFamily.Carrier.assocMat (oneSlotPt S) (WI k) (Fin q))ᴴ := by
    rw [rightUnitorMat_adj_eq_ofEquiv, ofEquiv_oneKron, wordSplit, ofEquiv_trans, ofEquiv_oneKron,
      carrierAssocMat_eq_ofEquiv, ofEquiv_adj, ofEquiv_trans]
    rfl
  rw [e]
  exact h3

/-- A map natural into the carrier of an opened word is natural into that of an equal word, reindexed. -/
theorem hom_oldCarrier_cast_out {u u' : List (Fin (Charged.dLetters period))} (h : u = u') {X : Type} [Fintype X]
    [DecidableEq X] {Q : S.outer.Carrier X} {M : Matrix (openedIdx S u) X ℂ}
    (hM : CodeFamily.Carrier.Hom Q (oldCarrier S u) M) :
    CodeFamily.Carrier.Hom Q (oldCarrier S u') (M.submatrix (Prod.map id (Equiv.cast (congrArg WI h.symm))) id) := by
  subst h
  exact hM

/-- A map natural out of the carrier of an opened word is natural out of that of an equal word, reindexed. -/
theorem hom_oldCarrier_cast_in {u u' : List (Fin (Charged.dLetters period))} (h : u = u') {X : Type} [Fintype X]
    [DecidableEq X] {Q : S.outer.Carrier X} {M : Matrix X (openedIdx S u) ℂ}
    (hM : CodeFamily.Carrier.Hom (oldCarrier S u) Q M) :
    CodeFamily.Carrier.Hom (oldCarrier S u') Q (M.submatrix id (Prod.map id (Equiv.cast (congrArg WI h.symm)))) := by
  subst h
  exact hM

end Split

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.TwoSorted.MarkedRectangularOperator Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.EActY Notation.WI Notation.AlphY Notation.LObjY

set_option hygiene false in
/-- The letter of charge `±1` of the letter `W` (`b = false`) or `Wᵛ` (`b = true`) of the cell. -/
local notation "lb" => shoreDLetter period (wireLetter b)

variable {U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))} {e Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U}
  {mu : aread (AlphY).obj U ⊗ aread (AlphY).obj U ⟶ aread (AlphY).obj U} {u : 𝟙_ _ ⟶ aread (AlphY).obj U}

set_option maxHeartbeats 4000000 in
/-- **The half-passage at the opened word through a letter is natural for the outer codes**
(Lemma 15.17), when the readings
of actual maps at the opened words are (`hold`) and the letter has the carrier of the letter `W` or `Wᵛ` of the
passage. -/
theorem letterPassA_old
    (hold : ∀ {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}, g.hom ∈ (EActY).actual →
      CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y V)) (oldCarrier S (keptWord Y W)) (rhat Y g))
    (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (a : Fin (Charged.dLetters period))
    (hcar : chargedDCarrier period S.V S.W a = chargedDCarrier period S.V S.W (lb)) :
    CodeFamily.Carrier.Hom ((oldCarrier S (keptWord Y U)).tensor (chargedDCarrier period S.V S.W a))
      ((chargedDCarrier period S.V S.W a).tensor (oldCarrier S (keptWord Y U))) (letterPassA Y P b a) := by
  have h1 := hom_oldCarrier_cast_in S (wireKept_append period ((AlphY).rword U) [b]) (hold (wordPass_actual Y P b))
  have h2 := hom_oldCarrier_cast_out S (keptWord_letter_tensor Y (U := U) b) h1
  have h3 := (oldCarrier_letter_hom S (keptWord Y U) (lb)).comp h2
  have h4 := h3.comp (passInMat_hom (chargedDCarrier period S.V S.W (lb)) (oldWordCarrier S (keptWord Y U)))
  rw [letterPassA, rhatPass_eq_opened, hcar]
  exact h4

/-- **The half-passage at the opened word through a left letter of charge `±1` is natural for the outer codes**
(Lemma 15.17; the field `oldPass` of `CellLetterData`), for every word and every passage of the word
through `W` and `Wᵛ`,
when the readings of actual maps at the opened words are natural for the outer codes. -/
theorem letterPassA_left_old
    (hold : ∀ {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}, g.hom ∈ (EActY).actual →
      CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y V)) (oldCarrier S (keptWord Y W)) (rhat Y g))
    (P : LetterPasses (AlphY) U e Pi mu u) (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    CodeFamily.Carrier.Hom ((oldCarrier S (keptWord Y U)).tensor (chargedDCarrier period S.V S.W a))
      ((chargedDCarrier period S.V S.W a).tensor (oldCarrier S (keptWord Y U)))
      (letterPassA Y P (letterOf (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) a) :=
  letterPassA_old Y hold P _ a (congrArg (chargedCarrier period S.V S.W) (chargeOf_left_wire ha h))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
