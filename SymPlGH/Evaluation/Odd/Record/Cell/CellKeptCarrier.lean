module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBridge
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCode
public import SymPlGH.Evaluation.Odd.Fine.OldOpeningReindex
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The old carrier of the opened word of a word of the cell (Section 15)

Lemma 15.17 (the opened words `F_K(T)`; the crossings with the old codes
are the old passage and its inverse), Lemma 15.17 (the physical legs are words on `V = W_1` and `Vᵛ = W_{N−1}`),
Section 13 (the passage through a word is the successive passage through its letters).

At the cell of a support pair (`RNatCell`), the letters `W`, `Wᵛ` of the cell carry the charged carriers of their
letters of charge `±1` (`wireLetter_car`: `W_1` and `W_{N−1}`). Hence the carrier of the letters of charge `±1` of a
list is the carrier of its base word read on the coordinates of the opened word (`oldWordCarrier_wireKept`), and for a
word `U` over the alphabet of the cell the old carrier of its opened word is the carrier of the pins and of its base
word (`oldCarrier_kept`). Consequently:

* `pinCarrier_pass`: an outer code passes the pins as the inverse of the pair of slots passing it (by the opposite
  passages);
* `oldWordCarrier_kept_pass`: an outer code passes the letters of charge `±1` of `U` as it passes the base word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-! ### Carriers on new coordinates -/

section Reindex

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X X' X'' : Type} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

/-- A carrier on its own coordinates. -/
theorem Carrier.ofEquiv_refl (P : F.Carrier X) : P.ofEquiv (Equiv.refl X) = P :=
  Carrier.ext_pass (funext fun _ => Matrix.submatrix_id_id _)

/-- A carrier read on new coordinates twice. -/
theorem Carrier.ofEquiv_trans (e₁ : X'' ≃ X') (e₂ : X' ≃ X) (P : F.Carrier X) :
    P.ofEquiv (e₁.trans e₂) = (P.ofEquiv e₂).ofEquiv e₁ :=
  Carrier.ext_pass (funext fun _ => rfl)

/-- A tensor carrier with its second factor read on new coordinates. -/
theorem Carrier.tensor_ofEquiv_right (e : X'' ≃ X') (P : F.Carrier X) (Q : F.Carrier X') :
    P.tensor (Q.ofEquiv e) = (P.tensor Q).ofEquiv ((Equiv.refl X).prodCongr e) := by
  rw [← Fine.Carrier.ofEquiv_tensor, Carrier.ofEquiv_refl]

variable {L : Type} {Yf : L → Type} [∀ a, Fintype (Yf a)] [∀ a, DecidableEq (Yf a)] (P : ∀ a, F.Carrier (Yf a))

/-- The carrier of a word read through the cast of the coordinates along an equality of words. -/
theorem wordCar_ofEquiv_cast {w w' : Word L} (h : w = w') :
    (wordCar P w').ofEquiv (Equiv.cast (congrArg (wordTy Yf) h)) = wordCar P w := by
  subst h
  exact Carrier.ext_pass (funext fun _ => Matrix.submatrix_id_id _)

end Reindex

section PairPass

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair) {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- **The one-slot algebra passing a carrier read on new coordinates** passes the carrier, on the new coordinates. -/
theorem pairPassage_ofEquiv (e : X' ≃ X) (Pc : S.outer.Carrier X) :
    pairPassage (Pc.ofEquiv e) = (pairPassage Pc).submatrix (Prod.map e id) (Prod.map id e) := by
  ext ⟨x, a, b⟩ ⟨⟨a', b'⟩, x'⟩
  change ((passageBlock (Pc.pass false) a a').submatrix e e * (passageBlock (Pc.pass true) b b').submatrix e e) x x' =
    (passageBlock (Pc.pass false) a a' * passageBlock (Pc.pass true) b b') (e x) (e x')
  rw [Matrix.submatrix_mul_equiv]
  rfl

/-- **An outer code passes the pins of the opened words as the inverse of the pair of slots passing it** (Lemma 15.17:
the crossings with the old codes are the old passage and its inverse; `CodeFamily.opposite`). -/
theorem pinCarrier_pass (s : Bool) :
    (pinCarrier S).pass s = (successiveCablePassage (S.outer.cross false s) (S.outer.cross true s))ᴴ := by
  show (successiveCablePassage (S.outer.cross s false)ᴴ (S.outer.cross s true)ᴴ)ᴴ =
    (successiveCablePassage (S.outer.cross false s) (S.outer.cross true s))ᴴ
  rw [← S.outer.opposite s false, ← S.outer.opposite s true]

end PairPass

/-! ### The carrier of the opened word of a word of the cell -/

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.AlphY Notation.CBaseY

/-- **The letters `W`, `Wᵛ` of the cell carry the charged carriers of their letters of charge `±1`** (Lemma 15.17):
`W_1` for `W` and `W_{N−1}` for `Wᵛ`. -/
theorem wireLetter_car (b : Bool) :
    (PBY) (Sum.inl (wireLetter b)) = chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b)) := by
  cases b
  · exact (leftL1_eq Y.M).trans (chargedDCarrier_dletter_false_one S C finite).symm
  · exact (leftLv_eq Y.M).trans (chargedDCarrier_dletter_false_negOne S).symm

/-- The carrier of the letters of charge `±1` of a list is the carrier of the word of its charged base letters, on
the coordinates of the opened word. -/
theorem oldWordCarrier_chargedList : ∀ l : List Bool,
    oldWordCarrier S (letterList (shoreDLetter period) (l.map wireLetter)) =
      (wordCar (PBY) (chargedListWord Bool (l.map wireLetter))).ofEquiv
        (chargedListEquiv (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) (shoreDLetter period) (l.map wireLetter))
  | [] => Carrier.unitC_ofEquiv_refl.symm
  | b :: l => by
    have h := (congrArg (fun Q => ((PBY) (Sum.inl (wireLetter b))).tensor Q) (oldWordCarrier_chargedList l)).trans
      (Carrier.tensor_ofEquiv_right (chargedListEquiv (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))
        (shoreDLetter period) (l.map wireLetter)) ((PBY) (Sum.inl (wireLetter b)))
        (wordCar (PBY) (chargedListWord Bool (l.map wireLetter))))
    refine Eq.trans ?_ h
    exact congrArg (fun P => P.tensor (oldWordCarrier S (letterList (shoreDLetter period) (l.map wireLetter))))
      (wireLetter_car Y b).symm

/-- **The carrier of the letters of charge `±1` of a list of the letters of the cell is the carrier of its base word**
(for Lemma 15.17), on the coordinates of the opened word (`wireCoordEquiv`). -/
theorem oldWordCarrier_wireKept (l : List Bool) :
    oldWordCarrier S (wireKept period l) = (wordCar (PBY) (wireBase Y l)).ofEquiv (wireCoordEquiv Y l) := by
  rw [wireCoordEquiv, Carrier.ofEquiv_trans, wordCar_ofEquiv_cast _ (wireBase_eq_chargedList Y l).symm]
  exact oldWordCarrier_chargedList Y l

/-- **An outer code passes the letters of charge `±1` of a list of the letters of the cell as it passes its base
word** (Lemma 15.17, Section 13), on the coordinates of the opened word. -/
theorem wordCar_pass_wireBase (s : Bool) (l : List Bool) :
    ((wordCar (PBY) (wireBase Y l)).pass s).submatrix (Prod.map (wireCoordEquiv Y l) id)
        (Prod.map id (wireCoordEquiv Y l)) = (oldWordCarrier S (wireKept period l)).pass s := by
  rw [oldWordCarrier_wireKept]
  rfl

/-- **The old carrier of the opened word of a word of the cell is the carrier of the pins and of its base word**
(Lemma 15.17), on the coordinates of the opened word. -/
theorem oldCarrier_kept (U : Detectors.Alpha.AWords (LObjY)) :
    oldCarrier S (wireKept period ((AlphY).rword U)) =
      ((pinCarrier S).tensor (wordCar (PBY) ((CBaseY) U))).ofEquiv
        ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)) :=
  (congrArg (fun Q => (pinCarrier S).tensor Q) (oldWordCarrier_wireKept Y ((AlphY).rword U))).trans
    (Carrier.tensor_ofEquiv_right (cellKeptEquiv Y U) (pinCarrier S) (wordCar (PBY) ((CBaseY) U)))

/-- **An outer code passes the letters of charge `±1` of a word of the cell as it passes its base word.** -/
theorem oldWordCarrier_kept_pass (U : Detectors.Alpha.AWords (LObjY)) (s : Bool) :
    (oldWordCarrier S (wireKept period ((AlphY).rword U))).pass s =
      reindexCarrierPassage (cellKeptEquiv Y U) ((wordCar (PBY) ((CBaseY) U)).pass s) := by
  rw [oldWordCarrier_wireKept]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
