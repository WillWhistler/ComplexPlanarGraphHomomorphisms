module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotTies
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal
public import SymPlGH.Evaluation.Odd.Structure.ChargeCarrierPassages
public import SymPlGH.Evaluation.Odd.Record.LegsX.PairWire
public import SymPlGH.Problem.Paid.PaidSuccessiveCarrierPassage
public import SymPlGH.Evaluation.Odd.Record.Member.MemberFrameOps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the outer codes through the fused letters are members

Theorem 15.11 (the charged passages `P_R^n`, `P_L^n`, `Q_L^n`, `Q_R^n` through the
charge letters), Lemma 13.19 (crossings extend to words by cabling), Section 15 (the members at the
palette), Lemma 15.17 (the pairs fused into letters), Lemma 15.19.

At the local palette of a support pair:

* the passage of an outer code through a letter `l(s, d)` of charge `u` is a member at the class chart of the code and
  the pin chart of the letter (`chargedPass_mem`): it is a power of a charged passage of Theorem 15.11, a member of
  the fine palette at the current of the letter, transferred to the local palette with the currents reduced; the
  reduced current is the charge `u` of the letter on its shore (`reduce_rightCyclicCharge` and its three companions);
* the passage through a word of letters is the successive passage through its letters, a member at the pin chart of
  the word (`wordPass_mem`, by `currentCodeMapBank_successiveCarrierPassage`);
* so the passage through a fused letter, the passage through its pair read on the coordinates of the fused letter,
  is a member at the class chart of the code and `pairChart` (`fusedPass_mem`): the field `hP` of the placement of
  the member frame at the fused letters.

The pin chart of a word of letters and the chart of a fused letter are those of charged data on any resolved frame
(`ResolvedChargedData.wordChart`, `fusedChart`); the passages of the codes are those of the code family of a slot
resolution.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open SymPlGH.Record.Direct (emptyChart isometry_submatrix)

section Currents

/-- The residue of a natural number is the image of its residue modulo a multiple. -/
theorem natCast_eq_castHom_natCast {N m : ℕ} (h : m ∣ N) (x : ℕ) :
    ((x : ℕ) : ZMod m) = ZMod.castHom h (ZMod m) (x : ZMod N) := (map_natCast _ x).symm

/-- The value of a residue, read modulo a divisor of the modulus, is the image of the residue. -/
theorem natCast_val_eq_castHom {N m : ℕ} [NeZero N] (h : m ∣ N) (u : ZMod N) :
    ((u.val : ℕ) : ZMod m) = ZMod.castHom h (ZMod m) u := by
  rw [natCast_eq_castHom_natCast h, ZMod.natCast_zmod_val]

/-- `N − 1` is `−1` modulo `N`. -/
theorem natCast_pred_eq_neg_one {N : ℕ} [NeZero N] : ((N - 1 : ℕ) : ZMod N) = -1 := by
  have h : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  rw [Nat.cast_sub h, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- `(N − 1) · u.val` is `−u` modulo `N`. -/
theorem natCast_pred_mul_val {N : ℕ} [NeZero N] (u : ZMod N) : (((N - 1) * u.val : ℕ) : ZMod N) = -u := by
  rw [Nat.cast_mul, natCast_pred_eq_neg_one, ZMod.natCast_zmod_val, neg_one_mul]

end Currents

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

section Reduce

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder)
  (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder)

/-- The current of the right letter of `P_R^n` at grade `−u`, reduced, is the charge `u` on the right shore. -/
theorem reduce_rightCyclicCharge (u : ZMod period) :
    reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
        (PlacedMaskedHadamardForm.rightCyclicCharge X.palette (Charged.grade period u)) =
      chargeCurrent (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) true u := by
  simp only [reduceCurrent, PlacedMaskedHadamardForm.rightCyclicCharge, chargeCurrent, map_zero, map_neg,
    map_natCast, Charged.grade]
  rw [natCast_val_eq_castHom (localPalette_rightOrder_dvd D period), map_neg, neg_neg]

/-- The current of the left letter of `P_L^n` at grade `u`, reduced, is the charge `u` on the left shore. -/
theorem reduce_leftCyclicCharge (u : ZMod period) :
    reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
        (PlacedMaskedHadamardForm.leftCyclicCharge X.palette u.val) =
      chargeCurrent (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) false u := by
  simp only [reduceCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, chargeCurrent, map_zero, map_natCast]
  rw [natCast_val_eq_castHom (localPalette_leftOrder_dvd D period)]

/-- The current of the right letter of `Q_R^n` at grade `(N − 1)(−u).val`, reduced, is the charge `u`. -/
theorem reduce_rightUp (u : ZMod period) :
    reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
        (PlacedMaskedHadamardForm.leftCyclicCharge X.palette.transpose
          ((period - 1) * Charged.grade period u)).swap =
      chargeCurrent (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) true u := by
  change reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
    ((0 : ZMod X.palette.leftOrder), (((period - 1) * Charged.grade period u : ℕ) : ZMod X.palette.rightOrder)) = _
  simp only [reduceCurrent, chargeCurrent, map_zero, map_natCast, Charged.grade]
  rw [natCast_eq_castHom_natCast (localPalette_rightOrder_dvd D period), natCast_pred_mul_val, neg_neg]

/-- The current of the left letter of `Q_L^n` at grade `(N − 1) u.val`, reduced, is the charge `u`. -/
theorem reduce_leftDown (u : ZMod period) :
    reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
        (PlacedMaskedHadamardForm.rightCyclicCharge X.palette.transpose ((period - 1) * u.val)).swap =
      chargeCurrent (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) false u := by
  change reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
    ((-(((period - 1) * u.val : ℕ) : ZMod X.palette.leftOrder)), (0 : ZMod X.palette.rightOrder)) = _
  simp only [reduceCurrent, chargeCurrent, map_zero, map_neg, map_natCast]
  rw [natCast_eq_castHom_natCast (localPalette_leftOrder_dvd D period), natCast_pred_mul_val, map_neg, neg_neg]

/-- The current word of a code line at current zero followed by a letter, reduced. -/
theorem reduce_append_zero_left {c' : X.palette.PortCurrent}
    {c : (FramedCyclicPresentation.localPalette D period).PortCurrent}
    (h : reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr c' = c) (i : Fin (1 + 1)) :
    reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
        (Fin.append (0 : Fin 1 → X.palette.PortCurrent) (fun _ : Fin 1 => c') i) =
      Fin.append (0 : Fin 1 → (FramedCyclicPresentation.localPalette D period).PortCurrent) (fun _ : Fin 1 => c) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.append_left, Pi.zero_apply, Pi.zero_apply, reduceCurrent_zero]
  · rw [Fin.append_right, Fin.append_right, h]

/-- The current word of a letter followed by a code line at current zero, reduced. -/
theorem reduce_append_zero_right {c' : X.palette.PortCurrent}
    {c : (FramedCyclicPresentation.localPalette D period).PortCurrent}
    (h : reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr c' = c) (i : Fin (1 + 1)) :
    reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
        (Fin.append (fun _ : Fin 1 => c') (0 : Fin 1 → X.palette.PortCurrent) i) =
      Fin.append (fun _ : Fin 1 => c) (0 : Fin 1 → (FramedCyclicPresentation.localPalette D period).PortCurrent) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.append_left, h]
  · rw [Fin.append_right, Fin.append_right, Pi.zero_apply, Pi.zero_apply, reduceCurrent_zero]

end Reduce

section Letters

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)

include xfer in
/-- **A member of the fine palette is a member of the local palette at the reduced currents.** -/
theorem fineToLocal_currents {a b : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z] {u : Fin a → Bool}
    {v : Fin b → Bool} {p : Fin a → X.palette.PortCurrent} {p' : Fin b → X.palette.PortCurrent}
    {J : Matrix (Fin a → Fin q ⊕ Fin q) Y ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Z ℂ} {T : Matrix Z Y ℂ}
    (h : T ∈ X.palette.currentCodeMapBank u v p p' J K)
    {pr : Fin a → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {pr' : Fin b → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    (hp : ∀ i, reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p i) = pr i)
    (hp' : ∀ i, reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p' i) = pr' i) :
    T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v pr pr' J K := by
  have e : (fun i => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p i)) = pr :=
    funext hp
  have e' : (fun i => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p' i)) = pr' :=
    funext hp'
  have h' := xfer h
  rwa [e, e'] at h'

variable (S : ChargedSupportInputs D period pair)

include xfer in
/-- **The passage of an outer code through a letter is a member** at the class chart of the code and the pin chart
of the letter (Section 15): the right letter `l(R, d)` of charge `u` is passed by `P_R^((−u).val)` and
`Q_R^((N−1)(−u).val)`, the left letter `l(L, d)` by `P_L^(u.val)` and `Q_L^((N−1) u.val)`, members of the fine
palette at the charge of the letter, transferred to the local palette. -/
theorem chargedPass_mem (a : Fin (Charged.dLetters period)) (s : Bool) :
    (chargedDCarrier period S.V S.W a).pass s ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s))
        (shores (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period)))))
      (Fin.append (shores (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period))))
        (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s))
        (currents (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period)))))
      (Fin.append (currents (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period))))
        (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart S.charts s)
        (wordPinChart (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a))))
      (orderedProductChart
        (wordPinChart (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a)))
        (outerCodeChart S.charts s)) := by
  have key : ∀ p : Bool × ZMod period,
      (if p.1 then S.V (Charged.grade period p.2) else S.W p.2.val).pass s ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => p.1))
        (Fin.append (fun _ : Fin 1 => p.1) (fun _ : Fin 1 => s))
        (Fin.append (0 : Fin 1 → (FramedCyclicPresentation.localPalette D period).PortCurrent)
          (fun _ : Fin 1 => chargeCurrent (FramedCyclicPresentation.localPalette D period) period
            (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) p.1 p.2))
        (Fin.append (fun _ : Fin 1 => chargeCurrent (FramedCyclicPresentation.localPalette D period) period
            (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) p.1 p.2)
          (0 : Fin 1 → (FramedCyclicPresentation.localPalette D period).PortCurrent))
        (orderedProductChart (outerCodeChart S.charts s) (physicalPinChart (shorePinEmbedding p.1)))
        (orderedProductChart (physicalPinChart (shorePinEmbedding p.1)) (outerCodeChart S.charts s)) := by
    rintro ⟨sh, u⟩
    cases sh <;> cases s
    · show (S.W u.val).pass false ∈ _
      rw [(S.passW u.val).2]
      exact fineToLocal_currents xfer (X.chargeCarrierPassages S.charts.right S.charts.rightForm S.charts.left
        S.charts.leftForm ((period - 1) * u.val)).2.2.1 (reduce_append_zero_left hl hr (reduce_leftDown hl hr u))
        (reduce_append_zero_right hl hr (reduce_leftDown hl hr u))
    · show (S.W u.val).pass true ∈ _
      rw [(S.passW u.val).1]
      exact fineToLocal_currents xfer (X.chargeCarrierPassages S.charts.right S.charts.rightForm S.charts.left
        S.charts.leftForm u.val).2.1 (reduce_append_zero_left hl hr (reduce_leftCyclicCharge hl hr u))
        (reduce_append_zero_right hl hr (reduce_leftCyclicCharge hl hr u))
    · show (S.V (Charged.grade period u)).pass false ∈ _
      rw [(S.passV _).2]
      exact fineToLocal_currents xfer (X.chargeCarrierPassages S.charts.right S.charts.rightForm S.charts.left
        S.charts.leftForm ((period - 1) * Charged.grade period u)).2.2.2
        (reduce_append_zero_left hl hr (reduce_rightUp hl hr u))
        (reduce_append_zero_right hl hr (reduce_rightUp hl hr u))
    · show (S.V (Charged.grade period u)).pass true ∈ _
      rw [(S.passV _).1]
      exact fineToLocal_currents xfer (X.chargeCarrierPassages S.charts.right S.charts.rightForm S.charts.left
        S.charts.leftForm (Charged.grade period u)).1
        (reduce_append_zero_left hl hr (reduce_rightCyclicCharge hl hr u))
        (reduce_append_zero_right hl hr (reduce_rightCyclicCharge hl hr u))
  rw [chargedDCarrier_eq]
  exact key ((Charged.dletterEquiv period a).1, (Charged.dletterEquiv period a).2.charge)

end Letters

/-- The pin chart of a typed word is isometric. -/
theorem wordPinChart_iso {R : ResiduePalette P} (W : Word (Letter R)) : (wordPinChart W)ᴴ * wordPinChart W = 1 := by
  have h := typedChart_gram (wordPinChart W) (wordPinChart_typed W)
  rw [typedChart_wordPinChart, Matrix.conjTranspose_one, Matrix.one_mul] at h
  exact h.symm

section ResolvedWords

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (C : FramedCyclicPresentation D period) (positive : 0 < q)

/-- **The chart of a word of letters**: the pin chart of its typed word, on the coordinates of the word. -/
abbrev ResolvedChargedData.wordChart (w : List (Fin X.base.letters)) :
    Matrix (Fin (len (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w)) → Fin q ⊕ Fin q)
      (WordIdx X.base.letterDim w) ℂ :=
  (wordPinChart (chargeWord (FramedCyclicPresentation.localPalette D period) period
    (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w)).submatrix id
    (chargeWordIndex (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
      (localPalette_rightOrder_dvd D period) w).symm

/-- The chart of a word of the resolved charged data is an isometry. -/
theorem ResolvedChargedData.wordChart_iso (w : List (Fin X.base.letters)) : (X.wordChart w)ᴴ * X.wordChart w = 1 :=
  isometry_submatrix _ _ (wordPinChart_iso _)

include C positive in
/-- The identity of a word of letters is a member at its chart. -/
theorem ResolvedChargedData.wordChart_wire (w : List (Fin X.base.letters)) :
    (1 : Matrix (WordIdx X.base.letterDim w) (WordIdx X.base.letterDim w) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w))
      (shores (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w))
      (currents (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w))
      (currents (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w))
      (X.wordChart w) (X.wordChart w) :=
  one_mem_bank_pinChart (thetaData C positive) _ (I := WordIdx X.base.letterDim w)
    (chargeWordIndex (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
      (localPalette_rightOrder_dvd D period) w).symm

/-- **The chart of a fused letter**: the chart of its pair read on the coordinates of the fused letter. -/
abbrev ResolvedChargedData.fusedChart (E : X.ExtendedReaders) (j : Fin 2) :
    Matrix (Fin (len (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (X.pairOf j))) → Fin q ⊕ Fin q)
      (Fin ((X.fusedDatum E).letterDim j)) ℂ :=
  LegsX.groupChart D (X.fusedDatum E) X.pairOf (X.fusedCoord E) j

/-- The chart of the pair word of a fused letter, restricted to the fused coordinates, is the fused chart. -/
theorem ResolvedChargedData.fusedChart_eq (E : X.ExtendedReaders) (j : Fin 2) :
    (X.wordChart (X.pairOf j)).submatrix id (X.fusedCoord E j) = X.fusedChart E j := rfl

end ResolvedWords

section Words

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin q)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (C : FramedCyclicPresentation D period) (positive : 0 < q)

/-- **The chart of a word of letters**: the pin chart of its typed word, on the coordinates of the word. -/
abbrev ChargedInputData.wordChart (w : List (Fin X.base.letters)) :
    Matrix (Fin (len (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w)) → Fin q ⊕ Fin q)
      (WordIdx X.base.letterDim w) ℂ :=
  X.toResolved.wordChart w

/-- The chart of a word of the charged input data is an isometry. -/
theorem ChargedInputData.wordChart_iso (w : List (Fin X.base.letters)) : (X.wordChart w)ᴴ * X.wordChart w = 1 :=
  X.toResolved.wordChart_iso w

include C positive in
/-- The identity of a word of letters is a member at its chart. -/
theorem ChargedInputData.wordChart_wire (w : List (Fin X.base.letters)) :
    (1 : Matrix (WordIdx X.base.letterDim w) (WordIdx X.base.letterDim w) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w))
      (shores (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w))
      (currents (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w))
      (currents (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w))
      (X.wordChart w) (X.wordChart w) :=
  X.toResolved.wordChart_wire C positive w

/-- **The chart of a fused letter**: the chart of its pair read on the coordinates of the fused letter. -/
abbrev ChargedInputData.fusedChart (E : X.ExtendedReaders) (j : Fin 2) :
    Matrix (Fin (len (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (X.pairOf j))) → Fin q ⊕ Fin q)
      (Fin ((X.fusedDatum E).letterDim j)) ℂ :=
  X.toResolved.fusedChart E.toResolved j

/-- The chart of the pair word of a fused letter, restricted to the fused coordinates, is the fused chart. -/
theorem ChargedInputData.fusedChart_eq (E : X.ExtendedReaders) (j : Fin 2) :
    (X.wordChart (X.pairOf j)).submatrix id (X.fusedCoord E j) = X.fusedChart E j :=
  X.toResolved.fusedChart_eq E.toResolved j

variable (codeWord : σ → Word (Letter (FramedCyclicPresentation.localPalette D period)))
  (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (F.X s) ℂ)
  (codeIso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
  (codeWire : ∀ s, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (codeWord s)) (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s)
    (codeChart s))
  (hpass1 : ∀ (a : Fin (Charged.dLetters period)) (s : σ), (chargedDCarrier period V W a).pass s ∈
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (codeWord s))
        (shores (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period)))))
      (Fin.append (shores (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period))))
        (shores (codeWord s)))
      (Fin.append (currents (codeWord s))
        (currents (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period)))))
      (Fin.append (currents (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a) :
            Word (Letter (FramedCyclicPresentation.localPalette D period))))
        (currents (codeWord s)))
      (orderedProductChart (codeChart s)
        (wordPinChart (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a))))
      (orderedProductChart
        (wordPinChart (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
          (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a)))
        (codeChart s)))

include C positive codeIso codeWire hpass1 in
/-- **The passage of a code through a word of letters is a member** at the chart of the code and the pin chart
of the word (Lemma 13.19: successive passages through the letters, `currentCodeMapBank_successiveCarrierPassage`; the
empty word is passed literally, the identity of the code), from the members of the passages through the letters. -/
theorem ChargedInputData.wordPass_mem (s : σ) : ∀ w : List (Fin X.base.letters),
    (wordCarrier X.base F (fun a => chargedDCarrier period V W a) w).pass s ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (chargeWord (FramedCyclicPresentation.localPalette D
        period) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w)))
      (Fin.append (shores (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (chargeWord (FramedCyclicPresentation.localPalette D
        period) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w)))
      (Fin.append (currents (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) w)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (X.wordChart w))
      (orderedProductChart (X.wordChart w) (codeChart s))
  | [] => by
    have e : (wordCarrier X.base F (fun a => chargedDCarrier period V W a) []).pass s =
        (1 : Matrix (F.X s) (F.X s) ℂ).submatrix (Equiv.punitProd _) (Equiv.prodPUnit _) := by
      ext ⟨⟨⟩, x'⟩ ⟨x, ⟨⟩⟩
      change (1 : Matrix (F.X s × Unit) (F.X s × Unit) ℂ) (x', ()) (x, ()) = (1 : Matrix (F.X s) (F.X s) ℂ) x' x
      simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
    rw [e]
    refine (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts
      (codeWire s) rfl (Nat.zero_add _) (Fin.append_right_nil _ _ rfl).symm
      (Fin.append_left_nil _ _ rfl).symm (Fin.append_right_nil _ _ rfl).symm (Fin.append_left_nil _ _ rfl).symm
      (Equiv.prodPUnit _) (Equiv.punitProd _) ?_ ?_
    · ext z ⟨x, ⟨⟩⟩
      change codeChart s (z ∘ Fin.cast _) x = codeChart s (fun i => z (Fin.castAdd 0 i)) x * 1
      rw [mul_one]
      rfl
    · ext z ⟨⟨⟩, x⟩
      change codeChart s (z ∘ Fin.cast _) x = 1 * codeChart s (fun i => z (Fin.natAdd 0 i)) x
      rw [one_mul]
      exact congrArg (fun z' => codeChart s z' x) (funext fun i => congrArg z (Fin.ext (Nat.zero_add _).symm))
  | a :: w => by
    have first := hpass1 a s
    have second := ChargedInputData.wordPass_mem s w
    have leftWire := one_mem_bank_pinChart (thetaData C positive)
      (.letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a)) (Equiv.refl _)
    simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at leftWire
    have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
      (codeIso s) (wordPinChart_iso _) (X.wordChart_iso w) first second leftWire (X.wordChart_wire C positive w)
    refine (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl ?_ ?_ ?_ ?_
      (Equiv.refl _) (Equiv.refl _) ?_ ?_
    · exact (congrArg (Fin.append (shores (codeWord s))) (shores_tensor _ _)).symm
    · exact (congrArg (fun f => Fin.append f (shores (codeWord s))) (shores_tensor _ _)).symm
    · exact (congrArg (Fin.append (currents (codeWord s))) (currents_tensor _ _)).symm
    · exact (congrArg (fun f => Fin.append f (currents (codeWord s))) (currents_tensor _ _)).symm
    · ext z ⟨x, ⟨y₁, y₂⟩⟩
      rfl
    · ext z ⟨⟨y₁, y₂⟩, x⟩
      rfl

end Words

section Outer

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (S : ChargedSupportInputs D period pair)
  (C : FramedCyclicPresentation D period) (positive : 0 < q)

/-- The chart of a fused letter of the charged inputs is `pairChart`. -/
theorem ChargedSupportInputs.pairChart_eq (E : S.X.ExtendedReaders) (j : Fin 2) :
    LegsX.pairChart S.X.toResolved E.srt E.toResolved.rs E.readerL j = S.X.fusedChart E j := rfl

end Outer

end SymPlGH.Evaluation.Odd.Record
