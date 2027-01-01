module

public import SymPlGH.Evaluation.Odd.Record.NewCodesLiteral
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamilySum
public import SymPlGH.Evaluation.Odd.Codes.FrobPointsRight
public import SymPlGH.Evaluation.Odd.Record.KeptLetters

@[expose] public section

attribute [local simp] Function.swap

/-!
# The new codes of the verification component as codes of Theorem 13.16 and Lemma 13.19, and the
fused record over their regular frame

Theorems 13.16, 15.1 and 15.20 and Lemmas 13.19, 13.27, 15.16 and 15.17.

At a support pair with the outer codes `F_old` (`ChargedSupportInputs.outer`, COPY codes), the new codes of the
verification component may be any codes of Theorem 13.16 and Lemma 13.19 (`FrobNewCodes`): a family
`G` of special dagger Frobenius codes,
the passages of the old codes through them and back (`FrobMixedCrossing`), the half-passages of the new codes through
the right and left carriers of the grades `1` and `N − 1` with their half-braids with the old passages, the naturality
of the readers of the letters of charge `±1` for the new passages, the mates of the new passages at dual kept grades
(in the conjugate form of `Carrier.MateOf`) and algebraic entries. The carriers of the grades `1` and `N − 1` carry the
letters `V`, `V^v` of charge `±1`, the only letters of the leg-expanded datum (Section 15, `Charged.IsKept`).

* `FrobNewCodes.family`: the old and the new codes as one family of codes of Theorem 13.16 and
  Lemma 13.19 on `Bool ⊕ τ`, with the old
  codes COPY; `V'`, `W'`, `charged`: the carriers of the charged letters (`frobChargedCarrier`), at the kept grades the
  old carriers with the half-passages of the new codes, the literal carrier at the other grades (`Charged.keptSum`);
* the charged letters and their duals are mates (`frobChargedMates_lt`, `FrobNewCodes.charged_mates`), the readers of
  the letters of charge `±1` are natural for the passages of every code (`FrobNewCodes.reader_natural`), so that their
  opened readers are right linear (`FrobNewCodes.readers_right`);
* `FrobNewCodes.exists_fusedRecord`: at a joint opening `O` of the old codes with algebraic coordinates, coordinates of
  the code diagrams of the family, a resolution `R'` of its regular frame Theorem 13.16 and
  Lemma 13.19 and the data of the odd record on
  the charged letters over the resolved frame of `R'` (`ResolvedChargedData`), with the points of the old codes and
  their readers, whose field contains the coordinates of `O.res` and of `R'` and splits the centre of the datum;
* `NewCodes.toFrob`: the new codes of the literal route are new codes of Theorem 13.16 and Lemma 13.19.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Charged

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {q : ℕ} (N : ℕ) [NeZero N]
  (V W : ℕ → F.Carrier (Fin q))

/-- **The carrier of a charged letter** over a family of codes of Theorem 13.16 and Lemma 13.19: the
right carrier at grade `−u`
(`s = true`) or the left carrier at grade `u` (as `chargedCarrier`). -/
def frobChargedCarrier (x : Fin (2 * N)) : F.Carrier (Fin q) :=
  if (Charged.letterEquiv N x).1 then V (Charged.grade N (Charged.letterEquiv N x).2)
  else W (Charged.letterEquiv N x).2.val

/-- **The charged letters and their duals are mates** (for Lemma 15.17), when the carriers at grades below `N`
of sum `≡ 0` are. -/
theorem frobChargedMates_lt
    (mateV : ∀ n m, n < N → m < N → (n + m) % N = 0 → (V m).MateOf (V n) (Equiv.refl _))
    (mateW : ∀ n m, n < N → m < N → (n + m) % N = 0 → (W m).MateOf (W n) (Equiv.refl _)) (x : Fin (2 * N)) :
    (frobChargedCarrier N V W (Charged.dual N x)).MateOf (frobChargedCarrier N V W x) (finCongr rfl) := by
  have hd : Charged.letterEquiv N (Charged.dual N x) =
      ((Charged.letterEquiv N x).1, -(Charged.letterEquiv N x).2) := by
    simp [Charged.dual, Charged.letter]
  have hsum := Charged.grade_add_neg N (Charged.letterEquiv N x).2
  unfold frobChargedCarrier
  rw [hd]
  dsimp only
  split_ifs
  · exact mateV _ _ (ZMod.val_lt _) (ZMod.val_lt _) hsum
  · have hsum' : ((Charged.letterEquiv N x).2.val + (-(Charged.letterEquiv N x).2).val) % N = 0 := by
      rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
    exact mateW _ _ (ZMod.val_lt _) (ZMod.val_lt _) hsum'

/-- The carrier of a charged letter of the right shore. -/
theorem frobChargedCarrier_true {x : Fin (2 * N)} (hs : (Charged.letterEquiv N x).1 = true) :
    frobChargedCarrier N V W x = V (Charged.grade N (Charged.letterEquiv N x).2) :=
  ite_eq_left hs

/-- The carrier of a charged letter of the left shore. -/
theorem frobChargedCarrier_false {x : Fin (2 * N)} (hs : (Charged.letterEquiv N x).1 = false) :
    frobChargedCarrier N V W x = W (Charged.letterEquiv N x).2.val :=
  ite_eq_right (Bool.eq_false_iff.mp hs)

/-- The charged carriers of carriers with algebraic passages have algebraic passages. -/
theorem frobChargedCarrier_algebraic (hV : ∀ m, (V m).Algebraic) (hW : ∀ m, (W m).Algebraic) (x : Fin (2 * N)) :
    (frobChargedCarrier N V W x).Algebraic := by
  unfold frobChargedCarrier
  split
  · exact hV _
  · exact hW _

end Charged

/-- **The atoms of the centre of the charged datum are minimal when those of the datum read at the kept letters
are**: the two data have the same reference. -/
theorem ResolvedChargedData.minimalCentral_of_baseK {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
    {D : FramedProductData P R₀} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
    {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)}
    {letterSort : Fin (2 * period) → σ}
    {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period Fr Lt letterSort lrd)
    (h : ∀ a, X.baseK.IsAtomIdem a → X.baseK.MinimalCentral a) : ∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a :=
  h

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- The old right carriers have algebraic passages. -/
theorem outerV_toFrob_algebraic (m : ℕ) : (S.V m).toFrob.Algebraic := fun s u v => by
  cases s
  · show IsAlgebraic ℚ ((S.V m).pass false u v)
    rw [(S.passV m).2]
    exact outerQR_algebraic S.charts _ u v
  · show IsAlgebraic ℚ ((S.V m).pass true u v)
    rw [(S.passV m).1]
    exact outerPR_algebraic S.charts _ u v

/-- The old left carriers have algebraic passages. -/
theorem outerW_toFrob_algebraic (m : ℕ) : (S.W m).toFrob.Algebraic := fun s u v => by
  cases s
  · show IsAlgebraic ℚ ((S.W m).pass false u v)
    rw [(S.passW m).2]
    exact outerQL_algebraic S.charts _ u v
  · show IsAlgebraic ℚ ((S.W m).pass true u v)
    rw [(S.passW m).1]
    exact outerPL_algebraic S.charts _ u v

/-- **The new codes of the verification component as codes of Theorem 13.16 and Lemma 13.19** (Lemma 15.17):
beside `NewCodes`, with the new codes any special dagger Frobenius codes, passing the letters of charge `±1`, the
letters `V`, `V^v` of the expanded datum (Section 15). -/
structure FrobNewCodes where
  τ : Type
  [fintype : Fintype τ]
  [decEq : DecidableEq τ]
  /-- The new codes with their crossings (Lemma 15.17). -/
  G : FrobCodeFamily τ
  /-- The passages of the old codes through the new codes and back (Lemma 15.17). -/
  mixed : FrobMixedCrossing S.outer.toFrob G
  /-- The half-passages of the new codes through the right and the left carriers of the grades `1` and `N − 1`, the
  carriers of the letters `V` and `V^v` (for Lemma 15.17). -/
  passV : Charged.KeptGrade period → G.Carrier (Fin q)
  passW : Charged.KeptGrade period → G.Carrier (Fin q)
  /-- The half-braids of an old and a new code through the carriers (Lemma 15.17). -/
  braidV_on : ∀ m s t, ProbeHalfBraid (mixed.mix s t) ((S.V m.1).pass s) ((passV m).pass t)
  braidV_no : ∀ m s t, ProbeHalfBraid (mixed.mix s t)ᴴ ((passV m).pass t) ((S.V m.1).pass s)
  braidW_on : ∀ m s t, ProbeHalfBraid (mixed.mix s t) ((S.W m.1).pass s) ((passW m).pass t)
  braidW_no : ∀ m s t, ProbeHalfBraid (mixed.mix s t)ᴴ ((passW m).pass t) ((S.W m.1).pass s)
  /-- The readers of the letters of charge `±1` are natural for the passages of the new codes Lemmas 15.17 and 13.19. -/
  readerNew : ∀ (a : Fin (2 * period)) (ha : Charged.IsKept period a) (t : τ) (b d : (G.code t).H)
    (x : S.outer.X (chargedShore period a)),
    passageBlock ((Charged.keptSel period passV passW a ha).pass t) b d * (S.rd a).proj x =
      ∑ b', ∑ x', passageBlock (mixed.mix (chargedShore period a) t)ᴴ b' d x' x •
        ((S.rd a).proj x' * passageBlock ((Charged.keptSel period passV passW a ha).pass t) b b')
  /-- The new passages at dual kept grades are mates (for Lemma 15.17). -/
  mateV : ∀ m, (passV (Charged.KeptGrade.dual period m)).MateOf (passV m) (Equiv.refl _)
  mateW : ∀ m, (passW (Charged.KeptGrade.dual period m)).MateOf (passW m) (Equiv.refl _)
  /-- Algebraic entries (for Lemma 15.17). -/
  algebraic : G.Algebraic
  mix_algebraic : ∀ s t p p', IsAlgebraic ℚ (mixed.mix s t p p')
  passV_algebraic : ∀ m, (passV m).Algebraic
  passW_algebraic : ∀ m, (passW m).Algebraic

attribute [instance] FrobNewCodes.fintype FrobNewCodes.decEq

namespace FrobNewCodes

variable {S} (N : FrobNewCodes S)

/-- **The old and the new codes as one family of codes of Theorem 13.16 and Lemma 13.19** (Lemma 15.17). -/
abbrev family : FrobCodeFamily (Bool ⊕ N.τ) := S.outer.toFrob.sum N.G N.mixed

/-- The half-passages of the new codes through the right carrier of a grade: `passV` at the kept grades, the literal
passages at the other grades. -/
def passV' (m : ℕ) : N.G.Carrier (Fin q) :=
  if h : Charged.IsKeptGrade period m then N.passV ⟨m, h⟩ else FrobCodeFamily.Carrier.literalC _ (Fin q)

/-- The half-passages of the new codes through the left carrier of a grade: `passW` at the kept grades, the literal
passages at the other grades. -/
def passW' (m : ℕ) : N.G.Carrier (Fin q) :=
  if h : Charged.IsKeptGrade period m then N.passW ⟨m, h⟩ else FrobCodeFamily.Carrier.literalC _ (Fin q)

/-- At a kept grade, the extended right passage is the right passage of the new codes. -/
theorem passV'_kept (m : Charged.KeptGrade period) : N.passV' m.1 = N.passV m := dite_eq_left m.2

/-- At a kept grade, the extended left passage is the left passage of the new codes. -/
theorem passW'_kept (m : Charged.KeptGrade period) : N.passW' m.1 = N.passW m := dite_eq_left m.2

/-- **The right carrier of a grade over the family**: at the kept grades the old carrier with the half-passages of the
new codes, the literal carrier at the other grades. -/
abbrev V' : ℕ → N.family.Carrier (Fin q) :=
  Charged.keptSum N.mixed period (fun m => (S.V m).toFrob) N.passV'
    (fun m s t => by rw [N.passV'_kept]; exact N.braidV_on m s t)
    (fun m s t => by rw [N.passV'_kept]; exact N.braidV_no m s t)

/-- **The left carrier of a grade over the family**: at the kept grades the old carrier with the half-passages of the
new codes, the literal carrier at the other grades. -/
abbrev W' : ℕ → N.family.Carrier (Fin q) :=
  Charged.keptSum N.mixed period (fun m => (S.W m).toFrob) N.passW'
    (fun m s t => by rw [N.passW'_kept]; exact N.braidW_on m s t)
    (fun m s t => by rw [N.passW'_kept]; exact N.braidW_no m s t)

/-- At a kept grade, the right carrier passes the old sorts as the old right carrier. -/
theorem V'_pass_inl (m : Charged.KeptGrade period) (s : Bool) : (N.V' m.1).pass (Sum.inl s) = (S.V m.1).pass s :=
  Charged.keptSum_pass_inl N.mixed period _ _ _ _ m s

/-- At a kept grade, the left carrier passes the old sorts as the old left carrier. -/
theorem W'_pass_inl (m : Charged.KeptGrade period) (s : Bool) : (N.W' m.1).pass (Sum.inl s) = (S.W m.1).pass s :=
  Charged.keptSum_pass_inl N.mixed period _ _ _ _ m s

/-- At a kept grade, the right carrier passes the new sorts as the new right passage. -/
theorem V'_pass_inr (m : Charged.KeptGrade period) (t : N.τ) : (N.V' m.1).pass (Sum.inr t) = (N.passV m).pass t := by
  rw [Charged.keptSum_pass_inr N.mixed period _ _ _ _ m t, N.passV'_kept]

/-- At a kept grade, the left carrier passes the new sorts as the new left passage. -/
theorem W'_pass_inr (m : Charged.KeptGrade period) (t : N.τ) : (N.W' m.1).pass (Sum.inr t) = (N.passW m).pass t := by
  rw [Charged.keptSum_pass_inr N.mixed period _ _ _ _ m t, N.passW'_kept]

/-- **The carriers of the charged letters** over the family. -/
abbrev charged (a : Fin (2 * period)) : N.family.Carrier (Fin q) := frobChargedCarrier period N.V' N.W' a

/-- The sort of a charged letter: the old code of its shore. -/
abbrev letterSort (a : Fin (2 * period)) : Bool ⊕ N.τ := Sum.inl (chargedShore period a)

/-- The old codes are COPY codes. -/
theorem letter_isCopy (a : Fin (2 * period)) : (N.family.code (N.letterSort a)).IsCopy :=
  FrobCode.copy_isCopy _

/-- At a letter of charge `±1` the old codes pass the charged letter through its old carrier. -/
theorem charged_pass_inl (a : Fin (2 * period)) (ha : Charged.IsKept period a) (s : Bool) :
    (N.charged a).pass (Sum.inl s) = (chargedCarrier period S.V S.W a).pass s := by
  show (frobChargedCarrier period N.V' N.W' a).pass (Sum.inl s) = _
  unfold chargedCarrier
  cases hs : (Charged.letterEquiv period a).1
  · rw [frobChargedCarrier_false period N.V' N.W' hs, ite_eq_right Bool.false_ne_true]
    exact N.W'_pass_inl ⟨_, Charged.isKeptGrade_val period ha⟩ s
  · rw [frobChargedCarrier_true period N.V' N.W' hs, ite_eq_left rfl]
    exact N.V'_pass_inl ⟨_, Charged.isKeptGrade_grade period ha⟩ s

/-- At a letter of charge `±1` the new codes pass the charged letter by their half-passages at its kept grade. -/
theorem charged_pass_inr (a : Fin (2 * period)) (ha : Charged.IsKept period a) (t : N.τ) :
    (N.charged a).pass (Sum.inr t) = (Charged.keptSel period N.passV N.passW a ha).pass t := by
  show (frobChargedCarrier period N.V' N.W' a).pass (Sum.inr t) = _
  cases hs : (Charged.letterEquiv period a).1
  · rw [frobChargedCarrier_false period N.V' N.W' hs, Charged.keptSel_false period N.passV N.passW a ha hs]
    exact N.W'_pass_inr ⟨_, Charged.isKeptGrade_val period ha⟩ t
  · rw [frobChargedCarrier_true period N.V' N.W' hs, Charged.keptSel_true period N.passV N.passW a ha hs]
    exact N.V'_pass_inr ⟨_, Charged.isKeptGrade_grade period ha⟩ t

/-- The family has algebraic entries. -/
theorem family_algebraic : N.family.Algebraic :=
  FrobCodeFamily.sum_algebraic _ _ _ (CodeFamily.toFrob_algebraic (outer_cross_algebraic S)) N.algebraic
    N.mix_algebraic

/-- The carriers of the charged letters have algebraic passages. -/
theorem charged_algebraic (a : Fin (2 * period)) : (N.charged a).Algebraic :=
  frobChargedCarrier_algebraic period N.V' N.W'
    (Charged.keptSum_algebraic N.mixed period _ _ _ _ (fun m => outerV_toFrob_algebraic S m.1)
      (fun m => by rw [N.passV'_kept]; exact N.passV_algebraic m))
    (Charged.keptSum_algebraic N.mixed period _ _ _ _ (fun m => outerW_toFrob_algebraic S m.1)
      (fun m => by rw [N.passW'_kept]; exact N.passW_algebraic m)) a

/-- **The charged letters and their duals are mates** over the family (for Lemma 15.17): at the kept grades the old
carriers by the transposed blocks of their magic passages (Section 15) and the new ones by `mateV`, `mateW`; the
literal carrier of the other grades is its own mate. -/
theorem charged_mates (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) (a : Fin (2 * period)) :
    (N.charged (Charged.dual period a)).MateOf (N.charged a) (finCongr rfl) := by
  obtain ⟨hV, hW⟩ := old_mates S C finite
  exact frobChargedMates_lt period N.V' N.W'
    (fun _ _ hn hm h => Charged.keptSum_mateOf N.mixed period _ _ _ _
      (fun m => CodeFamily.Carrier.toFrob_mateOf (Equiv.refl _) (hV _ _ (Charged.KeptGrade.add_dual_mod period m)))
      (fun m => by rw [N.passV'_kept, N.passV'_kept]; exact N.mateV m) hn hm h)
    (fun _ _ hn hm h => Charged.keptSum_mateOf N.mixed period _ _ _ _
      (fun m => CodeFamily.Carrier.toFrob_mateOf (Equiv.refl _) (hW _ _ (Charged.KeptGrade.add_dual_mod period m)))
      (fun m => by rw [N.passW'_kept, N.passW'_kept]; exact N.mateW m) hn hm h) a

/-- **The readers of the letters of charge `±1` are natural for the passage of every code of the family** (Lemma 13.19):
for the old codes by the naturality of the readers, for the new codes by `readerNew`. -/
theorem reader_natural (a : Fin (2 * period)) (ha : Charged.IsKept period a) (t : Bool ⊕ N.τ) :
    PassReaderNatural ((N.charged a).pass t) (N.family.T t (N.letterSort a)) (S.rd a).proj := by
  cases t with
  | inl t' =>
    rw [N.charged_pass_inl a ha]
    intro b c x
    exact (S.rd a).natural t' b c x
  | inr t'' =>
    rw [N.charged_pass_inr a ha]
    intro b c x
    exact N.readerNew a ha t'' b c x

variable {Cd : N.family.Coords} {k' : ℕ} (R : Cd.FrameResolution k')

/-- **The points of the old code of a charged letter** in the resolved frame of a resolution of the regular frame. -/
def points (a : Fin (2 * period)) : SortPoints R.toSlotFrame (N.letterSort a) :=
  R.copyPoints (N.letterSort a) (N.letter_isCopy a)

/-- **The readers of the charged letters** by the points of the old codes: the projections of the readers of the
support pair. -/
def readers (a : Fin (2 * period)) : ResolvedReader (N.points R a) (Fin q) :=
  R.copyReader (N.letterSort a) (N.letter_isCopy a) (S.rd a).proj (S.rd a).herm (S.rd a).orth (S.rd a).sum

/-- **The opened readers of the letters of charge `±1` are right linear** (Lemmas 13.23 and 13.19). -/
theorem readers_right :
    PointReadersRightOn (R.carrierLetters N.charged) (N.points R) (N.readers R) (Charged.IsKept period) :=
  fun a ha i => actionReader_right_of_line R.toSlotFrame.mul R.toSlotFrame.mul_assoc ((N.points R a).h i)
    (R.lineCompress (N.letterSort a)) (R.copyPoints_imagesPass (N.letter_isCopy a) i) (N.readers R a).proj
    (N.readers R a).herm ((R.carrierLetters N.charged).pass a)
    (R.carrierPass_readerNatural (N.letter_isCopy a) (N.charged a) (N.readers R a).proj (N.reader_natural a ha))

/-- The readers of the charged letters have algebraic entries. -/
theorem readers_algebraic (a : Fin (2 * period)) (x) (u v : Fin q) : IsAlgebraic ℚ ((N.readers R a).proj x u v) := by
  show IsAlgebraic ℚ ((S.rd a).proj x u v)
  rw [S.reader a x]
  exact old_carrier_algebraic S a _ _ _
/-- **The fused record over the regular frame of the family at an opening of the old codes** (Theorem 15.1, Lemmas
15.16 and 15.17 and Section 13): at a joint opening `O` of the old codes with algebraic coordinates, coordinates of the
code diagrams of the family, a resolution `R'` of its regular frame and the data of the odd record on the charged
letters over the resolved frame of `R'`, with the points of the old codes and the readers of the support pair, the
seeds of the pair and the root `1`, whose field contains the entries of the coordinates of `O.res` and of `R'` and
splits the centre of the datum (Section 15): every central element is a scalar of the field on every atom of the
central idempotents of its reference (that of the datum read at the kept letters). -/
theorem exists_fusedRecord (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (O : OuterOpening S.outer) (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) :
    ∃ (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed D period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields D X.ι ∧
      X.block = recordBlock D ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.baseK.CentralIdemsFromField X.baseK_laws := by
  obtain ⟨Cd⟩ := N.family.nonempty_coords
  obtain ⟨k', R', hι⟩ := Cd.exists_frameResolution_algebraic N.family_algebraic
  have hFr := R'.toSlotFrame_algebraic N.family_algebraic hι
  have hLt := R'.carrierLetters_algebraic hι N.charged N.charged_algebraic
  have hpts : ∀ a, (N.points R' a).Algebraic := fun a => R'.copyPoints_algebraic N.family_algebraic hι _ _
  have mates : (R'.carrierLetters N.charged).Mates (Charged.dual period) (fun _ => rfl) :=
    R'.carrierLetters_mates N.charged (Charged.dual period) (fun _ => rfl) (N.charged_mates C finite)
  obtain ⟨m, e, he, hsum⟩ := exists_resolvedAtomFamily hFr.mul hFr.unit
    ((R'.carrierLetters N.charged).pullback (Charged.chargeOf period))
    (chargedResolvedInputs period D.presentation (FramedCyclicPresentation.localPalette D period) (recordFields₀ D)
      (recordBlock D) (1 : ℂ)⁻¹ (supportSeed D period pair) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  let T : Finset ℂ := (Finset.univ.image (fun p : Cd.frameCode.H × Fin k' => R'.ι p.1 p.2) ∪
      Finset.univ.image (fun p : S.outer.Tup O.sort × Fin O.k => O.res.ι p.1 p.2)) ∪
    Finset.univ.image (fun p : Fin m × Fin k' => e p.1 p.2)
  have hT : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hι p.1 p.2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hO p.1 p.2
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact (he p.1).1 p.2
  obtain ⟨X, h1, h2, h3, h4, h5, h6, -⟩ := exists_resolvedChargedData_over D period N.letterSort
    (R'.carrierLetters N.charged) (N.points R') (N.readers R') R'.pos hFr hLt hpts (N.readers_algebraic R') mates
    (N.readers_right R') 1 one_ne_zero isAlgebraic_one (supportSeed D period pair) (supportSeed_norm D period pair)
    (supportSeed_algebraic D period pair) T hT
  have hrange : ∀ j i, e j i ∈ X.L.complexEmbedding.range := fun j i =>
    h6 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩))
  have hsumK : ∑ j, e j = fun i => X.L.complexEmbedding (X.baseK.unit i) :=
    hsum.trans (funext fun i => X.unitVecCK_eq i)
  refine ⟨Cd, k', R', X, fun t i => h6 _ ?_, fun x i => h6 _ ?_, h1, h2, h3, h4, h5,
    X.minimalCentral_of_baseK (RecordDatum.minimalCentral_of_complexAtoms X.baseK_laws R'.toSlotFrame.mul
      (fun i ab => X.embK_mul_eq i ab.1 ab.2) e (fun j => (he j).2) hsumK hrange),
    fun _ hp hpc hpp => RecordDatum.exists_centralIdem_of_complexAtoms X.baseK_laws R'.toSlotFrame.mul
      (fun i ab => X.embK_mul_eq i ab.1 ab.2) e (fun j => (he j).2) hsumK hrange hp hpc hpp⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t, i), Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩))


end FrobNewCodes

/-- **The new codes of the literal route are new codes of Theorem 13.16 and Lemma 13.19**: the COPY
families, mixed crossings and carriers
of `NewCodes` read as codes of Theorem 13.16 and Lemma 13.19, the mates of magic passages in the conjugate form. -/
def NewCodes.toFrob (N : NewCodes S) : FrobNewCodes S where
  τ := N.τ
  G := N.G.toFrob
  mixed := N.mixed.toFrob
  passV m := (N.passV m.1).toFrob
  passW m := (N.passW m.1).toFrob
  braidV_on m := N.braidV_on m.1
  braidV_no m := N.braidV_no m.1
  braidW_on m := N.braidW_on m.1
  braidW_no m := N.braidW_no m.1
  readerNew a ha t b d x := by
    have h : (Charged.keptSel period (fun m => (N.passV m.1).toFrob) (fun m => (N.passW m.1).toFrob) a ha).pass t =
        (chargedCarrier period N.passV N.passW a).pass t := by
      rw [← Charged.chargedSel_eq_keptSel period (fun m => (N.passV m).toFrob) (fun m => (N.passW m).toFrob) a ha]
      unfold chargedCarrier
      split <;> rfl
    rw [h]
    exact N.readerNew a t b d x
  mateV m := CodeFamily.Carrier.toFrob_mateOf (Equiv.refl _) (N.mateV _ _ (Charged.KeptGrade.add_dual_mod period m))
  mateW m := CodeFamily.Carrier.toFrob_mateOf (Equiv.refl _) (N.mateW _ _ (Charged.KeptGrade.add_dual_mod period m))
  algebraic := CodeFamily.toFrob_algebraic N.cross_algebraic
  mix_algebraic := N.mix_algebraic
  passV_algebraic m := N.passV_algebraic m.1
  passW_algebraic m := N.passW_algebraic m.1

/-- **New codes of Theorem 13.16 and Lemma 13.19 exist at every support pair**: the literal new
codes on two points read as codes of
Theorem 13.16 and Lemma 13.19. -/
theorem FrobNewCodes.nonempty : Nonempty (FrobNewCodes S) :=
  ⟨(NewCodes.literal S fun _ : Unit => Fin 2).toFrob⟩

end SymPlGH.Evaluation.Odd.Record
