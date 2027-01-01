module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreNatural
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePassList
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The new codes pass the carrier of the host word by their passages through its charged letters (Lemma 15.17)

Lemma 15.17 (the half-passages of the new codes through `V` and `Vᵛ`, realized at the letters),
Lemma 13.19 (the passage through a tensor of carriers is the successive passage).

The coordinates of the record word of a list of letters of the cell, carried to the word of their charged letters, are
those of its base word (`wireCoordEquiv_cellWireListEquiv`). For the new codes realized in opened words, a new code
passes the carrier of the host word by its passages through the letters of charge `±1` of the realization word, on
the coordinates of the base word (`hostCarrier_pass_inr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix MulOpposite
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Codes.CopyFrame (oldWord)
open SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily (mat)

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.AlphY Notation.cw Notation.NW Notation.HostW_2

/-- **The coordinates of the record word of a list of the letters of the cell, carried to the word of their charged
letters, are the coordinates of its base word.** -/
theorem wireCoordEquiv_cellWireListEquiv {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ}
    (R' : Cd.FrameResolution k') {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)}
    {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame pts rdr)) (E : X.ExtendedReaders) :
    ∀ (l : List Bool) (x : WordIdx (X.adjoinWireDatum E false).letterDim (l.map (X.cellWireLetter R' E))),
      wireCoordEquiv Y l (X.cellWireListEquiv R' E l x) = wireEquiv Y N R' X E l x
  | [], _ => rfl
  | false :: l, (y, x) => by
    refine (wireCoordEquiv_cons_false Y l _ _).trans ?_
    rw [wireEquiv, Equiv.trans_apply, Equiv.cast_apply]
    refine Eq.trans ?_ (wordTy_cast_tensor (A := Word.letter (Sum.inl ShoreCharged.V)) (YB)
      (wireBase_eq Y l).symm _ _ _).symm
    exact Prod.ext rfl (wireCoordEquiv_cellWireListEquiv R' X E l x)
  | true :: l, (y, x) => by
    refine (wireCoordEquiv_cons_true Y l _ _).trans ?_
    rw [wireEquiv, Equiv.trans_apply, Equiv.cast_apply]
    refine Eq.trans ?_ (wordTy_cast_tensor (A := Word.letter (Sum.inl ShoreCharged.Vd)) (YB)
      (wireBase_eq Y l).symm _ _ _).symm
    exact Prod.ext rfl (wireCoordEquiv_cellWireListEquiv R' X E l x)

omit [NeZero period] in
private theorem listCable_congr_of_mem {K : Type} [Fintype K] [DecidableEq K]
    {f f' : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ} :
    ∀ w : List (Fin (Charged.dLetters period)), (∀ a ∈ w, f a = f' a) → listCable f w = listCable f' w
  | [], _ => rfl
  | a :: w, h => by
    show successiveCarrierPassage (f a) (listCable f w) = successiveCarrierPassage (f' a) (listCable f' w)
    rw [h a List.mem_cons_self, listCable_congr_of_mem w fun b hb => h b (List.mem_cons_of_mem a hb)]

open scoped Notation.NO

set_option hygiene false in
local notation "RU" => (AlphY).rword U

set_option maxHeartbeats 300000 in
/-- **A new code passes the carrier of the host word by its passages through the letters of charge `±1`** of the
realization word, on the coordinates of the base word. -/
theorem hostCarrier_pass_inr {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
    {Cd : (NO).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((NO).letterSort c)}
    {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NO).charged)
      (NO).letterSort (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) (U : Detectors.Alpha.AWords (LObjY)) (t : τ) :
    (hostCarrier Y (NO) R' X E (U := U)).pass (Sum.inr t) =
      reindexCarrierPassage (wireCoordEquiv Y (RU)).symm ((Dt t).wordCable (keptWord Y U)) := by
  let Q : Fin (Charged.dLetters period) → Matrix (Fin q × ((NO).family.code (Sum.inr t)).H)
      (((NO).family.code (Sum.inr t)).H × Fin q) ℂ := fun b =>
    (chargedSel period (NO).V' (NO).W' (Charged.chargeOf period b)).pass (Sum.inr t)
  have hc : ∀ {A : Type} [Fintype A] [DecidableEq A] (M : Matrix (A × ((NO).family.code (Sum.inr t)).H)
      (((NO).family.code (Sum.inr t)).H × A) ℂ),
      compressBase (1 : Matrix ((NO).family.code (Sum.inr t)).H ((NO).family.code (Sum.inr t)).H ℂ) M =
        M := by
    intro A _ _ M
    simp [compressBase]
  obtain ⟨h1, -⟩ := X.adjoinWireWordCarrier_pass_compress R' E false (Sum.inr t)
    (1 : Matrix ((NO).family.code (Sum.inr t)).H
      ((NO).family.code (Sum.inr t)).H ℂ) (by simp) Q ((RU).map (X.cellWireLetter R' E))
    fun a _ b _ => ⟨(hc _).symm, by unfold MatrixPassNatural; simp⟩
  rw [hc] at h1
  have hQ : listCable Q (wireKept period (RU)) = (Dt t).wordCable (keptWord Y U) :=
    listCable_congr_of_mem _ fun b hb => by
      have hk := wireKept_kept (RU) b hb
      show (chargedSel period (NO).V' (NO).W' (Charged.chargeOf period b)).pass (Sum.inr t) =
        (Dt t).letterPass b
      rw [FrobNewCodes.chargedSel_pass_inr (NO) b hk t, openedNewCodes_passSel Dt L b hk t,
        (Dt t).letterPass_kept b hk]
  have h2 : reindexCarrierPassage (wireEquiv Y (NO) R' X E (RU)).symm
        ((X.adjoinWireWordCarrier R' E false ((RU).map (X.cellWireLetter R' E))).pass (Sum.inr t)) =
      reindexCarrierPassage (wireCoordEquiv Y (RU)).symm ((Dt t).wordCable (keptWord Y U)) := by
    refine (congrArg (reindexCarrierPassage (wireEquiv Y (NO) R' X E (RU)).symm) h1).trans ?_
    refine (congrArg (reindexCarrierPassage (wireEquiv Y (NO) R' X E (RU)).symm)
      (X.adjoinWireWordPassOf_cellWire R' E Q (RU))).trans ?_
    have he : (wireEquiv Y (NO) R' X E (RU)).symm.trans (X.cellWireListEquiv R' E (RU)) =
        (wireCoordEquiv Y (RU)).symm := by
      refine Equiv.ext fun z => (wireCoordEquiv Y (RU)).injective ?_
      have h := wireCoordEquiv_cellWireListEquiv Y (N := NO) R' X E (RU) ((wireEquiv Y (NO) R' X E (RU)).symm z)
      exact h.trans (((wireEquiv Y (NO) R' X E (RU)).apply_symm_apply z).trans
        ((wireCoordEquiv Y (RU)).apply_symm_apply z).symm)
    have hr : ∀ (e₁ : HostW ≃ WordIdx (X.adjoinWireDatum E false).letterDim ((RU).map (X.cellWireLetter R' E)))
        (e₂ : WordIdx (X.adjoinWireDatum E false).letterDim ((RU).map (X.cellWireLetter R' E)) ≃
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period (RU)))
        (B : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period (RU)) ×
          ((NO).family.code (Sum.inr t)).H) (((NO).family.code (Sum.inr t)).H ×
            WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period (RU))) ℂ),
        reindexCarrierPassage e₁ (reindexCarrierPassage e₂ B) = reindexCarrierPassage (e₁.trans e₂) B :=
      fun _ _ _ => rfl
    exact (hr _ _ _).trans (congrArg₂ reindexCarrierPassage he hQ)

  exact h2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
