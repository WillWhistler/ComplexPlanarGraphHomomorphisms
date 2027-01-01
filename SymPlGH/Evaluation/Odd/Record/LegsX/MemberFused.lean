module

public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberExpand
public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberRegroup
public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberCompress
public import SymPlGH.Evaluation.Odd.Record.ChargedCouponBank
public import SymPlGH.Evaluation.Odd.Typed.PaletteBankLive
public import SymPlGH.Evaluation.Odd.Record.Member.MemberZero
public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable

/-!
# Bank members at the fused letters

Lemma 15.17 (the pairs `V^v V` fused into letters), Theorem 15.22, Lemmas 13.25 and 15.7.

A fused letter `k` of the fused leg-expanded charged datum is placed on the typed word of its pair
`pairOf k = l(s, 1) l(s, −1)`, with the pin chart of the pair read through the coordinates of the fused letter
(`pairChart`). At a placement of the letters of the member frame of a merged frame that places the fused letters so
(`hword`, `hchart`), the realized word of a word `U` of fused letters is the grouped typed word of the pairs
(`merged_realize_letters`), and its chart is the pin chart of that word read through the coordinates of `U`
(`merged_tupleChart_letters`). So a palette map on the flat words of letters, read on the coordinates of words of fused
letters, is a bank member up to a nonzero factor (`mergedBankMem_of_pm`), and so is the compression by the openings of
its words of a map between words of fused letters read on the flat words (`mergedBankMem_of_flatWord`, in particular a
coupon: `mergedBankMem_of_flat`): a palette map on the flat words is a palette map on the grouped words
(`isPaletteMap_regroup`), hence a bank member at their pin charts (`mem_bank_of_isPaletteMap_live`), and the charts
differ by the coordinates only. The member frame of a slot resolution is that of its merged frame, so the same holds
at the resolution member frame (`realize_letters`, `tupleChart_letters`, `bankMem_of_pm`, `bankMem_of_flat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed PhysicalFrame
  OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame SymPlGH.Evaluation.Odd.Record.LegsX
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open SymPlGH.Record.Direct (isometry_submatrix)
open scoped Kronecker

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "PMc" => PM Rl period hLo hRo (frameEmb D)
local notation "cw" => chargeWord Rl period hLo hRo
local notation "cwi" => chargeWordIndex Rl period hLo hRo

namespace LegsX

section Grouped

variable (D)

variable {L : ExactFieldPresentation} (Dd : RecordDatum L) (pw : Fin Dd.letters → List (Fin (Charged.dLetters period)))
  (pc : ∀ k, Fin (Dd.letterDim k) ≃ Record.WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (pw k))

/-- **The chart of a grouped letter**: the pin chart of its word, read through the coordinates of the letter. -/
def groupChart (k : Fin Dd.letters) :
    Matrix (Fin (len (cw (pw k))) → Fin qP ⊕ Fin qP) (Fin (Dd.letterDim k)) ℂ :=
  (wordPinChart (cw (pw k))).submatrix id (fun y => (cwi (pw k)).symm (pc k y))

theorem groupChart_typed (k : Fin Dd.letters) (z : Fin (len (cw (pw k))) → Fin qP ⊕ Fin qP)
    (hz : ¬ ∀ j, shoreSide (z j) = shores (cw (pw k)) j) (x : Fin (Dd.letterDim k)) :
    groupChart D Dd pw pc k z x = 0 :=
  wordPinChart_typed _ z hz _

theorem groupChart_iso (k : Fin Dd.letters) : (groupChart D Dd pw pc k)ᴴ * groupChart D Dd pw pc k = 1 := by
  have h := typedChart_gram (wordPinChart (cw (pw k))) (wordPinChart_typed _)
  rw [typedChart_wordPinChart, Matrix.conjTranspose_one, Matrix.one_mul] at h
  exact isometry_submatrix _ ((pc k).trans (cwi (pw k)).symm) h.symm

/-- The coordinates of the flat word of a word of grouped letters, from those of the word. -/
def flatOf : ∀ U : List (Fin Dd.letters), WordIdx Dd.letterDim U → WordIdx dq (RecordDatum.flatWords pw U)
  | [] => fun _ => ()
  | k :: U => fun z => (appendEquiv dq (pw k) (RecordDatum.flatWords pw U)).symm (pc k z.1, flatOf U z.2)

section Merged

variable {slots : Dd.sorts → ℕ} (MF : MergedFrame Dd.sorts slots Dd.rdim) (slotOf : Fin Dd.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs Dd s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter Dd.sorts Dd.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB Dd MF.sortP (T := MF.T) x.2)) Dd.letterDim) X' Y' → Prop)

local notation "MMF" => mergedMemberFrame Dd MF slotOf typed hslot Mem

/-- The coordinates of a word of grouped letters, as those of the grouped typed word. -/
def mergedWordGroupEquiv : ∀ U : List (Fin Dd.letters),
    Index (MMF).dim ((MMF).toPhysical.lettersWord U) ≃
      Index (fun _ : Letter Rl => qP) (groupWord Rl period hLo hRo pw U)
  | [] => Equiv.refl _
  | k :: U => Equiv.prodCongr ((pc k).trans (cwi (pw k)).symm) (mergedWordGroupEquiv U)

/-- **The coordinates through the grouped word are those through the flat word.** -/
theorem merged_cwi_regroup (U : List (Fin Dd.letters)) (x : Index (MMF).dim ((MMF).toPhysical.lettersWord U)) :
    cwi (RecordDatum.flatWords pw U) ((regroupEquiv Rl period hLo hRo pw U).symm
      (mergedWordGroupEquiv D Dd pw pc MF slotOf typed hslot Mem U x)) =
      flatOf Dd pw pc U ((MMF).wordIdxEquiv U x) := by
  induction U with
  | nil => rfl
  | cons k U ih =>
    obtain ⟨a, x'⟩ := x
    have e : ∀ (b : Index (fun _ : Letter Rl => qP) (cw (pw k)))
        (c : Index (fun _ : Letter Rl => qP) (cw (RecordDatum.flatWords pw U))),
        cwi (pw k ++ RecordDatum.flatWords pw U)
          ((assocEquiv Rl period hLo hRo (pw k) (RecordDatum.flatWords pw U)).symm (b, c)) =
            (appendEquiv dq (pw k) (RecordDatum.flatWords pw U)).symm (cwi (pw k) b,
              cwi (RecordDatum.flatWords pw U) c) :=
      fun b c => Equiv.apply_symm_apply _ _
    refine (e _ _).trans ?_
    show (appendEquiv dq (pw k) (RecordDatum.flatWords pw U)).symm
        (cwi (pw k) ((cwi (pw k)).symm (pc k a)), cwi (RecordDatum.flatWords pw U)
          ((regroupEquiv Rl period hLo hRo pw U).symm
            (mergedWordGroupEquiv D Dd pw pc MF slotOf typed hslot Mem U x'))) =
      (appendEquiv dq (pw k) (RecordDatum.flatWords pw U)).symm (pc k a, flatOf Dd pw pc U ((MMF).wordIdxEquiv U x'))
    rw [Equiv.apply_symm_apply, ih x']

variable (pl : BankLetters (lineDimAlphabet Dd MF.sortP MF.T) (FramedCyclicPresentation.localPalette D period))
  (hword : ∀ k, pl.word (Sum.inr k) = chargeWord (FramedCyclicPresentation.localPalette D period) period
    (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (pw k))
  (hchart : ∀ k, HEq (pl.chart (Sum.inr k)) (groupChart D Dd pw pc k))

include hword in
/-- **The realized word of a word of grouped letters is the grouped typed word.** -/
theorem merged_realize_letters (U : List (Fin Dd.letters)) :
    pl.realization.realize ((MMF).toPhysical.lettersWord U) = groupWord Rl period hLo hRo pw U := by
  induction U with
  | nil => rfl
  | cons k U ih =>
    show Word.tensor (pl.word (Sum.inr k)) (pl.realization.realize ((MMF).toPhysical.lettersWord U))
      = _
    exact congrArg₂ Word.tensor (hword k) ih

include hword hchart in
/-- **The chart of a word of grouped letters is the pin chart of the grouped word**, read through its coordinates. -/
theorem merged_tupleChart_letters (U : List (Fin Dd.letters)) :
    HEq (pl.tupleChart ((MMF).toPhysical.lettersWord U))
      ((wordPinChart (groupWord Rl period hLo hRo pw U)).submatrix id
        (mergedWordGroupEquiv D Dd pw pc MF slotOf typed hslot Mem U)) := by
  induction U with
  | nil => exact HEq.rfl
  | cons k U ih =>
    refine (orderedProductChart_heq (congrArg len (hword k))
      (congrArg len (merged_realize_letters D Dd pw MF slotOf typed hslot Mem pl hword U))
      (hchart k) ih).trans (heq_of_eq ?_)
    ext z ⟨y₁, y₂⟩
    rfl

include hword hchart in
/-- **A palette map on the flat words, read on words of grouped letters, is a bank member up to a nonzero factor**
at the placement. -/
theorem mergedBankMem_of_pm (C : FramedCyclicPresentation D period) (positive : 0 < qP) {U V : List (Fin Dd.letters)}
    {M : Matrix (WordIdx dq (RecordDatum.flatWords pw V)) (WordIdx dq (RecordDatum.flatWords pw U)) ℂ}
    (h : PMc (RecordDatum.flatWords pw U) (RecordDatum.flatWords pw V) M) :
    lineBankMem Dd MF.sortP MF.T pl ((MMF).toPhysical.lettersWord U) ((MMF).toPhysical.lettersWord V)
      (Matrix.of fun y x => M
        (cwi (RecordDatum.flatWords pw V) ((regroupEquiv Rl period hLo hRo pw V).symm
          (mergedWordGroupEquiv D Dd pw pc MF slotOf typed hslot Mem V y)))
        (cwi (RecordDatum.flatWords pw U) ((regroupEquiv Rl period hLo hRo pw U).symm
          (mergedWordGroupEquiv D Dd pw pc MF slotOf typed hslot Mem U x)))) := by
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  obtain ⟨c, hc, hb⟩ := mem_bank_of_isPaletteMap_live (thetaData C positive) Mi (typedChart_wordPinChart _)
    (typedChart_wordPinChart _) (wordPinChart_typed _) (wordPinChart_typed _) (isPaletteMap_regroup h)
  have hb2 := (Rl).currentCodeMapBank_recastCuts hb rfl rfl rfl rfl rfl rfl
    (mergedWordGroupEquiv D Dd pw pc MF slotOf typed hslot Mem U)
    (mergedWordGroupEquiv D Dd pw pc MF slotOf typed hslot Mem V)
    (A' := (wordPinChart (groupWord Rl period hLo hRo pw U)).submatrix id
      (mergedWordGroupEquiv D Dd pw pc MF slotOf typed hslot Mem U))
    (B' := (wordPinChart (groupWord Rl period hLo hRo pw V)).submatrix id
      (mergedWordGroupEquiv D Dd pw pc MF slotOf typed hslot Mem V)) rfl rfl
  refine ⟨c, hc, ?_⟩
  exact bank_congr_words (merged_realize_letters D Dd pw MF slotOf typed hslot Mem pl hword U).symm
    (merged_realize_letters D Dd pw MF slotOf typed hslot Mem pl hword V).symm
    (merged_tupleChart_letters D Dd pw pc MF slotOf typed hslot Mem pl hword hchart U).symm
    (merged_tupleChart_letters D Dd pw pc MF slotOf typed hslot Mem pl hword hchart V).symm hb2

include hword hchart in
/-- **A map between words of grouped letters read on the flat words through a palette map is a bank member up to a
nonzero factor**: if a palette map on the flat words of two words of `Dd` reads a matrix `Tm` on the coordinates of the
flat words, the compression of `Tm` by the openings of the words is a member at the placement. -/
theorem mergedBankMem_of_flatWord (C : FramedCyclicPresentation D period) (positive : 0 < qP)
    {U V : List (Fin Dd.letters)} (Tm : Matrix (WordIdx Dd.letterDim V) (WordIdx Dd.letterDim U) ℂ)
    {M : Matrix (WordIdx dq (RecordDatum.flatWords pw V)) (WordIdx dq (RecordDatum.flatWords pw U)) ℂ}
    (h : PMc (RecordDatum.flatWords pw U) (RecordDatum.flatWords pw V) M)
    (hM : ∀ z z', M (flatOf Dd pw pc V z) (flatOf Dd pw pc U z') = Tm z z') :
    lineBankMem Dd MF.sortP MF.T pl ((MMF).toPhysical.physWord (.word U) ())
      ((MMF).toPhysical.physWord (.word V) ())
      (((MMF).toPhysical.opening (.word V) ())ᴴ *
        (MMF).toPhysical.withSpectators (s := .word U) (t := .word V)
          (P := 0) (σ := Attach.sorts (MMF).toPhysical (s := .word U) ())
          (σ' := Attach.sorts (MMF).toPhysical (s := .word V) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm)) (fun _ => Tm) *
        (MMF).toPhysical.opening (.word U) ()) := by
  have hb := mergedBankMem_of_pm D Dd pw pc MF slotOf typed hslot Mem pl hword hchart C positive h
  convert hb using 1
  · rfl
  · rfl
  refine heq_of_eq (Matrix.ext fun y x => ?_)
  refine (MemberFrame.compression_word_apply _ _ _ _ y x).trans ((hM _ _).symm.trans ?_)
  exact congrArg₂ M (merged_cwi_regroup D Dd pw pc MF slotOf typed hslot Mem _ y).symm
    (merged_cwi_regroup D Dd pw pc MF slotOf typed hslot Mem _ x).symm

include hword hchart in
/-- **A coupon read on the flat words through a palette map is a bank member up to a nonzero factor**: if a palette
map on the flat words of the two words of a coupon of `Dd` reads the coupon on the coordinates of the flat words,
the compression of the coupon by the openings of its words is a member at the placement. -/
theorem mergedBankMem_of_flat (C : FramedCyclicPresentation D period) (positive : 0 < qP)
    (kk : Fin Dd.signature.coupons)
    {M : Matrix (WordIdx dq (RecordDatum.flatWords pw (Dd.signature.output kk)))
      (WordIdx dq (RecordDatum.flatWords pw (Dd.signature.input kk))) ℂ}
    (h : PMc (RecordDatum.flatWords pw (Dd.signature.input kk)) (RecordDatum.flatWords pw (Dd.signature.output kk)) M)
    (hM : ∀ z z', M (flatOf Dd pw pc _ z) (flatOf Dd pw pc _ z') = L.complexEmbedding (Dd.signatureMat kk z z')) :
    lineBankMem Dd MF.sortP MF.T pl
      ((MMF).toPhysical.physWord (.word (Dd.signature.input kk)) ())
      ((MMF).toPhysical.physWord (.word (Dd.signature.output kk)) ())
      (((MMF).toPhysical.opening (.word (Dd.signature.output kk)) ())ᴴ *
        (MMF).toPhysical.withSpectators (s := .word (Dd.signature.input kk)) (t := .word (Dd.signature.output kk))
          (P := 0) (σ := Attach.sorts (MMF).toPhysical (s := .word (Dd.signature.input kk)) ())
          (σ' := Attach.sorts (MMF).toPhysical (s := .word (Dd.signature.output kk)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (Dd.signatureMat kk).map L.complexEmbedding) *
        (MMF).toPhysical.opening (.word (Dd.signature.input kk)) ()) :=
  mergedBankMem_of_flatWord D Dd pw pc MF slotOf typed hslot Mem pl hword hchart C positive
    ((Dd.signatureMat kk).map L.complexEmbedding) h hM

end Merged

variable {Fc : CodeFamily Dd.sorts} {n : ℕ} {sort : Fin (n + 2) → Dd.sorts}
  (Rs : Fc.SlotResolution sort Dd.rdim) (full : ∀ s, Fc.slotCount sort s = Fintype.card (Fc.X s))
  (slotOf : Fin Dd.slotWidth → Fin (n + 2)) (typed : ∀ s v, v ∈ slotLegs Dd s → sort (slotOf v) = s)
  (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter Dd.sorts Dd.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB Dd (Sigma.fst : Fc.Pt → Dd.sorts) (T := Fc.Tup sort) x.2))
      Dd.letterDim) X' Y' → Prop)

local notation "MF" => resMemberFrame Dd Fc Rs full slotOf typed hslot Mem

variable (pl : BankLetters (slotDimAlphabet Dd Fc sort) (FramedCyclicPresentation.localPalette D period))
  (hword : ∀ k, pl.word (Sum.inr k) = chargeWord (FramedCyclicPresentation.localPalette D period) period
    (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (pw k))
  (hchart : ∀ k, HEq (pl.chart (Sum.inr k)) (groupChart D Dd pw pc k))

end Grouped

end LegsX

end SymPlGH.Evaluation.Odd.Record
