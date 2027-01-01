module

public import SymPlGH.Paper.Section14PlusWrapLettersDecR
public import SymPlGH.Paper.Section14PlusWrapFoldTab
public import SymPlGH.Paper.Section14PlusWrapRawGate

/-!
# Lemma 14.36 at the table of `D⁺`: the data of the letters of a band from the selected word

A letter of the selected word of a band is a letter of the untyped datum with the number of its selected slot. Read
at the lift `h` of the front word of the disc inside it, it gives the data of the letter (`plusWrapReadB`): the old
letter it is the letter of (`plusOldOf`), the labels of its gate with all lists `1` reading the number
(`plusGateOf`), the number of its right end (`plusRightNum`) and `h`. Enclosing the inside by a letter moves the lift
by the letter and its dual (`plusWrapOuter`). Along a band whose right end numbers are those of the selected word,
whose labels of the gates are `plusGateOf` and whose wrapped disc has the front `vd`, the data read off the selected
word from the lift `wordPerm σ vd` match the data of the letters of the band (`plusWrapLabels_matches`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐕" => ClassVariant D DL DR C

/-! ## The data of a letter of the selected word -/

theorem zero_mem_oldNames : (0 : ℕ) ∈ (concreteCat X).oldNames.toFinset := by
  rw [List.mem_toFinset]
  show 0 ∈ List.range _
  exact List.mem_range.mpr Fintype.card_pos

/-- The old letter `(0, false)`. -/
def plusOldLetter₀ : PlusOldLetter X := (⟨0, zero_mem_oldNames X⟩, false)

/-- **The old letter of a letter of the untyped datum**: the letter it is the letter of, when that is an old letter;
`(0, false)` otherwise. -/
def plusOldOf (a : Fin (𝐔).letters) : PlusOldLetter X :=
  if h : (untypedLetter a).1 ∈ (concreteCat X).oldNames.toFinset then (⟨(untypedLetter a).1, h⟩, (untypedLetter a).2)
  else plusOldLetter₀ X

/-- **The old letter of the letter of an old letter is that letter.** -/
theorem plusOldOf_lo {x : Letter} (hx : x.1 ∈ (concreteCat X).oldNames) : (plusOldOf X (𝐥𝐨 x)).letter = x := by
  have hu : untypedLetter (𝐥𝐨 x) = x :=
    untypedLetter_lo (plusCore X (routeTyping X) (concExtra X)) (routeNames_old X (routeTyping X) _ hx)
  have hm : (untypedLetter (𝐥𝐨 x)).1 ∈ (concreteCat X).oldNames.toFinset := by
    rw [hu, List.mem_toFinset]; exact hx
  unfold plusOldOf
  rw [dif_pos hm]
  exact hu

/-- **The number of the right end of a letter** reading `j`: the reader `j` of the dual letter, the first one when
there is no such reader. -/
def plusRightNum (x : Letter) (j : ℕ) : PlusEndNum X :=
  ⟨𝐥𝐨 (dualLetter x), if h : j < (𝐔).readerCount (𝐥𝐨 (dualLetter x)) then ⟨j, h⟩
    else ⟨0, plusRD_readerCount_pos X (routeTyping X) (concExtra X) _⟩⟩

theorem plusRightNum_eq (x : Letter) (t : PlusEndNum X) (ht : t.1 = 𝐥𝐨 (dualLetter x)) :
    plusRightNum X x t.2.val = t := by
  obtain ⟨b, i⟩ := t
  dsimp only at ht
  subst ht
  unfold plusRightNum
  rw [dif_pos i.isLt]

/-- **The data of a letter of the selected word read at the lift `h` of the inside**: its old letter, the labels of its
gate with all lists `1` reading its number, the number of its right end, and `h`. -/
def plusWrapReadB (b : Fin (𝐔).letters × ℕ) (h : Equiv.Perm 𝐕) : PlusWrapRawR X :=
  ⟨plusOldOf X b.1, plusGateOf X (routeTyping X) (concExtra X) (plusOldOf X b.1).letter b.2,
    plusRightNum X (plusOldOf X b.1).letter b.2, h⟩

/-- **The lift of the inside moved by enclosing it in a letter of the selected word and its dual.** -/
def plusWrapOuter (b : Fin (𝐔).letters × ℕ) (h : Equiv.Perm 𝐕) : Equiv.Perm 𝐕 :=
  wordPerm (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter (plusOldOf X b.1).letter)] * h * wordPerm (𝐓𝐋𝐔).σ [𝐥𝐨 (plusOldOf X b.1).letter]

/-- The selected word of a band from its letters and the numbers of their right ends. -/
def plusWrapSel (Xs : List Letter) (tRr : TSel (𝐫𝐝)) : List (Fin (𝐔).letters × ℕ) :=
  (Xs.zip tRr).map fun xt => (𝐥𝐨 xt.1, xt.2.2.val)

/-! ## The data of the letters of a band -/

theorem plusWrap_liftB : ∀ (Xs : List Letter) (tRr : TSel (𝐫𝐝)), (∀ x ∈ Xs, x.1 ∈ (concreteCat X).oldNames) →
    Xs.length = tRr.length → ∀ (vd : List (Fin (𝐔).letters)),
      WrapEffect.liftB (plusWrapOuter X) (plusWrapSel X Xs tRr) (wordPerm (𝐓𝐋𝐔).σ vd) =
        wordPerm (𝐓𝐋𝐔).σ (bandLeftW 𝐥𝐨 Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs))
  | [], [], _, _, vd => by simp [plusWrapSel, WrapEffect.liftB, bandLeftW, bandRightW]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | x :: Xs, t :: tRr, hold, hl, vd => by
      have ih := plusWrap_liftB Xs tRr (fun y hy => hold y (List.mem_cons_of_mem _ hy))
        (by simpa using hl) vd
      have hx := plusOldOf_lo X (hold x List.mem_cons_self)
      change plusWrapOuter X (𝐥𝐨 x, t.2.val) (WrapEffect.liftB (plusWrapOuter X) (plusWrapSel X Xs tRr) _) = _
      rw [ih]
      unfold plusWrapOuter
      rw [hx]
      simp only [bandLeftW, bandRightW, List.map_cons, List.cons_append, wordPerm, wordPerm_append, mul_assoc,
        one_mul]

set_option maxHeartbeats 4000000 in
/-- **The data read off the selected word match the data of the letters of a band**: for a band of old letters whose
numbers of the right ends `tRr` are those of the selected word, whose labels of the gates are `plusGateOf` at these
numbers and whose wrapped disc has the front `vd`, the data read at the lift `wordPerm σ vd` of the inside match
`bandLetterData`, letter by letter. -/
theorem plusWrapLabels_matches (vd : List (Fin (𝐔).letters)) :
    ∀ (Xs : List Letter) (tL tRr : TSel (𝐫𝐝))
      (ps : List (Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x)) × 𝐏)),
      (∀ x ∈ Xs, x.1 ∈ (concreteCat X).oldNames) → tL.length = Xs.length →
      List.Forall₂ (fun x (t : PlusEndNum X) => t.1 = 𝐥𝐨 (dualLetter x)) Xs tRr →
      List.Forall₂ (fun (p : Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x)) × 𝐏)
          (xt : Letter × PlusEndNum X) =>
          p = ⟨xt.1, plusGateOf X (routeTyping X) (concExtra X) xt.1 xt.2.2.val, p.2.2⟩) ps (Xs.zip tRr) →
      List.Forall₂ (PlusWrapRawR.Matches X)
        (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Xs tRr) (wordPerm (𝐓𝐋𝐔).σ vd))
        (bandLetterData (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) vd Xs tL tRr ps)
  | [], _, _, _, _, _, _, _ => by
      simp [plusWrapSel, WrapEffect.labels, bandLetterData]
  | [x], [], _, _, _, hL, _, _ => by simp at hL
  | [x], s :: _, tRr, ps, hold, _, hR, hg => by
      obtain ⟨t, hxt, hR0⟩ : ∃ t, tRr = [t] ∧ t.1 = 𝐥𝐨 (dualLetter x) := by
        cases hR with
        | cons h h' => cases h'; exact ⟨_, rfl, h⟩
      subst hxt
      obtain ⟨p, hp⟩ : ∃ p, ps = [p] := by
        cases hg with
        | cons _ h' => cases h'; exact ⟨_, rfl⟩
      subst hp
      have hpe : p = ⟨x, plusGateOf X (routeTyping X) (concExtra X) x t.2.val, p.2.2⟩ := by
        cases hg with
        | cons h _ => exact h
      have hx := plusOldOf_lo X (hold x List.mem_cons_self)
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      refine ⟨?_, ?_, ?_⟩
      · change (⟨(plusOldOf X (𝐥𝐨 x)).letter, plusGateOf X (routeTyping X) (concExtra X)
          (plusOldOf X (𝐥𝐨 x)).letter t.2.val⟩ : Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x))) = ⟨p.1, p.2.1⟩
        rw [hpe, hx]
      · change plusRightNum X (plusOldOf X (𝐥𝐨 x)).letter t.2.val = t
        rw [hx]
        exact plusRightNum_eq X x t hR0
      · rfl
  | x :: x' :: Xs, [], _, _, _, hL, _, _ => by simp at hL
  | x :: x' :: Xs, s :: tL, tRr, ps, hold, hL, hR, hg => by
      obtain ⟨t, tRr', hxt, hR0, hR'⟩ : ∃ t tRr', tRr = t :: tRr' ∧ t.1 = 𝐥𝐨 (dualLetter x) ∧
          List.Forall₂ (fun x (t : PlusEndNum X) => t.1 = 𝐥𝐨 (dualLetter x)) (x' :: Xs) tRr' := by
        cases hR with
        | cons h h' => exact ⟨_, _, rfl, h, h'⟩
      subst hxt
      obtain ⟨p, ps', hp, hpe, hg'⟩ : ∃ p ps', ps = p :: ps' ∧
          p = ⟨x, plusGateOf X (routeTyping X) (concExtra X) x t.2.val, p.2.2⟩ ∧
          List.Forall₂ (fun (p : Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x)) × 𝐏)
            (xt : Letter × PlusEndNum X) =>
            p = ⟨xt.1, plusGateOf X (routeTyping X) (concExtra X) xt.1 xt.2.2.val, p.2.2⟩) ps' ((x' :: Xs).zip tRr') := by
        cases hg with
        | cons h h' => exact ⟨_, _, rfl, h, h'⟩
      subst hp
      have hx := plusOldOf_lo X (hold x List.mem_cons_self)
      have hold' : ∀ y ∈ x' :: Xs, y.1 ∈ (concreteCat X).oldNames := fun y hy => hold y (List.mem_cons_of_mem _ hy)
      have hlen : (x' :: Xs).length = tRr'.length := hR'.length_eq
      refine List.Forall₂.cons ?_ (plusWrapLabels_matches vd (x' :: Xs) tL tRr' ps' hold' (by simpa using hL) hR' hg')
      refine ⟨?_, ?_, ?_⟩
      · change (⟨(plusOldOf X (𝐥𝐨 x)).letter, plusGateOf X (routeTyping X) (concExtra X)
          (plusOldOf X (𝐥𝐨 x)).letter t.2.val⟩ : Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x))) = ⟨p.1, p.2.1⟩
        rw [hpe, hx]
      · change plusRightNum X (plusOldOf X (𝐥𝐨 x)).letter t.2.val = t
        rw [hx]
        exact plusRightNum_eq X x t hR0
      · change WrapEffect.liftB (plusWrapOuter X) (plusWrapSel X (x' :: Xs) tRr') (wordPerm (𝐓𝐋𝐔).σ vd) = _
        exact plusWrap_liftB X (x' :: Xs) tRr' hold' hlen vd

end SymPlGH.Paper.Section14Record
