module

public import SymPlGH.Paper.Section14PlusWrapFamilyOffset
public import SymPlGH.Paper.Section14PlusWrapChooseWB

/-!
# Lemma 14.36 at the table of `D⁺`: the station of the wrapped disc through the matching of the key

The class at the wrapped disc is read in two ways: by the pieces of Rule 2, as the class of the image of the station
`ω = (ρ, c)` of the entry under the inverse of the matching of the node of the key at the offset of the entry; and by
the choice of the fold, as the class of the right lift and the station of the wrapped disc reached through the
matchings of the right letters of the band (`bandInLift`, `bandInStation`). Here the two are the same pair:

* `bandSel`, `leftOf_bandSel`: the station of the wrapped disc is the block carried by the selected word of the
  numbers of the right letters of the band;
* `bandIn_one`: for a single letter, the pair reached through the matching of its dual letter;
* `visMatch_symm_sel`: the image of a pair under the inverse of the matching of a node is the pair at the lift
  `π_Y ρ` whose block is carried from `c` by the reversed word of the duals of the selected word of the node;
* `visMatch_symm_band`: when that word is the selected word of the numbers of the right letters of a band and `π_Y ρ`
  is the right lift of the wrapped disc, the image is the right lift and the station of the wrapped disc;
* `plusWrapCls_one`: at a wrap by one letter, the class of the image of the station under the inverse matching
  (at the offset `leftLift σ [lo (dual x)] ρ`, as produced by `plusWrapMatch_at`, `plusWrapMatch_front`) is the class
  of the right lift and the station of the wrapped disc of the choice.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Band

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ}
  {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The selected word of the numbers of the right letters of a band**, from the outside in: the outer letter, read
at the lift past it, is the last letter of the word, so that it acts first. -/
def bandSel : TSel readers → H → SelWord R
  | [], _ => []
  | t :: tRr, ρ => bandSel tRr (leftLift T.σ [t.1] ρ) ++ [wrapSlot T readers hreaders (leftLift T.σ [t.1] ρ) t.1 t.2]

/-- **The station of the wrapped disc is the block carried by the selected word of the numbers of the right letters.**
-/
theorem leftOf_bandSel : ∀ (tRr : TSel readers) (ρ : H) (c c' : Fin M.blocks),
    M.leftOf (bandSel T readers hreaders tRr ρ) c = some c' → bandInStation T readers hreaders tRr ρ c = c'
  | [], _, c, c', h => by
      simp only [bandSel, MoritaLines.leftOf, Option.some.injEq] at h
      exact h
  | t :: tRr, ρ, c, c', h => by
      rw [bandSel, MoritaLines.leftOf_append] at h
      obtain ⟨c₁, hc₁, h₁⟩ := Option.bind_eq_some_iff.mp h
      have hn : bandNextStation T readers hreaders ρ t c = c₁ := by
        unfold bandNextStation
        rw [hc₁, Option.getD_some]
      rw [bandInStation, hn]
      exact leftOf_bandSel tRr _ c₁ c' h₁

/-- **For a single letter the right lift and the station of the wrapped disc are the lift past the letter and the
block reached through the matching of its dual letter.** -/
theorem bandIn_one (ρ : H) (a : Fin n) (j : Fin (readers a)) (c c₂ : Fin M.blocks)
    (h : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [a] ρ) a j] c = some c₂) :
    ((leftLift T.σ [a] ρ, c₂) : H × Fin M.blocks) =
      (bandInLift T readers [⟨a, j⟩] ρ, bandInStation T readers hreaders [⟨a, j⟩] ρ c) := by
  simp only [bandInLift, bandInStation, bandNextStation, h, Option.getD_some]

end Band

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

section Vis

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {K : LoopCaps R laws T S mat A} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  {M : MoritaLines R laws} {hA : TwistLaws R A act} {hT : TwistsLetters A T laws} {dual : Fin n → Fin n}
  {hL : T.TotalLines M dual} {D : RibbonDiagram} {Z G Nm : Type*} [Group G] [SMul G Nm]
  {c₀ : Fin M.blocks} {lv : Z → ℕ → G} {nu : ℕ → Z → Nm} {letterOf : ℕ → Fin n}
  {hx : ∀ Y l, M.isLine (T.lo l (letterOf Y))} {slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y)))}

/-- **The image of a pair under the inverse of the matching of a node** (Lemma 14.48(b),(c)): at the pair `(ρ, c)`,
the image under the inverse of the matching of `Y` is the pair at the lift `π_Y ρ` whose block `c'` is carried from
`c` by the reversed word of the duals of the selected word of `Y` standing at `π_Y ρ`. -/
theorem visMatch_symm_sel (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x) (hDL : M.DualLines)
    (hld : ∀ x, M.isLine x → M.isLine (R.dual x))
    (Sm : (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).StringMatch)
    (Y : ℕ) (a : G) (z : Z) (ς ρ : H) (c : Fin M.blocks) :
    ∃ c', M.leftOf (dualSel hrc (stringSelOf D lv nu letterOf slotOf hrc Y a z (nodePerm (T := T) D letterOf Y * ρ)))
        c = some c' ∧ (Sm.m Y a z ς).symm (ρ, c) = (nodePerm (T := T) D letterOf Y * ρ, c') := by
  rw [Sm.m_eq_matchOf (fun Y x _ => letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x)) (fun _ _ _ _ => rfl)]
  set p := (matchOf (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)
    (fun Y x _ => letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x)) Y a z ς).symm (ρ, c) with hp
  have hmp : matchOf (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)
      (fun Y x _ => letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x)) Y a z ς p = (ρ, c) :=
    Equiv.apply_symm_apply _ _
  have h1 := matchOf_fst K readers hreaders M hA hT (hL := hL) D c₀ lv nu letterOf hx slotOf Y a z ς p
  rw [hmp] at h1
  have hp1 : p.1 = nodePerm (T := T) D letterOf Y * ρ := by
    rw [show ρ = (nodePerm (T := T) D letterOf Y)⁻¹ * p.1 from h1, mul_inv_cancel_left]
  obtain ⟨hl, h2⟩ := leftOf_selOf K readers hreaders M hA hT D c₀ lv nu letterOf hx slotOf hrc hDL hld Y a z ς
    p.1 p.2
  rw [show ((p.1, p.2) : H × Fin M.blocks) = p from rfl, hmp] at h2
  refine ⟨p.2, ?_, Prod.ext hp1 rfl⟩
  rw [← hp1]
  exact leftOf_dualSel M hrc hDL hld _ hl c p.2 h2

/-- **The image of the station of a band under the inverse of the matching of its node is the right lift and the
station of the wrapped disc**: when the reversed word of the duals of the selected word of the node `Y`, standing at
`π_Y ρ`, is the selected word of the numbers `tRr` of the right letters of the band, and `π_Y ρ` is the right lift of
the wrapped disc. -/
theorem visMatch_symm_band (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x) (hDL : M.DualLines)
    (hld : ∀ x, M.isLine x → M.isLine (R.dual x))
    (Sm : (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).StringMatch)
    {n' : ℕ} (TU : LiftedLetters R n' H) (readersU : Fin n' → ℕ)
    (hreadersU : ∀ l a, R.readerCount (TU.lo l a) = readersU a) (tRr : TSel readersU)
    (Y : ℕ) (a : G) (z : Z) (ς ρ : H) (c : Fin M.blocks)
    (hsel : dualSel hrc (stringSelOf D lv nu letterOf slotOf hrc Y a z (nodePerm (T := T) D letterOf Y * ρ)) =
      SymPlGH.Paper.StepsDiscs.bandSel TU readersU hreadersU tRr ρ)
    (hlift : nodePerm (T := T) D letterOf Y * ρ = SymPlGH.Paper.StepsDiscs.bandInLift TU readersU tRr ρ) :
    (Sm.m Y a z ς).symm (ρ, c) = (SymPlGH.Paper.StepsDiscs.bandInLift TU readersU tRr ρ,
      SymPlGH.Paper.StepsDiscs.bandInStation TU readersU hreadersU (M := M) tRr ρ c) := by
  obtain ⟨c', h1, h2⟩ := visMatch_symm_sel hrc hDL hld Sm Y a z ς ρ c
  rw [hsel] at h1
  rw [h2, hlift, SymPlGH.Paper.StepsDiscs.leftOf_bandSel TU readersU hreadersU tRr ρ c c' h1]

end Vis

/-! ## A wrap by one letter -/

section One

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.StepsDiscs (wrapSlot)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The Morita lines of the expansion. -/
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The typed letter of the dual of the letter. -/
local notation "𝐚" => plusLo X (routeTyping X) (concExtra X) (dualLetter x)
/-- The lift past the dual letter. -/
local notation "𝐨" => leftLift (𝐓𝐋𝐔).σ [(𝐚)] ρ

/-- **At a wrap by one letter the class of the image of the station under the inverse matching is the class of the
right lift and the station of the wrapped disc of the choice**: for any permutation `e` of the pairs (the inverse of
the matching of the node of the key at the offset `𝐨`) carrying the station `(ρ, c)` to `(𝐨, c₂)`, with `c₂` reached
from `c` through the matching of the dual letter numbered `j` (the conclusion of `plusWrapMatch_at` and
`plusWrapMatch_front`), the class of the image is the class of `(bandInLift [⟨𝐚, j⟩] ρ, bandInStation [⟨𝐚, j⟩] ρ c)`. -/
theorem plusWrapCls_one (x : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (𝐌).blocks)
    (j : Fin ((𝐫𝐝) (𝐚))) (e : Equiv.Perm (Equiv.Perm (ClassVariant D DL DR C) × Fin (𝐌).blocks))
    (hM : ∃ c₂, (𝐌).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐨) (𝐚) j] c = some c₂ ∧ e (ρ, c) = ((𝐨), c₂)) :
    e (ρ, c) = (SymPlGH.Paper.StepsDiscs.bandInLift (𝐓𝐋𝐔) (𝐫𝐝) [⟨(𝐚), j⟩] ρ,
        SymPlGH.Paper.StepsDiscs.bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) [⟨(𝐚), j⟩] ρ c) ∧
      plusWrapCls X (e (ρ, c)) = plusWrapCls X (SymPlGH.Paper.StepsDiscs.bandInLift (𝐓𝐋𝐔) (𝐫𝐝) [⟨(𝐚), j⟩] ρ,
        SymPlGH.Paper.StepsDiscs.bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) [⟨(𝐚), j⟩] ρ c) := by
  obtain ⟨c₂, hC, he⟩ := hM
  have h := SymPlGH.Paper.StepsDiscs.bandIn_one (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) ρ (𝐚) j c c₂ hC
  rw [he, h]
  exact ⟨rfl, rfl⟩

end One

end SymPlGH.Paper.Section14Record
