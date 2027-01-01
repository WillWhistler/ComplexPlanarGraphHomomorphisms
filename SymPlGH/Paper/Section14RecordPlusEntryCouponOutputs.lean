module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift
public import SymPlGH.Even.Direct.RailPassSel
public import SymPlGH.Even.Direct.Route.RouteLiftedOccInputs

/-!
# The coupon outputs of `D⁺` off its summed letters (Section 14.10; Lemma 14.37)

The colour letters of `D⁺` are summed (Section 14 numbers no colour wire). The output selected words of the coupons
by kind (`kindOutSel`) move the slot of the old letter of a passage `[a, b] → [c, a]` to its new letter and keep the
slot of a retyping `[x] → [c]`; off the summed letters this carries the positions only when a summed letter does not
pass its slot to a letter that is not summed. The output by kind off the summed letters (`summedOutSel`) is the
output by kind, except that a passage from a summed letter `b` to a letter `c` that is not summed and a retyping from
a summed letter to a letter that is not summed output the first slots (`summedLeak`):

* it outputs the output letters (`letters_summedOutSel`) and carries the positions off the summed letters
  (`agreeS_summedOutSel`, `couponFlowS_summedOut`);
* it is the output by kind at every other word pair (`summedOutSel_of_not_leak`);
* at `D⁺`: the summed letters (`plusSm`, typed: `plusSmT`), the coupon outputs of the typed datum (`plusCouponOutS`)
  and at the lifts (`plusCouponOutLS`), with their letters and agreement (`plusCouponOutLS_letters`,
  `plusCouponOutLS_spec`), and every coupon carries the positions off the colours at the lifts
  (`plusCouponFlowLS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} (R : RecordDatum L) (hpos : ∀ a, 0 < R.readerCount a)
  (sm : Fin R.letters → Bool)

/-- **A word pair passing the slot of a summed letter to a letter that is not summed**: a pair of words of two letters
whose second input letter is summed and first output letter not, or whose first input letter is summed and second
output letter not, or a retyping `[x] → [c]` with `x` summed and `c` not. -/
def summedLeak : List (Fin R.letters) → List (Fin R.letters) → Bool
  | [x₀, x₁], [y₀, y₁] => (sm x₁ && !sm y₀) || (sm x₀ && !sm y₁)
  | [x], [c] => sm x && !sm c
  | _, _ => false

/-- **A mirrored passage** `[b, a] → [a, c]` whose new letter `c` has as many slots as `b`, that is no passage
`[a, b] → [c, a]` of the output by kind. -/
def mirrorPair : List (Fin R.letters) → List (Fin R.letters) → Bool
  | [x₀, x₁], [y₀, y₁] => decide (¬ (y₁ = x₀ ∧ R.readerCount y₀ = R.readerCount x₁) ∧ y₀ = x₁ ∧
      R.readerCount y₁ = R.readerCount x₀)
  | _, _ => false

theorem mirrorPair_eq_true {u v : List (Fin R.letters)} (h : mirrorPair R u v = true) :
    ∃ x₀ x₁ y₁, u = [x₀, x₁] ∧ v = [x₁, y₁] ∧ R.readerCount y₁ = R.readerCount x₀ := by
  unfold mirrorPair at h
  split at h
  · rename_i x₀ x₁ y₀ y₁
    simp only [decide_eq_true_eq] at h
    obtain ⟨-, h0, hc⟩ := h
    subst h0
    exact ⟨_, _, y₁, rfl, rfl, hc⟩
  · exact absurd h (by simp)

/-- **A passage `[a, b] → [c, a]` of the output by kind is no mirrored passage.** -/
theorem mirrorPair_pass {a b c : Fin R.letters} (hc : R.readerCount c = R.readerCount b) :
    mirrorPair R [a, b] [c, a] = false := by
  simp [mirrorPair, hc]

/-- The output of a mirrored passage: the travelling letter at its slot, then the new letter at the slot of the old. -/
def mirrorOut : List (Fin R.letters) → SelWord R → SelWord R
  | [_, y₁], su => swapSelMirror y₁ su
  | v, _ => firstSlotSel R hpos v

/-- **The output selected word by kind off the summed letters**: the output by kind, a mirrored passage outputting its
travelling letter at its slot, except that a word pair passing the slot of a summed letter to a letter that is not
summed outputs the first slots. -/
def summedOutSel (u v : List (Fin R.letters)) (su : SelWord R) : SelWord R :=
  if summedLeak R sm u v then firstSlotSel R hpos v
  else if mirrorPair R u v then mirrorOut R hpos v su else kindOutSel R hpos u v su

/-- **Away from the leaking word pairs and the mirrored passages the output off the summed letters is the output by
kind.** -/
theorem summedOutSel_of_not_leak {u v : List (Fin R.letters)} (h : summedLeak R sm u v = false)
    (hm : mirrorPair R u v = false) (su : SelWord R) :
    summedOutSel R hpos sm u v su = kindOutSel R hpos u v su := by
  simp only [summedOutSel, h, hm, Bool.false_eq_true, ↓reduceIte]

/-- **At a mirrored passage away from the leaking word pairs the output off the summed letters is the mirrored
output.** -/
theorem summedOutSel_mirror {u v : List (Fin R.letters)} (h : summedLeak R sm u v = false)
    (hm : mirrorPair R u v = true) (su : SelWord R) :
    summedOutSel R hpos sm u v su = mirrorOut R hpos v su := by
  simp only [summedOutSel, h, hm, Bool.false_eq_true, ↓reduceIte]

/-- **The output off the summed letters has the output letters.** -/
theorem letters_summedOutSel (u v : List (Fin R.letters)) (su : SelWord R) (hsu : su.letters = u) :
    (summedOutSel R hpos sm u v su).letters = v := by
  unfold summedOutSel
  split_ifs with h₁ h₂
  · exact letters_firstSlotSel R hpos _
  · obtain ⟨x₀, x₁, y₁, rfl, rfl, hc⟩ := mirrorPair_eq_true R h₂
    exact swapSelMirror_letters hc su hsu
  · exact letters_kindOutSel R hpos _ _ su hsu

/-- **The output off the summed letters carries the positions off the summed letters.** -/
theorem agreeS_summedOutSel (u v : List (Fin R.letters)) (su su' : SelWord R) (hsu : su.letters = u)
    (hsu' : su'.letters = u) (hag : AgreeS sm u (R.posOf su) (R.posOf su')) :
    AgreeS sm v (R.posOf (summedOutSel R hpos sm u v su)) (R.posOf (summedOutSel R hpos sm u v su')) := by
  cases hl : summedLeak R sm u v
  · cases hm : mirrorPair R u v
    · rw [summedOutSel_of_not_leak R hpos sm hl hm, summedOutSel_of_not_leak R hpos sm hl hm]
      refine agreeS_kindOutSel R hpos sm u v (fun a b c hu hv _ hb => ?_) (fun x c hu hv hx => ?_) su su' hsu hsu'
        hag
      · subst hu hv
        simp only [summedLeak, hb, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at hl
        exact hl.1
      · subst hu hv
        simp only [summedLeak, hx, Bool.true_and, Bool.not_eq_false'] at hl
        exact hl
    · rw [summedOutSel_mirror R hpos sm hl hm, summedOutSel_mirror R hpos sm hl hm]
      obtain ⟨x₀, x₁, y₁, rfl, rfl, hc⟩ := mirrorPair_eq_true R hm
      obtain ⟨e0, e1⟩ := posOf_swapSelMirror hc su hsu
      obtain ⟨e0', e1'⟩ := posOf_swapSelMirror hc su' hsu'
      intro k hk hs
      match k, hk with
      | 0, _ =>
          change R.posOf (swapSelMirror y₁ su) 0 = R.posOf (swapSelMirror y₁ su') 0
          rw [e0, e0']
          exact hag 1 (by simp) hs
      | 1, _ =>
          change R.posOf (swapSelMirror y₁ su) 1 = R.posOf (swapSelMirror y₁ su') 1
          rw [e1, e1']
          have hs1 : sm y₁ = false := hs
          have hx : sm x₀ = false := by
            simp only [summedLeak, hs1, Bool.not_false, Bool.and_true, Bool.or_eq_false_iff] at hl
            exact hl.2
          exact hag 0 (by simp) hx
  · simp only [summedOutSel, hl, ↓reduceIte]
    exact agreeS_refl _ _

/-- **A passage `[a, b] → [c, a]` away from the leaking word pairs outputs its travelling letter at its slot**: the
letter at the output port `1` has the position of the input port `0`. -/
theorem posOf_summedOutSel_pass {a b c : Fin R.letters} (hl : summedLeak R sm [a, b] [c, a] = false)
    (hc : R.readerCount c = R.readerCount b) (su : SelWord R) (hsu : su.letters = [a, b]) :
    R.posOf (summedOutSel R hpos sm [a, b] [c, a] su) 1 = R.posOf su 0 := by
  rw [summedOutSel_of_not_leak R hpos sm hl (mirrorPair_pass R hc), kindOutSel_pass R hpos hc]
  exact (posOf_swapSel hc su hsu).2

/-- **A mirrored passage `[b, a] → [a, c]` away from the leaking word pairs outputs its travelling letter at its
slot**: the letter at the output port `0` has the position of the input port `1`. -/
theorem posOf_summedOutSel_mirror {b a c : Fin R.letters} (hl : summedLeak R sm [b, a] [a, c] = false)
    (hc : R.readerCount c = R.readerCount b) (su : SelWord R) (hsu : su.letters = [b, a]) :
    R.posOf (summedOutSel R hpos sm [b, a] [a, c] su) 0 = R.posOf su 1 := by
  cases hm : mirrorPair R [b, a] [a, c]
  · rw [summedOutSel_of_not_leak R hpos sm hl hm]
    have hcb : c = b := by
      simp only [mirrorPair, hc, and_true, decide_eq_false_iff_not, not_not] at hm
      exact hm
    subst hcb
    rw [kindOutSel_pass R hpos rfl]
    exact (posOf_swapSel rfl su hsu).1
  · rw [summedOutSel_mirror R hpos sm hl hm]
    exact (posOf_swapSelMirror hc su hsu).1

/-- **The coupon outputs off the summed letters**: the output off the summed letters of the words of a coupon. -/
def summedCouponOut (k : Fin R.signature.coupons) (_g : R.Perms) (su : SelWord R) : SelWord R :=
  summedOutSel R hpos sm (R.signature.input k) (R.signature.output k) su

theorem summedCouponOut_letters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (summedCouponOut R hpos sm k g su).letters = R.signature.output k :=
  fun _ _ su hsu => letters_summedOutSel R hpos sm _ _ su hsu

/-- **Every coupon carries the positions off the summed letters** under the outputs off the summed letters. -/
theorem couponFlowS_summedOut : CouponFlowS sm (summedCouponOut R hpos sm) :=
  fun _ _ su su' hsu hsu' hag => agreeS_summedOutSel R hpos sm _ _ su su' hsu hsu' hag

end Generic

end SymPlGH.Record.Direct

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names

/-! ## The untyped letters -/

/-- **A typed letter of the expansion has the readers of its untyped letter.** -/
theorem plusUntyped_readerCountT (b : Fin (2 * (typedNames 𝐕 𝐍).length)) :
    ((plusCore X R ex).datum 𝐟 𝐜).readerCount (routeUntyped X R b) = ((plusTD X R ex).datum 𝐟 𝐜).readerCount b := by
  have hmem : (Nat.unpair (untypedLetter b).1).1 ∈ 𝐍 :=
    name_mem_of_mem_typedNames _ (List.getElem_mem _)
  have hname : 𝐍[nameOf (routeUntyped X R b)] = (Nat.unpair (untypedLetter b).1).1 :=
    congrArg Prod.fst (untypedLetter_lo (routeDatumAt X R) (x := ((Nat.unpair (untypedLetter b).1).1,
      (untypedLetter b).2)) hmem)
  show (plusCore X R ex).family.slotCount (plusCore X R ex).sort ((plusCore X R ex).letterSort _ _) =
    (plusTD X R ex).family.slotCount (plusTD X R ex).sort ((plusTD X R ex).letterSort _ _)
  rw [(plusTD X R ex).full, (plusCore X R ex).full]
  refine Fintype.card_congr (Equiv.cast ?_)
  change (routeCodes X).X (LocalCode.forget ((routeNameCarriers X R (nameOf (routeUntyped X R b))).sort _)) =
    (routeCodes X).X (LocalCode.forget ((plusTD X R ex).letterSort _ _))
  rw [plusTD_forget_letterSort, routeNameCarriers_sort, hname]
  rfl

/-- **The untyped letter of the typed letter of a letter at a lift is the letter.** -/
theorem plusUntyped_loT (l : Equiv.Perm 𝐕) (a : Fin (2 * 𝐍.length)) :
    routeUntyped X R ((𝐓𝐋𝐔).lo l a) = a := by
  have hn := name_plusLifted_lo X R ex 𝐟 𝐜 (routePerm X) l a
  have ho : orientOf ((𝐓𝐋𝐔).lo l a) = orientOf a := by
    change orientOf ((plusTD X R ex).lo (typedLetter (routePerm X) (untypedLetter a) l)) = _
    simp [EvenDatumCore.lo, typedLetter, untypedLetter]
  have h : ((Nat.unpair (untypedLetter ((𝐓𝐋𝐔).lo l a)).1).1, (untypedLetter ((𝐓𝐋𝐔).lo l a)).2) =
      untypedLetter a := by
    simp only [untypedLetter]
    rw [hn, ho]
  unfold routeUntyped
  rw [h]
  exact EvenDatumCore.lo_untypedLetter (routeDatumAt X R) (routeNames_nodup X R) a

/-- **The typed letters of the expansion have readers.** -/
theorem plusTD_readerCount_posT : ∀ a, 0 < (plusTDatum X R ex).readerCount a := by
  intro b
  show 0 < (plusTD X R ex).family.slotCount (plusTD X R ex).sort ((plusTD X R ex).letterSort (nameOf b) (orientOf b))
  rw [(plusTD X R ex).full]
  refine Fintype.card_pos_iff.mpr ?_
  change Nonempty ((routeCodes X).X (LocalCode.forget _))
  exact routeX_nonempty X _

/-! ## The summed letters and the coupon outputs -/

/-- **The summed letters of `D⁺`**: the colour letters of the sides and their duals (Section 14 numbers no colour
wire). -/
def plusSm (a : Fin (plusRD X R ex).letters) : Bool :=
  decide (∃ s c : Bool, a = plusLo X R ex (colourAt X R s c))

/-- **The summed typed letters of `D⁺`**: the typed letters of the colour letters. -/
def plusSmT (b : Fin (plusTDatum X R ex).letters) : Bool := plusSm X R ex (routeUntyped X R b)

theorem plusSmT_lo (l : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (plusRD X R ex).letters) :
    plusSmT X R ex ((𝐓𝐋𝐔).lo l a) = plusSm X R ex a := by
  unfold plusSmT
  rw [plusUntyped_loT X R ex l a]

/-- **The coupon outputs of the typed datum of `D⁺` off its summed letters.** -/
abbrev plusCouponOutS :=
  summedCouponOut (plusTDatum X R ex) (plusTD_readerCount_posT X R ex) (plusSmT X R ex)

/-- **The coupon outputs of `D⁺` at the lifts off its summed letters.** -/
abbrev plusCouponOutLS :=
  couponOutLOf (𝐓𝐋𝐔) (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) (routeUntyped X R)
    (fun b => (plusUntyped_readerCountT X R ex b).symm) (plusTypedImage X R ex) (plusCouponOutS X R ex)

theorem plusCouponOutS_letters : ∀ k g (su : SelWord (plusTDatum X R ex)),
    su.letters = (plusTDatum X R ex).signature.input k →
      (plusCouponOutS X R ex k g su).letters = (plusTDatum X R ex).signature.output k :=
  summedCouponOut_letters (plusTDatum X R ex) (plusTD_readerCount_posT X R ex) (plusSmT X R ex)

theorem plusCouponOutLS_spec : ∀ ρ k g (tu : TSel (fun a => (plusRD X R ex).readerCount a)),
    TSel.letters tu = (plusRD X R ex).signature.input k →
      plusCouponOutS X R ex ((plusTypedImage X R ex).coupon ρ k) g
          ((𝐓𝐋𝐔).selWord _ (𝐡𝐫𝐝) tu (leftLift (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.input k) ρ)) =
        (𝐓𝐋𝐔).selWord _ (𝐡𝐫𝐝) (plusCouponOutLS X R ex ρ k g tu)
          (leftLift (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.output k) ρ) :=
  couponOutLOf_spec _ _ _ _ _ _ _ (plusUntyped_loT X R ex) (plusCouponOutS_letters X R ex)

theorem plusCouponOutLS_letters : ∀ ρ k g (tu : TSel (fun a => (plusRD X R ex).readerCount a)),
    TSel.letters tu = (plusRD X R ex).signature.input k →
      TSel.letters (plusCouponOutLS X R ex ρ k g tu) = (plusRD X R ex).signature.output k :=
  fun ρ k g tu htu => letters_couponOutLOf _ _ _ _ _ _ _ (plusUntyped_loT X R ex) (plusCouponOutS_letters X R ex)
    ρ k g tu htu

/-- **Every coupon of `D⁺` carries the positions off the colours at the lifts** (`CouponFlowSL`). -/
theorem plusCouponFlowLS : LiftedLetters.CouponFlowSL (plusSm X R ex) (plusCouponOutLS X R ex) :=
  (𝐓𝐋𝐔).couponFlowSL_of_typed (plusSm X R ex) (plusSmT X R ex) (plusSmT_lo X R ex) (plusTypedImage X R ex) (𝐡𝐫𝐝)
    (plusCouponOutS X R ex) (plusCouponOutLS X R ex) (plusCouponOutLS_spec X R ex)
    (couponFlowS_summedOut (plusTDatum X R ex) (plusTD_readerCount_posT X R ex) (plusSmT X R ex))

end SymPlGH.Paper.Section14Record
