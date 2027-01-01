module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalTableT
public import SymPlGH.Paper.Section14RecordPlusEntryEvalHtrans
public import SymPlGH.Paper.Section14RecordPlusEntryTransportFactsT
public import SymPlGH.Paper.Section14RecordPlusEntryCrossCode
public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Even.Direct.Route.RouteTurnDiag
public import SymPlGH.Even.Direct.Route.RouteHLeaf
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomP

/-!
# The node facts of the strands of `D⁺` at the lifts (Section 14.10; Lemma 14.37)

The node facts of the strands at the lifts (`LiftedLetters.LiftedStrandInputs`) at the expansion `D⁺`, read at the
lifted letters of the typed datum of the expansion, its coupon image and the twist of the copy reorders:

* the table clause of `D⁺` asks only that the slots of an entry name its labels (`plusTabC`): Section 14 numbers the
  factors of a string, not its colour wires, so the bounded read of the colour after the crossings reads a colour slot
  of its own; the output of a table is the output of its entry at the labels read from its slots (`plusTabF`);
* the entries of the table are untwisted and forced up to their read layers, so the output of a table is the output
  selected word of its entry and its labels are fixed by its slots (`plusTableFlow`, `plusTableLabels`);
* the read cups and caps of the words are the read cups and caps of the typed words, which vanish off the diagonal of
  their slots and are forced up to their reader layers (`plusCupVanish`, `plusCapVanish`, `plusCupLabels`,
  `plusCapLabels`);
* the top labels are read from the tuple (`plusTop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐦𝐚𝐭𝐞" => tablePerm_dual D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐓𝐃𝐃" => (plusTD X R ex).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-! ## The readers of the typed letters -/

/-- **The typed letters have at most as many readers as a bound of the readers of the letters.** -/
theorem plusTD_readerCount_le {d : ℕ} (hr : ∀ a, (plusRD X R ex).readerCount a ≤ d) :
    ∀ b, (plusTDatum X R ex).readerCount b ≤ d := fun b =>
  (plusUntyped_readerCountT X R ex b) ▸ hr _

/-! ## The table clause and the table output -/

open Classical in
/-- **The table clause of `D⁺`** (Section 14.10, 'Numbered strings'): the slots of an untwisted entry name its labels
at the lift, and nothing else. The entries of the table read the colour of a side after its crossings, and Section 14
numbers the factors of a string, not its colour wires. -/
def plusTabC (ws : WordProgram) {d : ℕ} (l : ℕ) (s t : ℕ × Bool) (ρ : Equiv.Perm 𝐕) (τ : List (Fin d))
    (_σ : TSel (fun a => (plusRD X R ex).readerCount a)) : Prop :=
  match (plusX X R ex).table l (portWordAt ws s) (portWordAt ws t) with
  | some e => if h : Expr.Untwisted (𝐓𝐋𝐔).σ e then
      ((𝐓𝐋𝐔).liftSlotLabels (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) ρ e h τ).isSome else True
  | none => True

/-- **The table output of `D⁺`**: the output selected word of its entry at the labels read from its slots. -/
abbrev plusTabF {d : ℕ} (ws : WordProgram) :
    ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin d) → TSel (fun a => (plusRD X R ex).readerCount a) →
      TSel (fun a => (plusRD X R ex).readerCount a) :=
  (𝐓𝐋𝐔).liftTabF (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) (plusX X R ex) ws (plusCouponOutLS X R ex)

section Irreducible

attribute [local irreducible] plusCore plusTD

/-- **The typed images of the entries of the table are forced up to their read layers.** -/
theorem plusXF : ∀ l us vs e, (plusX X R ex).table l us vs = some e → ∀ ρ h,
    ForcedR (plusTDatum X R ex) (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) :=
  fun l us vs e he ρ h => LiftedLetters.forcedR_typedImage (plusTypedImage X R ex) (plusTD_laws X R ex) (plusTwist X R ex)
    (plusTwist_unit X R ex) ρ e h (plusTableT_forcedRByT X R ex l us vs e he)

end Irreducible

/-- **The leaves of a text of `D⁺` other than its occurrences carry the label `1` at every consistent labelling at the
lifts** (§10.4 rules 1–3): their coupons are natural at every lift. -/
theorem plusHtopT (rail : Letter → Bool) (readers : Fin (plusRD X R ex).letters → ℕ) (ws : WordProgram) :
    ∀ c : CExpr (plusRD X R ex).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
        CExpr.expandVars (datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))
          rail (plusTableT X R ex)) ws c = some (E, ps) →
          ∀ (ρ : Equiv.Perm 𝐕) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (plusTDatum X R ex).Perms readers E.2.2),
            (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
              ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex)
              (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
              readers ρ E.2.2 ℓ →
            SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1 :=
  routeLeaf_htop (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (plusCore X R ex) rail (plusTableT X R ex)
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_laws X R ex) (copySlotConj_apply_one _ _)
    (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex) (plusTableT_forcedRByT X R ex) readers ws


variable {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d) (hr : ∀ a, (plusRD X R ex).readerCount a ≤ d)
  (ws : WordProgram)

/-- **The output of a table of `D⁺` is the output selected word of its entry** (`TableFlowL`). -/
theorem plusTableFlow :
    (𝐓𝐋𝐔).TableFlowL (plusTD_laws X R ex) (𝐡𝐫𝐝) (plusCouponOutLS X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (plusTwist X R ex) 𝐚𝐜𝐭 (plusX X R ex) ws code hr (plusTabF X R ex ws) :=
  fun l s t _ _ hE ρ ℓ τ tu hc hy _ => (𝐓𝐋𝐔).liftTabF_flow (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝)
    (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr
    (plusTD_readerCount_le X R ex hr) (plusTableT_untwistedT X R ex) (plusXF X R ex) l s t hE ρ ℓ τ tu hc hy

/-- **The labels of a table of `D⁺` are fixed by its slots** (`TableLabelsL`). -/
theorem plusTableLabels :
    (𝐓𝐋𝐔).TableLabelsL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (plusX X R ex) ws
      code hr :=
  fun l s t _ _ hE ρ ℓ ℓ' τ hc hc' hy hy' => (𝐓𝐋𝐔).liftTab_labels (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝)
    (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr
    (plusTD_readerCount_le X R ex hr) (plusTableT_untwistedT X R ex) (plusXF X R ex) l s t hE ρ ℓ ℓ' τ hc hc' hy hy'

/-- **The top labels of `D⁺` are read from the tuple at every right lift** (`TopL`). -/
theorem plusTop :
    (𝐓𝐋𝐔).TopL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (plusX X R ex) ws code hr
      (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) :=
  fun c _ _ hE ρ ℓ y hc hy => topCL_spec code 𝐚𝐜𝐭 (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
    (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) ws hr
    (liftedSelLaws_lift (laws := plusTD_laws X R ex) (A := plusTwist X R ex) (act := 𝐚𝐜𝐭) (𝐓𝐋𝐔)
      (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusCouponOutLS X R ex)
      (plusCouponOutLS_letters X R ex))
    (fun c _ _ hE => inPC_eq_wordPerm (𝐓𝐋𝐔) (plusX X R ex) ws c hE)
    (fun c _ _ hE => outPC_eq_wordPerm (𝐓𝐋𝐔) (plusX X R ex) ws c hE)
    (plusHtopT X R ex (fun _ => false) (fun a => (plusRD X R ex).readerCount a) ws) c hE ρ ℓ y hc hy

/-! ## The read cups and caps -/

section CapImage

attribute [local irreducible] plusCore plusTD

theorem plusHcap (ρ : Equiv.Perm 𝐕) (a : Letter) :
    (plusTypedImage X R ex).coupon ρ (datumCap (plusRD X R ex) (plusLo X R ex a)) =
      datumCap (plusTDatum X R ex) ((plusTD X R ex).lo (routeTypedLetter 𝐍 (routePerm X) a
        (((𝐓𝐋𝐔).σ (plusLo X R ex a))⁻¹ * ρ))) := by
  exact routeTypedCoupon_cap_lo (plusTypedCouponsOf X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a

end CapImage

theorem plusCupForced (a : Letter) : Forced (𝐓𝐃𝐃) (plusTD_laws X R ex)
    (letterCupOf (R := 𝐓𝐃𝐃) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) := by
  unfold letterCupOf
  rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
  exact SymPlGH.Record.Direct.naturalCoupon_datumCup _ _

theorem plusCapForced (a : Letter) : Forced (𝐓𝐃𝐃) (plusTD_laws X R ex)
    (letterCapOf (R := 𝐓𝐃𝐃) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) := by
  unfold letterCapOf
  rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
  exact SymPlGH.Record.Direct.naturalCoupon_datumCap _ _

theorem plusCupU (w : Word) : Expr.Untwisted (𝐓𝐋𝐔).σ (readCup (plusLo X R ex) (𝐜𝐮) w) :=
  untwisted_readCup (R := plusRD X R ex) (𝐓𝐋𝐔).σ (plusLo X R ex) _
    (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞)) w

theorem plusCapRU (w : Word) : Expr.Untwisted (𝐓𝐋𝐔).σ (readCap (plusLo X R ex) (𝐜𝐚) w) :=
  untwisted_readCap (R := plusRD X R ex) (𝐓𝐋𝐔).σ (plusLo X R ex) _
    (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞)) w

theorem plusCapU (w : Word) : Expr.Untwisted (𝐓𝐋𝐔).σ (wordCapAt (plusLo X R ex) (𝐜𝐚) (fun _ => false) w) := by
  rw [wordCapAt_of_not_railWord (railWord_noRail w)]
  exact plusCapRU X R ex w

/-- **The read cup of a word of `D⁺` vanishes off the diagonal of its slots at every right lift**. -/
theorem plusCupVanish : ∀ (w : Word) (ρ : Equiv.Perm 𝐕)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a)
      (readCup (plusLo X R ex) (𝐜𝐮) w)) (τ : List (Fin d)),
    (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) ρ (readCup (plusLo X R ex) (𝐜𝐮) w) ℓ →
    Agrees code hr (readCup (plusLo X R ex) (𝐜𝐮) w) ℓ (readSlots (readCup (plusLo X R ex) (𝐜𝐮) w)) τ →
    ¬ TurnDiag w.length (LiftedLetters.slotPos τ) →
    (𝐓𝐋𝐔).unitL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex)
      (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) ρ (readCup (plusLo X R ex) (𝐜𝐮) w) ℓ = 0 :=
  fun w ρ ℓ τ hc hy hn => (𝐓𝐋𝐔).unitL_eq_zero_of_slots (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝)
    (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr
    (plusTD_readerCount_le X R ex hr) ρ _ (plusCupU X R ex w) (fun τ => TurnDiag w.length (LiftedLetters.slotPos τ))
    (LiftedLetters.vanishOffDiag_typedReadCup (R₀ := plusRD X R ex) (plusTypedImage X R ex) (plusTD_laws X R ex)
      (lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex))
      (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
      (routeTypedLetter_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
      ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))
      code (plusTD_readerCount_le X R ex hr) (plusHcupT X R ex) (plusCupForced X R ex)
      (fun a => mapRep_letterCupOf (R := 𝐓𝐃𝐃) (plusTD X R ex).lo _
        ((plusTD X R ex).cupsGenuine (plusTD_rangeSection X R ex)) a)
      (fun a p hp => (plusTD X R ex).readCupT_letter_route (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
        (plusTD_laws X R ex) a p hp) w ρ (plusCupU X R ex w))
    ℓ τ hc hy hn

/-- **The read cap of a word of `D⁺` vanishes off the diagonal of its slots at every right lift**. -/
theorem plusCapVanish : ∀ (w : Word), railWord (fun _ => false) w = false → ∀ (ρ : Equiv.Perm 𝐕)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a)
      (readCap (plusLo X R ex) (𝐜𝐚) w)) (τ : List (Fin d)),
    (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) ρ (readCap (plusLo X R ex) (𝐜𝐚) w) ℓ →
    Agrees code hr (readCap (plusLo X R ex) (𝐜𝐚) w) ℓ (readSlots (readCap (plusLo X R ex) (𝐜𝐚) w)) τ →
    ¬ TurnDiag w.length (LiftedLetters.slotPos τ) →
    (𝐓𝐋𝐔).unitL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex)
      (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) ρ (readCap (plusLo X R ex) (𝐜𝐚) w) ℓ = 0 :=
  fun w _ ρ ℓ τ hc hy hn => (𝐓𝐋𝐔).unitL_eq_zero_of_slots (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝)
    (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr
    (plusTD_readerCount_le X R ex hr) ρ _ (plusCapRU X R ex w) (fun τ => TurnDiag w.length (LiftedLetters.slotPos τ))
    (LiftedLetters.vanishOffDiag_typedReadCap (R₀ := plusRD X R ex) (plusTypedImage X R ex) (plusTD_laws X R ex)
      (lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex))
      (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
      (routeTypedLetter_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
      ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))
      code (plusTD_readerCount_le X R ex hr) (plusHcap X R ex) (plusCapForced X R ex)
      (fun a => mapRep_letterCapOf (R := 𝐓𝐃𝐃) (plusTD X R ex).lo _
        ((plusTD X R ex).capsGenuine (plusTD_rangeSection X R ex)) a)
      (fun a p hp => (plusTD X R ex).readCapT_letter_route (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
        (plusTD_laws X R ex) a p hp) w ρ (plusCapRU X R ex w))
    ℓ τ hc hy hn

/-- **The labels of a read cup of `D⁺` are fixed by its slots at every right lift** (`CupLabelsL`). -/
theorem plusCupLabels :
    (𝐓𝐋𝐔).CupLabelsL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (plusX X R ex)
      (𝐜𝐮) code hr :=
  fun w ρ ℓ ℓ' τ hc hc' hy hy' => (𝐓𝐋𝐔).labels_eq_of_slots (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝)
    (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr
    (plusTD_readerCount_le X R ex hr) ρ _ (plusCupU X R ex w)
    (LiftedLetters.forcedR_typedReadCup (R₀ := plusRD X R ex) (plusTypedImage X R ex) (plusTD_laws X R ex)
      (lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex))
      (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
      (routeTypedLetter_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
      ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusHcupT X R ex) (plusCupForced X R ex) w ρ (plusCupU X R ex w))
    ℓ ℓ' τ hc hc' hy hy'

/-- **The labels of the cap of a word of `D⁺` are fixed by its slots at every right lift** (`CapLabelsL`). -/
theorem plusCapLabels :
    (𝐓𝐋𝐔).CapLabelsL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (plusX X R ex)
      (𝐜𝐚) (fun _ => false) code hr :=
  fun w ρ ℓ ℓ' τ hc hc' hy hy' => (𝐓𝐋𝐔).labels_eq_of_slots (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝)
    (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr
    (plusTD_readerCount_le X R ex hr) ρ _ (plusCapU X R ex w)
    (LiftedLetters.forcedR_typedWordCapAt (R₀ := plusRD X R ex) (plusTypedImage X R ex) (plusTD_laws X R ex)
      (lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex))
      (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
      (routeTypedLetter_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
      ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusHcap X R ex) (plusCapForced X R ex) (rail' := fun _ => false) (fun _ _ => rfl) w ρ
      (plusCapU X R ex w))
    ℓ ℓ' τ hc hc' hy hy'

/-! ## The summed letters and the carrying coupons -/

/-- **The carrying coupons of `D⁺`**: the coupons whose output letters are all summed (the equality tensors of the
colours and the inclusions into the colour wires). -/
def plusCarries (k : Fin (plusRD X R ex).signature.coupons) : Bool :=
  ((plusRD X R ex).signature.output k).all (plusSm X R ex)

/-- **The carrying coupons of `D⁺` keep the selected parts off the summed letters at the lifts**: their outputs are
summed. -/
theorem plusCouponSel :
    (𝐓𝐋𝐔).CouponSelSL (plusTD_laws X R ex) (plusSm X R ex) (𝐡𝐫𝐝) (plusCouponOutLS X R ex)
      (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (plusCarries X R ex) := by
  intro k hk ρ g tu _ _ r hr
  refine absurd (fun i hi hs => ?_) hr
  have hall := List.all_eq_true.mp hk _ (List.getElem_mem hi)
  rw [hs] at hall
  exact absurd hall Bool.false_ne_true

/-! ## The word nodes -/

/-- **The expansions of the word nodes of `D⁺` keep the selected parts off the colours at the lifts**, when the typed
images of the entries of its table keep them (`WordKeepsL`): an identity as the identity of its typed word, a read cup
as the read cup of its typed word, a cap having no output letter. -/
theorem plusWordKeeps_of (ws : WordProgram)
    (hXK : ∀ l us vs e, (plusX X R ex).table l us vs = some e → ∀ ρ h,
      KeepsSelS (plusTD_laws X R ex) (plusSmT X R ex) (plusCouponOutS X R ex)
        (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h)) :
    (𝐓𝐋𝐔).WordKeepsL (plusTD_laws X R ex) (plusSm X R ex) (𝐡𝐫𝐝) (plusCouponOutLS X R ex)
      (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (plusX X R ex) ws :=
  (𝐓𝐋𝐔).liftWordKeeps (plusSm X R ex) (plusSmT X R ex) (plusSmT_lo X R ex) (plusTypedImage X R ex) (plusTD_laws X R ex)
    (𝐡𝐫𝐝) (plusTwist X R ex) (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) (plusCouponOutS X R ex)
    (plusCouponOutLS X R ex) (plusCouponOutLS_spec X R ex) (plusCouponOutLS_letters X R ex) (plusX X R ex) ws
    (plusTableT_untwistedT X R ex) hXK
    (fun W e he => by
      have he' : some (readCup (plusLo X R ex) (𝐜𝐮) W) = some e := he
      obtain rfl := Option.some.inj he'
      exact ⟨plusCupU X R ex W, fun ρ => LiftedLetters.keepsSelS_typedReadCup (R₀ := plusRD X R ex) (plusTypedImage X R ex)
        (plusTD_laws X R ex) (lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex))
        (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
        (routeTypedLetter_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) (𝐦𝐚𝐭𝐞))
        ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))
        (plusHcupT X R ex) (plusSmT X R ex) (plusCouponOutS_letters X R ex) W ρ (plusCupU X R ex W)⟩)

/-! ## The colours are summed; the crossings output their travelling letters at their slots -/

/-- **The typed colours of `D⁺` are summed.** -/
theorem plusSmT_colour (s o : Bool) (μ : Equiv.Perm 𝐕) :
    plusSmT X R ex ((plusTD X R ex).lo (typedLetter (routePerm X) (colourAt X R s o) μ)) = true := by
  have hsn := (routeStrand_names X R s).1
  have e : (plusTD X R ex).lo (typedLetter (routePerm X) (colourAt X R s o) μ) =
      (𝐓𝐋𝐔).lo μ (plusLo X R ex (colourAt X R s o)) := by
    rw [← lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)]
    show _ = (plusTD X R ex).lo (typedLetter (routePerm X) (canonLetter 𝐍 (colourAt X R s o)) μ)
    rw [show canonLetter 𝐍 (colourAt X R s o) = colourAt X R s o from Prod.ext (canonName_of_mem hsn) rfl]
  rw [e, plusSmT_lo]
  exact decide_eq_true ⟨s, o, rfl⟩

/-- The typed colours of one side have the readers of one sort at every lift. -/
theorem plusTD_readerCount_colour (s o : Bool) (μ μ' : Equiv.Perm 𝐕) :
    (plusTDatum X R ex).readerCount ((plusTD X R ex).lo (typedLetter (routePerm X) (colourAt X R s o) μ)) =
      (plusTDatum X R ex).readerCount ((plusTD X R ex).lo (typedLetter (routePerm X) (colourAt X R s o) μ')) :=
  plusTD_readerCount_congr X R ex (routeStrand_names X R s).1 (routeStrand_names X R s).1 rfl μ μ'

/-- **A crossing from the right outputs its travelling letter at its slot**: output port `1` at input port `0`. -/
theorem plusCouponOutS_crossR (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) (g : (plusTDatum X R ex).Perms)
    (su : SelWord (plusTDatum X R ex))
    (hsu : su.letters = (plusTDatum X R ex).signature.input ((plusTD X R ex).tableCoupon 𝐟 𝐜
      ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ))))) :
    (plusTDatum X R ex).posOf (plusCouponOutS X R ex ((plusTD X R ex).tableCoupon 𝐟 𝐜
      ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))) g su) 1 =
      (plusTDatum X R ex).posOf su 0 := by
  have hyn : y.1 ∈ 𝐍 := routeNames_old X R _ hy
  have hin := ((plusTD X R ex).tableCoupon_input (f := 𝐟) (conj := 𝐜) _).trans (plusCrossR_in X R ex s c y hyn h ρ)
  have hout := ((plusTD X R ex).tableCoupon_output (f := 𝐟) (conj := 𝐜) _).trans (plusCrossR_out X R ex s c y hyn h ρ)
  show (plusTDatum X R ex).posOf (summedOutSel _ _ _ _ _ su) 1 = _
  rw [hin, hout]
  rw [hin] at hsu
  refine posOf_summedOutSel_pass _ _ _ ?_ (plusTD_readerCount_colour X R ex s c _ _) su hsu
  simp [summedLeak, plusSmT_colour]

/-- **A crossing from the left outputs its travelling letter at its slot**: output port `0` at input port `1`. -/
theorem plusCouponOutS_crossL (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c false false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) (g : (plusTDatum X R ex).Perms)
    (su : SelWord (plusTDatum X R ex))
    (hsu : su.letters = (plusTDatum X R ex).signature.input ((plusTD X R ex).tableCoupon 𝐟 𝐜
      ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c false false y) h, ρ))))) :
    (plusTDatum X R ex).posOf (plusCouponOutS X R ex ((plusTD X R ex).tableCoupon 𝐟 𝐜
      ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c false false y) h, ρ)))) g su) 0 =
      (plusTDatum X R ex).posOf su 1 := by
  have hyn : y.1 ∈ 𝐍 := routeNames_old X R _ hy
  have hin := ((plusTD X R ex).tableCoupon_input (f := 𝐟) (conj := 𝐜) _).trans (plusCrossL_in X R ex s c y hyn h ρ)
  have hout := ((plusTD X R ex).tableCoupon_output (f := 𝐟) (conj := 𝐜) _).trans (plusCrossL_out X R ex s c y hyn h ρ)
  show (plusTDatum X R ex).posOf (summedOutSel _ _ _ _ _ su) 0 = _
  rw [hin, hout]
  rw [hin] at hsu
  refine posOf_summedOutSel_mirror _ _ _ ?_ (plusTD_readerCount_colour X R ex s c _ _) su hsu
  simp [summedLeak, plusSmT_colour]

/-! ## The entries of the table keep the selected parts -/

/-- **The typed images of the entries of the table of `D⁺` keep the selected parts off the colours**: the read crossings of the colours, which pass the travelling letters at their slots,
and the transport reads of the bank currents. -/
theorem plusHXK : ∀ l us vs e, (plusX X R ex).table l us vs = some e → ∀ ρ h,
    KeepsSelS (plusTD_laws X R ex) (plusSmT X R ex) (plusCouponOutS X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) := by
  intro l us vs e he ρ h
  change plusTableT X R ex l us vs = some e at he
  obtain ⟨-, hc | ⟨-, ht⟩⟩ := plusTableT_cases X R ex he
  · exact plusCrossTable_keepsSelS X R ex (plusSmT X R ex) (plusCouponOutS X R ex) (plusCouponOutS_letters X R ex)
      (couponFlowS_summedOut _ _ _) (fun s o μ => plusSmT_colour X R ex s o μ) (plusCouponOutS_crossR X R ex)
      (plusCouponOutS_crossL X R ex) (plusTypedImage X R ex) (plusTypedImage_coupon X R ex) hc ρ h
  · exact plusTransKeeps X R ex us vs e ht ρ h

/-! ## The node facts -/

/-- **The node facts of the strands of `D⁺` at the lifts** (`LiftedStrandInputs`; Section 14.10, Lemma 14.37): at the lifted letters of the typed datum of the expansion,
its coupon image, the twist of the copy reorders, the colours summed, the coupons with summed outputs carrying, no
strip and no rail, the table clause `plusTabC` and the table output `plusTabF`. -/
theorem plusLiftedStrandInputs (ws : WordProgram) :
    (𝐓𝐋𝐔).LiftedStrandInputs (plusTD_laws X R ex) (plusSm X R ex) (𝐡𝐫𝐝) (plusCouponOutLS X R ex)
      (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭 (plusX X R ex) ws (by exact 𝐜𝐮) (by exact 𝐜𝐚)
      (fun _ => false) code hr (plusCarries X R ex) (fun _ => false)
      (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (plusTabC X R ex ws) (plusTabF X R ex ws) where
  couponLetters := plusCouponOutLS_letters X R ex
  couponSel := plusCouponSel X R ex
  couponFlow := plusCouponFlowLS X R ex
  wordKeeps := plusWordKeeps_of X R ex ws (plusHXK X R ex)
  cupVanish := plusCupVanish X R ex code hr
  capVanish := plusCapVanish X R ex code hr
  cupLabels := plusCupLabels X R ex code hr
  capLabels := plusCapLabels X R ex code hr
  tableVanish := fun l s t E ps hE _ ρ ℓ τ _ hc hy _ hn => by
    obtain ⟨e, he, rfl, rfl⟩ := LiftedLetters.expandVars_table_inv hE
    refine absurd ?_ hn
    have hU := plusTableT_untwistedT X R ex l _ _ e he
    have hsl := (𝐓𝐋𝐔).liftSlotLabels_eq (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) (plusTwist X R ex)
      (plusTwist_unit X R ex) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr (plusTD_readerCount_le X R ex hr) ρ e hU
      (plusXF X R ex _ _ _ e he ρ hU) ℓ τ hc hy
    unfold plusTabC
    rw [show (plusX X R ex).table l (portWordAt ws s) (portWordAt ws t) = some e from he]
    dsimp only
    simp only [hsl, Option.isSome_some]
    split <;> rfl
  tableCongr := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc => hc
  tableFlow := plusTableFlow X R ex code hr ws
  tableLabels := plusTableLabels X R ex code hr ws
  top := plusTop X R ex code hr ws

end SymPlGH.Paper.Section14Record
