module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveWitnessNonzero
public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Paper.Section14RecordPlusDatumPlus
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryFields
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Evaluation.Odd.Record.ActionGraphTest

/-!
# The live labellings of `D⁺` witness positions (Section 14.10, Lemmas 14.46 and 14.47;
Lemma 14.37)

The node facts of `D⁺` (`plusLiftedStrandInputs`), the twist of its typed letters and readers by the copy reorders
(`plusTwistsLetters`, `plusTwistsReaders`) and the vanishing of its tables off their clauses (`plusTableVanish`) give,
at every closed expansion of `D⁺`, positions witnessed by every live labelling at the root lift (`plusPosWit`).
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


/-- **An old letter is not a colour** of `D⁺`: the colours are the strands, which are no old letters. -/
theorem plusSm_old {a : Letter} (ha : a.1 ∈ (routeTable X R).oldLetters) : plusSm X R ex (plusLo X R ex a) = false := by
  unfold plusSm
  refine decide_eq_false ?_
  rintro ⟨s, c, h⟩
  have han : a.1 ∈ 𝐍 := routeNames_old X R _ ha
  obtain ⟨hsn, hso⟩ := routeStrand_names X R s
  have e1 := (plusCore X R ex).names_nameOf_lo (a := a) han
  have e2 := (plusCore X R ex).names_nameOf_lo (a := colourAt X R s c) hsn
  have h' : nameOf ((plusCore X R ex).lo a) = nameOf ((plusCore X R ex).lo (colourAt X R s c)) := congrArg nameOf h
  have hms : a.1 = (routeTable X R).L.strand s := e1.symm.trans ((congrArg (fun j => 𝐍[j]) h').trans e2)
  exact hso (hms ▸ ha)

/-- **Being a colour of `D⁺` does not depend on the orientation**: the dual of a colour is a colour. -/
theorem plusSm_dual (a : Letter) :
    plusSm X R ex (plusLo X R ex (dualLetter a)) = plusSm X R ex (plusLo X R ex a) := by
  have key : ∀ b : Letter, plusSm X R ex (plusLo X R ex (dualLetter b)) = true →
      plusSm X R ex (plusLo X R ex b) = true := by
    intro b h
    unfold plusSm at h ⊢
    obtain ⟨s, c, hc⟩ := of_decide_eq_true h
    refine decide_eq_true ⟨s, !c, ?_⟩
    have e1 := (plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜) (dualLetter b)
    have e2 := (plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜) (colourAt X R s c)
    rw [dualLetter_dualLetter] at e1
    show (plusCore X R ex).lo b = (plusCore X R ex).lo (dualLetter (colourAt X R s c))
    rw [e1, e2]
    exact congrArg _ hc
  exact Bool.eq_iff_iff.mpr ⟨key a, fun h => key (dualLetter a) (by rwa [dualLetter_dualLetter])⟩

/-! ## The node facts of `D⁺` used by the witnessed positions -/

/-- **The typed letters of `D⁺` are twisted by the copy reorders** (`typedTwist_twistsLetters`). -/
theorem plusTwistsLetters : TwistsLetters (plusTwist X R ex) (𝐓𝐋𝐔) (plusTD_laws X R ex) :=
  typedTwist_twistsLetters (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐟 𝐜 (routePerm X) (fun _ => rfl) (𝐦𝐚𝐭𝐞)
    (plusTD_rangeSection X R ex) (plusTD_laws X R ex) (fun t i j => rangeSection_spec _ (routeTwistMem X t i j))

/-- **The readers of the typed letters of `D⁺` are twisted by the copy reorders** (`SlotTwist.twists_readers`). -/
theorem plusTwistsReaders : TwistsReaders (plusTwist X R ex) (𝐓𝐋𝐔) (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) :=
  (plusSlotTwist X R ex).twists_readers

variable {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d) (hr : ∀ a, (plusRD X R ex).readerCount a ≤ d)

/-- **A table of `D⁺` vanishes on the selection where its clause fails**, at every right lift. -/
theorem plusTableVanish (ws : WordProgram) : ∀ (l : ℕ) (s t : ℕ × Bool)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (plusX X R ex) ws (.table l s t) = some (E, ps) → ∀ (ρ : Equiv.Perm 𝐕)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) E.2.2)
    (τ : List (Fin d)) (tu : TSel (fun a => (plusRD X R ex).readerCount a)),
    (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ plusTabC X R ex ws l s t ρ τ tu →
    (𝐓𝐋𝐔).unitL (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex)
      (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) ρ E.2.2 ℓ *
        (𝐓𝐋𝐔).selAtL (plusTD_laws X R ex) E.1 (leftLift (𝐓𝐋𝐔).σ E.1 ρ) tu.pos = 0 := by
  intro l s t E ps hE ρ ℓ τ tu hc hy _ hn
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

/-- **A live labelling of an expansion of `D⁺` witnesses positions** (Section 14.10, Lemma 14.46;
Lemma 14.37): at a closed expansion of `D⁺`, a labelling consistent at the root lift, reading the text tuple `y` and
the turn tuple `t`, with a nonzero record, has positions at every interface of the expression at which every node is
nonzero (`PosWit`, `posWit_of_liftRecord` with the node facts of `D⁺`). -/
theorem plusPosWit (ws : WordProgram) {c : CExpr (plusRD X R ex).signature}
    {e : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], e⟩, ps))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) e) (y t : List (Fin d))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) 1 e ℓ)
    (hy : Agrees code hr e ℓ ps y) (hw : Agrees code hr e ℓ (wordCoords ws (plusX X R ex) (turnCoords (plusX X R ex) (by exact 𝐜𝐮) ws) c) t)
    (hne : plusRecord X R ex e ℓ ≠ 0) :
    PosWit (𝐓𝐋𝐔) (plusSm X R ex) (𝐡𝐫𝐝) code 𝐚𝐜𝐭 (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws (by exact 𝐜𝐮) (plusCouponOutLS X R ex)
      (plusCarries X R ex) (plusTabC X R ex ws) (plusTabF X R ex ws) 1 c y t [] [] := by
  have hcupX : ∀ w, (plusX X R ex).cup w = some (readCup (plusLo X R ex) (𝐜𝐮) w) := fun _ => rfl
  have hcapX : ∀ w, (plusX X R ex).cap w =
      some (wordCapAt (plusLo X R ex) (𝐜𝐚) (fun _ => false) w) := fun _ => rfl
  have hcupT : ∀ w, readSlots (readCup (plusLo X R ex) (𝐜𝐮) w) =
      (readsSlots ((w ++ WordNode.dualWord w).map (plusLo X R ex))).map
        (· + (1 + Expr.arity (wordCup (plusLo X R ex) (𝐜𝐮) w))) := fun w =>
    readSlots_readCup (laws := plusRD_laws X R ex) _ _ (forced_letterCupOf (plusRD_laws X R ex) _ _) w
  have hcapS : ∀ a, readSlots ((𝐜𝐚) a) = [] := fun a =>
    readSlots_letterCapOf (R := plusRD X R ex) (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a
  have hact1 : ∀ u, 𝐚𝐜𝐭 u 1 = 1 := fun u => copySlotConj_apply_one _ _ u
  exact posWit_of_liftRecord (plusLiftedStrandInputs X R ex code hr ws) (plusTwist_laws X R ex)
    (plusTwistsLetters X R ex) (plusTwistsReaders X R ex) hact1 hcupX hcapX hcupT hcapS
    (fun g _ _ hg => inPC_eq_wordPerm (𝐓𝐋𝐔) (plusX X R ex) ws g hg)
    (fun g _ _ hg => outPC_eq_wordPerm (𝐓𝐋𝐔) (plusX X R ex) ws g hg)
    (plusTableVanish X R ex code hr ws) hE 1 ℓ y t hc hy hw hne

end SymPlGH.Paper.Section14Record
