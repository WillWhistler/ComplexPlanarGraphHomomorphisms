module

public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps
public import SymPlGH.Even.Direct.Typed.TypedStripVanish
public import SymPlGH.Even.Direct.Typed.TypedCoreSummed
public import SymPlGH.Even.Direct.Typed.TypedSelections
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Even.Direct.Route.RouteHLeaf
public import SymPlGH.Even.Direct.Route.RouteTurnDiag
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Decision.Even.Exist.CertFrameTerms

/-!
# The node facts of the strands at the lifts at the datum of the route

Section 12 and Lemmas 14.36 and 14.37, read in the labelled frame of Section 13.

At the typed datum of the route over its untyped datum, with the permutations of the variants by the letters of the
table, the twist of the copy reorders and the island cores of the table side of the route (`routeIslandC`), the node
facts of the strands at the lifts (`LiftedStrandInputs`) hold over the network at the lifts off the label of COPY
(`liftedStrandInputs_routeAt`, `RouteIslandC.liftedStrandInputs_route` at the route):

* the coupon outputs at the lifts are those of the outputs by kind of the typed datum (`couponOutLOf`), the carrying
  coupons those pulled back from the typed datum (`pullCarries`); the carrying coupons are untwisted
  (`routePullCarries_untwisted`: the passages of the dual rails, COPY of the rail letters, the genuine cups and caps);
* the typed rails read the rail of the letter of a typed letter (`routeRailT`, `routeRailT_typed`);
* the typed images of the entries of the table vanish off their strands (`vanishNodes_tdX_route_gates`), keep the
  selected parts off the summed letters (`routeTD_keepsSelS_typedImage_routeCoreTable`) and are blind to the summed
  letters (`sumBlind_typedRouteEntry`): the transport entries run through bank currents
  (`routeTable_transport_bank`), the label of the transports is no label of an island core
  (the label of the transports is no label of an island core), and the kept leaves lie on words of old letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The datum of the typed names of the route. -/
local notation "𝐓" => (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The lifted letters of the route. -/
local notation "𝐋" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)
set_option hygiene false in
/-- The coupons of the route. -/
local notation "𝐇" => routeCouponsAt X (routeTyping X)
set_option hygiene false in
/-- The typed coupons of the route. -/
local notation "𝐡" => routeTypedCouponsOf X (routeTyping X)
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

/-! ## The typed rails -/

/-- **The rails of the typed letters of the route**: the rail of the name a typed name types, in its orientation. -/
def routeRailT (y : Letter) : Bool := routeRail X ((Nat.unpair y.1).1, y.2)

/-- **The rail of a letter of the route is that of its canonical letter**: a strand is a name, and the first name is
an old letter, below the strands. -/
theorem routeRail_canonLetter (x : Letter) : routeRail X (canonLetter 𝛋.names x) = routeRail X x := by
  by_cases hx : x.1 ∈ 𝛋.names
  · rw [show canonLetter 𝛋.names x = x from Prod.ext (canonName_of_mem hx) rfl]
  · have hr : routeRail X x = false := by
      rw [routeRail_eq X 𝐑]
      refine decide_eq_false fun h => hx ?_
      rcases h with h | h
      · rw [h]
        exact (routeStrand_names X 𝐑 false).1
      · rw [h]
        exact (routeStrand_names X 𝐑 true).1
    rw [hr]
    have hc : canonName 𝛋.names x.1 = 𝛋.names.headD 0 := by
      unfold canonName
      simp [hx]
    have hold : 𝛋.names.headD 0 ∈ (routeTable X 𝐑).oldLetters := by
      have hpos := routeOldLetters_pos X
      change ((routeTable X 𝐑).oldLetters ++
        [(routeTable X 𝐑).L.strandL, (routeTable X 𝐑).L.strandR, (routeTable X 𝐑).L.host]).headD 0 ∈ _
      cases ho : (routeTable X 𝐑).oldLetters with
      | nil =>
          exfalso
          have hb : 0 ∈ (routeTable X 𝐑).oldLetters := by
            change 0 ∈ List.range (routeLetters X).letterCount
            exact List.mem_range.mpr hpos
          rw [ho] at hb
          exact List.not_mem_nil hb
      | cons a w => exact List.mem_cons_self
    have hlt : 𝛋.names.headD 0 < (routeLetters X).letterCount := by
      change 𝛋.names.headD 0 ∈ List.range (routeLetters X).letterCount at hold
      exact List.mem_range.mp hold
    unfold canonLetter
    rw [hc, routeRail]
    refine decide_eq_false ?_
    omega

/-- **The typed rail of a typed letter is the rail of its letter.** -/
theorem routeRailT_typed (x : Letter) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    routeRailT X (routeTypedLetter 𝛋.names (tablePerm D DL DR C X.fixed X.finite) x l) = routeRail X x := by
  unfold routeRailT routeTypedLetter typedLetter typedName
  rw [Nat.unpair_pair]
  exact routeRail_canonLetter X x

/-! ## The carrying coupons are untwisted -/

/-- **The carrying coupons of the route are untwisted** (Section 13 and Lemma 14.24: `d_f = 1` at
the passages of the dual
rails and COPY of the rail letters; the genuine cups and caps by the mate law). -/
theorem routePullCarries_untwisted (k : Fin (𝐓₀).signature.coupons)
    (hk : pullCarries (routeTD X 𝐑) 𝐟 𝐜 𝐇 𝐡 k = true) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (𝐋).σ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (𝐓₀).signature) k) := by
  rcases routeCoupon_cases (f := 𝐟) (conj := 𝐜) k with ⟨k₀, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [pullCarries_table] at hk
    have hmem := 𝐇.idxKey_mem k₀
    change wordPerm (𝐋).σ ((𝐓₀).signature.input ((routeDatumAt X 𝐑).tableCoupon 𝐟 𝐜 k₀)) =
      wordPerm (𝐋).σ ((𝐓₀).signature.output ((routeDatumAt X 𝐑).tableCoupon 𝐟 𝐜 k₀))
    rw [𝐇.idxKey_input 𝐟 𝐜 k₀, 𝐇.idxKey_output 𝐟 𝐜 k₀]
    have hrailσ : ∀ a ∈ 𝛋.railLetters, (𝐋).σ ((routeDatumAt X 𝐑).lo a) = 1 := fun a ha => by
      rw [routeLifted_σ_lo (routeRailNames X 𝐑 a ha)]
      exact routeRail_tablePerm X 𝐑 a ha
    generalize 𝐇.idxKey k₀ = key at hk hmem
    cases key with
    | rot sh z =>
        have hA := routeStrand_σ (f := 𝐟) (conj := 𝐜) X 𝐑 sh true
        show wordPerm (𝐋).σ ([z, ((routeTable X 𝐑).L.strand sh, true)].map (routeDatumAt X 𝐑).lo) =
          wordPerm (𝐋).σ ([((routeTable X 𝐑).L.strand sh, true), z].map (routeDatumAt X 𝐑).lo)
        simp only [List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, one_mul, hA, mul_one]
    | one a =>
        have ha := RouteKeyData.one_mem_keys hmem
        simp only [RouteKeyData.words, List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, one_mul,
          hrailσ a ha]
    | dup a b =>
        obtain ⟨ha, hb⟩ := RouteKeyData.dup_mem_keys hmem
        simp only [RouteKeyData.words, List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, one_mul,
          hrailσ a ha, hrailσ b hb]
    | occ _ _ _ => exact absurd hk Bool.false_ne_true
    | rail _ _ => exact absurd hk Bool.false_ne_true
    | trans _ _ => exact absurd hk Bool.false_ne_true
  · exact routeUntwisted_cup (tablePerm_dual D DL DR C X.fixed X.finite) b
  · exact routeUntwisted_cap (tablePerm_dual D DL DR C X.fixed X.finite) b

/-! ## The transport entries of the route -/

/-- **The label of the transports is no label of an island core.** -/
private theorem routeCoreOf_transportLabel :
    routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel (routeTable X 𝐑).transportLabel = none := by
  cases h : routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel (routeTable X 𝐑).transportLabel with
  | none => rfl
  | some k =>
      exfalso
      have e := (routeCoreOf_mem h).1
      cases k <;> simp only [coreLabel] at e <;> exact (routeTable X 𝐑).islandLabel_ne_transportLabel _ e.symm

/-- **The transport entries of the table of the route run through bank currents** (Lemma 14.37): a transport
entry is the transport read of a guarded word, whose running current at the empty suffix is a current. -/
theorem routeTable_transport_bank (u v : Word)
    (e : OExpr (𝐓₀).signature (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo))
    (he : 𝐇.routeTable 𝐟 𝐜 (routeNames_nodup X 𝐑) (routeRail X) (routeTable X 𝐑).transportLabel
      (routeStripAt X 𝐑 𝐟 𝐜) (routeTable X 𝐑).transportLabel u v = some e) :
    ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW (routeTr 𝛋) Y N, false) :: Y ∧
      N ∈ (routeLetters X).bankLetterList ∧ HEq e (𝐇.trRead 𝐟 𝐜 Y N) := by
  obtain ⟨Y, N, hu, hv, hg, hq⟩ := 𝐇.routeTable_transportGuard 𝐟 𝐜 (routeNames_nodup X 𝐑) (routeRail X)
    (routeTable X 𝐑).transportLabel (routeStripAt X 𝐑 𝐟 𝐜) he
  have hN := RouteKeyData.isCurrent_of_transportRail (hg.2 Y [] (List.append_nil Y).symm)
  rw [routeKeyData_isCurrent] at hN
  exact ⟨Y, N, hu, hv, of_decide_eq_true hN, hq⟩

/-! ## The node facts of the strands at the lifts -/

set_option hygiene false in
/-- The table of the table side of the route in the form of the table with the island cores. -/
local notation "𝐭𝐚𝐛" => (routeCouponsAt X (routeTyping X)).routeCoreTable (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X))
  (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
  (slAtOf (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeNames_nodup X (routeTyping X)) (routeTable X (routeTyping X)) (routeRotIdx X (routeTyping X))
    (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X)) (routeLine X (routeTyping X))
    ((routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false)))
  (dlAtOf (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeTable X (routeTyping X)) (routeRotIdx X (routeTyping X)) (route_rot_in X (routeTyping X))
    (route_rot_out X (routeTyping X)))
  ((routeCouponsAt X (routeTyping X)).clAtOf (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeTable X (routeTyping X)).islandLabel)
  (routeRail X) (routeTable X (routeTyping X)).transportLabel
  (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The transport entries of the table with the island cores run through bank currents** (Lemma 14.37): the
label of the transports is no label of an island core, and no chart has an entry. -/
theorem routeCoreTable_transport_bank (Y : Word) (N : ℕ) (vs : Word)
    (e : OExpr (𝐓₀).signature ((Y ++ [(N, false)]).map (routeDatumAt X 𝐑).lo) (vs.map (routeDatumAt X 𝐑).lo))
    (he : 𝐭𝐚𝐛 (routeTable X 𝐑).transportLabel (Y ++ [(N, false)]) vs = some e) :
    N ∈ (routeLetters X).bankLetterList := by
  rw [𝐇.routeCoreTable_of_none 𝐟 𝐜 (routeNames_nodup X 𝐑) _ _ _ _ _ _ _ _ (routeCoreOf_transportLabel X)] at he
  by_cases hch : (routeTable X 𝐑).transportLabel ∈ (routeTable X 𝐑).charts false ∨
      (routeTable X 𝐑).transportLabel ∈ (routeTable X 𝐑).charts true
  · unfold RouteCoupons.routeChartTable at he
    rw [ite_eq_left hch] at he
    cases he
  · rw [𝐇.routeChartTable_of_not 𝐟 𝐜 (routeNames_nodup X 𝐑) _ _ _ _ hch] at he
    obtain ⟨Y', N', hu, -, hN', -⟩ := routeTable_transport_bank X _ _ e he
    obtain ⟨-, h2⟩ := List.append_inj' hu rfl
    obtain ⟨rfl, -⟩ := Prod.mk.inj (List.cons.inj h2).1
    exact hN'

/-- **The leaves of the island cores of the route are leaf labels.** -/
theorem route_core_leaf_l {l : ℕ} {sh : Bool}
    (h : routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel l = some (.dl sh)) :
    coreLeafL (routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) l = true := by
  unfold coreLeafL
  rw [h]


/-- **The route has a bank current**: the label of a vacuum current of the left shore. -/
theorem exists_routeBankLetter : ∃ m, m ∈ (routeLetters X).bankLetterList :=
  ⟨_, (routeLetters X).mem_bankLetterList.mpr
    ⟨false, Classical.choice (SymPlGH.Decision.Even.Exist.nonempty_labelL (DL := DL)), rfl⟩⟩

/-- **The node facts of the strands at the lifts at the datum of the route** (`LiftedStrandInputs`;
Lemmas 14.36 and 14.37 at the lifts; Section 13): `RouteIslandC.liftedStrandInputs_route` at the
typed datum of the route, the permutations of the variants by the letters of the table, the twist of the copy
reorders, any data `DI` of the island cores of the table side of the route whose leaf labels are those of the island
cores (`hleafL`) and whose leaf words are words of old letters (`hZs`), over the network at the lifts off the label of
COPY. The coupon outputs at the lifts are those of the outputs by kind of the typed datum (`couponOutLOf`), the
carrying coupons those pulled back from the typed datum (`pullCarries`); the coupons of the typed datum carry the
positions off the summed letters (`hk`). -/
theorem liftedStrandInputs_routeAt
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑)) {states : Set MacroState}
    (DI : RouteIslandC (routeDatumAt X 𝐑) (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite)
      (routeTD_laws X 𝐑) (routeTwist X 𝐑) M (routeRail X) (routeTableSide X).table (routeTable X 𝐑)
      (routeTableSide X).NT states)
    (hleafL : ∀ l sh, routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel l = some (.dl sh) →
      DI.leafL l = true)
    (hZs : ∀ Z ∈ DI.Zs, ∀ y ∈ Z, y.1 ∈ (routeTable X 𝐑).oldLetters)
    (hpos : ∀ a, 0 < (𝐓).readerCount a) (un : Fin (𝐓).letters → Fin (𝐓₀).letters)
    (hun : ∀ x, (𝐓).readerCount x = (𝐓₀).readerCount (un x)) (hunlo : ∀ l a, un ((𝐋).lo l a) = a)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) 𝐡)
    (hk : CouponFlowS (typedSm 𝛋 (ClassVariant D DL DR C)) (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos))
    (ws : WordProgram) {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d) :
    (𝐋).LiftedStrandInputs (routeTD_laws X 𝐑) (RouteCoupons.routeSm 𝛋)
      (routeTD_readerCount_lifted X 𝐑 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite))
      (couponOutLOf 𝐋 (𝐓₀).readerCount (routeTD_readerCount_lifted X 𝐑 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite))
        un hun I (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos))
      (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑)
      (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (DI.liftX (routeTable X 𝐑).L.copy) ws 𝔠𝔲 𝔠𝔞 (routeRail X) code hr (pullCarries (routeTD X 𝐑) 𝐟 𝐜 𝐇 𝐡)
      (fun _ => false)
      (EvenProg.inPC 𝐋 (DI.liftX (routeTable X 𝐑).L.copy) ws)
      (EvenProg.outPC 𝐋 (DI.liftX (routeTable X 𝐑).L.copy) ws)
      ((𝐋).liftTabC I (routeTD_laws X 𝐑) (routeTD_readerCount_lifted X 𝐑 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite))
        (DI.liftX (routeTable X 𝐑).L.copy) ws (fun _ => false) (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos)
        (typedCarries (routeTD X 𝐑) 𝐟 𝐜 𝐇 𝐡))
      ((𝐋).liftTabF I (routeTD_laws X 𝐑) (routeTD_readerCount_lifted X 𝐑 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite))
        (DI.liftX (routeTable X 𝐑).L.copy) ws
        (couponOutLOf 𝐋 (𝐓₀).readerCount (routeTD_readerCount_lifted X 𝐑 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite))
          un hun I (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos))) := by
  obtain ⟨m₀, hm₀⟩ := exists_routeBankLetter X
  have hB1 : routeTwist X 𝐑 1 = 1 := (routeTwist_laws X 𝐑).one
  have hfT := routeTD_rangeSection X 𝐑
  have hf₀ := routeDatum_rangeSection X 𝐑
  have hc := (routeLetters X).conj_emb
  have mate := tablePerm_dual D DL DR C X.fixed X.finite
  have hreaders := routeTD_readerCount_lifted X 𝐑 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite)
  have couponSel := routeTD_typedCouponSelS X 𝐑 hpos (routeTD_laws X 𝐑) hfT hc
  have hrotK : ∀ sh z, (𝐇.idxKey (routeRotIdx X 𝐑 sh z)).IsCarrying = true := fun sh z => by
    unfold routeRotIdx
    rw [𝐇.idxKey_idx]
    rfl
  have hKZ : ∀ l (us vs : Word), DI.Keep l us vs → ∀ sh,
      routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel l = some (.dl sh) →
        ∀ y ∈ vs, y.1 ∈ (routeTable X 𝐑).oldLetters :=
    fun l us vs hkeep sh hl y hy => hZs vs (hkeep (hleafL l sh hl)) y hy
  have hV := vanishNodes_tdX_route_gates (H := 𝐇) (hI := hI) (lawsV := routeTD_laws X 𝐑)
    (cur := (· ∈ (routeLetters X).bankLetterList)) (hcs := routeBank_canonPerm X 𝐑)
    (hct := fun x m hm => routeCur_closed X 𝐑 m hm x) (hm₀ := hm₀) (hfT := hfT) (hc := hc) (mate := mate)
    (rotIn := route_rot_in X 𝐑) (rotOut := route_rot_out X 𝐑) (hrotK := hrotK) (hpos := hpos) (couponSel := couponSel)
    (hA := fun sh => (routeStrand_names X 𝐑 sh).1)
    (hrail := fun sh => tablePerm_of_not_old X (routeStrand_names X 𝐑 sh).2 true)
    (readers := (𝐓₀).readerCount) (hreaders := hreaders) (hB1 := hB1)
    (hcupN := routeLiftNatural_datumCup mate hB1 hf₀ hfT) (hcapN := routeLiftNatural_datumCap mate hB1 hf₀ hfT)
    (rotN := routeTD_rot_liftNatural X 𝐑 hB1 hf₀ hfT) (D := DI) (hU := routeTableSide_untwisted X)
    (railT := routeRailT X) (hsmOld := routeSm_lo_old X 𝐑)
    (hsmStrand := fun sh => routeSm_strand (C := routeDatumAt X 𝐑) (fun sh => (routeStrand_names X 𝐑 sh).1)
      (routeStrand_rail X 𝐑) sh false)
    (chartV := fun _ _ _ _ h => by cases h) (stripV := fun _ _ _ _ h => by cases h) (hleafL := hleafL) (hZs := hZs)
    (hcurT := fun Y N vs e he => routeCoreTable_transport_bank X Y N vs e he)
  refine DI.liftedStrandInputs_route (routeTable X 𝐑).L.copy I (routeTableSide_untwisted X) (routeRailT X) hB1
    (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
    (fun g => copySlotConj_one _ _ g) hreaders (RouteCoupons.routeSm 𝛋) (typedSm 𝛋 (ClassVariant D DL DR C))
    (fun l a => typedSm_routeLifted (routeTD X 𝐑) 𝐟 𝐜 a l) (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos)
    (couponOutLOf 𝐋 (𝐓₀).readerCount hreaders un hun I (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos))
    (couponOutLOf_spec 𝐋 (𝐓₀).readerCount hreaders un hun I (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos) hunlo
      (typedCouponOut_letters (routeTD X 𝐑) 𝐟 𝐜 hpos))
    (letters_couponOutLOf 𝐋 (𝐓₀).readerCount hreaders un hun I (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos) hunlo
      (typedCouponOut_letters (routeTD X 𝐑) 𝐟 𝐜 hpos))
    (typedCarries (routeTD X 𝐑) 𝐟 𝐜 𝐇 𝐡) (pullCarries (routeTD X 𝐑) 𝐟 𝐜 𝐇 𝐡)
    (typedCouponOut_letters (routeTD X 𝐑) 𝐟 𝐜 hpos) couponSel hk
    (fun ρ k => typedCarries_coupon (routeTD X 𝐑) 𝐟 𝐜 𝐇 𝐡 hI ρ k) (routePullCarries_untwisted X)
    (fun l u v e' he' => hV l u v e' rfl he')
    (fun l us vs e₀ he _ _ ρ h => routeTD_keepsSelS_typedImage_routeCoreTable X 𝐑 hfT hc (routeTD_laws X 𝐑) hI hpos hk
      (routeLine X 𝐑) ((routeDatumAt X 𝐑).lo ((routeTable X 𝐑).L.host, false)) (routeTable X 𝐑).islandLabel hm₀
      (routeChartAt X 𝐑 𝐟 𝐜) (fun _ _ _ => rfl) (routeStripAt X 𝐑 𝐟 𝐜) (fun _ _ _ => rfl) (routeRail X)
      (routeTable X 𝐑).transportLabel (routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel)
      (routeTable_transport_bank X) l us vs e₀ he ρ h)
    (fun l us vs e₀ he hkeep hl _ ρ h => sumBlind_typedRouteEntry 𝐇 hI hrotK (routeSm_lo_old X 𝐑)
      (fun N hN => routeSm_lo_of_rail X 𝐑 (N, false) hN) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      hl he (hKZ l us vs hkeep) ρ h)
    (tl := routeTypedLetter 𝛋.names (tablePerm D DL DR C X.fixed X.finite))
    (fun x l => lo_routeTypedLetter (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) x l)
    (routeLifted_σ_lo_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate)
    (routeTypedLetter_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate)
    (fun ρ a => by rw [hI]; exact routeTypedCoupon_cup_lo 𝐡 mate ρ a)
    (fun ρ a => by rw [hI]; exact routeTypedCoupon_cap_lo 𝐡 mate ρ a)
    (routeRailT_typed X)
    (fun a => by
      unfold letterCupOf
      rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
      exact SymPlGH.Record.Direct.naturalCoupon_datumCup _ _)
    (fun a => mapRep_letterCupOf (R := 𝐓) (routeTD X 𝐑).lo _ ((routeTD X 𝐑).cupsGenuine hfT) a)
    (fun a p hp => (routeTD X 𝐑).readCupT_letter_route hfT hc (routeTD_laws X 𝐑) a p hp)
    (fun a => by
      unfold letterCapOf
      rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
      exact SymPlGH.Record.Direct.naturalCoupon_datumCap _ _)
    (fun a => mapRep_letterCapOf (R := 𝐓) (routeTD X 𝐑).lo _ ((routeTD X 𝐑).capsGenuine hfT) a)
    (fun a p hp => (routeTD X 𝐑).readCapT_letter_route hfT hc (routeTD_laws X 𝐑) a p hp)
    (untwisted_readCup (R := 𝐓₀) (𝐋).σ (routeDatumAt X 𝐑).lo _
      (routeLifted_σ_lo_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate))
    (untwisted_readCap (R := 𝐓₀) (𝐋).σ (routeDatumAt X 𝐑).lo _
      (routeLifted_σ_lo_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate))
    (fun w => by
      unfold wordCapAt
      split
      · exact untwisted_wordCap (𝐋).σ (routeDatumAt X 𝐑).lo _
          (untwisted_letterCapOf (R := 𝐓₀) (𝐋).σ (routeDatumAt X 𝐑).lo _
            (routeLifted_σ_lo_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate)) w
      · exact untwisted_readCap (R := 𝐓₀) (𝐋).σ (routeDatumAt X 𝐑).lo _
          (routeLifted_σ_lo_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate) w)
    ws code hr hrT

end Route

end SymPlGH.Record.Direct
