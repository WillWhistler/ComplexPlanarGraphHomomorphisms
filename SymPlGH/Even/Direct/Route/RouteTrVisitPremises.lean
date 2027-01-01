module

public import SymPlGH.Even.Direct.Route.RouteTrTableFacts

/-!
# The premises of the visit and the selections of a transport visit at a token

Section 14, Lemmas 14.36 and 14.37, at the lifts of the letters.

The premises at one transport visit of the walk of the visit and the selections of the transport
(`routeTrTupleFacts_of_table`) at the tuples of a domain `Dz` with readings `Dr`, frames `fr` and the lift `lift` of
the token (`RouteTrVisitPremises`): the readings at the dual letters and the letters, the lift, ports, offset and turn
data of the visit, the turn and input oracles with the condition of the walk at the table, the input and output
selections of the visit with their letters and reader layers. From them the visit and the selections follow
(`RouteTrVisitPremises.facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement SymPlGH.Evaluation.Odd.Record.EvenProg SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn)

section Route

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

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
/-- The untyped datum of the route. -/
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The coupons of the route. -/
local notation "𝐇" => routeCouponsAt X (routeTyping X)
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)


set_option hygiene false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
local notation "TDt" => routeTD X 𝐑
local notation "sT" => routePerm X
local notation "RtD" => (routeTD X 𝐑).datum 𝐟 𝐜
local notation "RtH" => Equiv.Perm (ClassVariant D DL DR C)
local notation "RtS" => routeLiftedU TDt 𝐟 𝐜 sT (routeDatumAt X 𝐑)
local notation "RtL" => (routeDatumAt X 𝐑).lo
local notation "RtY" => routeTypedLetter 𝛋.names sT
local notation "RtC" => stateCl TDt sT (RouteCurTD X) (routeM₀ X)
local notation "RtTr" => stateTrT 𝛋 sT (RouteCurTD X) (routeM₀ X)
local notation "RtB" => (routeTable X 𝐑).transportLabel
local notation "RtT" => (routeTableSide X).table
local notation "RtP" => typedDecoProgram RtS RtL RtY P
local notation "RtU" x:max => ((portWordAt ws x).map RtL)
local notation "RtV" x:max => leftLift (RtS).σ (RtU x) ρ
local notation "RtZ" => Fin N → Fin qw
local notation "RtA" z:max h:max => liftSelTyped RtS readers hreaders un hun act RtP (Dr z) hunlo hS (hcons z h)

variable [((routeTD X 𝐑).datum 𝐟 𝐜).PrincipalReaders]
  (I : (RtS).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
  (A : RtH → Matrix (RtD).Reg (RtD).Reg (routeLetters X).K.K)
  (act : RtH → (RtD).Perms → (RtD).Perms)
  (readers : Fin (𝐓₀).letters → ℕ)
  (hreaders : ∀ l a, (RtD).readerCount ((RtS).lo l a) = readers a)
  (un : Fin (RtD).letters → Fin (𝐓₀).letters)
  (hun : ∀ x, (RtD).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((RtS).lo l a) = a)
  (hS : (RtS).ActsOnSorts readers hreaders act)
  (hpos : ∀ a, 0 < readers a)
  (S' : CouponSignature (𝐓₀).letters)
  {dl : ℕ} (hrd : ∀ a, (RtD).readerCount a ≤ dl) (hrL : ∀ a, readers a ≤ dl)
  (code : (RtD).Perms ↪ Fin dl)
  (couponOut : Fin (RtD).signature.coupons → (RtD).Perms → SelWord RtD → SelWord RtD)
  (couponOutL : RtH → Fin (𝐓₀).signature.coupons → (RtD).Perms → TSel readers → TSel readers)
  (P : DecoProgram) (ws : WordProgram) (wp : CExpr (𝐓₀).signature → List ℕ)
  (hd₀ : ∀ a, RtL (dualLetter a) = (𝐓₀).dual (RtL a))
  {N qw : ℕ} (Dz : (RtZ) → Prop) (z₀ : RtZ)
  (op : Fin qw → Fin qw → Fin qw → Fin qw) (hq : (RtD).slotWidth ≤ qw)
  (Dr : (RtZ) → DecoReading RtD)
  (fr : (RtZ) → WFrame (LiftSt RtH (RtD).Perms) (List (Tok RtD × (RtH × RtH))))
  (lift : RtH)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **The premises of the visit and the selections of a transport visit** (Lemmas 14.36 and 14.37): at
the tuples of the domain `Dz`, the readings `Dr` keep the dual letters and the letters, the visit has the lift `lift`
of the token, ports `a`, `b`, the offset `off` of the frames and turn data `y`; the condition of the walk holds at the
table at the turn oracle `Or₀` and the input oracle `Ir`, whose references at `z₀` pass to every tuple, the turn oracle
`Or` has the values of `Or₀` at the offset; the input selection `vσ` is the input oracle value, and the input and
output selections `tu`, `tw` have the letters of the port words and reader layers combining under `op`. -/
structure RouteTrVisitPremises : Type 1 where
  hDs : ∀ z, Dz z → ∀ g t, (((Dr z).selOf g (DecoLetter.dual t)).2 : ℕ) = ((Dr z).selOf g t).2
  hDlo : ∀ z, Dz z → ∀ x, (Dr z).lo x = (TDt).lo x
  hcons : ∀ z, Dz z → ∀ a g fb, SelWord.letters (DecoSel.den RtP (Dr z) (.ref a g fb)) =
    (RtS).word ((SelWord.letters (DecoSel.den RtP (Dr z) (.ref a g fb))).map un) (refLift RtS un RtP (Dr z) a fb)
  ρ : RtH
  hl : ρ = lift
  a : ℕ × Bool
  b : ℕ × Bool
  off : ℕ
  y : (RtZ) → List (Fin dl)
  hoff : ∀ z, Dz z → (fr z).2.2.2.1 = off
  Or : (RtZ) → ℕ → DecoSel RtD (RtD).Perms
  Ir : (RtZ) → ℕ → DecoSel RtD (RtD).Perms
  Or₀ : (RtZ) → ℕ → DecoSel RtD (RtD).Perms
  hO : ∀ z, Dz z → DecoSel.den RtP (Dr z) (Or z off) = DecoSel.den RtP (Dr z) (Or₀ z off)
  href : ∀ z, Dz z → ∀ i g fb, Ir z₀ off = .ref i g fb → ∃ g', Ir z off = .ref i g' fb
  hQ : ∀ z, Dz z → routeQt RtS readers act RtP (Dr z) RtL hd₀ (routeRail X) RtT ws RtB hrd code A (TDt).lo RtY hrL wp
    (laws := routeTD_laws X 𝐑) (mat := routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (Or₀ z) (Ir z) (.table RtB a b) (y z) off ρ
  vσ : ∀ z (hz : Dz z), (liftSelTyped RtS readers hreaders un hun act RtP (Dr z) hunlo hS (hcons z hz)).Sel
  hin : ∀ z (hz : Dz z), InputCT (R₀ := 𝐓₀) RtP (Dr z) RtB (Or z) (Ir z) (.table RtB a b) off 1 (vσ z hz).1
  tu : (RtZ) → TSel readers
  tw : (RtZ) → TSel readers
  htu : ∀ z (hz : Dz z), (liftSelTyped RtS readers hreaders un hun act RtP (Dr z) hunlo hS (hcons z hz)).den
    (vσ z hz) = tu z
  htw : ∀ z (hz : Dz z), (liftSelTyped RtS readers hreaders un hun act RtP (Dr z) hunlo hS (hcons z hz)).den
    (tdHoutL (laws := routeTD_laws X 𝐑) RtS readers hreaders un hun act RtP (Dr z) hunlo hS (hcons z hz)
      I RtL RtT ws couponOut RtC RtTr RtB hrd couponOutL code (Or z) (Ir z) (.table RtB a b)
      (y z) off ρ ((liftSelTyped RtS readers hreaders un hun act RtP (Dr z) hunlo hS (hcons z hz)).move 1 1
        (vσ z hz))) = tw z
  hletU : ∀ z, Dz z → TSel.letters (tu z) = (portWordAt ws a).map RtL
  hletV : ∀ z, Dz z → TSel.letters (tw z) = (portWordAt ws b).map RtL
  hpu : ReadsCombine RtS S' hreaders hpos hq op Dz tu ((portWordAt ws a).map RtL)
    (leftLift (RtS).σ ((portWordAt ws a).map RtL) ρ)
  hpv : ReadsCombine RtS S' hreaders hpos hq op Dz tw ((portWordAt ws b).map RtL)
    (leftLift (RtS).σ ((portWordAt ws b).map RtL) ρ)

variable {X I A act readers hreaders un hun hunlo hS hpos S' hrd hrL code couponOut couponOutL P ws wp hd₀ Dz z₀ op hq
  Dr fr lift} in
/-- **The visit and the selections of a transport visit from its premises** (`routeTrTupleFacts_of_table`), with the
oracles of the premises, the word of the visit and the selected input and output words of the bent strip at every
tuple of the domain. -/
theorem RouteTrVisitPremises.facts
    (V : RouteTrVisitPremises X I A act readers hreaders un hun hunlo hS hpos S' hrd hrL code couponOut couponOutL P ws
      wp hd₀ Dz z₀ op hq Dr fr lift)
    (hI : I.coupon = routeTypedCoupon (routeTypedCouponsOf X 𝐑))
    (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g) (hmul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hlo : ∀ x l, (TDt).lo (RtY x l) = (RtS).lo l (RtL x))
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt RtL hd₀ (routeRail X) RtT)
        (letterCupOf (R := 𝐓₀) RtL hd₀) ws c)
    (htabU : ∀ l u v e, RtT l u v = some e → Expr.Untwisted (RtS).σ e) (hz₀ : Dz z₀) :
    ∃ F : RouteTrTupleFacts (X := X) (Dz := Dz) (op := op) (dl := dl) (P' := RtP) (Dr := Dr) (T' := RtS)
        (hreaders' := hreaders) (un' := un) (hun' := hun) (act' := act) (hunlo' := hunlo) (hS' := hS)
        (hcons' := V.hcons) (lift := lift) (fr := fr) (hrd := hrd) (hq := hq) (S' := S') (hpos := hpos)
        (trLabel := RtB),
      F.Or = V.Or ∧ F.Ir = V.Ir ∧
      pw (eraseDecorated RtP) F.i (!F.fb) = routeTW (C₀ := routeDatumAt X 𝐑) TDt sT 𝐟 𝐜 ws V.a V.ρ ∧
      ∀ z, Dz z →
        (RtS).selWord readers hreaders (V.tu z) (leftLift (RtS).σ ((portWordAt ws V.a).map RtL) V.ρ) =
          DecoSel.den RtP (Dr z) (.ref F.i (F.g z) F.fb) ∧
        (RtS).selWord readers hreaders (V.tw z) (leftLift (RtS).σ ((portWordAt ws V.b).map RtL) V.ρ) =
          F.m z :: (DecoSel.den RtP (Dr z) (.ref F.i (F.g z) F.fb)).dropLast :=
  routeTrTupleFacts_of_table X I hI A act readers hreaders un hun hunlo hS hpos S' hrd hrL code couponOut couponOutL
    hA1 hact hmul hlo P ws wp hd₀ hwp htabU Dz z₀ hz₀ op hq Dr V.hDs V.hDlo V.hcons fr lift V.ρ V.hl V.a V.b V.off V.y
    V.hoff V.Or V.Ir V.Or₀ V.hO V.href V.hQ V.vσ V.hin V.tu V.tw V.htu V.htw V.hletU V.hletV V.hpu V.hpv

end Route
end SymPlGH.Record.Direct

end
