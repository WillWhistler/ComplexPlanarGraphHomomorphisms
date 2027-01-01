module

public import SymPlGH.Even.Direct.Route.RouteTransportRowsOnD

/-!
# The visit and the selections of a transport visit at the tuples of the record

Section 14, Lemmas 14.36 and 14.37, at the lifts of the letters.

At a transport visit of the walk at the lifts, on the environment `e` and the frame `fr` of the visit at every tuple:
the node of the visit, the single reference of the key and the slot of its current, the input equation and the
selections of the input and the output of the transport on the domain (`RouteTrTupleFacts`). With the facts of the
environment and the laws of the tables these give the rows of the bent strip (`RouteTrTupleFacts.rows`).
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

variable
    (I : (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (routeTypedCouponsOf X 𝐑))
    {qw : ℕ}
    (CL : RecordCodeLegs ((routeTD X 𝐑).datum 𝐟 𝐜) (routeTD_laws X 𝐑) qw)
    (A : Equiv.Perm (ClassVariant D DL DR C) → Matrix ((routeTD X 𝐑).datum 𝐟 𝐜).Reg ((routeTD X 𝐑).datum 𝐟 𝐜).Reg
        (routeLetters X).K.K)
    (act : Equiv.Perm (ClassVariant D DL DR C) → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
    (readers : Fin (2 * 𝛋.names.length) → ℕ)
    (hreaders : ∀ l a, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount ((routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).lo l a) =
        readers a)
    {d : ℕ}
    (code : ((routeTD X 𝐑).datum 𝐟 𝐜).Perms ↪ Fin d)
    (hr : ∀ a, readers a ≤ d)
    (K : LoopCaps ((routeTD X 𝐑).datum 𝐟 𝐜) (routeTD_laws X 𝐑) (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X))
        (routeSignatureM (routeDatumAt X 𝐑) 𝐟 𝐜) (routeMatM (routeDatumAt X 𝐑) 𝐟 𝐜) A)
    {Λ : Type}
    [CommGroup Λ]
    {val : Λ →* (routeLetters X).K.Kˣ}
    (P : ProbeTables (routeML X) (routeML_size_pos X) Λ val)
    {N : ℕ}
    (Dz : (Fin N → Fin qw) → Prop)
    (op : Fin qw → Fin qw → Fin qw → Fin qw)
    (un : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters → Fin (2 * 𝛋.names.length))
    (hun : ∀ x, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount x = readers (un x))
    (hunlo : ∀ l a, un ((routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).lo l a) = a)
    (ET : EvenTables (routeML X) (routeML_size_pos X) Λ val)
    (LB : LedgerOps Λ)
    (Gl : List ℕ)
    (dl : ℕ)
    (clP : Program ℕ (Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters) NB (finBitEncoding ((routeTD X 𝐑).datum 𝐟 𝐜).letters))
    (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
    (gateEP : Program (Letter × ℕ × ((routeTD X 𝐑).datum 𝐟 𝐜).Perms) P.LEntry
      (prodBitEncoding letterBits (prodBitEncoding NB permsBits)) (plBits P LB))
    (idEP : Program ((Σ a : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters, Fin (((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a)) ×
      ((routeTD X 𝐑).datum 𝐟 𝐜).Perms × Fin (routeML X).blocks) P.Entry
      (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding (routeML X).blocks))) (peBits P LB))
    (s₀ : Σ a : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters, Fin (((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a))
    (WG WI : ℕ)
    (P' : DecoProgram)
    (Dr : (Fin N → Fin qw) → DecoReading ((routeTD X 𝐑).datum 𝐟 𝐜))
    {R₀w : RecordDatum (routeLetters X).K}
    {H' : Type}
    [Group H']
    [Fintype H']
    [DecidableEq H']
    (T' : LiftedLetters ((routeTD X 𝐑).datum 𝐟 𝐜) R₀w.letters H')
    {readers' : Fin R₀w.letters → ℕ}
    (hreaders' : ∀ l a, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount (T'.lo l a) = readers' a)
    (un' : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters → Fin R₀w.letters)
    (hun' : ∀ x, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount x = readers' (un' x))
    (act' : H' → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
    (hunlo' : ∀ l a, un' (T'.lo l a) = a)
    (hS' : T'.ActsOnSorts readers' hreaders' act')
    (hcons' : ∀ z, Dz z → ∀ (a : ℕ) (mm : ((routeTD X 𝐑).datum 𝐟 𝐜).Perms) (b : Bool),
      SelWord.letters (DecoSel.den P' (Dr z) (.ref a mm b)) =
        T'.word ((SelWord.letters (DecoSel.den P' (Dr z) (.ref a mm b))).map un') (refLift T' un' P' (Dr z) a b))

    {lift : Equiv.Perm (ClassVariant D DL DR C)}
    (e : (Fin N → Fin qw) → WEnvL ET Gl R₀w H' dl)
    (fr : (Fin N → Fin qw) → WFrame (LiftSt H' ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
      (List (Tok ((routeTD X 𝐑).datum 𝐟 𝐜) × (H' × H'))))
    (trLabel : ℕ) (hrd : ∀ a, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a ≤ dl)
    {hq : ((routeTD X 𝐑).datum 𝐟 𝐜).slotWidth ≤ qw} {S' : CouponSignature R₀w.letters} (hpos : ∀ a, 0 < readers' a)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 4000000 in
/-- **The visit and the selections of a transport visit at the tuples of the domain** (Lemma 14.37): the
lift `l` of the visit is `lift`, its node is a table of the transport label at the key of `eT`, the frame `fr z` has
the oracle values `Or z`, `Ir z` at its offset with the single reference of the key and the slot `m z` of its current,
and the input and the output of the transport at the lifts are `tu`, `tw`, whose position codes combine. -/
structure RouteTrTupleFacts : Type 1 where
  (l : Equiv.Perm (ClassVariant D DL DR C))
  hl : l = lift
  (i : ℕ)
  (fb : Bool)
  (wsT : WordProgram)
  (a b : ℕ × Bool)
  (eT : OExpr (𝐓₀).signature ((portWordAt wsT a).map (routeDatumAt X 𝐑).lo) ((portWordAt wsT b).map (routeDatumAt X
      𝐑).lo))
  (he : (routeTableSide X).table (routeTable X 𝐑).transportLabel (portWordAt wsT a) (portWordAt wsT b) = some eT)
  (hU : Expr.Untwisted (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).σ eT)
  (isStrip : ℕ → Bool)
  (hDs : ∀ z, Dz z → ∀ g t, (((Dr z).selOf g (DecoLetter.dual t)).2 : ℕ) = ((Dr z).selOf g t).2)
  (hDlo : ∀ z, Dz z → ∀ x, (Dr z).lo x = (routeTD X 𝐑).lo x)
  (g : (Fin N → Fin qw) → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
  (m : (Fin N → Fin qw) → Σ a : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters, Fin (((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a))
  (Or Ir : (Fin N → Fin qw) → ℕ → DecoSel ((routeTD X 𝐑).datum 𝐟 𝐜) ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
  (hIr : ∀ z, Dz z → Ir z ((fr z).2.2.2.1) = .ref i (g z) fb)
  (z₀ : Fin N → Fin qw) (hz₀ : Dz z₀) {σt : DecoSel ((routeTD X 𝐑).datum 𝐟 𝐜) ((routeTD X 𝐑).datum 𝐟 𝐜).Perms}
  (hsh : OracleShapeT (R₀ := 𝐓₀) (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)) (routeDatumAt X 𝐑).lo
    (routeTypedLetter 𝛋.names (routePerm X)) wsT P' (routeTable X 𝐑).transportLabel isStrip (Ir z₀)
    (.table (routeTable X 𝐑).transportLabel a b) l ((fr z₀).2.2.2.1) σt)
  (hslot : ∀ z, Dz z → slotSel (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) (trW (stateTrT 𝛋
      (routePerm
      X) (RouteCurTD X) (routeM₀ X)) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb)))))
      (selTurns hrd (DecoSel.den P' (Dr z) (Or z ((fr z).2.2.2.1)))) = [m z])
  (vσ : (z : Fin N → Fin qw) → (hz : Dz z) → (liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z) hunlo' hS'
      (hcons' z hz)).Sel)
  (s₁ t₁ : ℕ × Bool)
  (hin : ∀ z (hz : Dz z), InputCT (R₀ := R₀w) P' (Dr z) trLabel (Or z) (Ir z) (.table trLabel s₁ t₁)
      ((fr z).2.2.2.1) 1 (vσ z hz).1)
  (u₁ : List (Fin R₀w.letters))
  (l₁ : H')
  (tu : (Fin N → Fin qw) → TSel readers')
  (htu : ∀ z (hz : Dz z), (liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z)
      hunlo' hS' (hcons' z hz)).den (vσ z hz) = tu z)
  (hletU : ∀ z, Dz z → TSel.letters (tu z) = u₁)
  (hletT : ∀ z (hz : Dz z), SelWord.letters (DecoSel.den P' (Dr z) (vσ z hz).1) = T'.word u₁ l₁)
  (hpu : ∀ z₁ z₂ z₃, Dz z₁ → Dz z₂ → Dz z₃ → ∀ j,
      posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
        (TSel.orFirst hpos u₁ (tu fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos u₁ _))) j =
        op (posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
              (TSel.orFirst hpos u₁ (tu z₁)) (TSel.letters_orFirst hpos u₁ _))) j)
          (posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
              (TSel.orFirst hpos u₁ (tu z₂)) (TSel.letters_orFirst hpos u₁ _))) j)
          (posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
              (TSel.orFirst hpos u₁ (tu z₃)) (TSel.letters_orFirst hpos u₁ _))) j))
  {mat' : ∀ k, Matrix (WordIdx T'.dim (R₀w.signature.output k)) (WordIdx T'.dim (R₀w.signature.input k))
      (routeLetters X).K.K}
  (I' : T'.CouponImage mat')
  (lo₀ : Letter → Fin R₀w.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀w.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram)
  (couponOut' : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).signature.coupons → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms → SelWord
      ((routeTD X 𝐑).datum 𝐟 𝐜) →
      SelWord ((routeTD X 𝐑).datum 𝐟 𝐜))
  (couponOutL : H' → Fin R₀w.signature.coupons → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms → TSel readers' → TSel readers')
  (code' : ((routeTD X 𝐑).datum 𝐟 𝐜).Perms ↪ Fin dl)
  (yo : (Fin N → Fin qw) → List (Fin dl))
  (ρo lo : H')
  (u₂ : List (Fin R₀w.letters))
  (l₂ : H')
  (tw : (Fin N → Fin qw) → TSel readers')
  (htw : ∀ z (hz : Dz z), (liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z)
      hunlo' hS' (hcons' z hz)).den (tdHoutL (laws := (routeTD_laws X 𝐑)) T' readers' hreaders' un' hun' act' P' (Dr z)
      hunlo' hS'
      (hcons' z hz) I' lo₀ table₀ ws couponOut' (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X))
          (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) trLabel hrd couponOutL
      code' (Or z) (Ir z) (.table trLabel s₁ t₁) (yo z) ((fr z).2.2.2.1) ρo
      ((liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z) hunlo' hS' (hcons' z hz)).move 1 lo
          (vσ z hz))) = tw z)
  (hletV : ∀ z, Dz z → TSel.letters (tw z) = u₂)
  (hletO : ∀ z, Dz z →
      SelWord.letters (m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast) = T'.word u₂ l₂)
  (hpv : ∀ z₁ z₂ z₃, Dz z₁ → Dz z₂ → Dz z₃ → ∀ j,
      posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
        (TSel.orFirst hpos u₂ (tw fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos u₂ _))) j =
        op (posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
              (TSel.orFirst hpos u₂ (tw z₁)) (TSel.letters_orFirst hpos u₂ _))) j)
          (posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
              (TSel.orFirst hpos u₂ (tw z₂)) (TSel.letters_orFirst hpos u₂ _))) j)
          (posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
              (TSel.orFirst hpos u₂ (tw z₃)) (TSel.letters_orFirst hpos u₂ _))) j))

variable {X P Dz op ET LB Gl dl clP trProgram gateEP idEP s₀ WG WI P' Dr
  T' hreaders' un' hun' act' hunlo' hS' hcons' fr trLabel hrd hpos} in
include hI hunlo hunlo' readers hreaders code hr K hun un in
/-- **The rows of the bent strip of a transport visit from its visit and selections**
(Lemmas 14.36 and 14.37): `routeTransportRowsRouteOnD` at the frames `fr`, with the facts of the
environment and the laws of the
tables. -/
def RouteTrTupleFacts.rows
    (F : RouteTrTupleFacts (X := X) (Dz := Dz) (op := op) (dl := dl) (P' := P') (Dr := Dr) (T' := T')
        (hreaders' := hreaders') (un' := un') (hun' := hun') (act' := act') (hunlo' := hunlo') (hS' := hS')
            (hcons' := hcons') (lift := lift) (fr := fr) (hrd := hrd) (hq := hq) (S' := S') (hpos := hpos)
                (trLabel := trLabel))
    (hA : TwistLaws ((routeTD X 𝐑).datum 𝐟 𝐜) A act)
    (hact1 : ∀ g, act 1 g = g)
    (hmal : IsMalTsev op)
    (hcovG : ∀ E, (∃ i, (routeGateFam (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X 𝐑) (routeCur_tr X 𝐑) (routeM₀_mem X)) i = E) →
      ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum X).readerCount E.2.2)
        (h : (routeTDatum X).Perms), ∃ a, P.lrep a = (routeMLs X).lmat E.2.2 ℓ h ∧ P.lout a = E.2.1)
    (hcovI : ∀ (x : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) (t : (routeTDatum X).Perms)
      (c : Fin (routeML X).blocks), ∃ e : P.Entry, P.Represents e ((routeMLs X).prow
        (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hprowB : ∀ {u v : List (Fin (routeTDatum X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum
      X).signature u v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum
      X).readerCount e), u.length ≤ 3 → (routeTDatum X).ConsistentNode (routeTD_laws X (routeTyping X)) e ℓ → ∀ (h :
      (routeTDatum X).Perms) (sv : SelWord (routeTDatum X)) (ev : sv.letters = v), (∀ s ∈ sv, (routeML X).isLine s.1)
      → ∀ c : Fin (routeML X).blocks, InLinesP P.rep ((routeMLs X).prow e ℓ h sv ev c))
    (lens : (Fin N → Fin qw) → List ℕ)
    (vals : (Fin N → Fin qw) → List ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
    (Ks : (Fin N → Fin qw) → ℕ)
    (hctx : ∀ z, Dz z → (e z).2.2.1.1.1 = (P', lens z, vals z))
    (hFits : ∀ z, Dz z → DCtx.Fits (P', lens z, vals z) (Dr z))
    (hsl : ∀ z, Dz z → ∀ j, (e z).2.2.1.1.2.1.getD j emptySlots = wordSlots (Ks z) (Dr z) (P'.word j))
    (hks : ∀ z, Dz z → 1 ≤ Ks z)
    (hrl : ∀ z, Dz z → (e z).2.2.1.2.length = P'.length)
    (hnodes : ∀ z, Dz z → ∀ j, j < P'.length →
        ntAt (e z).2.2.1.1.2.2.1 j = sumTab Gl (wordSum (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) (Dr z)
            (P'.word j)))
    (hturns : ∀ z, Dz z → otAt (e z).2.2.2.2.1 ((fr z).2.2.2.1) = (F.Or z ((fr z).2.2.2.1)).tokens)
    (hinputs : ∀ z, Dz z → otAt (e z).2.2.2.2.2 ((fr z).2.2.2.1) = (F.Ir z ((fr z).2.2.2.1)).tokens)
    (hOr : ∀ z, Dz z → NoDupRef (F.Or z ((fr z).2.2.2.1)))
    (hG : ∀ a N, N ∈ Gl → stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X) a N ∈ Gl)
    (hlast : ∀ a, a < P'.length → ∀ b, lastCur (pw (eraseDecorated P') a b) ∈ Gl)
    (hcl : ∀ N, N ∈ Gl → clP.run N = stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) N)
    (hcl0 : clP.run 0 = stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) 0)
    (htrP : ∀ a N, trProgram.run (a, N) = stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X) a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = (routeGateET X LB P) a N h)
    (hid : ∀ s' t c, idEP.run (s', t, c) = (routeIdET X LB P) s' t c)
    (hGw : ∀ a N h, P.plw LB.wt ((routeGateET X LB P) a N h) ≤ WG)
    (hIw : ∀ s' t c, P.pew LB.wt ((routeIdET X LB P) s' t c) ≤ WI)
    (hCL : CL = RecordCodeLegs.ofSlots _ hq (routeTD_laws X 𝐑))
    (hD : PreservesRelation op Dz)
    (hmul : ∀ t a b, act' t (a * b) = act' t a * act' t b)
    :=
  routeTransportRowsRouteOnD X
    (I := I) (hI := hI) (CL := CL) (A := A) (act := act) (readers := readers) (hreaders := hreaders) (l := F.l)
    (i := F.i) (fb := F.fb) (wsT := F.wsT) (a := F.a) (b := F.b) (eT := F.eT) (he := F.he) (hU := F.hU)
    (isStrip := F.isStrip) (hDs := F.hDs) (hDlo := F.hDlo) (g := F.g) (m := F.m) (Or := F.Or) (Ir := F.Ir)
    (hIr := F.hIr) (z₀ := F.z₀) (hz₀ := F.hz₀) (σt := F.σt) (hsh := F.hsh) (hslot := F.hslot) (vσ := F.vσ)
    (s₁ := F.s₁) (t₁ := F.t₁) (hin := F.hin) (u₁ := F.u₁) (l₁ := F.l₁) (tu := F.tu) (htu := F.htu) (hletU := F.hletU)
    (hletT := F.hletT) (hpu := F.hpu) (mat' := F.mat') (I' := F.I') (lo₀ := F.lo₀) (table₀ := F.table₀) (ws := F.ws)
    (couponOut' := F.couponOut') (couponOutL := F.couponOutL) (code' := F.code') (yo := F.yo) (ρo := F.ρo)
    (lo := F.lo) (u₂ := F.u₂) (l₂ := F.l₂) (tw := F.tw) (htw := F.htw) (hletV := F.hletV) (hletO := F.hletO)
    (hpv := F.hpv) (hq := hq) (S' := S') (hpos := hpos) (trLabel := trLabel) (hrd := hrd) (e := e)
    (tk := fun z => (fr z).1) (pk := fun z => (fr z).2.1) (yk := fun z => (fr z).2.2.1)
    (off := fun z => (fr z).2.2.2.1) (st := fun z => (fr z).2.2.2.2.1) (xs := fun z => (fr z).2.2.2.2.2) (hA := hA)
    (hact1 := hact1) (hmal := hmal) (hcovG := hcovG) (hcovI := hcovI) (hprowB := hprowB) (lens := lens) (vals := vals)
    (Ks := Ks) (hctx := hctx) (hFits := hFits) (hsl := hsl) (hks := hks) (hrl := hrl) (hnodes := hnodes)
    (hturns := hturns) (hinputs := hinputs) (hOr := hOr) (hG := hG) (hlast := hlast) (hcl := hcl) (hcl0 := hcl0)
    (htrP := htrP) (hgate := hgate) (hid := hid) (hGw := hGw) (hIw := hIw) (hCL := hCL) (hD := hD) (hmul := hmul)
    (code := code) (hr := hr) (K := K) (P := P) (Dz := Dz) (op := op) (un := un) (hun := hun) (hunlo := hunlo)
    (ET := ET) (LB := LB) (Gl := Gl) (dl := dl) (clP := clP) (trProgram := trProgram) (gateEP := gateEP) (idEP := idEP) (s₀ := s₀)
    (WG := WG) (WI := WI) (P' := P') (Dr := Dr) (T' := T') (hreaders' := hreaders') (un' := un') (hun' := hun')
    (act' := act') (hunlo' := hunlo') (hS' := hS') (hcons' := hcons')

end Route

end SymPlGH.Record.Direct
