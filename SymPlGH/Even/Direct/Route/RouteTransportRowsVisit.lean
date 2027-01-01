module

public import SymPlGH.Even.Direct.Route.RouteDirStripEntry

/-!
# The rows of the bent strip of a transport visit of the route

Section 14 and Lemmas 14.36 and 14.37, at the lifts of the letters
(Lemma 14.24).

At a transport visit of the walk at the lifts at the typed datum of the route, the rows of its bent strip
(`TransportStripRows`) at the reached columns, the strip entries being the probe entries of the bent transport on the
bridged frames of the visit and the rows those of the nested bent strip of the route (`routeTransportRows_visit`,
`transportStripRows_route_visit` at the guarded word of the transport entry, its current in the bank, the transport
node of the route and its typed old travelling letters).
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
    (laws : ((routeTD X 𝐑).datum 𝐟 𝐜).Laws)
    {qw : ℕ}
    (CL : RecordCodeLegs ((routeTD X 𝐑).datum 𝐟 𝐜) laws qw)
    (A : Equiv.Perm (ClassVariant D DL DR C) → Matrix ((routeTD X 𝐑).datum 𝐟 𝐜).Reg ((routeTD X 𝐑).datum 𝐟 𝐜).Reg
        (routeLetters X).K.K)
    (act : Equiv.Perm (ClassVariant D DL DR C) → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
    (readers : Fin (2 * 𝛋.names.length) → ℕ)
    (hreaders : ∀ l a, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount ((routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).lo l a) =
        readers a)
    {d : ℕ}
    (code : ((routeTD X 𝐑).datum 𝐟 𝐜).Perms ↪ Fin d)
    (hr : ∀ a, readers a ≤ d)
    (K : LoopCaps ((routeTD X 𝐑).datum 𝐟 𝐜) laws (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)) (routeSignatureM
        (routeDatumAt X 𝐑) 𝐟 𝐜) (routeMatM (routeDatumAt X 𝐑) 𝐟 𝐜) A)
    {M : MoritaLines ((routeTD X 𝐑).datum 𝐟 𝐜) laws}
    {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize)
    {Λ : Type}
    [CommGroup Λ]
    {val : Λ →* (routeLetters X).K.Kˣ}
    (P : ProbeTables M hsize Λ val)
    {N : ℕ}
    (Dz : (Fin N → Fin qw) → Prop)
    (op : Fin qw → Fin qw → Fin qw → Fin qw)
    (un : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters → Fin (2 * 𝛋.names.length))
    (hun : ∀ x, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount x = readers (un x))
    (hunlo : ∀ l a, un ((routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).lo l a) = a)
    (ET : EvenTables M hsize Λ val)
    (LB : LedgerOps Λ)
    (Gl : List ℕ)
    (dl : ℕ)
    (clP : Program ℕ (Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters) NB (finBitEncoding ((routeTD X 𝐑).datum 𝐟 𝐜).letters))
    (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
    (gateEP : Program (Letter × ℕ × ((routeTD X 𝐑).datum 𝐟 𝐜).Perms) P.LEntry
      (prodBitEncoding letterBits (prodBitEncoding NB permsBits)) (plBits P LB))
    (idEP : Program ((Σ a : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters, Fin (((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a)) ×
      ((routeTD X 𝐑).datum 𝐟 𝐜).Perms × Fin M.blocks) P.Entry
      (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits P LB))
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
    (hcons' : ∀ z (a : ℕ) (mm : ((routeTD X 𝐑).datum 𝐟 𝐜).Perms) (b : Bool),
      SelWord.letters (DecoSel.den P' (Dr z) (.ref a mm b)) =
        T'.word ((SelWord.letters (DecoSel.den P' (Dr z) (.ref a mm b))).map un') (refLift T' un' P' (Dr z) a b))


include hI hunlo hunlo' readers hreaders code hr K hun un ML in
/-- **The rows of the bent strip of a transport visit of the route** (Lemmas 14.36 and 14.37;
`transportStripRows_route_visit` at the typed datum of the route): at a table node of the transport label whose key
has the typed source port word of the entry `eT` at the lift `l` (`hpwT`), with the guarded word of the entry
(`routeTableSide_transportGuard`), its current (`routeTableSide_transport_cur`), the transport node
(`routeTransportNodeT`), its typed old travelling letters (`routeTransport_dropLast`) and the forced cups of the gates
of the states. -/
def routeTransportRows_visit
    (hA : TwistLaws ((routeTD X 𝐑).datum 𝐟 𝐜) A act)
    (hact1 : ∀ g, act 1 g = g)
    (hmal : IsMalTsev op)
    (l : Equiv.Perm (ClassVariant D DL DR C))
    (i : ℕ)
    (fb : Bool)
    (wsT : WordProgram) (a b : ℕ × Bool)
    (eT : OExpr (𝐓₀).signature ((portWordAt wsT a).map (routeDatumAt X 𝐑).lo) ((portWordAt wsT b).map (routeDatumAt X
        𝐑).lo))
    (he : (routeTableSide X).table (routeTable X 𝐑).transportLabel (portWordAt wsT a) (portWordAt wsT b) = some eT)
    (hU : Expr.Untwisted (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).σ eT)
    (hpwT : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)) (routeDatumAt X
        𝐑).lo (routeTypedLetter 𝛋.names (routePerm X)) (portWordAt wsT a) (leftLift (routeLifted (routeTD X 𝐑) 𝐟 𝐜
        (routePerm X)).σ ((portWordAt wsT a).map (routeDatumAt X 𝐑).lo) l))
    (natural : ∀ x, (RouteTransportQ X) x → ∀ M, ((routeTD X 𝐑).datum 𝐟 𝐜).NaturalCoupon laws
        (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X) x M))
    {gateE : Letter → ℕ → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms → P.LEntry}
    {idE : (Σ a : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters, Fin (((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a)) →
        ((routeTD X 𝐑).datum 𝐟 𝐜).Perms → Fin M.blocks → P.Entry}
    (hgateE : ∀ (y : Letter), (RouteTransportQ X) y → ∀ (M' : ℕ) (h : ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
        (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels ((routeTD X 𝐑).datum 𝐟 𝐜).Perms ((routeTD X 𝐑).datum 𝐟
            𝐜).readerCount
          (trGate (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀
              X)) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X)
              (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
            (stateTpT_input (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
                (routeM₀_mem X)) (stateTpT_output (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜
                (routeCur_perm X 𝐑) (routeCur_tr X 𝐑) (routeM₀_mem X))
            (stateCupG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite)) y M')),
        ((routeTD X 𝐑).datum 𝐟 𝐜).ConsistentNode laws
          (trGate (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀
              X)) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X)
              (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
            (stateTpT_input (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
                (routeM₀_mem X)) (stateTpT_output (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜
                (routeCur_perm X 𝐑) (routeCur_tr X 𝐑) (routeM₀_mem X))
            (stateCupG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite)) y M') ℓg →
        P.LRepresents (gateE y M' h)
          ([stateLoT (routeTD X 𝐑) (routePerm X) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X) y M')
              (dualLetter y)] ++
            ([stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) (stateTrT 𝛋 (routePerm X) (RouteCurTD X)
                (routeM₀ X) y M')] ++ [stateLoT (routeTD X 𝐑) (routePerm X) M' y]))
          (ML.lmat (trGate (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X)
              (routeM₀ X)) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X))
            (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
                (stateTpT_input (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
                (routeM₀_mem X))
            (stateTpT_output (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
                (routeCur_tr X 𝐑) (routeM₀_mem X)) (stateCupG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (tablePerm_dual D DL DR
                C X.fixed X.finite)) y M') ℓg h))
    (hidE : ∀ (x : Σ a : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters, Fin (((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a))
        (t : ((routeTD X 𝐑).datum 𝐟 𝐜).Perms) (c : Fin M.blocks),
        P.Represents (idE x t c) (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hlF : LineExpr M (transportFoldS (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X)
        (RouteCurTD X) (routeM₀ X)) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X))
        (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
            (stateTpT_input (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
            (routeM₀_mem X))
        (stateTpT_output (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑) (routeCur_tr
            X 𝐑) (routeM₀_mem X)) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb)))))
    (hcupY : ∀ st ∈ trSteps (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) (pw (eraseDecorated P') i
        (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb))),
        LineExpr M (stateCupG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (cur := (RouteCurTD X)) (m₀ := (routeM₀ X))
            (tablePerm_dual D DL DR C X.fixed X.finite) st.1 st.2))
    (hSB : PortNest.StripBank (fun y M => stateLoT (routeTD X 𝐑) (routePerm X) (stateTrT 𝛋 (routePerm X) (RouteCurTD
        X) (routeM₀ X) y M) (dualLetter y))
        (fun y M => stateLoT (routeTD X 𝐑) (routePerm X) M y) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X))
            (portW := fun M => [stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) M])
        (trGate (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀
            X)) (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X)
            (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
          (stateTpT_input (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑) (routeM₀_mem
              X)) (stateTpT_output (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
              (routeCur_tr X 𝐑) (routeM₀_mem X))
          (stateCupG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite))) ML P ((pw
              (eraseDecorated P') i (!fb)).dropLast).reverse
            (lastCur (pw (eraseDecorated P') i (!fb)))
        (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X)
          (innerPort (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) ((pw (eraseDecorated P') i
              (!fb)).dropLast).reverse
            (lastCur (pw (eraseDecorated P') i (!fb))))]) 1)
    (hDs : ∀ z g t, (((Dr z).selOf g (DecoLetter.dual t)).2 : ℕ) = ((Dr z).selOf g t).2)
    (hDlo : ∀ z x, (Dr z).lo x = (routeTD X 𝐑).lo x)
    (g : (Fin N → Fin qw) → ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
    (m : (Fin N → Fin qw) → Σ a : Fin ((routeTD X 𝐑).datum 𝐟 𝐜).letters, Fin (((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a))
    (e : (Fin N → Fin qw) → WEnvL ET Gl R₀w H' dl)
    (tk pk yk off : (Fin N → Fin qw) → ℕ)
    (st : (Fin N → Fin qw) → LiftSt H' ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
    (xs : (Fin N → Fin qw) → List (Tok ((routeTD X 𝐑).datum 𝐟 𝐜) × (H' × H')))
    (Or Ir : (Fin N → Fin qw) → ℕ → DecoSel ((routeTD X 𝐑).datum 𝐟 𝐜) ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
    (trLabel : ℕ)
    (hIr : ∀ z, Ir z (off z) = .ref i (g z) fb)
    (lens : (Fin N → Fin qw) → List ℕ)
    (vals : (Fin N → Fin qw) → List ((routeTD X 𝐑).datum 𝐟 𝐜).Perms)
    (Ks : (Fin N → Fin qw) → ℕ)
    (hctx : ∀ z, (e z).2.2.1.1.1 = (P', lens z, vals z))
    (hFits : ∀ z, DCtx.Fits (P', lens z, vals z) (Dr z))
    (hsl : ∀ z j, (e z).2.2.1.1.2.1.getD j emptySlots = wordSlots (Ks z) (Dr z) (P'.word j))
    (hks : ∀ z, 1 ≤ Ks z)
    (hrl : ∀ z, (e z).2.2.1.2.length = P'.length)
    (hnodes : ∀ z j, j < P'.length →
        ntAt (e z).2.2.1.1.2.2.1 j = sumTab Gl (wordSum (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) (Dr z)
            (P'.word j)))
    (hturns : ∀ z, otAt (e z).2.2.2.2.1 (off z) = (Or z (off z)).tokens)
    (hinputs : ∀ z, otAt (e z).2.2.2.2.2 (off z) = (Ir z (off z)).tokens)
    (hOr : ∀ z, NoDupRef (Or z (off z)))
    (hG : ∀ a N, N ∈ Gl → stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X) a N ∈ Gl)
    (hlast : ∀ a, a < P'.length → ∀ b, lastCur (pw (eraseDecorated P') a b) ∈ Gl)
    (hcl : ∀ N, N ∈ Gl → clP.run N = stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) N)
    (hcl0 : clP.run 0 = stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) 0)
    (htrP : ∀ a N, trProgram.run (a, N) = stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X) a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h)
    (hid : ∀ s' t c, idEP.run (s', t, c) = idE s' t c)
    (hGw : ∀ a N h, P.plw LB.wt (gateE a N h) ≤ WG)
    (hIw : ∀ s' t c, P.pew LB.wt (idE s' t c) ≤ WI)
    (hrd : ∀ a, ((routeTD X 𝐑).datum 𝐟 𝐜).readerCount a ≤ dl)
    (hslot : ∀ z, slotSel (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) (trW (stateTrT 𝛋 (routePerm
        X) (RouteCurTD X) (routeM₀ X)) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb)))))
        (selTurns hrd (DecoSel.den P' (Dr z) (Or z (off z)))) = [m z])
    {hq : ((routeTD X 𝐑).datum 𝐟 𝐜).slotWidth ≤ qw}
    (hCL : CL = RecordCodeLegs.ofSlots _ hq laws)
    (hD : PreservesRelation op Dz)
    {S' : CouponSignature R₀w.letters}
    (hpos : ∀ a, 0 < readers' a)
    (hmul : ∀ t a b, act' t (a * b) = act' t a * act' t b)
    (vσ : (z : Fin N → Fin qw) → (liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z) hunlo' hS' (hcons' z)).Sel)
    (s₁ t₁ : ℕ × Bool)
    (hin : ∀ z, Dz z → InputCT (R₀ := R₀w) P' (Dr z) trLabel (Or z) (Ir z) (.table trLabel s₁ t₁) (off z) 1 (vσ z).1)
    (u₁ : List (Fin R₀w.letters))
    (l₁ : H')
    (tu : (Fin N → Fin qw) → TSel readers')
    (htu : ∀ z, Dz z → (liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z)
        hunlo' hS' (hcons' z)).den (vσ z) = tu z)
    (hletU : ∀ z, Dz z → TSel.letters (tu z) = u₁)
    (hletT : ∀ z, Dz z → SelWord.letters (DecoSel.den P' (Dr z) (vσ z).1) = T'.word u₁ l₁)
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
    (htw : ∀ z, Dz z → (liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z)
        hunlo' hS' (hcons' z)).den (tdHoutL (laws := laws) T' readers' hreaders' un' hun' act' P' (Dr z) hunlo' hS'
        (hcons' z) I' lo₀ table₀ ws couponOut' (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X))
            (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X)) trLabel hrd couponOutL
        code' (Or z) (Ir z) (.table trLabel s₁ t₁) (yo z) (off z) ρo
        ((liftSelTyped T' readers' hreaders' un' hun' act' P' (Dr z) hunlo' hS' (hcons' z)).move 1 lo (vσ z))) = tw z)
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
                (TSel.orFirst hpos u₂ (tw z₃)) (TSel.letters_orFirst hpos u₂ _))) j)) :=
  transportStripRows_route_visit (TD := routeTD X 𝐑) (H := 𝐇) (s := routePerm X) (hTC := routeTypedCouponsOf
      X 𝐑) (f := 𝐟) (conj := 𝐜) (cur := RouteCurTD X) (m₀ := routeM₀ X) (hcs := routeCur_perm X 𝐑) (hct := routeCur_tr
      X 𝐑) (hm₀ := routeM₀_mem X) (mate := tablePerm_dual D DL DR C X.fixed X.finite) (I := I) (hI := hI) (laws :=
      laws) (CL := CL) (A := A) (act := act) (readers := readers) (hreaders := hreaders) (code := code) (hr := hr) (K
      := K) (ML := ML) (P := P) (D := Dz) (op := op) (un := un) (hun := hun) (hunlo := hunlo) (ET := ET) (LB := LB)
      (Gl := Gl) (dl := dl) (clP := clP) (trProgram := trProgram) (gateEP := gateEP) (idEP := idEP) (s₀ := s₀) (WG := WG) (WI :=
      WI) (P' := P') (Dr := Dr) (T' := T') (hreaders' := hreaders') (un' := un') (hun' := hun') (act' := act') (hunlo'
      := hunlo') (hS' := hS') (hcons' := hcons') (hA := hA) (hact1 := hact1) (hmal := hmal) (l := l) (i := i) (fb :=
      fb) (natural := natural) (hgateE := hgateE) (hidE := hidE) (hlF := hlF) (hcupY := hcupY) (hSB := hSB) (hDs :=
      hDs) (hDlo := hDlo) (g := g) (m := m) (e := e) (tk := tk) (pk := pk) (yk := yk) (off := off) (st := st) (xs :=
      xs) (Or := Or) (Ir := Ir) (trLabel := trLabel) (hIr := hIr) (lens := lens) (vals := vals) (Ks := Ks) (hctx :=
      hctx) (hFits := hFits) (hsl := hsl) (hks := hks) (hrl := hrl) (hnodes := hnodes) (hturns := hturns) (hinputs :=
      hinputs) (hOr := hOr) (hG := hG) (hlast := hlast) (hcl := hcl) (hcl0 := hcl0) (htrP := htrP) (hgate := hgate)
      (hid := hid) (hGw := hGw) (hIw := hIw) (hrd := hrd) (hslot := hslot) (hCL := hCL) (hD := hD) (hpos := hpos)
      (hmul := hmul) (vσ := vσ) (s₁ := s₁) (t₁ := t₁) (hin := hin) (u₁ := u₁) (l₁ := l₁) (tu := tu) (htu := htu)
      (hletU := hletU) (hletT := hletT) (hpu := hpu) (I' := I') (lo₀ := lo₀) (table₀ := table₀) (ws := ws) (couponOut'
      := couponOut') (couponOutL := couponOutL) (code' := code') (yo := yo) (ρo := ρo) (lo := lo) (u₂ := u₂) (l₂ :=
      l₂) (tw := tw) (htw := htw) (hletV := hletV) (hletO := hletO) (hpv := hpv) (hcanon := routeCurTD_canon X) (Y₀ :=
      (routeTableSide_transportGuard X he).choose) (hN₀ := routeTableSide_transport_cur X _ _ eT he _ _
      (routeTableSide_transportGuard X he).choose_spec.choose_spec.1) (hpw := hpwT.trans (congrArg (fun u : Word =>
        typedWordAt (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)) (routeDatumAt X 𝐑).lo
          (routeTypedLetter 𝛋.names (routePerm X)) u
          (leftLift (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).σ (u.map (routeDatumAt X 𝐑).lo) l))
        (routeTableSide_transportGuard X he).choose_spec.choose_spec.1))
      (hT := (routeTransportNodeT X I hI wsT P' a b eT he l hU i fb hpwT))
      (hFcup := fun N y => forced_stateCupG _ _ _ _ _ _ N y)
      (hY := (routeTransport_dropLast X I hI wsT P' a b eT he l hU i fb hpwT))

end Route

end SymPlGH.Record.Direct
