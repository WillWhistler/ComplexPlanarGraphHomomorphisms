module

public import SymPlGH.Even.Direct.Route.RouteTransportVisitLines
public import SymPlGH.Even.Direct.Route.RouteTrTupleFacts
public import SymPlGH.Even.Direct.Route.RouteTransportRowsChange
public import SymPlGH.Even.Direct.Route.RouteTransportVisitIff
public import SymPlGH.Even.Direct.Route.RouteTrRows

/-!
# The rows of the bent strip of a transport visit are good rows

Section 14, Lemmas 14.36 and 14.37 in the case of a string passing a node, at the lifts of the letters.

From the visit and the selections of a transport visit at the tuples of the domain (`RouteTrTupleFacts`), the facts
of the environment and the laws of the tables, the rows of the bent strip with strip entries agreeing with the probe
entries of the bent transport on the domain are good rows (`RouteTrTupleFacts.good`): the label of the directions is
defined exactly at the reached columns on the domain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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

variable {X P Dz op ET LB Gl dl clP trProgram gateEP idEP s₀ WG WI P' Dr
  T' hreaders' un' hun' act' hunlo' hS' hcons' fr trLabel hrd hpos} in
include hI hunlo hunlo' readers hreaders code hr K hun un in
/-- **The rows of the bent strip of a transport visit are good rows** (Lemmas 14.36 and 14.37): the rows of
`RouteTrTupleFacts.rows`, with strip entries `ent'` agreeing with the probe entries of the bent transport on the bridged
frames on the domain (`TransportStripRows.changeEntries`); the label of the directions is defined exactly at the
reached columns on the domain (`TransportStripRows.stripDir_transportVisit_ne_last_iff`). -/
theorem RouteTrTupleFacts.good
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
    (ent' : Fin (routeML X).blocks → (Fin N → Fin qw) → P.Entry)
    (hent : ∀ col z, Dz z → ent' col z = (tbStripEntryP ET LB Gl dl P clP trProgram gateEP idEP s₀ WG WI col).run
      ((wBridgeProgram ET LB Gl R₀w dl (wTrTokProgram ET LB Gl R₀w dl trLabel)).run (e z, fr z))) :
    ∃ xr, TrRowsGood (routeTD X 𝐑) 𝐟 𝐜 (routePerm X) (routeTD_laws X 𝐑) CL (routeDatumAt X 𝐑) A act readers hreaders
      code hr K (routeMLs X) P Dz op lift
      (fun col => (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).Reached (routeML X) lift col) ent' xr := by
  let R := RouteTrTupleFacts.rows
    (X := X) (I := I) (hI := hI) (CL := CL) (A := A) (act := act)
    (readers := readers) (hreaders := hreaders) (code := code) (hr := hr) (K := K) (P := P)
    (Dz := Dz) (op := op) (un := un) (hun := hun) (hunlo := hunlo) (ET := ET)
    (LB := LB) (Gl := Gl) (dl := dl) (clP := clP) (trProgram := trProgram) (gateEP := gateEP)
    (idEP := idEP) (s₀ := s₀) (WG := WG) (WI := WI) (P' := P') (Dr := Dr)
    (T' := T') (hreaders' := hreaders') (un' := un') (hun' := hun') (act' := act') (hunlo' := hunlo')
    (hS' := hS') (hcons' := hcons') (e := e) (fr := fr) (trLabel := trLabel) (hrd := hrd)
    (hpos := hpos) (F := F) (hA := hA) (hact1 := hact1) (hmal := hmal) (hcovG := hcovG)
    (hcovI := hcovI) (hprowB := hprowB) (lens := lens) (vals := vals) (Ks := Ks) (hctx := hctx)
    (hFits := hFits) (hsl := hsl) (hks := hks) (hrl := hrl) (hnodes := hnodes) (hturns := hturns)
    (hinputs := hinputs) (hOr := hOr) (hG := hG) (hlast := hlast) (hcl := hcl) (hcl0 := hcl0)
    (htrP := htrP) (hgate := hgate) (hid := hid) (hGw := hGw) (hIw := hIw) (hCL := hCL)
    (hD := hD) (hmul := hmul)
  have hpw := routeTransport_hpw_of_shape (R₀ := 𝐓₀) (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)) (routeDatumAt X 𝐑).lo
    (routeTypedLetter 𝛋.names (routePerm X)) F.wsT P' (routeTable X 𝐑).transportLabel F.isStrip
    (F.Ir F.z₀) F.hsh (F.hIr F.z₀ F.hz₀)
  have hT := routeTransportNodeT X I hI F.wsT P' F.a F.b F.eT F.he F.l F.hU F.i F.fb hpw
  have hF := forced_routeStripNest (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
      (routeCur_tr X 𝐑) (routeM₀_mem X) (tablePerm_dual D DL DR C X.fixed X.finite)
    (fun N y => forced_stateCupG _ _ _ _ _ _ N y) (routeTransportRows_natural X) _ (lastCur (pw
        (eraseDecorated P') F.i (!F.fb)))
    (routeTransport_dropLast X I hI F.wsT P' F.a F.b F.eT F.he F.l F.hU F.i F.fb hpw)

  rw [← F.hl]
  let b := transportGoodAt Dz F.z₀
  have hb (z : Fin N → Fin qw) : Dz (b z) := transportGoodAt_mem F.hz₀ z
  let R' := R.changeEntries (ent' := ent') (by
    intro col z _ hz
    rw [hent col z hz]
    let E := fun y => (tbStripEntryP ET LB Gl dl P clP trProgram gateEP idEP s₀ WG WI col).run
          ((wBridgeProgram ET LB Gl R₀w dl (wTrTokProgram ET LB Gl R₀w dl trLabel)).run (e y, fr y))
    exact congrArg E (transportGoodAt_eq F.z₀ hz).symm)
  refine ⟨_, ⟨R'⟩, ?_⟩
  intro col z hz
  exact TransportStripRows.stripDir_transportVisit_ne_last_iff (routeTD X 𝐑) 𝐇 (routePerm X)
      (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite)
    (routeTD_rangeSection X 𝐑) (routeLetters X).star_emb (routeTD_laws X 𝐑) (routeCur_perm X 𝐑) (routeCur_tr X 𝐑)
        (routeM₀_mem X) (routeMLs X) P
    (fun a => a.1 ∈ (routeTable X 𝐑).oldLetters)
    (routeTD_stateTp_natT X 𝐑) (routeTD_stateTp_codeT X 𝐑) (routeTD_stateTp_unitT X 𝐑)
    (routeTD_stateLoT_far_isLine (routeML X) (routeML_isLine X) (routePerm X) (stateTrT 𝛋 (routePerm X)
        (RouteCurTD X) (routeM₀ X)))
    (routeTD_stateLoT_isLine (routeML X) (routeML_isLine X) (routePerm X))
    (routeML_row X) (routeTD_stateCl_isLine (routeML X) (routeML_isLine X) (routePerm X)) P' F.i F.fb hT
    (routeTransport_dropLast X I hI F.wsT P' F.a F.b F.eT F.he F.l F.hU F.i F.fb hpw) hF
    (fun t => Dr (b t)) (fun t => F.hDs (b t) (hb t)) (fun t => F.hDlo (b t) (hb t))
    (fun t => F.g (b t)) (fun t => F.m (b t)) (fun t => fst_of_slotSel_eq (F.hslot (b t) (hb t)))
    R' col z hz

end Route

end SymPlGH.Record.Direct
