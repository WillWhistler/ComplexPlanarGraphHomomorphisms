module

public import SymPlGH.Even.Direct.Route.RouteBentVisit
public import SymPlGH.Even.Direct.Route.RouteTransportNodes
public import SymPlGH.Even.Direct.Route.RouteBentStrip
public import SymPlGH.Even.Direct.Route.RouteOpenInputs

/-!
# The probe entry of the bent transport of a transport visit of the route represents the row of its bent strip

For Lemma 14.36: the direction fibres at a column are the fibres of the map sending a tuple to the representative of
the direction there; with Lemmas 14.13 and 14.37, at the lifts of the letters (Lemma 14.24).

At the typed datum of the route the transport entries are guarded words `Y N` of old letters and a bank current
(`routeTableSide_transportGuard`, `routeTableSide_transport_cur`), whose typed images at a key with the typed source
port word are transport nodes (`routeTransportNodeT`), their travelling letters typed old letters
(`routeTransport_dropLast`). The cups of the gates of the states are forced (`forced_stateCupG`). So at a transport
visit of the walk at the lifts, the probe entry of the bent transport on its bridged frames represents the row of its
bent strip at every reached column and every tuple of the domain (`tbStripEntry_represents_route`, from
`transportStripRows_route_visit`): the premise `hent` of `routeDirSeg_lab_stripDir`.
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

/-- **The travelling letters of a transport node of the route are typed old letters** (Lemma 14.37): all but the last
letter of the port word of its key (`routeTransportNodeT`). -/
theorem routeTransport_dropLast
    (I : (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (routeTypedCouponsOf X 𝐑)) (ws : WordProgram) (P' : DecoProgram)
    (a b : ℕ × Bool)
    (eT : OExpr (𝐓₀).signature ((portWordAt ws a).map (routeDatumAt X 𝐑).lo)
      ((portWordAt ws b).map (routeDatumAt X 𝐑).lo))
    (he : (routeTableSide X).table (routeTable X 𝐑).transportLabel (portWordAt ws a) (portWordAt ws b) = some eT)
    (l : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).σ eT)
    (i : ℕ) (fb : Bool)
    (hpwT : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X))
      (routeDatumAt X 𝐑).lo (routeTypedLetter 𝛋.names (routePerm X)) (portWordAt ws a)
        (leftLift (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).σ ((portWordAt ws a).map (routeDatumAt X 𝐑).lo) l)) :
    ∀ y ∈ (pw (eraseDecorated P') i (!fb)).dropLast, RouteTransportQ X y := by
  obtain ⟨Y', N', hp', hQ, -⟩ := routeTransportNodeT X I hI ws P' a b eT he l hU i fb hpwT
  rw [hp', List.dropLast_concat]
  exact hQ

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

end Route

end SymPlGH.Record.Direct
