module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreHW
public import SymPlGH.Even.Direct.RouteStrip.RouteStripCover
public import SymPlGH.Even.Direct.RouteStrip.RouteStripDiagFits
public import SymPlGH.Evaluation.Odd.Record.Core.CoreNativeRestrict
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafHW
public import SymPlGH.Even.Direct.Core.CoreWalkMapSig
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessSmall
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The word tables and the native facts of an island core at the route, on the datum without mirrors

Lemma 14.36 (at a word subdivision), Lemma 14.32, read at the datum of the typed names of the route (Section 14).

The word tables and the native facts of an island core are proved at the walk over the datum with mirrors
(`routeCoreLeaf_HW_Hn`). A walk of a core over the datum of the route is carried into the datum with mirrors along the
embedding of its coupon types (`CoreWalk.mapSig`, `CoreEval.mapSig`), and the word tables and the native facts pass back
(`CoreSegWordTables.of_mapSig`, `CoreNative.of_mapSig`): `routeCoreLeaf_HW_Hn_mapSig`. The carrying of positions at the
  mirrors is read off the datum by `mirrorCarries`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Carries

/-- **The carrying of positions at the coupons of the datum with mirrors read from the datum**: the value at a kept
coupon type, `false` at a mirror. -/
def mirrorCarries {L' : ExactFieldPresentation} (R : RecordDatum L') (carries : Fin R.signature.coupons → Bool) :
    Fin R.withMirrors.signature.coupons → Bool := fun k =>
  @dite _ (∃ j, R.embedIdx j = k) (Classical.propDecidable _) (fun h => carries h.choose) (fun _ => false)

theorem mirrorCarries_embedIdx {L' : ExactFieldPresentation} (R : RecordDatum L')
    (carries : Fin R.signature.coupons → Bool) (j : Fin R.signature.coupons) :
    mirrorCarries R carries (R.embedIdx j) = carries j := by
  unfold mirrorCarries
  split
  · rename_i h
    exact congrArg carries (embedIdx_injective R h.choose_spec)
  · rename_i h
    exact absurd ⟨j, rfl⟩ h

/-- The facts of the pair test at a root hold at an equal root. -/
theorem CoreNative.congr_root {L' : ExactFieldPresentation} {R : RecordDatum L'} {laws : R.Laws}
    {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L'.Kˣ}
    {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
    {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
    {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {ok : H → Fin M.blocks → Prop}
    {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool} {carries : Fin S.coupons → Bool}
    {op : Fin q → Fin q → Fin q → Fin q} {nC : ℕ} {cls : H → Fin M.blocks → Option (Fin nC)}
    {colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop} {u u' : CoreVisit.Of Wk} (h : u = u')
    (Hn : CoreNative Wk Ev ok D localL stripL leafL carries op cls colMap dg u) :
    CoreNative Wk Ev ok D localL stripL leafL carries op cls colMap dg u' :=
  h ▸ Hn

end Carries

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open scoped Notation.𝔗 Notation.𝔏 Notation.𝔘 Notation.𝔛 Notation.𝔞 Notation.𝔊

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))

variable (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
  (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
  (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)

open scoped Notation.𝔎 Notation.𝔱 Notation.𝔙

variable {Ctx : Type} {bits : BitEncoding Ctx} (arity : Ctx → ℕ) (stP : Program Ctx MacroState bits macroStateBits)
  (cutsP : Program Ctx (List (ℕ × ℕ)) bits (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (KDP : Program Ctx (List (Fin ((routeTDatum X).letters + 1))) bits (kindListBits (routeTDatum X).letters))
  (S : Ctx → SharedPositions 𝔘)

variable (st : Ctx → MacroState) (mk : Ctx → StartMarks)
  (letterCup : ∀ a : Letter, OExpr (𝔘).signature [] [(𝔛).letterOf a, (𝔛).letterOf (dualLetter a)])

open scoped Notation.𝔴 Notation.𝔠

variable (PP : Program Ctx DecoProgram bits decoProgramBits)

variable (MKP : Program Ctx (List ((ℕ × ℕ) × ℕ)) bits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (WP : Program Ctx (List GroupWordNode) bits (listBitEncoding EvenProg.gwBits))

variable (hpos₀ : ∀ a, 0 < (𝔘).readerCount a) (hMK : ∀ x, MKP.run x = (mk x).1)
  (hWP : ∀ x, WP.run x = (S x).words)

variable {r : ℕ} (hrS : Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r)
  [Fintype 𝔊] (hrG : Fintype.card 𝔊 ≤ r) (dflt : Fin r)

open scoped Notation.𝔚 Notation.𝔭_routeCore Notation.𝔡

variable (e₀ : Ctx → OExpr (𝔘).signature [] []) (ps : Ctx → List ℕ)
  (hE : ∀ x, CExpr.expandVars 𝔛 (𝔴 x) (𝔠 x) = some (⟨[], [], e₀ x⟩, ps x))

variable (K F : LabelSegment bits (routeTDatum X).slotWidth r arity)
  (Dom : (x : Ctx) → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)

open scoped Notation.𝔇_routeCore


set_option hygiene false in
/-- The untyped datum of the route with mirrors. -/
local notation "𝔐" => ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)).withMirrors


set_option hygiene false in
/-- The walk of the core with its coupons mapped into the datum with mirrors. -/
local notation "𝕎𝕜" => CoreWalk.mapSig (𝔘).embedIdx WkS

set_option hygiene false in
/-- The probe evaluator of the core with its coupons mapped. -/
local notation "𝔼𝕧" => CoreEval.mapSig (𝔘).embedIdx EvS

set_option hygiene false in
/-- The root of the core with its coupons mapped. -/
local notation "𝕡₀" => coreAtMapSig p₀S

set_option hygiene false in
/-- The visit of the root of the walk of the text with its coupons mapped. -/
local notation "𝕧₀" => CoreVisit.mapSig (𝔘).embedIdx WkS v₀S

set_option hygiene false in
/-- The closure of the core with its coupons mapped. -/
local notation "𝕔𝕝" => CExpr.mapSig (𝔘).embedIdx clS

set_option hygiene false in
/-- The enlarged root of the core with its coupons mapped. -/
local notation "𝕌" => CExpr.mapSig (𝔘).embedIdx US

set_option hygiene false in
/-- The column map of the word subdivisions of a core at the route, at the length of the right outer word. -/
local notation "𝔰" => stripColMap (M := M) (routePerm X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (𝕎𝕜) id (fun w => coreStripLen (𝕎𝕜).ws w.row.node)

set_option hygiene false in
/-- The diagonal of the word subdivisions of a core at the route, at the length of the right outer word. -/
local notation "𝔡𝔤" => stripDiag (routePerm X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (𝕎𝕜) id
  (fun w => coreStripLen (𝕎𝕜).ws w.row.node)

set_option hygiene false in
/-- The rows of a visit of a core at the route. -/
local notation "𝔯" => RouteVisitRows (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) CL (routeDatumAt X (routeTyping X))
  (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  code hrc 𝔎 ML (𝕎𝕜) (𝔼𝕧) ok (Dom x) op id

set_option hygiene false in
/-- The rows of a word subdivision of a core at the route and of its child. -/
local notation "𝔖" => RouteStripRows (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) CL (routeDatumAt X (routeTyping X))
  (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  code hrc 𝔎 ML (𝕎𝕜) (𝔼𝕧) ok (Dom x) op id far dualL nextPort gate couponOutL good (fun w => coreStripLen (𝕎𝕜).ws
    w.row.node)

end Route

end SymPlGH.Record.Direct
