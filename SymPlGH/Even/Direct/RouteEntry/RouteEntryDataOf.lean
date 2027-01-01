module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleData
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryInputs
public import SymPlGH.Even.Direct.Route.RouteLiftedU

/-!
# The parts of the entry of the record of the text from the data of the entry on every ledger

Lemma 14.37, read in the labelled frame of Section 14.

On a ledger the programs and facts of an entry of the route (`RouteEntryLedger`) come from its data
(`RouteEntryLedgerData`): the lines, the tables, the programs of the leaves of the walk at the relift and their facts,
the domain with the vanishing of the marginal off it, at every tuple of the domain the data of an entry there
(`TDEntryTupleData`) with its root data (`TDEntryRootData`), and the data at the empty tuple. The leaf programs are
those of the walk at the relift (`tdLeafRP`, `tdLeafOPKR`, `islandColTD`, with the move `moveRtProgram`), so the facts at
every tuple of the domain are `TDEntryTupleData.tuple` (`RouteEntryLedger.ofData`). A finite set of nonzero factors
with such data on every ledger whose values contain them (`RouteEntryData`) gives the parts of the entry
(`RouteEntryParts.ofData`), at every entrance of every even datum (`routeEntryParts_every_of_data`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
/-- The untyped datum of the route read in the field of its letters. -/
local notation "R₀X" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
set_option quotPrecheck false in
/-- The letters of the typed names of the route at the lifts. -/
local notation "TX" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
set_option quotPrecheck false in
/-- The expansion of the compiled expressions of the route. -/
local notation "XX" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
/-- The lift group of the route. -/
local notation "HX" => Equiv.Perm (ClassVariant D DL DR C)
/-- The number of labels of the text of the route. -/
local notation "dX" => textLabelCount (routeTDatum X)
set_option quotPrecheck false in
/-- The readers of the typed letters of the route are those of their untyped letters. -/
local notation "HRX" => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
set_option quotPrecheck false in
set_option hygiene false in
/-- The word programs of the states with the readers at the cuts. -/
local notation "WSOF" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x)
set_option quotPrecheck false in
set_option hygiene false in
/-- The compressed expressions of the states with the readers at the cuts. -/
local notation "COF" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (st x)
set_option quotPrecheck false in
set_option hygiene false in
/-- The lifted record of the route. -/
local notation "RECOF" => fun E ℓ => routeLiftRecord (routeTD X (routeTyping X)) (routePerm X)
  (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X))) (routeReaders X) (HRX) 1 E ℓ

open Classical in
/-- **The data of an entry of the route on one ledger** (Lemmas 14.36 and 14.37): the lines, the tables of the
ledger, the typed letters and the twists of the lifts, the programs of the leaves of the walk at the relift with the
coupons, the tables and the handles they compute, the programs of the environment, of the domain and of the test of
the carried positions (`zstarProgram`), the vanishing of the marginal of the lifted record off the domain and off the
carried positions (`off`, `offZ`), at every tuple of the domain whose positions are carried the data of an entry
there (`TDEntryTupleData`) with its root data (`TDEntryRootData`), at the states `st`.
-/
structure RouteEntryLedgerDataAt (RT : RecordDatum (routeLetters X).K) [RT.PrincipalReaders] (laws : RT.Laws)
    (T : LiftedLetters RT (R₀X).letters (HX)) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = (routeReaders X) a)
    (recOf : ∀ E : OExpr (R₀X).signature [] [],
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms (routeReaders X) E → (routeLetters X).K.K)
    (st : Input D → MacroState) (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)]
    (k : ℕ) (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ) : Type 1 where
  (M : MoritaLines RT laws)
  (hsize : ∀ b, 0 < M.size b)
  (Tb : EvenTables M hsize (ScalarLedger Γ k) val)
  (Gl : List ℕ)
  (un : Fin RT.letters → Fin (R₀X).letters)
  (hun : ∀ x, RT.readerCount x = (routeReaders X) (un x))
  (act : (HX) → RT.Perms → RT.Perms)
  (xl : Letter → Fin (R₀X).letters)
  (tl : Letter → (HX) → Letter)
  (loT : Letter → Fin RT.letters)
  (Am : (HX) → Matrix RT.Reg RT.Reg (routeLetters X).K.K)
  (τ : (HX) → Equiv.Perm (Σ s, Fin (RT.slots s)))
  (hτ : SlotTwist T Am act (routeReaders X) hreaders τ)
  (hcount : ∀ a, (R₀X).readerCount (un a) = RT.readerCount a)
  (hunlo : ∀ l a, un (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (xl x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (xl x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (xl (dualLetter x)) = (T.σ (xl x))⁻¹)
  (hS : T.ActsOnSorts (routeReaders X) hreaders act)
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding
    permsBits swBits)
    (colBits Tb (EvenProg.scalarLedgerOps Γ k)))
  (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (EvenProg.eBits Tb (EvenProg.scalarLedgerOps Γ k)))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin
    M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb (EvenProg.scalarLedgerOps Γ k)))
  (Pt : ProbeTables M hsize (ScalarLedger Γ k) val)
  (Rd : ReadTables Pt Tb)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB permsBits)) (EvenProg.plBits Pt
      (EvenProg.scalarLedgerOps Γ k)))
  (idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms
    × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (EvenProg.peBits Pt
      (EvenProg.scalarLedgerOps Γ k)))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a))
  (WG WI : ℕ)
  (trLabel : ℕ)
  (letProgram : Program (((HX) × RT.Perms × (HX)) × (Σ a : Fin (R₀X).letters, Fin ((routeReaders X) a))) (Fin
    M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits (HX)) (prodBitEncoding permsBits (liftBits (HX))))
      (idColLetterBits (routeReaders X))) (colBits Tb (EvenProg.scalarLedgerOps Γ k)))
  (emptyP : Program ((HX) × RT.Perms × (HX)) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits (HX)) (prodBitEncoding permsBits (liftBits (HX)))) (colBits Tb
      (EvenProg.scalarLedgerOps Γ k)))
  (LKi : ℕ)
  (occTP : Program (ℕ × Option (Fin (textLabelCount RT)) × (HX) × RT.Perms × (HX) × List (Σ a : Fin (R₀X).letters, Fin
    ((routeReaders X) a)))
    ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin (R₀X).letters, Fin ((routeReaders X) a))) (occKeyLBits RT
      (R₀X).letters (routeReaders X) (textLabelCount RT))
    (prodBitEncoding (colBits Tb (EvenProg.scalarLedgerOps Γ k)) (listBitEncoding (slotLBits (R₀X).letters
      (routeReaders X)))))
  (mI : ℕ)
  (rdP : Program (WEnvL Tb Gl (R₀X) (HX) (textLabelCount RT) × WFrame (LiftSt (HX) RT.Perms) (List (Tok RT × ((HX) ×
    (HX)))))
    (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) (HX) (textLabelCount RT)) (wgFrBits
      (liftStBits
      RT (HX)) (aToksBits RT (HX)))) (colBits Tb (EvenProg.scalarLedgerOps Γ k)))
  (rdOP : Program (WEnvL Tb Gl (R₀X) (HX) (textLabelCount RT) × WFrame (LiftSt (HX) RT.Perms) (List (Tok RT × ((HX) ×
    (HX)))))
    (List (Tok RT × ((HX) × (HX))))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) (HX) (textLabelCount RT)) (wgFrBits
      (liftStBits
      RT (HX)) (aToksBits RT (HX)))) (aToksBits RT (HX)))
  (islP : Program (WEnvL Tb Gl (R₀X) (HX) (textLabelCount RT) × (WFrame (LiftSt (HX) RT.Perms) (List (Tok RT × ((HX) ×
    (HX)))) ×
      List (Tok RT × ((HX) × (HX))))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) (HX) (textLabelCount RT)) (prodBitEncoding
      (wgFrBits
      (liftStBits RT (HX)) (aToksBits RT (HX)))
      (aToksBits RT (HX)))) (colBits Tb (EvenProg.scalarLedgerOps Γ k)))
  (rtP : Program (WEnvL Tb Gl (R₀X) (HX) (textLabelCount RT) × WFrame (LiftSt (HX) RT.Perms) (List (Tok RT × ((HX) ×
    (HX)))))
    (WEnvL Tb Gl (R₀X) (HX) (textLabelCount RT) × WFrame (LiftSt (HX) RT.Perms) (List (Tok RT × ((HX) ×
      (HX)))))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) (HX) (textLabelCount RT)) (wgFrBits
      (liftStBits
      RT (HX)) (aToksBits RT (HX))))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) (HX) (textLabelCount RT)) (wgFrBits
      (liftStBits
      RT (HX)) (aToksBits RT (HX)))))
  (tabOP : Program (WEnvL Tb Gl (R₀X) (HX) (textLabelCount RT) × WFrame (LiftSt (HX) RT.Perms) (List (Tok RT × ((HX) ×
    (HX)))))
    (List (Tok RT × ((HX) × (HX))))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) (HX) (textLabelCount RT)) (wgFrBits
      (liftStBits
      RT (HX)) (aToksBits RT (HX)))) (aToksBits RT (HX)))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin (R₀X).signature.coupons → Bool)
  (envInP : Program (Input D × List (Fin (textLabelCount RT))) (((CExpr (R₀X).signature × DecoProgram) × List (Fin
    (textLabelCount RT))) ×
    EvenProg.TDBase Tb Gl)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))) (EvenProg.envLInBits Tb
      (EvenProg.scalarLedgerOps Γ k) Gl (R₀ := (R₀X)) (d := (textLabelCount RT))))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((XX).letterOf x).val)
  (d₀ : ℕ)
  (code₀ : (R₀X).Perms ↪ Fin d₀)
  (mat : ∀ k, Matrix (WordIdx T.dim ((R₀X).signature.output k)) (WordIdx T.dim ((R₀X).signature.input k))
    (routeLetters X).K.K)
  (Im : T.CouponImage mat)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord
    RT)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ)
  (hr : ∀ a, RT.readerCount a ≤ (textLabelCount RT))
  (stripL : ℕ → Bool)
  (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin
    M.blocks → Pt.Entry)
  (leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry)
  (letE : (HX) → RT.Perms → (HX) → (Σ a : Fin (R₀X).letters, Fin ((routeReaders X) a)) → Fin M.blocks →
    Tb.Entry)
  (emptyE : (HX) → RT.Perms → (HX) → Fin M.blocks → Tb.Entry)
  (lo' : Letter → Fin RT.letters)
  (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a))
  (WL : WordLines M)
  (Aw : (HX) → Matrix RT.Reg RT.Reg (routeLetters X).K.K)
  (closeL localL leafL : ℕ → Bool)
  (KT Cw ew : ℕ)
  (c₀ : Fin M.blocks)
  (hrL : ∀ a, (routeReaders X) a ≤ (textLabelCount RT))
  (domP : Program (Input D × List (Fin (textLabelCount RT))) Bool (prodBitEncoding (InputBits D) (listBitEncoding
    (finBitEncoding
    (textLabelCount RT)))) BB)
  (zstarProgram : Program (Input D × List (Fin (textLabelCount RT))) Bool (prodBitEncoding (InputBits D) (listBitEncoding
    (finBitEncoding
    (textLabelCount RT)))) BB)
  (off : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ},
    CExpr.expandVars (XX) (WSOF x) (COF x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (textLabelCount RT),
      domP.run (x, List.ofFn z) = false →
        Finset.sum (@Finset.univ _ (Expr.labelsFintype (G := RT.Perms) (routeReaders X) E)) (fun ℓ =>
          if Agrees (textLabelCode RT) hrL E ℓ ps (List.ofFn z) then recOf E ℓ else 0) = 0)
  (offZ : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ},
    CExpr.expandVars (XX) (WSOF x) (COF x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (textLabelCount RT),
      domP.run (x, List.ofFn z) = true → zstarProgram.run (x, List.ofFn z) = false →
        Finset.sum (@Finset.univ _ (Expr.labelsFintype (G := RT.Perms) (routeReaders X) E)) (fun ℓ =>
          if Agrees (textLabelCode RT) hrL E ℓ ps (List.ofFn z) then recOf E ℓ else 0) = 0)
  (tup : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ},
    CExpr.expandVars (XX) (WSOF x) (COF x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (textLabelCount RT),
      domP.run (x, List.ofFn z) = true →
        TDEntryTupleData (RT := RT) (laws := laws) (M := M) (hsize := hsize)
          (val := val) Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) (HX) (textLabelCount RT) T (routeReaders X) hreaders
            un hun act
          xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI
          trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP islandTokProgram carriesC (InputBits D) envInP
          (routeDatumAt X (routeTyping X)).lo (routeDatumAt X (routeTyping X)).lo_dual_datum (routeRail X)
          (routeTableSide X).table letterP letter_run (textLabelCode RT) code₀ Im couponOut cl tr hr
          stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL KT Cw ew hrL
          (WSOF) (COF) x (List.ofFn z))
  (root : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (XX) (WSOF x) (COF x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin (textLabelCount RT))
      (hd : domP.run (x, List.ofFn z) = true) (_ : zstarProgram.run (x, List.ofFn z) = true),
        TDEntryRootData (RT := RT) (laws := laws) (M := M) (hsize := hsize)
          (val := val) Tb (EvenProg.scalarLedgerOps Γ k) Gl (R₀X) (HX) (textLabelCount RT) T (routeReaders X) hreaders
            un hun act
          xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI
          trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP islandTokProgram carriesC (InputBits D) envInP
          (routeDatumAt X (routeTyping X)).lo (routeDatumAt X (routeTyping X)).lo_dual_datum (routeRail X)
          (routeTableSide X).table letterP letter_run (textLabelCode RT) code₀ Im couponOut cl tr hr
          stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL KT Cw ew c₀ hrL
          (WSOF) (COF) x z (recOf E) (tup x hE z hd))

/-- **The data of an entry of the route on one ledger** at the typed datum of the route, its laws, the typed letters
of its lifts, their readers and the lifted record of the route (`RouteEntryLedgerDataAt`). -/
abbrev RouteEntryLedgerData (st : Input D → MacroState) (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)]
    (k : ℕ) (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ) : Type 1 :=
  RouteEntryLedgerDataAt X (routeTDatum X) (routeTD_laws X (routeTyping X)) (TX) (HRX) (RECOF) st Γ k val

variable {X}

/-- **The programs and facts of an entry of the route on a ledger from its data** (Lemmas 14.36 and 14.37): the leaf
programs of the walk at the relift (`tdLeafRP`, `tdLeafOPKR`, `islandColTD`, the move `moveRtProgram`), the domain and the
test of the carried positions with the vanishing off them, and on them the facts of the entry at every tuple from
its data and its root data (`TDEntryTupleData.tuple`). -/
def RouteEntryLedger.ofData {st : Input D → MacroState} {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)]
    {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LD : RouteEntryLedgerData X st Γ k val) :
    RouteEntryLedger X st Γ k val where
  M := LD.M
  hsize := LD.hsize
  Tb := LD.Tb
  Gl := LD.Gl
  un := LD.un
  hun := LD.hun
  act := LD.act
  leafRP := _
  leafOP := _
  islandColP := _
  islandTokProgram := LD.islandTokProgram
  carriesC := LD.carriesC
  envInP := LD.envInP
  domP := LD.domP
  zstarProgram := LD.zstarProgram
  letterP := LD.letterP
  letter_run := LD.letter_run
  d₀ := LD.d₀
  code₀ := LD.code₀
  mvProgram := _
  Cw := LD.Cw
  ew := LD.ew
  c₀ := LD.c₀
  hrL := LD.hrL
  ledger :=
    { off := LD.off
      offZ := LD.offZ
      on := fun x {_E} {_ps} hE z hd hz =>
        ⟨TDEntryTupleData.tuple (couponLetters := LD.couponLetters) (Dt := LD.tup x hE z hd)
          (Dr := LD.root x hE z hd hz) ..⟩ }

variable (X)

/-- **The data of the entry of the record of the text at the states of the inputs** (Lemma 14.37):
a finite set of nonzero factors of the record field, and on every ledger whose values contain them the data of an
entry on that ledger (`RouteEntryLedgerData`). -/
structure RouteEntryData (st : Input D → MacroState) : Type 1 where
  F : Set (routeLetters X).K.K
  hF : F.Finite
  h0 : (0 : (routeLetters X).K.K) ∉ F
  ledger : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ),
    (∀ c ∈ F, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) → RouteEntryLedgerData X st Γ k val

variable {X}

/-- **The data of the entry give its parts** (`RouteEntryLedger.ofData` on every covering ledger). -/
def RouteEntryParts.ofData {st : Input D → MacroState} (Dd : RouteEntryData X st) : RouteEntryParts X st where
  F := Dd.F
  hF := Dd.hF
  h0 := Dd.h0
  ledger := fun Γ _ _ k val hcov => RouteEntryLedger.ofData (Dd.ledger Γ k val hcov)

end Route

section Entrance

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

/-- **The data of the entry of the record of the text at the entrance of an even datum**
(Lemma 14.37): `RouteEntryData` at the route of the entrance, at the respelled final states of the replay of the design
of the route, the cyclic presentation read at its tag period (`EvenRouteEntrance.st`). -/
def EvenRouteEntrance.EntryData (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Type 1 :=
  haveI : Nonempty (Fin q) := E.nonempty
  RouteEntryData E.X (E.st raw)

/-- **The data of the entry give its parts** at the entrance of an even datum (`RouteEntryParts.ofData`). -/
def EvenRouteEntrance.entryPartsOfData (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    (Dd : E.EntryData raw) : E.EntryParts raw :=
  haveI : Nonempty (Fin q) := E.nonempty
  RouteEntryParts.ofData Dd

end Entrance

/-- **The parts of the entry of the record of the text at every entrance of every even datum from its data there**
(Lemma 14.37): the statement `RouteEntryPartsEvery`. -/
theorem routeEntryParts_every_of_data
    (data : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, Nonempty (E.EntryData raw)) :
    ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, Nonempty (E.EntryParts raw) :=
  fun C hev raw hroots E => (data C hev raw hroots E).map (E.entryPartsOfData raw)

end SymPlGH.Record.Direct
