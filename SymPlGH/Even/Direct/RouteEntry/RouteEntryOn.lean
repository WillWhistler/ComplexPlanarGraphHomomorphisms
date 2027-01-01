module

public import SymPlGH.Even.Direct.TD.TDEntryRun
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTD
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryRecord

/-!
# The entry of the labelled record at the route

Lemmas 14.34, 14.36 and 14.37, at the lifts of the letters
(Section 14). The program of an entry at the typed datum (`tdEntryP`) has, at a tuple of its domain, the
marginal of the record of the text at the listed coordinates as its value (`tdEntryP_value_on`): its run there is the
root entry of the evaluator at the lifts (`tdEntryP_run_td`, under the facts of the walk at the lifts at that tuple),
and that root entry reads the record (`entry_value_at`, under the facts of the evaluator at that tuple). Off its domain
it returns no entry, where the record vanishes (`tdEntryP_value_off`). So an entry program with
these values has the record of the route at every tuple of the variables of the text, read
through a ledger embedding (`routeEntry_of_values`), and entry programs with these values on every ledger whose
values contain given factors give the entry of the record on every S-unit ledger embedding containing them
(`routeEntryOn_of_ledgerValues`, Lemma 14.37).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB lensOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits NoDupRef SmallToks ntok occKeyLBits slotLBits idColLetterBits)
open SymPlGH.Evaluation.Summation (marginal)
open scoped BigOperators

/-! ## The value of the entry program at the typed datum -/

section Value

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (EvenProg.eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb LB))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB permsBits)) (EvenProg.plBits Pt LB))
  (idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (EvenProg.peBits Pt LB))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (WG WI : ℕ) (trLabel : ℕ)
  (letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin R₀.letters, Fin (readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits readers)) (colBits Tb LB))
  (emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB)) (LKi : ℕ)
  (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
    ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
    (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
  (rdP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (colBits Tb LB))
  (rdOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
  (islP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (domP : Program (I × List (Fin d)) Bool (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) BB)
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀) (P₀ : DecoProgram)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (hr : ∀ a, RT.readerCount a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  {carries : Fin RT.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry}
  {letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry}
  {gateE : Letter → ℕ → RT.Perms → Pt.LEntry}
  {idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry}
  {vals : List RT.Perms} {Ks : ℕ} {leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry}
  {letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry}
  {emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry}

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "INP" => EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)
local notation "IP" => EvenProg.inPC T X (eraseDecorated P₀)
local notation "OP" => EvenProg.outPC T X (eraseDecorated P₀)
local notation "HOUT" => tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀
  (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code Or Ir
local notation "ENTRY" => tdEntryP Tb LB Gl R₀ H d T readers hreaders un hun act
  (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI
    trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveATokSP T readers hreaders un hun act) (projectSecond _ _))
  (tdLeafOP Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel occTP mI rdOP (projectSecond _ _))
  (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveATokSP T readers hreaders un
    hun act))
    islandTokProgram carriesC (moveATokSP T
    readers hreaders un hun act) eI envInP
  domP X letterP letter_run code code₀

end Value

/-! ## The record of the route from the values of an entry -/

section Route

open SymPlGH.UnitEquation (ScalarLedger scalarLedgerBits)
open SymPlGH.Problem.CaiChen (RecordEntryQuery recordEntryQueryBits)
open SymPlGH.TwoSorted (probeCoordinateValue)

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  [StarRing L.K] {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)
  (laws : (TD.datum f conj).Laws) (C : EvenDatumCore K' e names dimOf) {G : Type} [Fintype G]
  (Pi : Equiv.Perm V → G → Matrix ((TD.datum f conj).Reg × (TD.datum f conj).Reg)
    ((TD.datum f conj).Reg × (TD.datum f conj).Reg) L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {labels : ℕ} (code : G ↪ Fin labels) (T : ReplayTable L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (NT : NodeTables (C.datum f conj).signature) (cutsOf : MacroState → List (ℕ × ℕ))

/-- **An entry with the marginal of the lifted record at every tuple of the listed coordinates of the closed expansion
of every state has the record of the route as its value at every tuple of the variables of the text** (Section 14),
read through a ledger embedding: the states of the inputs have closed expansions. -/
theorem routeEntry_of_values {I : Type} {Γ : Type} [CommGroup Γ] {k : ℕ} (val : ScalarLedger Γ k →* L.Kˣ)
    (run : I × List (Fin labels) → Option (ScalarLedger Γ k)) (stOf : I → MacroState)
    (hclosed : ∀ x, ∃ E ps, CExpr.expandVars (C.routeExpansion f conj rail table)
      (EvenDatumCore.routeWordsC cutsOf (stOf x)) (C.routeCC f conj T rail table NT cutsOf (stOf x)) =
        some (⟨[], [], E⟩, ps))
    (hval : ∀ x (E : OExpr (C.datum f conj).signature [] []) (ps : List ℕ)
      (hE : CExpr.expandVars (C.routeExpansion f conj rail table) (EvenDatumCore.routeWordsC cutsOf (stOf x))
        (C.routeCC f conj T rail table NT cutsOf (stOf x)) = some (⟨[], [], E⟩, ps))
      (z' : Fin ps.length → Fin labels),
      (run (x, List.ofFn z')).elim 0 (fun g => ((val g : L.Kˣ) : L.K)) =
        marginal (CExpr.selectOf _ _ hE)
          (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
            fun ℓ => routeLiftRecord TD s laws C Pi readers hreaders 1 E ℓ) z')
    (x : I) (z : Fin (C.routeTextArityC f conj T rail table NT cutsOf (stOf x)) → Fin labels) :
    probeCoordinateValue val (run (x, List.ofFn z)) =
      liftedTextRecord TD s laws C Pi readers hreaders code (C.routeTerminalC f conj T rail table NT cutsOf (stOf x))
        (C.routeSelectC f conj T rail table NT cutsOf (stOf x)) z := by
  obtain ⟨E, ps, hE⟩ := hclosed x
  exact probeCoordinateValue_routeEntry TD s laws C Pi readers hreaders code T rail table NT cutsOf val run x (stOf x)
    hE (hval x E ps hE) z

open scoped NumberField in
/-- **The entry of the labelled record on every covering ledger** (Lemma 14.37): when, on every ledger
whose values contain the factors `F`, some entry program has at every tuple of the listed coordinates of the closed
expansion of every state the marginal of the lifted record as its value, then on every S-unit ledger embedding whose
values contain `F` some entry program has the record of the route as its value at every tuple of the variables of the
text. -/
theorem routeEntryOn_of_ledgerValues [NumberField L.K] {I : Type} (eI : BitEncoding I) (stOf : I → MacroState)
    (F : Set L.K)
    (hclosed : ∀ x, ∃ E ps, CExpr.expandVars (C.routeExpansion f conj rail table)
      (EvenDatumCore.routeWordsC cutsOf (stOf x)) (C.routeCC f conj T rail table NT cutsOf (stOf x)) =
        some (⟨[], [], E⟩, ps))
    (hentry : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →* L.Kˣ),
      (∀ c ∈ F, ∃ g, ((val g : L.Kˣ) : L.K) = c) →
      ∃ entry : Program (RecordEntryQuery I labels) (Option (ScalarLedger Γ k)) (recordEntryQueryBits eI)
          (optionBitEncoding (scalarLedgerBits Γ k)),
        ∀ x (E : OExpr (C.datum f conj).signature [] []) (ps : List ℕ)
          (hE : CExpr.expandVars (C.routeExpansion f conj rail table) (EvenDatumCore.routeWordsC cutsOf (stOf x))
            (C.routeCC f conj T rail table NT cutsOf (stOf x)) = some (⟨[], [], E⟩, ps))
          (z' : Fin ps.length → Fin labels),
          ((entry.run (x, List.ofFn z')).elim 0 (fun g => ((val g : L.Kˣ) : L.K))) =
            marginal (CExpr.selectOf _ _ hE)
              (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
                fun ℓ => routeLiftRecord TD s laws C Pi readers hreaders 1 E ℓ) z') :
    ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (units : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 L.K))) (emb : ScalarLedger Γ k →* units.unit L.K),
      Function.Injective emb → (∀ c ∈ F, ∃ g, ((emb g).val : L.K) = c) →
      ∃ entry : Program (RecordEntryQuery I labels) (Option (ScalarLedger Γ k)) (recordEntryQueryBits eI)
          (optionBitEncoding (scalarLedgerBits Γ k)),
        ∀ (x : I) (z : Fin (C.routeTextArityC f conj T rail table NT cutsOf (stOf x)) → Fin labels),
          probeCoordinateValue ((units.unit L.K).subtype.comp emb) (entry.run (x, List.ofFn z)) =
            liftedTextRecord TD s laws C Pi readers hreaders code
              (C.routeTerminalC f conj T rail table NT cutsOf (stOf x))
              (C.routeSelectC f conj T rail table NT cutsOf (stOf x)) z := by
  intro Γ _ _ k units emb _ hcover
  obtain ⟨entry, hval⟩ := hentry Γ k ((units.unit L.K).subtype.comp emb) hcover
  exact ⟨entry, fun x z => routeEntry_of_values TD s laws C Pi readers hreaders code T rail table NT cutsOf
    ((units.unit L.K).subtype.comp emb) (fun q => entry.run q) stOf hclosed hval x z⟩

end Route

end SymPlGH.Record.Direct
