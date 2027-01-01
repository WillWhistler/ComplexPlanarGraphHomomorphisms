module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreHW
public import SymPlGH.Even.Direct.RouteStrip.RouteStripCover
public import SymPlGH.Even.Direct.RouteStrip.RouteStripDiagFits
public import SymPlGH.Evaluation.Odd.Record.Core.CoreNativeRestrict
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The word tables and the native facts of an island core at the route

Lemma 14.36 (at a word subdivision), Lemmas 14.32 and 14.37, read at the datum of the typed names of the route
(Section 14).

The fields `HW` and `Hn` of the data of the block of an island core (`CoreLeafData`) share the classes, the column map
and the diagonal of the word subdivisions. At the route the classes are the visible classes of the reached pairs
(`routeWordClasses`), the column map the forced block under the dual selections (`stripColMap`) and the diagonal the
agreement of the readings of the far and the dual letters (`stripDiag`), both at the length of the right outer word
(`coreStripLen`). The native facts at the visible classes give those at the visible classes of the reached pairs
(`CoreNative.visibleReached`); at every reached word subdivision the rows of the subdivision and of its child give the
coverage of the classes (`RouteStripRows.stripColMap_classOf`) and, with an oracle fitting the subdivision whose turns
at the strip coupon are paired, the diagonal (`RouteStripRows.stripDiag_of_fits`); so the word tables of the core
are those of its segment (`routeCoreLeaf_HW_Hn`, from `routeCoreSegWordTables_sites`).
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
/-- The column map of the word subdivisions of a core at the route, at the length of the right outer word. -/
local notation "𝔰" => stripColMap (M := M) (routePerm X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) Wk id (fun w => coreStripLen Wk.ws w.row.node)

set_option hygiene false in
/-- The diagonal of the word subdivisions of a core at the route, at the length of the right outer word. -/
local notation "𝔡𝔤" => stripDiag (routePerm X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) Wk id
  (fun w => coreStripLen Wk.ws w.row.node)

set_option hygiene false in
/-- The rows of a visit of a core at the route. -/
local notation "𝔯" => RouteVisitRows (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) CL (routeDatumAt X (routeTyping X))
  (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  code hrc 𝔎 ML Wk Ev ok (Dom x) op id

set_option hygiene false in
/-- The rows of a word subdivision of a core at the route and of its child. -/
local notation "𝔖" => RouteStripRows (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) CL (routeDatumAt X (routeTyping X))
  (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  code hrc 𝔎 ML Wk Ev ok (Dom x) op id far dualL nextPort gate couponOutL good (fun w => coreStripLen Wk.ws w.row.node)

/-- **The word tables and the native facts of an island core at the route** (the fields `HW` and `Hn` of
`CoreLeafData`; Lemmas 12.4, 14.32 and 14.36): at the visible classes of the reached pairs, the column map
`stripColMap` and the diagonal `stripDiag` at the length of the right outer word, the word tables of the core are
those of its segment and the native facts hold, when the native facts hold at the visible classes (`Hn₀`), every
reached word subdivision has rows related by `RouteStripRows` whose node is its expansion with labels agreeing with
the turns of an oracle fitting it (`hrows`, `hfitV`) whose turns at the strip coupon are paired (`hpairV`), and the
word table at the key of a reached word subdivision has its premises at the column map (`hkey`), with the hypotheses
of `routeCoreSegWordTables_sites`. -/
theorem routeCoreLeaf_HW_Hn (hst : ∀ x, stP.run x = st x)
    (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b)
    (x : Ctx)
    (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x)
    (rest : FoldDefs r)
    {dW : ℕ}
    {mvW : (routeTDatum X).Perms → Equiv.Perm (ClassVariant D DL DR C) →
      List (Σ a : Fin (𝔐).letters, Fin ((routeReaders X) a)) → List (Σ a : Fin (𝔐).letters, Fin ((routeReaders X) a))}
    (Wk : CoreWalk (routeTDatum X) (𝔐).signature (Equiv.Perm (ClassVariant D DL DR C)) dW mvW
      (Fin (arity x) → Fin (routeTDatum X).slotWidth))
    {Λ : Type}
    [CommGroup Λ]
    {val : Λ →* (routeLetters X).K.Kˣ}
    {hsize : ∀ b, 0 < M.size b}
    (Ev : CoreEval Wk M hsize Λ val)
    (ok : Equiv.Perm (ClassVariant D DL DR C) → Fin M.blocks → Prop)
    (localL stripL leafL : ℕ → Bool)
    (carries : Fin (𝔐).signature.coupons → Bool)
    {Δ Θ : Type}
    {eΔ : BitEncoding Δ}
    {eΘ : BitEncoding Θ}
    (Kd : DescLabels bits (routeTDatum X).slotWidth r arity eΔ eΘ)
    (hKd : Kd.segment = K)
    {Kmax Omax : ℕ}
    (ξS : CoreShape Kmax Omax)
    (posS : ℕ → ℕ → Bool → ℕ)
    (oc : CoreVisit.Of Wk → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes →
      (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)
    (Lb : ℕ)
    (idIdx : CExpr (𝔐).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) →
      Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ)
    (p₀ : CoreVisit.Of Wk × ℕ × ℕ)
    (identLt : ∀ c off ρ s col K', coreKind localL stripL leafL c = .ident → idIdx c off ρ s col K' < Lb)
    (identO : ∀ w tv st', CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → coreKind localL stripL leafL w.row.node = .ident → ∀ col K' z,
        oc w col K' z ↔ Dom x z ∧ FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
          (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) (idIdx w.row.node w.row.off w.row.ρ w.s col K') z)
    (sites : List (ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ))
    (ρ₀ : Equiv.Perm (ClassVariant D DL DR C))
    {lawsE : (routeTDatum X).Laws}
    {ME : MoritaLines (routeTDatum X) lawsE}
    {hsizeE : ∀ b, 0 < ME.size b}
    {ΛE : Type}
    [CommGroup ΛE]
    {valE : ΛE →* (routeLetters X).K.Kˣ}
    {Tb : EvenTables ME hsizeE ΛE valE}
    {LB : EvenProg.LedgerOps ΛE}
    {Gl : List ℕ}
    {dE : ℕ}
    {act_e : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {XE : CompressedExpansion (𝔐).signature}
    {letterP : Program (ℕ × Bool) ℕ CompileProg.PB NB}
    {letter_run : ∀ a, letterP.run a = (XE.letterOf a).val}
    {codeE : (routeTDatum X).Perms ↪ Fin dE}
    {d₀ : ℕ}
    {code₀ : (𝔐).Perms ↪ Fin d₀}
    {c : CExpr (𝔐).signature}
    {P₀ : DecoProgram}
    {yE : List (Fin dE)}
    {TE : LiftedLetters (routeTDatum X) (𝔐).letters (Equiv.Perm (ClassVariant D DL DR C))}
    {bE : EvenProg.TDBase Tb Gl}
    {e : EvenProg.WEnvL Tb Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE}
    (he : (EvenProg.envLP Tb LB Gl TE XE letterP letter_run codeE act_e code₀).run (((c, P₀), yE), bE) =
      e)
    {locLP stripLP leafLP : Program ℕ Bool NB BB}
    (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l)
    (v₀ : CoreVisit.Of Wk)
    (cl U : CExpr (𝔐).signature)
    (pc tq wU β : ℕ)
    (hU : EvenProg.SubAt c 0 0 U tq wU)
    (hp₀ : p₀ = (CoreVisit.armCR Wk v₀ cl U, tq, β))
    (hoff₀ : (CoreVisit.armCR Wk v₀ cl U).row.off =
      (EvenProg.envOffProgram Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE).run (e, tq))
    (jbAt : ℕ → ℕ × Bool)
    (hsites : sites = coreStripSites Wk.inProgram Wk.outP carries (isLeafC leafL)
      (fun t => (EvenProg.routeKindP Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE code₀ locLP stripLP leafLP).run
        (e, t))
      (EvenProg.routeOffAt (LB := LB) e) jbAt (fun _ => 0)
      (pc, U, tq, (CoreVisit.armCR Wk v₀ cl U).row.ρ))
    (mW : ℕ)
    (bW : ℕ)
    (hpre : CoreWtPlaced (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) mW (shapeCount (routeReaders X) dW ξS)
      (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (fun e => e.2.2.2) (coreWtBF 𝔚 Kd x posS false)
      (coreWtBF 𝔚 Kd x posS true)
      (fun e t => match coreWtSplit (nb := M.blocks) (nC := (routeWordClasses X M hML hcol hrow).classes) t with
        | some (col, K') => tabIdx (routeWordClasses X M hML hcol hrow)
            (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊)
            ((labelsFibreLenProgram 𝔚 K F).run x)
            (typedAddr e.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e.2.2.1.1 e.2.2.1.2 e.2.1)) e.2.2.1.2 e.2.1 1
            col K'
        | none => 0) (coreWtKeys sites ρ₀) bW)
    (hLb : bW + (coreWtKeys sites ρ₀).length * coreWtWidth mW (M.blocks * (routeWordClasses X M hML hcol hrow).classes)
      ≤ Lb)
    (hb₀ : (fibreDefs id (labelsRds 𝔚 K F x)).length ≤ bW)
    (hcount : shapeCount (routeReaders X) dW ξS ≤ r)
    (hmem : ∀ c₀ : Fin dW, (([c₀], 0, []) : CoreValue (routeReaders X) dW) ∈ shapeValues (routeReaders X) dW ξS)
    (v : ℕ → Fin r)
    (hv : ∀ j < shapeCount (routeReaders X) dW ξS, (v j : ℕ) = j)
    (htabLt : ∀ e ∈ coreWtKeys sites ρ₀, ∀ (col : Fin M.blocks) (K' : Fin (routeWordClasses X M hML hcol hrow).classes),
      tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x)
        (typedAddr e.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e.2.2.1.1 e.2.2.1.2 e.2.1)) e.2.2.1.2 e.2.1 1 col K'
          < bW)
    (hokR : ∀ ρ c, ok ρ c ↔ (𝔗).Reached M ρ c)
    {dc : ℕ} (code : (routeTDatum X).Perms ↪ Fin dc) (hrc : ∀ a, routeReaders X a ≤ dc)
    (CL : RecordCodeLegs (routeTDatum X) (routeTD_laws X (routeTyping X)) (routeTDatum X).slotWidth)
    (ML : MultLines M hsize)
    (op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth)
    {far dualL : Fin (2 * (routeKeyData X (routeTyping X)).names.length) →
      Fin (2 * (routeKeyData X (routeTyping X)).names.length)}
    {nextPort : Fin (2 * (routeKeyData X (routeTyping X)).names.length) →
      List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)) →
        List (Fin (2 * (routeKeyData X (routeTyping X)).names.length))}
    {gate : ∀ (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length))
      (Q : List (Fin (2 * (routeKeyData X (routeTyping X)).names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (𝔐).signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (𝔐).signature.coupons → (routeTDatum X).Perms →
      TSel (routeReaders X) → TSel (routeReaders X)}
    {good : Fin (2 * (routeKeyData X (routeTyping X)).names.length) →
      List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)) → Prop}
    (couponLetters : ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = (𝔐).signature.input k →
      (couponOutL ρ k g tu).letters = (𝔐).signature.output k)
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (hr₁ : ∀ a, routeReaders X a ≤ dW)
    {Xd : CompressedExpansion (𝔐).signature} {wp : CExpr (𝔐).signature → List ℕ}
    (hwpT : ∀ l a b e, Xd.table l (portWordAt Wk.ws a) (portWordAt Wk.ws b) = some e →
      wp (.table l a b) = readSlots e)
    {R'' : RecordDatum (routeLetters X).K} (hrT : ∀ a, R''.readerCount a ≤ dW)
    (AZ : (Fin (arity x) → Fin (routeTDatum X).slotWidth) → SelAlg R'') (OZ : ∀ z, ℕ → (AZ z).Sel)
    (QZ : ∀ z, CExpr (𝔐).signature → (AZ z).Sel → Prop)
    (hrows : ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes
      carries p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∃ (Rw : 𝔯 w) (Rc : 𝔯 (stripChildOf Wk w)) (E : Σ u v, OExpr (𝔐).signature u v) (ps' : List ℕ),
        𝔖 w Rw Rc ∧
        CExpr.expandVars Xd Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
          some (E, ps') ∧ Rw.u = E.1 ∧ Rw.v = E.2.1 ∧ HEq Rw.eN E.2.2 ∧
        ∀ z, Dom x z → Agrees Wk.code hr₁ Rw.eN (Rw.ℓ₀ z)
          (wordCoords Wk.ws Xd wp (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
          (oracleTurns hrT (AZ z) (OZ z) (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
            w.row.off))
    (hfitV : ∀ w tv st', CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → ∀ z, Dom x z → OracleFits wp (AZ z) (OZ z) (QZ z) w.row.node w.row.off)
    (hpairV : ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes
      carries p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∀ z, Dom x z → ∀ k < (portWordAt Wk.ws w₂).length, ∃ t,
        (selTurns hrT ((AZ z).den (OZ z w.row.off)))[k]? = some t ∧
        (selTurns hrT ((AZ z).den (OZ z w.row.off)))[2 * (portWordAt Wk.ws w₂).length - 1 - k]? = some t)
    (hkey : ∀ w tv st' f g, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip →
      ∀ jb, jb = jbAt (EvenProg.rootAt tv (.comp f g)) →
        jb.1 < (PP.run x).length ∧
        TypesNode 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (PP.run x) jb.1
          (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 w.row.ρ) ∧
        TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) jb.1 ∧
        TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) jb.1 ∧
        (∀ z, Dom x z → ∀ col, M.leftOf (DecoSel.den
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x))
          (typedRd (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (PP.run x) (routeUntyped X (routeTyping X))
            (routeUntyped_readerCount X (routeTyping X) _ _) (routeWordKappa X S st mk PP x) (𝔡 x) (𝔭 x) z)
          (.ref (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 w.row.ρ)) 1 jb.2)) col =
            𝔰 w z col) ∧
        tabNodeLift (𝔗).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x)) (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 w.row.ρ)) jb.2 w.row.ρ =
          (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ)
    (Hn₀ : CoreNative Wk Ev ok (Dom x) localL stripL leafL carries op
      (fun ρ b => ((𝔎).visibleClasses (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M (routeTwist_laws X (routeTyping X)) 𝔱
        (routeWordTotalLines X M hML hcol hrow)).classOf ρ b) 𝔰 𝔡𝔤
      (CoreVisit.armCR Wk v₀ cl U)) :
    CoreSegWordTables Wk Ev ok (Dom x) localL stripL leafL (routeWordClasses X M hML hcol hrow).classes carries oc
      (FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x) (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest)) Lb
      idIdx (coreWtIdx (routeWordClasses X M hML hcol hrow) bW mW
        (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (coreWtKeyOf sites) coreWtTOf)
      (fun K' => ((routeWordClasses X M hML hcol hrow).rep K').2) (routeWordClasses X M hML hcol hrow).classOf
      𝔰 𝔡𝔤 p₀ ∧
    CoreNative Wk Ev ok (Dom x) localL stripL leafL carries op (routeWordClasses X M hML hcol hrow).classOf 𝔰 𝔡𝔤
      (CoreVisit.armCR Wk v₀ cl U) := by
  refine ⟨routeCoreSegWordTables_sites (colMap := 𝔰) (dg := 𝔡𝔤) (hdiag := ?_) (hcov := ?_)
      (X := X) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (arity := arity) (stP := stP) (cutsP := cutsP)
      (NTP := NTP) (KDP := KDP) (S := S) (st := st) (mk := mk) (letterCup := letterCup) (PP := PP) (MKP := MKP)
      (WP := WP) (hpos₀ := hpos₀) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG := hrG) (dflt := dflt) (e₀ := e₀)
      (ps := ps) (hE := hE) (K := K) (F := F) (Dom := Dom) (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x)
      (hpvΓ := hpvΓ) (rest := rest) (Wk := Wk) (Ev := Ev) (ok := ok) (localL := localL)
      (stripL := stripL) (leafL := leafL) (carries := carries) (Kd := Kd) (hKd := hKd) (ξS := ξS) (posS := posS)
      (oc := oc) (Lb := Lb) (idIdx := idIdx) (p₀ := p₀) (identLt := identLt) (identO := identO) (sites := sites)
      (ρ₀ := ρ₀) (he := he) (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (v₀ := v₀) (cl := cl) (U := U)
      (pc := pc) (tq := tq) (wU := wU) (β := β) (hU := hU) (hp₀ := hp₀) (hoff₀ := hoff₀) (jbAt := jbAt)
      (hsites := hsites)
      (mW := mW) (bW := bW) (hpre := hpre) (hLb := hLb) (hb₀ := hb₀) (hcount := hcount) (hmem := hmem) (v := v)
      (hv := hv) (htabLt := htabLt) (hokR := hokR) (hkey := hkey),
    CoreNative.visibleReached 𝔎 _ (routeTwist_laws X (routeTyping X)) 𝔱 (routeWordTotalLines X M hML hcol hrow) Hn₀⟩
  · intro w tv st' f g hR hn hk z hz
    obtain ⟨l, a, b, w₁, Cc, w₂, rfl, rfl, hs⟩ := coreKind_strip_shapeL hk
    obtain ⟨Rw, Rc, E, ps', hS, hE', hu, hvv, heN, hy⟩ := hrows w tv st' l a b w₁ Cc w₂ hR hn hs
    refine RouteStripRows.stripDiag_of_fits (routeTwist_laws X (routeTyping X)) hS couponLetters hgR hr₁ hE' hu hvv
      heN (hwpT l a b) hrT AZ OZ QZ (fun z hz => ?_) hy (fun z hz k hk => ?_) z hz
    · have h := hfitV w tv st' hR z hz
      rwa [hn] at h
    · simp only [hn] at hk ⊢
      exact hpairV w tv st' l a b w₁ Cc w₂ hR hn hs z hz k hk
  · intro w tv st' f g hR hn hk col z b' hz hok hb
    obtain ⟨l, a, b, w₁, Cc, w₂, rfl, rfl, hs⟩ := coreKind_strip_shapeL hk
    obtain ⟨Rw, Rc, -, -, hS, -⟩ := hrows w tv st' l a b w₁ Cc w₂ hR hn hs
    have h := RouteStripRows.stripColMap_classOf (K := 𝔎) (routeTwist_laws X (routeTyping X)) 𝔱
      (routeWordTotalLines X M hML hcol hrow) hS ((hokR _ _).mp hok) z hz hb
    unfold stripChildOf at h
    rw [hn] at h
    exact h

end Route

end SymPlGH.Record.Direct
