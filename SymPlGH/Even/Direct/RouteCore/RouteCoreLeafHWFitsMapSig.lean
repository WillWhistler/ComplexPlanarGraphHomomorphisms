module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafHW
public import SymPlGH.Even.Direct.RouteStrip.RouteStripTurnsReached
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafHWFits
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafHWMapSig
public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWithOf
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The word tables and the native facts of an island core at the route from the fit of the oracle, on the datum without
# mirrors

Lemma 14.36 (at a word subdivision), Lemmas 14.32 and 14.37, read at the datum of the typed names of the route
(Section 14).

The word tables and the native facts of an island core follow from the fit of the oracle at the root at the walk over
the datum with mirrors (`routeCoreLeaf_HW_Hn_fits`). A walk of a core over the datum of the route is carried into the
datum with mirrors along the embedding of its coupon types, at the permutations of the words of the expressions
with mirrors (`CoreWalk.mapSigWith`), and the facts pass back (`CoreSegWordTables.of_mapSigWith`,
`CoreNative.of_mapSigWith`): `routeCoreLeaf_HW_Hn_fits_mapSig`.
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
/-- The walk of the core with its coupons mapped into the datum with mirrors. -/
local notation "𝕎𝕜" => CoreWalk.mapSigWith (𝔘).embedIdx WkS iW oW

set_option hygiene false in
/-- The probe evaluator of the core with its coupons mapped. -/
local notation "𝔼𝕧" => CoreEval.mapSigWith (f := (𝔘).embedIdx) EvS iW oW

set_option hygiene false in
/-- The root of the core with its coupons mapped. -/
local notation "𝕡₀" => coreAtMapSigWith (𝔘).embedIdx iW oW p₀S

set_option hygiene false in
/-- The visit of the root of the walk of the text with its coupons mapped. -/
local notation "𝕧₀" => CoreVisit.mapSigWith (𝔘).embedIdx WkS iW oW v₀S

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

/-- **The word tables and the native facts of an island core at the route from the fit of the oracle, on the
datum without mirrors** (the fields `HW` and `Hn` of `CoreLeafData`; Lemma 14.36): `routeCoreLeaf_HW_Hn_fits` at
the walk of the core carried into the datum with mirrors, read back at the walk. -/
theorem routeCoreLeaf_HW_Hn_fits_mapSig
    (hst : ∀ x, stP.run x = st x)
    (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b)
    (x : Ctx)
    (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x)
    (rest : FoldDefs r)
    {dW : ℕ}
    {mvW : (routeTDatum X).Perms → Equiv.Perm (ClassVariant D DL DR C) →
      List (Σ a : Fin (𝔐).letters, Fin ((routeReaders X) a)) → List (Σ a : Fin (𝔐).letters, Fin ((routeReaders X) a))}
    (WkS : CoreWalk (routeTDatum X) (𝔘).signature (Equiv.Perm (ClassVariant D DL DR C)) dW mvW
      (Fin (arity x) → Fin (routeTDatum X).slotWidth))
    (iW oW : CExpr (𝔐).signature → Equiv.Perm (ClassVariant D DL DR C))
    (hiW : ∀ c, iW (CExpr.mapSig (𝔘).embedIdx c) = WkS.inProgram c)
    (hoW : ∀ c, oW (CExpr.mapSig (𝔘).embedIdx c) = WkS.outP c)
    {Λ : Type}
    [CommGroup Λ]
    {val : Λ →* (routeLetters X).K.Kˣ}
    {hsize : ∀ b, 0 < M.size b}
    (EvS : CoreEval WkS M hsize Λ val)
    (ok : Equiv.Perm (ClassVariant D DL DR C) → Fin M.blocks → Prop)
    (localL stripL leafL : ℕ → Bool)
    (carries : Fin (𝔐).signature.coupons → Bool)
    (carriesS : Fin (𝔘).signature.coupons → Bool)
    (hcar : ∀ k, carries ((𝔘).embedIdx k) = carriesS k)
    {Δ Θ : Type}
    {eΔ : BitEncoding Δ}
    {eΘ : BitEncoding Θ}
    (Kd : DescLabels bits (routeTDatum X).slotWidth r arity eΔ eΘ)
    (hKd : Kd.segment = K)
    {Kmax Omax : ℕ}
    (ξS : CoreShape Kmax Omax)
    (posS : ℕ → ℕ → Bool → ℕ)
    (oc : CoreVisit.Of (𝕎𝕜) → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes →
      (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)
    (Lb : ℕ)
    (idIdx : CExpr (𝔐).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) →
      Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ)
    (p₀S : CoreVisit.Of WkS × ℕ × ℕ)
    (identLt : ∀ c off ρ s col K', coreKind localL stripL leafL c = .ident → idIdx c off ρ s col K' < Lb)
    (identO : ∀ w tv st', CoreReachedAt (𝕎𝕜) (𝔼𝕧) leafL (routeWordClasses X M hML hcol hrow).classes carries (𝕡₀)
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
    (v₀S : CoreVisit.Of WkS)
    (clS US : CExpr (𝔘).signature)
    (pc tq wU β : ℕ)
    (hU : EvenProg.SubAt c 0 0 (𝕌) tq wU)
    (hp₀S : p₀S = (CoreVisit.armCR WkS v₀S clS US, tq, β))
    (hoff₀ : (CoreVisit.armCR (𝕎𝕜) (𝕧₀) (𝕔𝕝) (𝕌)).row.off =
      (EvenProg.envOffProgram Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE).run (e, tq))
    (jbAt : ℕ → ℕ × Bool)
    (hsites : sites = coreStripSites (𝕎𝕜).inProgram (𝕎𝕜).outP carries (isLeafC leafL)
      (fun t => (EvenProg.routeKindP Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE code₀ locLP stripLP leafLP).run
        (e, t))
      (EvenProg.routeOffAt (LB := LB) e) jbAt (fun _ => 0)
      (pc, (𝕌), tq, (CoreVisit.armCR (𝕎𝕜) (𝕧₀) (𝕔𝕝) (𝕌)).row.ρ))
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
    {dc : ℕ}
    (code : (routeTDatum X).Perms ↪ Fin dc)
    (hrc : ∀ a, routeReaders X a ≤ dc)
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
    (hgR : ∀ a Q, readSlots (gate a Q) = [])
    (hr₁ : ∀ a, routeReaders X a ≤ dW)
    {Xd : CompressedExpansion (𝔐).signature}
    {wp : CExpr (𝔐).signature → List ℕ}
    (hwpT : ∀ l a b e, Xd.table l (portWordAt (𝕎𝕜).ws a) (portWordAt (𝕎𝕜).ws b) = some e →
      wp (.table l a b) = readSlots e)
    {R'' : RecordDatum (routeLetters X).K} [R''.PrincipalReaders]
    (hrT : ∀ a, R''.readerCount a ≤ dW)
    (AZ : (Fin (arity x) → Fin (routeTDatum X).slotWidth) → SelAlg R'')
    (OZ : ∀ z, ℕ → (AZ z).Sel)
    (hrows : ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt (𝕎𝕜) (𝔼𝕧) leafL (routeWordClasses X M hML hcol hrow).classes
      carries (𝕡₀) (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∃ (Rw : 𝔯 w) (Rc : 𝔯 (stripChildOf (𝕎𝕜) w)) (E : Σ u v, OExpr (𝔐).signature u v) (ps' : List ℕ),
        𝔖 w Rw Rc ∧
        CExpr.expandVars Xd (𝕎𝕜).ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
          some (E, ps') ∧ Rw.u = E.1 ∧ Rw.v = E.2.1 ∧ HEq Rw.eN E.2.2 ∧
        ∀ z, Dom x z → Agrees (𝕎𝕜).code hr₁ Rw.eN (Rw.ℓ₀ z)
          (wordCoords (𝕎𝕜).ws Xd wp (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
          (oracleTurns hrT (AZ z) (OZ z) (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
            w.row.off))
    (hkey : ∀ w tv st' f g, CoreReachedAt (𝕎𝕜) (𝔼𝕧) leafL (routeWordClasses X M hML hcol hrow).classes carries (𝕡₀)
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
          (CoreVisit.stripChild (𝕎𝕜) (CoreVisit.armCR (𝕎𝕜) w f g)).row.ρ)
    (hfitR : ∀ z, Dom x z → OracleFits wp (AZ z) (OZ z) (fun J σ => StripPairW (𝕎𝕜).ws stripL J ((AZ z).den σ)) c 0)
    (hswV : ∀ w, (∃ tv st', CoreReachedAt (𝕎𝕜) (𝔼𝕧) leafL (routeWordClasses X M hML hcol hrow).classes carries (𝕡₀)
      (w, tv, st')) → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (Cc : CExpr (𝔐).signature),
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      StripWords (𝕎𝕜).ws w.row.node)
    (Hn₀ : CoreNative (𝕎𝕜) (𝔼𝕧) ok (Dom x) localL stripL leafL carries op
      (fun ρ b => ((𝔎).visibleClasses (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M (routeTwist_laws X (routeTyping X)) 𝔱
        (routeWordTotalLines X M hML hcol hrow)).classOf ρ b) 𝔰 𝔡𝔤
      (CoreVisit.armCR (𝕎𝕜) (𝕧₀) (𝕔𝕝) (𝕌))) :
    CoreSegWordTables WkS EvS ok (Dom x) localL stripL leafL (routeWordClasses X M hML hcol hrow).classes carriesS
      (fun w => oc (CoreVisit.mapSigWith (𝔘).embedIdx WkS iW oW w))
      (FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x) (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest)) Lb
      (fun c => idIdx (CExpr.mapSig (𝔘).embedIdx c)) (fun c => coreWtIdx (routeWordClasses X M hML hcol hrow) bW mW
        (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (coreWtKeyOf sites) coreWtTOf
        (CExpr.mapSig (𝔘).embedIdx c))
      (fun K' => ((routeWordClasses X M hML hcol hrow).rep K').2) (routeWordClasses X M hML hcol hrow).classOf
      (fun w => 𝔰 (CoreVisit.mapSigWith (𝔘).embedIdx WkS iW oW w)) (fun w => 𝔡𝔤 (CoreVisit.mapSigWith (𝔘).embedIdx WkS
        iW oW w)) p₀S ∧
    CoreNative WkS EvS ok (Dom x) localL stripL leafL carriesS op (routeWordClasses X M hML hcol hrow).classOf
      (fun w => 𝔰 (CoreVisit.mapSigWith (𝔘).embedIdx WkS iW oW w)) (fun w => 𝔡𝔤 (CoreVisit.mapSigWith (𝔘).embedIdx WkS
        iW oW w))
      (CoreVisit.armCR WkS v₀S clS US) := by
  have hf := embedIdx_injective (𝔘)
  have hin : ∀ j, (𝔐).signature.input ((𝔘).embedIdx j) = (𝔘).signature.input j := (𝔘).input_embedIdx
  have hout : ∀ j, (𝔐).signature.output ((𝔘).embedIdx j) = (𝔘).signature.output j := (𝔘).output_embedIdx
  have hp₀ : (𝕡₀) = (CoreVisit.armCR (𝕎𝕜) (𝕧₀) (𝕔𝕝) (𝕌), tq, β) := by
    rw [hp₀S]
    simp only [coreAtMapSigWith, CoreVisit.mapSigWith_armCR WkS hf hin hiW hoW]
  obtain ⟨h₁, h₂⟩ := routeCoreLeaf_HW_Hn_fits (Wk := 𝕎𝕜) (Ev := 𝔼𝕧) (p₀ := 𝕡₀) (v₀ := 𝕧₀) (cl := 𝕔𝕝) (U := 𝕌) (hp₀ :=
    hp₀)
    (X := X) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (arity := arity) (stP := stP) (cutsP := cutsP) (NTP :=
      NTP) (KDP := KDP) (S := S) (st := st) (mk := mk) (letterCup := letterCup) (PP := PP) (MKP := MKP) (WP := WP)
      (hpos₀ := hpos₀) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG := hrG) (dflt := dflt) (e₀ := e₀) (ps := ps) (hE :=
      hE) (K := K) (F := F) (Dom := Dom) (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hpvΓ := hpvΓ) (rest :=
      rest) (dW := dW) (mvW := mvW) (Λ := Λ) (val := val) (hsize := hsize) (ok := ok) (localL := localL) (stripL :=
      stripL) (leafL := leafL) (carries := carries) (Δ := Δ) (Θ := Θ) (eΔ := eΔ) (eΘ := eΘ) (Kd := Kd) (hKd := hKd)
      (Kmax := Kmax) (Omax := Omax) (ξS := ξS) (posS := posS) (oc := oc) (Lb := Lb) (idIdx := idIdx) (identLt :=
      identLt) (identO := identO) (sites := sites) (ρ₀ := ρ₀) (lawsE := lawsE) (ME := ME) (hsizeE := hsizeE) (ΛE := ΛE)
      (valE := valE) (Tb := Tb) (LB := LB) (Gl := Gl) (dE := dE) (act_e := act_e) (XE := XE) (letterP := letterP)
      (letter_run := letter_run) (codeE := codeE) (d₀ := d₀) (code₀ := code₀) (c := c) (yE := yE) (TE := TE) (bE := bE)
      (e := e) (he := he) (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP) (hlocL := hlocL) (hstripL := hstripL)
      (hleafL := hleafL) (pc := pc) (tq := tq) (wU := wU) (β := β) (hU := hU) (hoff₀ := hoff₀) (jbAt := jbAt) (hsites :=
      hsites) (mW := mW) (bW := bW) (hpre := hpre) (hLb := hLb) (hb₀ := hb₀) (hcount := hcount) (hmem := hmem) (v := v)
      (hv := hv) (htabLt := htabLt) (hokR := hokR) (dc := dc) (code := code) (hrc := hrc) (CL := CL) (ML := ML) (op :=
      op) (far := far) (dualL := dualL) (nextPort := nextPort) (gate := gate) (couponOutL := couponOutL) (good := good)
      (couponLetters := couponLetters) (hgR := hgR) (hr₁ := hr₁) (Xd := Xd) (wp := wp) (hwpT := hwpT) (R'' := R'') (hrT
      := hrT) (AZ := AZ) (OZ := OZ) (hrows := hrows) (hkey := hkey) (hfitR := hfitR) (hswV := hswV) (Hn₀ := Hn₀)
  refine ⟨CoreSegWordTables.of_mapSigWith hf hin hout hiW hoW hcar h₁, ?_⟩
  exact CoreNative.of_mapSigWith hf hin hout hiW hoW hcar
    (CoreNative.congr_root (CoreVisit.mapSigWith_armCR WkS hf hin hiW hoW v₀S clS US) h₂)

end Route

end SymPlGH.Record.Direct
