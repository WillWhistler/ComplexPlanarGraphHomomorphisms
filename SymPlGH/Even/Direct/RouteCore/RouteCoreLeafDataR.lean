module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafOutputsData
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTensorLines
public import SymPlGH.Even.Direct.RouteCore.RouteCoreDirs
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHeadShapes

/-!
# The data of the block of an island core of the route at the relifting walk

Lemmas 14.36 and 14.37, at the lifts of the letters (Section 14).

The data of the block of an island core (`CoreLeafData.ofOutputs`) at the walk of the cores of the route at the
relifting algebra (`routeCoreWalkR`): the typed terms over the typed program at the typed readings of the tuples,
retyped at every move, on the lifted letters of the route (`routeTL`) over its expansion (`routeEx`) and its strip
labels (`routeStripL`). The outer words of the word subdivisions of the route are lines (`routeStripOuter_lines`), and
so are the old letters of the words of the leaves (`routeGood_old`): `routeCoreLeafData`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Summation (FoldDefs DenotesAt FoldRel)
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

section Route

variable {qr : ℕ} [Nonempty (Fin qr)] {period phasePeriod : ℕ} {Pp : Presentation qr qr} {Rp : ResiduePalette Pp}
  {Dp : FramedProductData Pp Rp}
  {Lc : NativeUniformCodeModel (P := Dp.presentation) Dp.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin qr ↪ Fin qr ⊕ Fin qr) Dp.presentation.field.complexEmbedding}
  {Tc : NativeUniformCodeModel (P := Dp.presentation) Dp.residuePalette true
    (FieldReaderCycle.rightCarryColour qr qr) Dp.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData Lc} {DR : NativeBankShoreData Tc}
  {Cc : Dp.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance Dp DL DR Cc) [Fintype (ClassVariant Dp DL DR Cc)] [DecidableEq (ClassVariant Dp DL DR Cc)]
  {laws : (routeTDatum X).Laws} (ML : MoritaLines (routeTDatum X) laws)
  (hML : ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm Dp DL DR Cc X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping
      X))))
  {hsize : ∀ b, 0 < ML.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
  {readers : Fin (routeRd X).letters → ℕ} {d : ℕ}
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Θ : Type} {eΘ : BitEncoding Θ}
  (hreaders : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = readers a) (VC : WordClasses (routeTL X) ML)
  {Kmax Omax : ℕ} {eΞ : BitEncoding (CoreShape Kmax Omax)}
  (Kd₀ : DescLabels bits q r arity (readDescBits eΞ) eΘ)
  (sP : Program Context (List (ℕ × ℕ × (CoreShape Kmax Omax × Option ℕ))) bits (listBitEncoding (stripDescBits eΞ)))
  (valsS : List (Fin r)) (stripLab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r)
  (stripQ : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
  (stripRead : ∀ x p (a : Fin (arity x) → Fin q), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)
  (pc : ℕ) (shapeAt : ℕ → Equiv.Perm (ClassVariant Dp DL DR Cc) → CoreShape Kmax Omax) (ρc : Equiv.Perm (ClassVariant
      Dp DL DR Cc))

set_option hygiene false in
/-- The labels of the readings of the visited cores followed by the readings of the word subdivisions. -/
local notation "𝕂" => withStrips Kd₀ sP valsS stripLab stripQ stripRead

set_option hygiene false in
/-- The shapes of the readings of the head of the core: the input letter at the root of the core, the shapes at the
lift of the core elsewhere. -/
local notation "𝕩" => coreHeadShape CoreShape.inLetter pc fun t' => shapeAt t' ρc

set_option hygiene false in
/-- The walk of the cores of the route at the relifting algebra. -/
local notation "𝕎" => routeCoreWalkR (routeRd X) d (routeTL X) readers hreaders un hun act (routeEx X) tl loT hτ Pw D₀Z
  hcountR vZ κ hunlo hlo hdual hmate hS code HoutL

include hML in
/-- **The data of the block of an island core of the route at the relifting walk**
(Lemmas 14.36 and 14.37): `CoreLeafData.ofOutputs` at the walk `routeCoreWalkR` of the cores of the route,
over the lifted letters `routeTL` and the expansion `routeEx` of the route, at its strip labels `routeStripL`, the
outer words of the word subdivisions being lines (`routeStripOuter_lines`) and the leaves reading words of old
letters, which are lines (`routeGood_old`). -/
def routeCoreLeafData
    (W F : LabelSegment bits q r arity)
    (D : (x : Context) → (Fin (arity x) → Fin q) → Prop)
    (x : Context)
    (pre : FoldDefs r)
    (sv : Fin ML.blocks → (Fin (arity x) → Fin q) → Prop)
    (blk : FoldDefs r)
    (hpre : fibreDefs id (labelsRds W (𝕂).segment F x) <+: pre)
    (Lb : ℕ)
    (hLb : (fibreDefs id (labelsRds W (𝕂).segment F x)).length ≤ Lb)
    (un : Fin (routeTDatum X).letters → Fin (routeRd X).letters)
    (hun : ∀ x', (routeTDatum X).readerCount x' = readers (un x'))
    (act : (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (routeTDatum X).Perms → (routeTDatum X).Perms)
    (tl : Letter → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → Letter) (loT : Letter → Fin (routeTDatum X).letters)
    {Am : (Equiv.Perm (ClassVariant Dp DL DR Cc)) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {τm : (Equiv.Perm (ClassVariant Dp DL DR Cc)) → Equiv.Perm (Σ s', Fin ((routeTDatum X).slots s'))}
    (hτ : SlotTwist (routeTL X) Am act readers hreaders τm) (Pw : DecoProgram)
    (D₀Z : (Fin (arity x) → Fin q) → DecoReading (routeRd X))
    (hcountR : ∀ a, (routeRd X).readerCount (un a) = (routeTDatum X).readerCount a)
    (vZ : (Fin (arity x) → Fin q) → ℕ → (routeTDatum X).Perms) (κ : ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)))
    (hunlo : ∀ l' a, un ((routeTL X).lo l' a) = a)
    (hlo : ∀ y l', loT (tl y l') = (routeTL X).lo l' ((routeEx X).letterOf y))
    (hdual : ∀ y l', tl (dualLetter y) ((routeTL X).σ ((routeEx X).letterOf y) * l') = dualLetter (tl y l'))
    (hmate : ∀ y, (routeTL X).σ ((routeEx X).letterOf (dualLetter y)) = ((routeTL X).σ ((routeEx X).letterOf y))⁻¹)
    (hS : (routeTL X).ActsOnSorts readers hreaders act) (code : (routeTDatum X).Perms ↪ Fin d)
    (HoutL : (z : Fin (arity x) → Fin q) → CExpr (routeRd X).signature → List (Fin d) → ℕ → (Equiv.Perm (ClassVariant
      Dp DL DR Cc)) →
      (liftSelReliftTD (routeEx X).letterOf tl loT hτ Pw (D₀Z z) un hcountR (vZ z) κ hun hunlo hlo hdual hmate
        hS).Sel →
      (liftSelReliftTD (routeEx X).letterOf tl loT hτ Pw (D₀Z z) un hcountR (vZ z) κ hun hunlo hlo hdual hmate
        hS).Sel)
    (Ev : CoreEval 𝕎 ML hsize Λ val)
    (closeL : ℕ → Bool)
    (localL : ℕ → Bool)
    (leafL : ℕ → Bool)
    (carries : Fin (routeRd X).signature.coupons → Bool)
    (Tab : EvenTables ML hsize Λ val)
    (Rd : ReadTables Ev.P Tab)
    (l : ℕ)
    (s : ℕ × Bool)
    (t : ℕ × Bool)
    (U : CExpr (routeRd X).signature)
    (vm : RowVisit (routeRd X).signature (Equiv.Perm (ClassVariant Dp DL DR Cc)) (Fin (arity x) → Fin q) (fun z =>
      ((𝕎).AL z).Sel) d)
    (hcl : vm.node = .comp (.table l s t) U)
    {Zs : List Word}
    {v₀ : RowVisit (routeRd X).signature (Equiv.Perm (ClassVariant Dp DL DR Cc)) (Fin (arity x) → Fin q) (fun z =>
      ((𝕎).AL z).Sel) d}
    (h₀ : RowVisits (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL carries (fun _ => false) v₀ vm)
    (hocc : occReadNode carries (.table l s t) U = false)
    (hroot : ∃ E ps, CExpr.expandVars (routeEx X) (𝕎).ws v₀.node = some (E, ps))
    (houtP : ∀ (c : CExpr (routeRd X).signature) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ},
      CExpr.expandVars (routeEx X) (𝕎).ws c = some (E, ps) → (𝕎).outP c = wordPerm (routeTL X).σ E.2.1)
    (hinP : ∀ (c : CExpr (routeRd X).signature) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ},
      CExpr.expandVars (routeEx X) (𝕎).ws c = some (E, ps) → (𝕎).inProgram c = wordPerm (routeTL X).σ E.1)
    (hcR : ∀ v, RowVisits (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL carries (fun _ => false) v₀ v → ∀
      f g, v.node =
      .comp f g → ∀ z, D x z → v.CompRelift readers (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL f g z)
    (hTv : ∀ v, RowVisits (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL carries (fun _ => false) v₀ v → ∀
      f g, v.node =
      .tensor f g → ∀ z, D x z → v.TensorMoves readers (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL f g z)
    (hletv : ∀ v, RowVisits (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL carries (fun _ => false) v₀ v →
      ∀ z, D x z → ∀
      {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}, CExpr.expandVars (routeEx X) (𝕎).ws v.node = some (E,
      ps) → TSel.letters (v.outSel readers (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL z) = E.2.1)
    (hvis : ∀ l c, (routeTL X).Reached ML l c → (VC.classOf l c).isSome)
    (hrep : ∀ l c Kc, (routeTL X).Reached ML l c → VC.classOf l c = some Kc → (routeTL X).Reached ML (VC.rep Kc).1
      (VC.rep Kc).2)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, y.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (hLN : LeafNodesAt leafL Zs (𝕎).ws U)
    (hp : ProbeWords (𝕎).ws (isLocalC closeL localL) (isStripC (routeStripL X)) U)
    (hclose : closeL l = true)
    (hdisj : ∀ l, (routeStripL X) l = true → closeL l = false ∧ localL l = false)
    (hU : EnlargedC localL (routeStripL X) leafL U)
    (tq : ℕ)
    (β : ℕ)
    (hL : Lb ≤ β)
    (posD : ℕ → Fin ML.blocks → ℕ)
    (tokOfBlock : ℕ → ℕ)
    (hdir : coreDirN Ev.P + 1 ≤ r)
    (hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r)
    (turnsL : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Fin (arity x) → Fin q) →
      List (Fin d))
    (turnsProgram : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Fin (arity x) → Fin q) →
      List (Fin d))
    (lhT : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Equiv.Perm (ClassVariant Dp DL
      DR Cc)) → CoreValue readers d → Ev.P.LEntry)
    (phT : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Equiv.Perm (ClassVariant Dp DL
      DR Cc)) → CoreValue readers d → Fin ML.blocks → Ev.P.Entry)
    (idIdx : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Equiv.Perm (ClassVariant Dp
      DL DR Cc)) → Fin ML.blocks → Fin VC.classes → ℕ)
    (wtIdx : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Equiv.Perm (ClassVariant Dp
      DL DR Cc)) → Fin ML.blocks → Fin VC.classes → ℕ)
    (repB : Fin VC.classes → Fin ML.blocks)
    (op : Fin q → Fin q → Fin q → Fin q)
    (cls : (Equiv.Perm (ClassVariant Dp DL DR Cc)) → Fin ML.blocks → Option (Fin VC.classes))
    (colMap : CoreVisit.Of 𝕎 → (Fin (arity x) → Fin q) → Fin ML.blocks → Option (Fin ML.blocks))
    (dg : CoreVisit.Of 𝕎 → (Fin (arity x) → Fin q) → Prop)
    (HE : CoreEvalTables 𝕎 Ev (D x) closeL localL (routeStripL X) leafL turnsL turnsProgram lhT phT)
    (HP : CoreReadPlaces 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL (routeStripL X) leafL VC.classes
      carries turnsL turnsProgram 𝕩 (descPos ((𝕂).readP.run x) pc) posD tokOfBlock ((𝕂).readP.run x) (𝕂).valsProgram.run ((𝕂).labR
      x) ((𝕂).dirP.run x) ((𝕂).labD x) hdir (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm) (.table l s t) U, tq, β))
    (HS : CoreReadShapes 𝕎 Ev (D x) localL (routeStripL X) leafL VC.classes carries turnsL turnsProgram 𝕩 tokOfBlock
      (CoreVisit.ofRow 𝕎 vm) (.table l s t) U tq β)
    (Hn : CoreNative 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL (routeStripL X) leafL carries op cls
      colMap dg (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm) (.table l s t) U))
    (HW : CoreSegWordTables 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL (routeStripL X) leafL VC.classes
      carries (coreOutCls (routeTL X) readers hreaders VC 𝕎 (D x) localL (routeStripL X) leafL) (FoldRel (D x) (fun _ _
      => False) (labelsLab W (𝕂).segment F x) pre) Lb idIdx wtIdx repB cls colMap dg (CoreVisit.armCR 𝕎
      (CoreVisit.ofRow 𝕎 vm) (.table l s t) U, tq, β))
    (hreach : ∀ w tv st f g, CoreReachedAt 𝕎 Ev leafL VC.classes carries (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm)
      (.table l s t) U, tq, β) (w, tv, st) → w.row.node = .tensor f g → coreKind localL (routeStripL X) leafL (.tensor f
      g) = .tensor → ∀ col z g₂ r', (fun l c => (routeTL X).Reached
      ML l c) w.row.ρ col → D x z → CoreVisit.entryOf 𝕎 Ev (CoreVisit.armTR 𝕎 w f g) z col = some (some (g₂, r')) →
      (fun l c => (routeTL X).Reached ML l c) (permLift ((𝕎).outP g) w.row.ρ) (Ev.P.outLeft r'))
    (hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL) (CoreVisit.armCL 𝕎) (CoreVisit.armCR 𝕎)
      (CoreVisit.armTL 𝕎) (CoreVisit.armTR 𝕎) ML.blocks (coreDirN Ev.P) VC.classes (CoreVisit.NzF 𝕎 Ev (fun l c =>
      (routeTL X).Reached ML l c) (D x) localL (routeStripL X) leafL) (CoreVisit.DrF 𝕎 Ev (fun l c => (routeTL
      X).Reached ML l c) (D x) localL (routeStripL X) leafL) (CoreVisit.OcF 𝕎 localL (routeStripL X) leafL (coreOutCls
      (routeTL X) readers hreaders VC 𝕎 (D x) localL (routeStripL X) leafL)) U (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎
      vm) (.table l s t) U)).length = siteDefs (coreWidth ML.blocks (coreDirN Ev.P) VC.classes) (𝕎).inProgram (𝕎).outP carries
      (isLeafC leafL) (coreBlkC localL (routeStripL X) leafL ML.blocks (coreDirN Ev.P) VC.classes (coreLocSup readers d
      𝕎 Ev ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 tokOfBlock lhT)
      (coreLocDir readers d 𝕎 Ev ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩
      tokOfBlock lhT) wtIdx repB (coreSLab (routeRd X).signature (Equiv.Perm (ClassVariant Dp DL DR Cc)) (W.lenP.run x)
      ((𝕂).readP.run x).length posD) (coreDCode 𝕎 Ev hdir)) (coreBlkT (r₀ := r) localL (routeStripL X) leafL ML.blocks
      (coreDirN Ev.P) VC.classes (fun c _ ρ _ => tensPairsOf Ev.P ((𝕎).act (coreTensTwist readers d 𝕎 c ρ)))
      (fun c _ ρ _ => tensDirOf Ev.P ((𝕎).act (coreTensTwist readers d 𝕎 c ρ)))
      (coreDirOutLeft Ev.P) (fun K => (VC.rep K).2))
      (coreBlkL (r₀ := r) localL (routeStripL X) leafL ML.blocks (coreDirN Ev.P) VC.classes (coreLSup readers d 𝕎 Ev
      ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 (fun l c => (routeTL
      X).Reached ML l c) phT) (coreLDir readers d 𝕎 Ev ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos
      ((𝕂).readP.run x) pc) 𝕩 (fun l c => (routeTL X).Reached ML l c) phT) (coreLOut readers d ((secondFibreBaseProgram
      W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 (fun l c => (routeTL X).Reached ML l c)
      (coreOutT (routeTL X) readers hreaders VC 𝕎)) idIdx) U tq ((CoreVisit.ofRow 𝕎 vm).row.off + nWord (CExpr.table
      (S := (routeRd X).signature) l s t)) (CoreVisit.ofRow 𝕎 vm).row.ρ 1 β)
    (hlen : β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL 𝕎) (CoreVisit.armCR 𝕎) (CoreVisit.armTL 𝕎)
      (CoreVisit.armTR 𝕎) ML.blocks (coreDirN Ev.P) VC.classes (CoreVisit.NzF 𝕎 Ev (fun l c => (routeTL X).Reached ML l
      c) (D x) localL (routeStripL X) leafL) (CoreVisit.DrF 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL
      (routeStripL X) leafL) (CoreVisit.OcF 𝕎 localL (routeStripL X) leafL (coreOutCls (routeTL X) readers hreaders VC
      𝕎 (D x) localL (routeStripL X) leafL)) U (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm) (.table l s t) U)).length ≤
      pre.length)
    (σ : (z : Fin (arity x) → Fin q) → ((𝕎).AL z).Sel)
    (hsv : ∀ col z, sv col z ↔ (fun l c => (routeTL X).Reached ML l c) (CoreVisit.ofRow 𝕎 vm).row.ρ col ∧ D x z ∧ ∃ g
      r', islandHPL (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (routeTL X).σ ((𝕎).AL z) Ev.P Rd
      ((routeTL X).selWord readers hreaders) closeL localL (routeStripL X) (Ev.LH z) (Ev.SH z) (Ev.PH z)
      (.comp (.table l s t) U) ((CoreVisit.ofRow
      𝕎 vm).row.y z) (CoreVisit.ofRow 𝕎 vm).row.off (CoreVisit.ofRow 𝕎 vm).row.ρ (σ z) ((CoreVisit.ofRow 𝕎 vm).sv z)
      col = some (some (g, r')))
    (hblk : blk = (coreLeafBlock (r₀ := r) ML.blocks (coreDirN Ev.P) VC.classes (coreTriples Ev.P Rd (shapeValues
      readers d (𝕩 (tq - 1))) (coreReadIdx readers d ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos
      ((𝕂).readP.run x) pc) 𝕩 (tq - 1)) (fun a => lhT (.table l s t) (CoreVisit.ofRow 𝕎 vm).row.off (CoreVisit.ofRow 𝕎
      vm).row.ρ 1 (a.1, ((𝕎).code 1 : ℕ), [])) (readerSlotList readers) (fun s' => coreReadIdx readers d
      ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 pc (coreInValue s')) (fun
      x' => typedSlot (routeTL X) readers hreaders (leftLift (routeTL X).σ [x'.1] (CoreVisit.ofRow 𝕎 vm).row.ρ) x')) (β
      + (walkRels carries (isLeafC leafL) (CoreVisit.armCL 𝕎) (CoreVisit.armCR 𝕎) (CoreVisit.armTL 𝕎) (CoreVisit.armTR
      𝕎) ML.blocks (coreDirN Ev.P) VC.classes (CoreVisit.NzF 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL
      (routeStripL X) leafL) (CoreVisit.DrF 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL (routeStripL X)
      leafL) (CoreVisit.OcF 𝕎 localL (routeStripL X) leafL (coreOutCls (routeTL X) readers hreaders VC 𝕎 (D x) localL
      (routeStripL X) leafL)) U (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm) (.table l s t) U)).length - coreWidth
      ML.blocks (coreDirN Ev.P) VC.classes)))
    {inPD outPD : CExpr (routeRd X).signature → (Equiv.Perm (ClassVariant Dp DL DR Cc))}
    {carriesD : Fin (routeRd X).signature.coupons → Bool}
    {island islC : CExpr (routeRd X).signature → Bool}
    {kindAt : ℕ → ℕ}
    (c : CExpr (routeRd X).signature)
    (ρ₀ σ₀ : (Equiv.Perm (ClassVariant Dp DL DR Cc)))
    (hread : Kd₀.readP.run x = (visitedCores inPD outPD carriesD island c ρ₀ σ₀).flatMap (coreReadDescs inPD outPD
      carriesD islC kindAt shapeAt CoreShape.inLetter))
    (hvals : ∀ dsc, Kd₀.valsProgram.run dsc = shapeCodes readers d r dsc.2.2)
    (hy : (pc, U, tq, ρc) ∈ visitedCores inPD outPD carriesD island c ρ₀ σ₀)
    (s₀ : Σ a : Fin (routeRd X).letters, Fin (readers a))
    (hone : ∀ z, D x z → ∃ s', ((𝕎).AL z).den (σ z) = [s'])
    (hlabIn : ∀ z, D x z → (Kd₀.labR x (pc, pc, CoreShape.inLetter) z : ℕ) = valueCode readers d (CoreShape.inLetter :
      CoreShape Kmax Omax) (coreInValue (coreInLetter (𝕎).AL σ s₀ z)))
    (htcl : tq - 1 ≠ pc)
    (k : Fin (Kmax + 1))
    (hclk : shapeAt (tq - 1) ρc = .closure k)
    (hkl : ∀ z, D x z → (((CoreVisit.ofRow 𝕎 vm).row.y z).take (nVars (CExpr.table (S := (routeRd X).signature) l s t))
      ++ turnsL (.table l s t) (CoreVisit.ofRow 𝕎 vm).row.off (CoreVisit.ofRow 𝕎 vm).row.ρ
      z).length = k)
    (hlabCl : ∀ z, D x z → (Kd₀.labR x (pc, tq - 1, .closure k) z : ℕ) = valueCode readers d (CoreShape.closure k :
      CoreShape Kmax Omax) (coreClosureValue (CoreVisit.ofRow 𝕎 vm) (.table l s t) (turnsL (.table l s t)
      (CoreVisit.ofRow 𝕎 vm).row.off (CoreVisit.ofRow 𝕎 vm).row.ρ z) z)) :
    CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := (routeRd X).letters) (S := (routeRd X).signature)
      (H := Equiv.Perm (ClassVariant Dp DL DR Cc)) (readers := readers) (d := d) (mv := (routeTL X).moveSel readers
        hreaders) W F 𝕂 D x pre
      VC.classes sv (fun col K z => vm.outCls (routeTL X) readers hreaders (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws
        (𝕎).AL
        (𝕎).HoutL VC (D x) col K z) blk :=
  CoreLeafData.ofOutputs (routeTL X) hreaders VC Kd₀ sP valsS stripLab stripQ stripRead pc shapeAt ρc W F D x pre sv
      blk hpre Lb hLb 𝕎 Ev closeL localL (routeStripL X) leafL carries Tab Rd l s t U vm hcl h₀ hocc hroot houtP hinP
      hcR hTv hletv hvis hrep (fun Z hZs y hy => (routeGood_old X (routeTyping X) ML hML (routePerm X) y (hZ Z hZs y
      hy)).1) (routeStripOuter_lines X ML hML (eraseDecorated Pw)) hLN hp hclose hdisj hU tq β hL posD tokOfBlock hdir
      hcount turnsL turnsProgram lhT phT idIdx wtIdx repB op cls colMap dg HE HP HS Hn HW hreach hrefs hfib hplace hlen σ hsv
      hblk c ρ₀ σ₀ hread hvals hy s₀ hone hlabIn htcl k hclk hkl hlabCl


include hML in
/-- **The data of the block of an island core of the route at the relifting walk, from the readings of the core**
(Lemmas 14.36 and 14.37): `routeCoreLeafData` with the places and the shapes of the
readings at the shapes `ξR` of the readings, which agree with the shapes at every lift, moved to the shape of the head
of the core (`CoreReadPlaces.toHead`, `CoreReadShapes.toHead`): the reached nodes of the core lie before its root. -/
def routeCoreLeafDataI
    (W F : LabelSegment bits q r arity)
    (D : (x : Context) → (Fin (arity x) → Fin q) → Prop)
    (x : Context)
    (pre : FoldDefs r)
    (sv : Fin ML.blocks → (Fin (arity x) → Fin q) → Prop)
    (blk : FoldDefs r)
    (hpre : fibreDefs id (labelsRds W (𝕂).segment F x) <+: pre)
    (Lb : ℕ)
    (hLb : (fibreDefs id (labelsRds W (𝕂).segment F x)).length ≤ Lb)
    (un : Fin (routeTDatum X).letters → Fin (routeRd X).letters)
    (hun : ∀ x', (routeTDatum X).readerCount x' = readers (un x'))
    (act : (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (routeTDatum X).Perms → (routeTDatum X).Perms)
    (tl : Letter → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → Letter) (loT : Letter → Fin (routeTDatum X).letters)
    {Am : (Equiv.Perm (ClassVariant Dp DL DR Cc)) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {τm : (Equiv.Perm (ClassVariant Dp DL DR Cc)) → Equiv.Perm (Σ s', Fin ((routeTDatum X).slots s'))}
    (hτ : SlotTwist (routeTL X) Am act readers hreaders τm) (Pw : DecoProgram)
    (D₀Z : (Fin (arity x) → Fin q) → DecoReading (routeRd X))
    (hcountR : ∀ a, (routeRd X).readerCount (un a) = (routeTDatum X).readerCount a)
    (vZ : (Fin (arity x) → Fin q) → ℕ → (routeTDatum X).Perms) (κ : ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)))
    (hunlo : ∀ l' a, un ((routeTL X).lo l' a) = a)
    (hlo : ∀ y l', loT (tl y l') = (routeTL X).lo l' ((routeEx X).letterOf y))
    (hdual : ∀ y l', tl (dualLetter y) ((routeTL X).σ ((routeEx X).letterOf y) * l') = dualLetter (tl y l'))
    (hmate : ∀ y, (routeTL X).σ ((routeEx X).letterOf (dualLetter y)) = ((routeTL X).σ ((routeEx X).letterOf y))⁻¹)
    (hS : (routeTL X).ActsOnSorts readers hreaders act) (code : (routeTDatum X).Perms ↪ Fin d)
    (HoutL : (z : Fin (arity x) → Fin q) → CExpr (routeRd X).signature → List (Fin d) → ℕ → (Equiv.Perm (ClassVariant
      Dp DL DR Cc)) →
      (liftSelReliftTD (routeEx X).letterOf tl loT hτ Pw (D₀Z z) un hcountR (vZ z) κ hun hunlo hlo hdual hmate
        hS).Sel →
      (liftSelReliftTD (routeEx X).letterOf tl loT hτ Pw (D₀Z z) un hcountR (vZ z) κ hun hunlo hlo hdual hmate
        hS).Sel)
    (Ev : CoreEval 𝕎 ML hsize Λ val)
    (closeL : ℕ → Bool)
    (localL : ℕ → Bool)
    (leafL : ℕ → Bool)
    (carries : Fin (routeRd X).signature.coupons → Bool)
    (Tab : EvenTables ML hsize Λ val)
    (Rd : ReadTables Ev.P Tab)
    (l : ℕ)
    (s : ℕ × Bool)
    (t : ℕ × Bool)
    (U : CExpr (routeRd X).signature)
    (vm : RowVisit (routeRd X).signature (Equiv.Perm (ClassVariant Dp DL DR Cc)) (Fin (arity x) → Fin q) (fun z =>
      ((𝕎).AL z).Sel) d)
    (hcl : vm.node = .comp (.table l s t) U)
    {Zs : List Word}
    {v₀ : RowVisit (routeRd X).signature (Equiv.Perm (ClassVariant Dp DL DR Cc)) (Fin (arity x) → Fin q) (fun z =>
      ((𝕎).AL z).Sel) d}
    (h₀ : RowVisits (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL carries (fun _ => false) v₀ vm)
    (hocc : occReadNode carries (.table l s t) U = false)
    (hroot : ∃ E ps, CExpr.expandVars (routeEx X) (𝕎).ws v₀.node = some (E, ps))
    (houtP : ∀ (c : CExpr (routeRd X).signature) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ},
      CExpr.expandVars (routeEx X) (𝕎).ws c = some (E, ps) → (𝕎).outP c = wordPerm (routeTL X).σ E.2.1)
    (hinP : ∀ (c : CExpr (routeRd X).signature) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ},
      CExpr.expandVars (routeEx X) (𝕎).ws c = some (E, ps) → (𝕎).inProgram c = wordPerm (routeTL X).σ E.1)
    (hcR : ∀ v, RowVisits (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL carries (fun _ => false) v₀ v → ∀
      f g, v.node =
      .comp f g → ∀ z, D x z → v.CompRelift readers (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL f g z)
    (hTv : ∀ v, RowVisits (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL carries (fun _ => false) v₀ v → ∀
      f g, v.node =
      .tensor f g → ∀ z, D x z → v.TensorMoves readers (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL f g z)
    (hletv : ∀ v, RowVisits (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL carries (fun _ => false) v₀ v →
      ∀ z, D x z → ∀
      {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}, CExpr.expandVars (routeEx X) (𝕎).ws v.node = some (E,
      ps) → TSel.letters (v.outSel readers (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (𝕎).AL (𝕎).HoutL z) = E.2.1)
    (hvis : ∀ l c, (routeTL X).Reached ML l c → (VC.classOf l c).isSome)
    (hrep : ∀ l c Kc, (routeTL X).Reached ML l c → VC.classOf l c = some Kc → (routeTL X).Reached ML (VC.rep Kc).1
      (VC.rep Kc).2)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, y.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (hLN : LeafNodesAt leafL Zs (𝕎).ws U)
    (hp : ProbeWords (𝕎).ws (isLocalC closeL localL) (isStripC (routeStripL X)) U)
    (hclose : closeL l = true)
    (hdisj : ∀ l, (routeStripL X) l = true → closeL l = false ∧ localL l = false)
    (hU : EnlargedC localL (routeStripL X) leafL U)
    (tq : ℕ)
    (β : ℕ)
    (hL : Lb ≤ β)
    (posD : ℕ → Fin ML.blocks → ℕ)
    (tokOfBlock : ℕ → ℕ)
    (hdir : coreDirN Ev.P + 1 ≤ r)
    (hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r)
    (turnsL : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Fin (arity x) → Fin q) →
      List (Fin d))
    (turnsProgram : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Fin (arity x) → Fin q) →
      List (Fin d))
    (lhT : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Equiv.Perm (ClassVariant Dp DL
      DR Cc)) → CoreValue readers d → Ev.P.LEntry)
    (phT : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Equiv.Perm (ClassVariant Dp DL
      DR Cc)) → CoreValue readers d → Fin ML.blocks → Ev.P.Entry)
    (idIdx : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Equiv.Perm (ClassVariant Dp
      DL DR Cc)) → Fin ML.blocks → Fin VC.classes → ℕ)
    (wtIdx : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Equiv.Perm (ClassVariant Dp
      DL DR Cc)) → Fin ML.blocks → Fin VC.classes → ℕ)
    (repB : Fin VC.classes → Fin ML.blocks)
    (op : Fin q → Fin q → Fin q → Fin q)
    (cls : (Equiv.Perm (ClassVariant Dp DL DR Cc)) → Fin ML.blocks → Option (Fin VC.classes))
    (colMap : CoreVisit.Of 𝕎 → (Fin (arity x) → Fin q) → Fin ML.blocks → Option (Fin ML.blocks))
    (dg : CoreVisit.Of 𝕎 → (Fin (arity x) → Fin q) → Prop)
    (ξR : ℕ → CoreShape Kmax Omax) (hshR : ∀ t ρ, shapeAt t ρ = ξR t)
    (hpcU : tq + U.tokens.length ≤ pc)
    (htokB : ∀ w tv st f g, CoreReachedAt 𝕎 Ev leafL VC.classes carries (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm)
      (.table l s t) U, tq, β) (w, tv, st) → w.row.node = .comp f g →
        coreKind localL (routeStripL X) leafL (.comp f g) = .local →
          tokOfBlock (coreArmBlock 𝕎 Ev leafL VC.classes carries st f) = EvenProg.rootAt tv (.comp f g))
    (hE : CoreEvalTables 𝕎 Ev (D x) closeL localL (routeStripL X) leafL turnsL turnsProgram lhT phT)
    (hP : CoreReadPlaces 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL (routeStripL X) leafL VC.classes
      carries turnsL turnsProgram ξR (descPos ((𝕂).readP.run x) pc) posD tokOfBlock ((𝕂).readP.run x) (𝕂).valsProgram.run ((𝕂).labR
      x) ((𝕂).dirP.run x) ((𝕂).labD x) hdir (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm) (.table l s t) U, tq, β))
    (hSh : CoreReadShapes 𝕎 Ev (D x) localL (routeStripL X) leafL VC.classes carries turnsL turnsProgram ξR tokOfBlock
      (CoreVisit.ofRow 𝕎 vm) (.table l s t) U tq β)
    (Hn : CoreNative 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL (routeStripL X) leafL carries op cls
      colMap dg (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm) (.table l s t) U))
    (HW : CoreSegWordTables 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL (routeStripL X) leafL VC.classes
      carries (coreOutCls (routeTL X) readers hreaders VC 𝕎 (D x) localL (routeStripL X) leafL) (FoldRel (D x) (fun _ _
      => False) (labelsLab W (𝕂).segment F x) pre) Lb idIdx wtIdx repB cls colMap dg (CoreVisit.armCR 𝕎
      (CoreVisit.ofRow 𝕎 vm) (.table l s t) U, tq, β))
    (hreach : ∀ w tv st f g, CoreReachedAt 𝕎 Ev leafL VC.classes carries (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm)
      (.table l s t) U, tq, β) (w, tv, st) → w.row.node = .tensor f g → coreKind localL (routeStripL X) leafL (.tensor f
      g) = .tensor → ∀ col z g₂ r', (fun l c => (routeTL X).Reached
      ML l c) w.row.ρ col → D x z → CoreVisit.entryOf 𝕎 Ev (CoreVisit.armTR 𝕎 w f g) z col = some (some (g₂, r')) →
      (fun l c => (routeTL X).Reached ML l c) (permLift ((𝕎).outP g) w.row.ρ) (Ev.P.outLeft r'))
    (hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL) (CoreVisit.armCL 𝕎) (CoreVisit.armCR 𝕎)
      (CoreVisit.armTL 𝕎) (CoreVisit.armTR 𝕎) ML.blocks (coreDirN Ev.P) VC.classes (CoreVisit.NzF 𝕎 Ev (fun l c =>
      (routeTL X).Reached ML l c) (D x) localL (routeStripL X) leafL) (CoreVisit.DrF 𝕎 Ev (fun l c => (routeTL
      X).Reached ML l c) (D x) localL (routeStripL X) leafL) (CoreVisit.OcF 𝕎 localL (routeStripL X) leafL (coreOutCls
      (routeTL X) readers hreaders VC 𝕎 (D x) localL (routeStripL X) leafL)) U (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎
      vm) (.table l s t) U)).length = siteDefs (coreWidth ML.blocks (coreDirN Ev.P) VC.classes) (𝕎).inProgram (𝕎).outP carries
      (isLeafC leafL) (coreBlkC localL (routeStripL X) leafL ML.blocks (coreDirN Ev.P) VC.classes (coreLocSup readers d
      𝕎 Ev ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 tokOfBlock lhT)
      (coreLocDir readers d 𝕎 Ev ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩
      tokOfBlock lhT) wtIdx repB (coreSLab (routeRd X).signature (Equiv.Perm (ClassVariant Dp DL DR Cc)) (W.lenP.run x)
      ((𝕂).readP.run x).length posD) (coreDCode 𝕎 Ev hdir)) (coreBlkT (r₀ := r) localL (routeStripL X) leafL ML.blocks
      (coreDirN Ev.P) VC.classes (fun c _ ρ _ => tensPairsOf Ev.P ((𝕎).act (coreTensTwist readers d 𝕎 c ρ)))
      (fun c _ ρ _ => tensDirOf Ev.P ((𝕎).act (coreTensTwist readers d 𝕎 c ρ)))
      (coreDirOutLeft Ev.P) (fun K => (VC.rep K).2))
      (coreBlkL (r₀ := r) localL (routeStripL X) leafL ML.blocks (coreDirN Ev.P) VC.classes (coreLSup readers d 𝕎 Ev
      ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 (fun l c => (routeTL
      X).Reached ML l c) phT) (coreLDir readers d 𝕎 Ev ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos
      ((𝕂).readP.run x) pc) 𝕩 (fun l c => (routeTL X).Reached ML l c) phT) (coreLOut readers d ((secondFibreBaseProgram
      W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 (fun l c => (routeTL X).Reached ML l c)
      (coreOutT (routeTL X) readers hreaders VC 𝕎)) idIdx) U tq ((CoreVisit.ofRow 𝕎 vm).row.off + nWord (CExpr.table
      (S := (routeRd X).signature) l s t)) (CoreVisit.ofRow 𝕎 vm).row.ρ 1 β)
    (hlen : β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL 𝕎) (CoreVisit.armCR 𝕎) (CoreVisit.armTL 𝕎)
      (CoreVisit.armTR 𝕎) ML.blocks (coreDirN Ev.P) VC.classes (CoreVisit.NzF 𝕎 Ev (fun l c => (routeTL X).Reached ML l
      c) (D x) localL (routeStripL X) leafL) (CoreVisit.DrF 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL
      (routeStripL X) leafL) (CoreVisit.OcF 𝕎 localL (routeStripL X) leafL (coreOutCls (routeTL X) readers hreaders VC
      𝕎 (D x) localL (routeStripL X) leafL)) U (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm) (.table l s t) U)).length ≤
      pre.length)
    (σ : (z : Fin (arity x) → Fin q) → ((𝕎).AL z).Sel)
    (hsv : ∀ col z, sv col z ↔ (fun l c => (routeTL X).Reached ML l c) (CoreVisit.ofRow 𝕎 vm).row.ρ col ∧ D x z ∧ ∃ g
      r', islandHPL (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws (routeTL X).σ ((𝕎).AL z) Ev.P Rd
      ((routeTL X).selWord readers hreaders) closeL localL (routeStripL X) (Ev.LH z) (Ev.SH z) (Ev.PH z)
      (.comp (.table l s t) U) ((CoreVisit.ofRow
      𝕎 vm).row.y z) (CoreVisit.ofRow 𝕎 vm).row.off (CoreVisit.ofRow 𝕎 vm).row.ρ (σ z) ((CoreVisit.ofRow 𝕎 vm).sv z)
      col = some (some (g, r')))
    (hblk : blk = (coreLeafBlock (r₀ := r) ML.blocks (coreDirN Ev.P) VC.classes (coreTriples Ev.P Rd (shapeValues
      readers d (𝕩 (tq - 1))) (coreReadIdx readers d ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos
      ((𝕂).readP.run x) pc) 𝕩 (tq - 1)) (fun a => lhT (.table l s t) (CoreVisit.ofRow 𝕎 vm).row.off (CoreVisit.ofRow 𝕎
      vm).row.ρ 1 (a.1, ((𝕎).code 1 : ℕ), [])) (readerSlotList readers) (fun s' => coreReadIdx readers d
      ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 pc (coreInValue s')) (fun
      x' => typedSlot (routeTL X) readers hreaders (leftLift (routeTL X).σ [x'.1] (CoreVisit.ofRow 𝕎 vm).row.ρ) x')) (β
      + (walkRels carries (isLeafC leafL) (CoreVisit.armCL 𝕎) (CoreVisit.armCR 𝕎) (CoreVisit.armTL 𝕎) (CoreVisit.armTR
      𝕎) ML.blocks (coreDirN Ev.P) VC.classes (CoreVisit.NzF 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL
      (routeStripL X) leafL) (CoreVisit.DrF 𝕎 Ev (fun l c => (routeTL X).Reached ML l c) (D x) localL (routeStripL X)
      leafL) (CoreVisit.OcF 𝕎 localL (routeStripL X) leafL (coreOutCls (routeTL X) readers hreaders VC 𝕎 (D x) localL
      (routeStripL X) leafL)) U (CoreVisit.armCR 𝕎 (CoreVisit.ofRow 𝕎 vm) (.table l s t) U)).length - coreWidth
      ML.blocks (coreDirN Ev.P) VC.classes)))
    {inPD outPD : CExpr (routeRd X).signature → (Equiv.Perm (ClassVariant Dp DL DR Cc))}
    {carriesD : Fin (routeRd X).signature.coupons → Bool}
    {island islC : CExpr (routeRd X).signature → Bool}
    {kindAt : ℕ → ℕ}
    (c : CExpr (routeRd X).signature)
    (ρ₀ σ₀ : (Equiv.Perm (ClassVariant Dp DL DR Cc)))
    (hread : Kd₀.readP.run x = (visitedCores inPD outPD carriesD island c ρ₀ σ₀).flatMap (coreReadDescs inPD outPD
      carriesD islC kindAt shapeAt CoreShape.inLetter))
    (hvals : ∀ dsc, Kd₀.valsProgram.run dsc = shapeCodes readers d r dsc.2.2)
    (hy : (pc, U, tq, ρc) ∈ visitedCores inPD outPD carriesD island c ρ₀ σ₀)
    (s₀ : Σ a : Fin (routeRd X).letters, Fin (readers a))
    (hone : ∀ z, D x z → ∃ s', ((𝕎).AL z).den (σ z) = [s'])
    (hlabIn : ∀ z, D x z → (Kd₀.labR x (pc, pc, CoreShape.inLetter) z : ℕ) = valueCode readers d (CoreShape.inLetter :
      CoreShape Kmax Omax) (coreInValue (coreInLetter (𝕎).AL σ s₀ z)))
    (htcl : tq - 1 ≠ pc)
    (k : Fin (Kmax + 1))
    (hclk : shapeAt (tq - 1) ρc = .closure k)
    (hkl : ∀ z, D x z → (((CoreVisit.ofRow 𝕎 vm).row.y z).take (nVars (CExpr.table (S := (routeRd X).signature) l s t))
      ++ turnsL (.table l s t) (CoreVisit.ofRow 𝕎 vm).row.off (CoreVisit.ofRow 𝕎 vm).row.ρ
      z).length = k)
    (hlabCl : ∀ z, D x z → (Kd₀.labR x (pc, tq - 1, .closure k) z : ℕ) = valueCode readers d (CoreShape.closure k :
      CoreShape Kmax Omax) (coreClosureValue (CoreVisit.ofRow 𝕎 vm) (.table l s t) (turnsL (.table l s t)
      (CoreVisit.ofRow 𝕎 vm).row.off (CoreVisit.ofRow 𝕎 vm).row.ρ z) z)) :
    CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := (routeRd X).letters) (S := (routeRd X).signature)
      (H := Equiv.Perm (ClassVariant Dp DL DR Cc)) (readers := readers) (d := d) (mv := (routeTL X).moveSel readers
        hreaders) W F 𝕂 D x pre
      VC.classes sv (fun col K z => vm.outCls (routeTL X) readers hreaders (𝕎).code (𝕎).act (𝕎).inProgram (𝕎).outP (𝕎).ws
        (𝕎).AL
        (𝕎).HoutL VC (D x) col K z) blk :=
  routeCoreLeafData X ML hML hreaders VC Kd₀ sP valsS stripLab stripQ stripRead pc shapeAt ρc W F D x pre sv blk hpre
    Lb hLb un hun act tl loT hτ Pw D₀Z hcountR vZ κ hunlo hlo hdual hmate hS code HoutL Ev closeL localL leafL carries
    Tab Rd l s t U vm hcl h₀ hocc hroot houtP hinP hcR hTv hletv hvis hrep hZ hLN hp hclose hdisj hU tq β hL posD
    tokOfBlock hdir hcount turnsL turnsProgram lhT phT idIdx wtIdx repB op cls colMap dg hE
    (hP.toHead CoreShape.inLetter pc (fun t' => shapeAt t' ρc) hpcU (fun t _ => hshR t ρc) htokB)
    (hSh.toHead CoreShape.inLetter pc (fun t' => shapeAt t' ρc) hpcU (fun t _ => hshR t ρc) htokB) Hn HW hreach hrefs
    hfib hplace hlen σ hsv hblk c ρ₀ σ₀ hread hvals hy s₀ hone hlabIn htcl k hclk hkl hlabCl

end Route

end SymPlGH.Record.Direct
