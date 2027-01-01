module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafDataOf
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafOutputs

/-!
# The data of the block of an island core with its output classes

Lemma 14.36 (the output classes over a concatenation), Lemma 14.36 (the output classes of the
island node are those of its enlarged root), Lemma 14.37.

The data of the block of an island core with its head readings (`CoreLeafData.ofHead`) at the visit of the island node
of the walk of the text read as a visit of the walk of its core (`CoreVisit.ofRow`), with the output classes of the
visits `coreOutCls`, the tables of the leaves `coreOutT`, the columns of the representatives of the visible classes, the
reached columns as the columns of the supports, and the output classes of the island node as the output classes of the
block; the recursion of the output classes and the output classes of the island node are `coreLeaf_outputs`:
`CoreLeafData.ofOutputs`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr Word LeafNodesAt)
open SymPlGH.Evaluation.Summation (FoldDefs DenotesAt FoldRel)
open EvenProg (rootAt)

section Outputs

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Θ : Type} {eΘ : BitEncoding Θ}
  (T : LiftedLetters R n H) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (VC : WordClasses T M)
  {Kmax Omax : ℕ} {eΞ : BitEncoding (CoreShape Kmax Omax)}
  (Kd₀ : DescLabels bits q r arity (readDescBits eΞ) eΘ)
  (sP : Program Context (List (ℕ × ℕ × (CoreShape Kmax Omax × Option ℕ))) bits (listBitEncoding (stripDescBits eΞ)))
  (valsS : List (Fin r)) (stripLab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r)
  (stripQ : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
  (stripRead : ∀ x p (a : Fin (arity x) → Fin q), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)
  (pc : ℕ) (shapeAt : ℕ → H → CoreShape Kmax Omax) (ρc : H)

set_option hygiene false in
/-- The labels of the readings of the visited cores followed by the readings of the word subdivisions. -/
local notation "𝕂" => withStrips Kd₀ sP valsS stripLab stripQ stripRead

set_option hygiene false in
/-- The shapes of the readings of the core. -/
local notation "𝕩" => coreHeadShape CoreShape.inLetter pc fun t' => shapeAt t' ρc

/-- **The data of the block of an island core with its head readings and its output classes**
(Lemmas 14.36 and 14.37): `CoreLeafData.ofHead` at the visit `CoreVisit.ofRow Wk vm` of the island
node `vm` of the walk of the
text, with the output classes `coreOutCls` of the visits of the walk of the core, the tables `coreOutT`, the columns of
the representatives of the classes and the output classes of the island node (`coreLeaf_outputs`). -/
def CoreLeafData.ofOutputs (W F : LabelSegment bits q r arity)
    (D : (x : Context) → (Fin (arity x) → Fin q) → Prop)
    (x : Context)
    (pre : FoldDefs r)
    (sv : Fin M.blocks → (Fin (arity x) → Fin q) → Prop)
    (blk : FoldDefs r)
    (hpre : fibreDefs id (labelsRds W (𝕂).segment F x) <+: pre)
    (Lb : ℕ)
    (hLb : (fibreDefs id (labelsRds W (𝕂).segment F x)).length ≤ Lb)
    (Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin (arity x) → Fin q))
    (Ev : CoreEval Wk M hsize Λ val)
    (closeL : ℕ → Bool)
    (localL : ℕ → Bool)
    (stripL : ℕ → Bool)
    (leafL : ℕ → Bool)
    (carries : Fin S.coupons → Bool)
    (Tab : EvenTables M hsize Λ val)
    (Rd : ReadTables Ev.P Tab)
    (l : ℕ)
    (s : ℕ × Bool)
    (t : ℕ × Bool)
    (U : CExpr S)
    (vm : RowVisit S H (Fin (arity x) → Fin q) (fun z => (Wk.AL z).Sel) d)
    (hcl : vm.node = .comp (.table l s t) U)
    {X : CompressedExpansion S} {Zs : List Word} {v₀ : RowVisit S H (Fin (arity x) → Fin q) (fun z => (Wk.AL z).Sel) d}
    (h₀ : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ vm)
    (hocc : occReadNode carries (.table l s t) U = false)
    (hroot : ∃ E ps, CExpr.expandVars X Wk.ws v₀.node = some (E, ps))
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
      Wk.outP c = wordPerm T.σ E.2.1)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
      Wk.inProgram c = wordPerm T.σ E.1)
    (hcR : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v →
      ∀ f g, v.node = .comp f g → ∀ z, D x z →
        v.CompRelift readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL f g z)
    (hTv : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v →
      ∀ f g, v.node = .tensor f g → ∀ z, D x z →
        v.TensorMoves readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL f g z)
    (hletv : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v →
      ∀ z, D x z → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws v.node = some (E, ps) →
        TSel.letters (v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1)
    (hvis : ∀ l c, T.Reached M l c → (VC.classOf l c).isSome)
    (hrep : ∀ l c Kc, T.Reached M l c → VC.classOf l c = some Kc → T.Reached M (VC.rep Kc).1 (VC.rep Kc).2)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, ∀ l, M.isLine (T.lo l (X.letterOf y)))
    (hstrip : StripOuterLetters X Wk.ws (fun a => ∀ l, M.isLine (T.lo l a)) stripL)
    (hLN : LeafNodesAt leafL Zs Wk.ws U) (hp : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) U)
    (hclose : closeL l = true)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hU : EnlargedC localL stripL leafL U)
    (tq : ℕ)
    (β : ℕ)
    (hL : Lb ≤ β)
    (posD : ℕ → Fin M.blocks → ℕ)
    (tokOfBlock : ℕ → ℕ)
    (hdir : coreDirN Ev.P + 1 ≤ r)
    (hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r)
    (turnsL : CExpr S → ℕ → H → (Fin (arity x) → Fin q) → List (Fin d))
    (turnsProgram : CExpr S → ℕ → H → (Fin (arity x) → Fin q) → List (Fin d))
    (lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry)
    (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry)
    (idIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin VC.classes → ℕ)
    (wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin VC.classes → ℕ)
    (repB : Fin VC.classes → Fin M.blocks)
    (op : Fin q → Fin q → Fin q → Fin q)
    (cls : H → Fin M.blocks → Option (Fin VC.classes))
    (colMap : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Fin M.blocks → Option (Fin M.blocks))
    (dg : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Prop)
    (HE : CoreEvalTables Wk Ev (D x) closeL localL stripL leafL turnsL turnsProgram lhT phT)
    (HP : CoreReadPlaces Wk Ev (fun l c => T.Reached M l c) (D x) localL stripL leafL VC.classes carries turnsL turnsProgram
      𝕩 (descPos ((𝕂).readP.run x) pc)
      posD tokOfBlock ((𝕂).readP.run x) (𝕂).valsProgram.run ((𝕂).labR x) ((𝕂).dirP.run x) ((𝕂).labD x) hdir (CoreVisit.armCR
      Wk (CoreVisit.ofRow Wk vm) (.table l s t) U, tq, β))
    (HS : CoreReadShapes Wk Ev (D x) localL stripL leafL VC.classes carries turnsL turnsProgram 𝕩 tokOfBlock (CoreVisit.ofRow
      Wk vm) (.table l s t) U tq β)
    (Hn : CoreNative Wk Ev (fun l c => T.Reached M l c) (D x) localL stripL leafL carries op cls colMap dg
      (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) (.table l s t)
      U))
    (HW : CoreSegWordTables Wk Ev (fun l c => T.Reached M l c) (D x) localL stripL leafL VC.classes carries (coreOutCls
      T readers hreaders VC Wk (D x) localL stripL leafL) (FoldRel (D x) (fun _ _ => False)
      (labelsLab W (𝕂).segment F x) pre) Lb idIdx wtIdx repB cls colMap dg (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm)
        (.table l s t) U, tq,
      β))
    (hreach : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm)
      (.table l s t) U, tq, β) (w, tv,
      st) → w.row.node = .tensor f g → coreKind localL stripL leafL (.tensor f g) = .tensor → ∀ col z g₂ r', (fun l c =>
      T.Reached M l c) w.row.ρ col → D x z →
        CoreVisit.entryOf Wk Ev (CoreVisit.armTR
      Wk w f g) z col = some (some (g₂, r')) → (fun l c => T.Reached M l c) (permLift (Wk.outP g) w.row.ρ)
        (Ev.P.outLeft r'))
    (hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) VC.classes (CoreVisit.NzF Wk Ev (fun l c =>
        T.Reached M l c) (D x) localL stripL
      leafL) (CoreVisit.DrF Wk Ev (fun l c => T.Reached M l c) (D x) localL stripL leafL) (CoreVisit.OcF Wk localL
        stripL leafL (coreOutCls T readers hreaders VC Wk (D x) localL stripL leafL)) U
      (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) (.table l s t) U)).length = siteDefs (coreWidth M.blocks (coreDirN
        Ev.P) VC.classes) Wk.inProgram Wk.outP
      carries (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) VC.classes (coreLocSup readers d
        Wk Ev
      ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 tokOfBlock lhT) (coreLocDir
      readers d Wk Ev ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 tokOfBlock
      lhT) wtIdx repB (coreSLab S H (W.lenP.run x) ((𝕂).readP.run x).length posD) (coreDCode Wk Ev hdir)) (coreBlkT (r₀
      := r) localL stripL leafL M.blocks (coreDirN Ev.P) VC.classes (fun c _ ρ _ => tensPairsOf Ev.P (Wk.act
        (coreTensTwist
      readers d Wk c ρ))) (fun c _ ρ _ => tensDirOf Ev.P (Wk.act (coreTensTwist readers d Wk c ρ))) (coreDirOutLeft
      Ev.P) (fun K => (VC.rep K).2)) (coreBlkL (r₀ := r) localL stripL leafL M.blocks (coreDirN Ev.P) VC.classes
        (coreLSup readers d Wk Ev
      ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 (fun l c => T.Reached M l
        c) phT) (coreLDir readers d
      Wk Ev ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 (fun l c =>
        T.Reached M l c) phT) (coreLOut
      readers d ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 (fun l c =>
        T.Reached M l c) (coreOutT T readers hreaders VC Wk)) idIdx) U
      tq ((CoreVisit.ofRow Wk vm).row.off + nWord (CExpr.table (S := S) l s t)) (CoreVisit.ofRow Wk vm).row.ρ 1 β)
    (hlen : β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk)
      (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) VC.classes (CoreVisit.NzF Wk Ev (fun l c => T.Reached M l c) (D x)
        localL stripL leafL) (CoreVisit.DrF
      Wk Ev (fun l c => T.Reached M l c) (D x) localL stripL leafL) (CoreVisit.OcF Wk localL stripL leafL (coreOutCls T
        readers hreaders VC Wk (D x) localL stripL leafL)) U (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) (.table l s
      t) U)).length ≤ pre.length)
    (σ : (z : Fin (arity x) → Fin q) → (Wk.AL z).Sel)
    (hsv : ∀ col z, sv col z ↔ (fun l c => T.Reached M l c) (CoreVisit.ofRow Wk vm).row.ρ col ∧ D x z ∧ ∃ g r',
      islandHPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws T.σ (Wk.AL
      z) Ev.P Rd (T.selWord readers hreaders) closeL localL stripL (Ev.LH z) (Ev.SH z) (Ev.PH z) (.comp (.table l s t)
      U) ((CoreVisit.ofRow Wk vm).row.y z) (CoreVisit.ofRow Wk vm).row.off (CoreVisit.ofRow Wk vm).row.ρ (σ z)
        ((CoreVisit.ofRow Wk vm).sv z) col = some (some (g, r')))
    (hblk : blk = (coreLeafBlock (r₀ := r) M.blocks (coreDirN Ev.P) VC.classes (coreTriples Ev.P Rd (shapeValues
      readers d (𝕩
      (tq - 1))) (coreReadIdx readers d ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x)
      pc) 𝕩 (tq - 1)) (fun a => lhT (.table l s t) (CoreVisit.ofRow Wk vm).row.off (CoreVisit.ofRow Wk vm).row.ρ 1
        (a.1, (Wk.code 1 : ℕ), [])) (readerSlotList
      readers) (fun s' => coreReadIdx readers d ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos
      ((𝕂).readP.run x) pc) 𝕩 pc (coreInValue s')) (fun x' => typedSlot T readers hreaders (leftLift T.σ [x'.1]
        (CoreVisit.ofRow Wk vm).row.ρ)
      x')) (β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk)
      (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) VC.classes (CoreVisit.NzF Wk Ev (fun l c => T.Reached M l c) (D x)
        localL stripL leafL) (CoreVisit.DrF
      Wk Ev (fun l c => T.Reached M l c) (D x) localL stripL leafL) (CoreVisit.OcF Wk localL stripL leafL (coreOutCls T
        readers hreaders VC Wk (D x) localL stripL leafL)) U (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) (.table l s
      t) U)).length - coreWidth M.blocks (coreDirN Ev.P) VC.classes)))
    {inPD outPD : CExpr S → H}
    {carriesD : Fin S.coupons → Bool}
    {island islC : CExpr S → Bool}
    {kindAt : ℕ → ℕ}
    (c : CExpr S)
    (ρ₀ σ₀ : H)
    (hread : Kd₀.readP.run x = (visitedCores inPD outPD carriesD island c ρ₀ σ₀).flatMap
      (coreReadDescs inPD outPD carriesD islC kindAt shapeAt CoreShape.inLetter))
    (hvals : ∀ dsc, Kd₀.valsProgram.run dsc = shapeCodes readers d r dsc.2.2)
    (hy : (pc, U, tq, ρc) ∈ visitedCores inPD outPD carriesD island c ρ₀ σ₀)
    (s₀ : Σ a : Fin n, Fin (readers a))
    (hone : ∀ z, D x z → ∃ s', (Wk.AL z).den (σ z) = [s'])
    (hlabIn : ∀ z, D x z → (Kd₀.labR x (pc, pc, CoreShape.inLetter) z : ℕ) =
      valueCode readers d (CoreShape.inLetter : CoreShape Kmax Omax) (coreInValue (coreInLetter Wk.AL σ s₀ z)))
    (htcl : tq - 1 ≠ pc)
    (k : Fin (Kmax + 1))
    (hclk : shapeAt (tq - 1) ρc = .closure k)
    (hkl : ∀ z, D x z → (((CoreVisit.ofRow Wk vm).row.y z).take (nVars (CExpr.table (S := S) l s t)) ++
      turnsL (.table l s t) (CoreVisit.ofRow Wk vm).row.off (CoreVisit.ofRow Wk vm).row.ρ z).length = k)
    (hlabCl : ∀ z, D x z → (Kd₀.labR x (pc, tq - 1, .closure k) z : ℕ) =
      valueCode readers d (CoreShape.closure k : CoreShape Kmax Omax)
        (coreClosureValue (CoreVisit.ofRow Wk vm) (.table l s t) (turnsL (.table l s t) (CoreVisit.ofRow Wk vm).row.off
          (CoreVisit.ofRow Wk vm).row.ρ z) z)) :
    CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := n) (S := S) (H := H) (readers := readers) (d := d)
      (mv := T.moveSel readers hreaders) W F 𝕂 D x pre VC.classes sv (fun col K z => vm.outCls T readers hreaders
        Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL VC (D x) col K z) blk :=
  have houts := coreLeaf_outputs (T := T) (readers := readers) (hreaders := hreaders) (VC := VC) (Ev := Ev)
    (D := D x) (closeL := closeL) (carries := carries) (tq := tq) (β := β) h₀ hcl hocc hU hroot houtP hinP hcR hTv
    hletv hvis hrep hdisj hZ hstrip hLN hp turnsProgram
  CoreLeafData.ofHead T hreaders Kd₀ sP valsS stripLab stripQ stripRead pc shapeAt ρc W F D x pre VC.classes sv (fun
      col K z => vm.outCls T readers hreaders Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL VC (D x) col K z) blk
      hpre Lb hLb Wk Ev (fun l c => T.Reached M l c) closeL localL stripL leafL carries (coreOutCls T readers hreaders
      VC Wk (D x) localL stripL leafL) Tab Rd (CoreVisit.ofRow Wk vm) l s t U hclose hdisj hU tq β hL posD tokOfBlock
      hdir hcount turnsL turnsProgram lhT phT (coreOutT T readers hreaders VC Wk) idIdx wtIdx repB (fun K => (VC.rep K).2) op
      cls colMap dg HE HP HS Hn HW houts.1 hreach hrefs hfib hplace hlen σ hsv houts.2 hblk c ρ₀ σ₀ hread hvals hy s₀
      hone hlabIn htcl k hclk hkl hlabCl

end Outputs

end SymPlGH.Evaluation.Odd.Record
