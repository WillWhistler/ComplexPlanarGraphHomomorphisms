module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafAssembly

/-!
# The block of an island core from the facts of its readings

Lemma 14.36 (the support of the enlarged root row `u_c`, and
that of the column of `J`), Lemma 14.37, with the quotient lemma of Lemma 12.4.

The identities of the nested fold of an island core follow from the facts of its readings (`coreSegHyps_route`), and
with them the block of the core denotes its support read off its hook and its output classes
(`denotesAt_coreLeafBlock_route`): `denotesAt_coreLeafBlock_tables` composes the two, in the form of the field `leaves`
of the fold of the supports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs DenotesAt FoldRel)
open EvenProg (rootAt)

section Route

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}

/-- **The block of an island core denotes its support and its output classes from the facts of its readings**
(Lemmas 14.36 and 14.37; the field `leaves` of the fold of the supports at an island core): the identities of
the nested fold of the core from the facts of its readings (`coreSegHyps_route`: the tables of the probe evaluator,
the places and the shapes of the readings, the facts of the pair test, the word tables, the output classes and the
reached output left blocks at the tensor products), and the block of the core from its hook and its output classes
(`denotesAt_coreLeafBlock_route`). -/
theorem denotesAt_coreLeafBlock_tables (W F : LabelSegment bits q r arity) (Kd : DescLabels bits q r arity eΔ eΘ)
    (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) (x : Context) (pre : FoldDefs r)
    (hpre : fibreDefs id (labelsRds W Kd.segment F x) <+: pre) {Lb : ℕ}
    (hLb : (fibreDefs id (labelsRds W Kd.segment F x)).length ≤ Lb)
    (Wk : CoreWalk R S H d mv (Fin (arity x) → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
    (ok : H → Fin M.blocks → Prop) (closeL localL stripL leafL : ℕ → Bool) {nC : ℕ} (carries : Fin S.coupons → Bool)
    (oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop)
    {Tab : EvenTables M hsize Λ val} (Rd : ReadTables Ev.P Tab) (lift : Fin n → H)
    (tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R)
    (v : CoreVisit.Of Wk) (l : ℕ) (s t : ℕ × Bool) (U : CExpr S) (hclose : closeL l = true)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false) (hU : EnlargedC localL stripL leafL U)
    (tq β : ℕ) (hL : Lb ≤ β)
    {Kmax Omax : ℕ} (ξ : ℕ → CoreShape Kmax Omax) (posR : ℕ → ℕ) (posD : ℕ → Fin M.blocks → ℕ)
    (tokOfBlock : ℕ → ℕ) (hdir : coreDirN Ev.P + 1 ≤ r) (tin tcl : ℕ)
    (hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r)
    (turnsL turnsProgram : CExpr S → ℕ → H → (Fin (arity x) → Fin q) → List (Fin d))
    (lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry)
    (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry)
    (outT : CExpr S → ℕ → H → CoreValue readers d → Fin M.blocks → Option (Fin nC))
    (idIdx wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ) (repB repO : Fin nC → Fin M.blocks)
    {op : Fin q → Fin q → Fin q → Fin q} {cls : H → Fin M.blocks → Option (Fin nC)}
    {colMap : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Prop}
    (HE : CoreEvalTables Wk Ev (D x) closeL localL stripL leafL turnsL turnsProgram lhT phT)
    (HP : CoreReadPlaces Wk Ev ok (D x) localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock
      (Kd.readP.run x) Kd.valsProgram.run (Kd.labR x) (Kd.dirP.run x) (Kd.labD x) hdir
      (CoreVisit.armCR Wk v (.table l s t) U, tq, β))
    (HS : CoreReadShapes Wk Ev (D x) localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v (.table l s t) U tq β)
    (Hn : CoreNative Wk Ev ok (D x) localL stripL leafL carries op cls colMap dg
      (CoreVisit.armCR Wk v (.table l s t) U))
    (HW : CoreSegWordTables Wk Ev ok (D x) localL stripL leafL nC carries oc
      (FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre) Lb idIdx wtIdx repB cls colMap dg
      (CoreVisit.armCR Wk v (.table l s t) U, tq, β))
    (HO : CoreOutputClasses Wk Ev ok (D x) localL stripL leafL nC carries turnsProgram oc outT repO
      (CoreVisit.armCR Wk v (.table l s t) U, tq, β))
    (hreach : ∀ w tv st f g,
      CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v (.table l s t) U, tq, β) (w, tv, st) →
      w.row.node = .tensor f g → coreKind localL stripL leafL (.tensor f g) = .tensor → ∀ col z g₂ r',
        ok w.row.ρ col → D x z → CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk w f g) z col = some (some (g₂, r')) →
          ok (permLift (Wk.outP g) w.row.ρ) (Ev.P.outLeft r'))
    (hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok (D x) localL stripL leafL) (CoreVisit.DrF Wk Ev ok (D x) localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v (.table l s t) U)).length =
        siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP carries (isLeafC leafL)
          (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC (coreLocSup readers d Wk Ev ((secondFibreBaseProgram
            W).run x) (Kd.segment.rdsProgram.run x) posR ξ tokOfBlock lhT) (coreLocDir readers d Wk Ev ((secondFibreBaseProgram
            W).run x) (Kd.segment.rdsProgram.run x) posR ξ tokOfBlock lhT) wtIdx repB (coreSLab S H (W.lenP.run x)
            (Kd.readP.run x).length posD) (coreDCode Wk Ev hdir))
          (coreBlkT (r₀ := r) localL stripL leafL M.blocks (coreDirN Ev.P) nC (fun c _ ρ _ => tensPairsOf Ev.P (Wk.act
            (coreTensTwist readers d Wk c ρ))) (fun c _ ρ _ => tensDirOf Ev.P (Wk.act (coreTensTwist readers d Wk c ρ)))
            (coreDirOutLeft Ev.P) repO)
          (coreBlkL (r₀ := r) localL stripL leafL M.blocks (coreDirN Ev.P) nC (coreLSup readers d Wk Ev
            ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ ok phT) (coreLDir readers d Wk Ev
            ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ ok phT) (coreLOut readers d ((secondFibreBaseProgram
            W).run x) (Kd.segment.rdsProgram.run x) posR ξ ok outT) idIdx) U tq
          (v.row.off + nWord (CExpr.table (S := S) l s t)) v.row.ρ 1 β)
    (hlen : β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
      (CoreVisit.NzF Wk Ev ok (D x) localL stripL leafL) (CoreVisit.DrF Wk Ev ok (D x) localL stripL leafL)
      (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v (.table l s t) U)).length ≤ pre.length)
    (σ : (z : Fin (arity x) → Fin q) → (Wk.AL z).Sel) (sv : Fin M.blocks → (Fin (arity x) → Fin q) → Prop)
    (hsv : ∀ col z, sv col z ↔ ok v.row.ρ col ∧ D x z ∧ ∃ g r',
      islandHPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws lift (Wk.AL z) Ev.P Rd tySel closeL localL stripL (Ev.LH z)
        (Ev.SH z) (Ev.PH z) (.comp (.table l s t) U) (v.row.y z) v.row.off v.row.ρ (σ z) (v.sv z) col =
          some (some (g, r')))
    (inL : (Fin (arity x) → Fin q) → Σ a : Fin n, Fin (readers a)) (hσ : ∀ z, D x z → (Wk.AL z).den (σ z) = [inL z])
    (tyL : (Σ a : Fin n, Fin (readers a)) → Σ a : Fin R.letters, Fin (R.readerCount a))
    (htyL : ∀ x', tySel [x'] (leftLift lift [x'.1] v.row.ρ) = [tyL x'])
    (hξin : ξ tin = .inLetter)
    (hposIn : ∃ dsc, (Kd.readP.run x)[posR tin]? = some dsc ∧ Kd.valsProgram.run dsc = shapeCodes readers d r (ξ tin) ∧
      ∀ z, D x z → (Kd.labR x dsc z : ℕ) = valueCode readers d (ξ tin) (coreInValue (d := d) (inL z)))
    (hposCl : ∃ dsc, (Kd.readP.run x)[posR tcl]? = some dsc ∧ Kd.valsProgram.run dsc = shapeCodes readers d r (ξ tcl) ∧
      ∀ z, D x z → (Kd.labR x dsc z : ℕ) = valueCode readers d (ξ tcl)
        (coreClosureValue v (.table l s t) (turnsL (.table l s t) v.row.off v.row.ρ z) z))
    (hξcl : ∃ k : Fin (Kmax + 1), ξ tcl = .closure k ∧ ∀ z, D x z →
      ((v.row.y z).take (nVars (CExpr.table (S := S) l s t)) ++ turnsL (.table l s t) v.row.off v.row.ρ z).length = k)
    (ov : Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop)
    (hO : ∀ col K z, ov col K z ↔ D x z ∧
      CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armCR Wk v (.table l s t) U) col K z) :
    ∀ (B : ℕ) (rel : ℕ → (Fin (arity x) → Fin q) → Prop),
      (∀ j < pre.length, rel j = FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre j) →
        pre.length ≤ B → BlockRel M.blocks nC (rel := rel) B sv ov →
          DenotesAt (D x) (labelsLab W Kd.segment F x) B (coreLeafBlock (r₀ := r) M.blocks (coreDirN Ev.P) nC
            (coreTriples Ev.P Rd (shapeValues readers d (ξ tcl))
              (coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tcl)
              (fun a => lhT (.table l s t) v.row.off v.row.ρ 1 (a.1, (Wk.code 1 : ℕ), [])) (readerSlotList readers)
              (fun s' => coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tin
                (coreInValue s')) tyL)
            (β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
              (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC
              (CoreVisit.NzF Wk Ev ok (D x) localL stripL leafL)
              (CoreVisit.DrF Wk Ev ok (D x) localL stripL leafL)
              (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v (.table l s t) U)).length -
              coreWidth M.blocks (coreDirN Ev.P) nC)) rel :=
  denotesAt_coreLeafBlock_route W F Kd D x pre hpre Wk Ev ok closeL localL stripL leafL Rd lift tySel v l s t U hclose
    hdisj hU tq β hL ξ posR tin tcl hcount turnsL turnsProgram lhT phT HE
    (coreSegHyps_route W F Kd D x pre hpre hLb Wk Ev ok closeL localL stripL leafL carries oc v (.table l s t) U tq β
      hdisj hU ξ posR posD tokOfBlock hdir hcount turnsL turnsProgram lhT phT outT idIdx wtIdx repB repO HE HP HS Hn HW HO
      hreach)
    hrefs hfib hplace hlen σ sv hsv inL hσ tyL htyL hξin hposIn hposCl hξcl ov hO

/-- **The data of the block of an island core at a visit** (Lemmas 14.36 and 14.37): the walk and the
probe evaluator of the core at the lifts, its closure and enlarged root, the places and the shapes of its readings, the
facts of its readings (the tables of the probe evaluator, the places and the shapes of the readings, the facts of the
pair test, the word tables, the output classes, the reached output left blocks at the tensor products), the placement
of its nested fold among the definitions before the nodes, its support read off its hook, its output classes, and the
block `blk` as the block of the core (`coreLeafBlock`). -/
structure CoreLeafData (W F : LabelSegment bits q r arity) (Kd : DescLabels bits q r arity eΔ eΘ) (D : (x : Context) →
    (Fin (arity x) → Fin q) → Prop) (x : Context) (pre : FoldDefs r) (nC : ℕ) (sv : Fin M.blocks → (Fin (arity x) → Fin
    q) → Prop) (ov : Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop) (blk : FoldDefs r) where
  hpre : fibreDefs id (labelsRds W Kd.segment F x) <+: pre
  Lb : ℕ
  hLb : (fibreDefs id (labelsRds W Kd.segment F x)).length ≤ Lb
  Wk : CoreWalk R S H d mv (Fin (arity x) → Fin q)
  Ev : CoreEval Wk M hsize Λ val
  ok : H → Fin M.blocks → Prop
  closeL : ℕ → Bool
  localL : ℕ → Bool
  stripL : ℕ → Bool
  leafL : ℕ → Bool
  carries : Fin S.coupons → Bool
  oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop
  Tab : EvenTables M hsize Λ val
  Rd : ReadTables Ev.P Tab
  lift : Fin n → H
  tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R
  v : CoreVisit.Of Wk
  l : ℕ
  s : ℕ × Bool
  t : ℕ × Bool
  U : CExpr S
  hclose : closeL l = true
  hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false
  hU : EnlargedC localL stripL leafL U
  tq : ℕ
  β : ℕ
  hL : Lb ≤ β
  Kmax : ℕ
  Omax : ℕ
  ξ : ℕ → CoreShape Kmax Omax
  posR : ℕ → ℕ
  posD : ℕ → Fin M.blocks → ℕ
  tokOfBlock : ℕ → ℕ
  hdir : coreDirN Ev.P + 1 ≤ r
  tin : ℕ
  tcl : ℕ
  hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r
  turnsL : CExpr S → ℕ → H → (Fin (arity x) → Fin q) → List (Fin d)
  turnsProgram : CExpr S → ℕ → H → (Fin (arity x) → Fin q) → List (Fin d)
  lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry
  phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry
  outT : CExpr S → ℕ → H → CoreValue readers d → Fin M.blocks → Option (Fin nC)
  idIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ
  wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ
  repB : Fin nC → Fin M.blocks
  repO : Fin nC → Fin M.blocks
  op : Fin q → Fin q → Fin q → Fin q
  cls : H → Fin M.blocks → Option (Fin nC)
  colMap : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Fin M.blocks → Option (Fin M.blocks)
  dg : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Prop
  HE : CoreEvalTables Wk Ev (D x) closeL localL stripL leafL turnsL turnsProgram lhT phT
  HP : CoreReadPlaces Wk Ev ok (D x) localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock (Kd.readP.run
    x) Kd.valsProgram.run (Kd.labR x) (Kd.dirP.run x) (Kd.labD x) hdir (CoreVisit.armCR Wk v (.table l s t) U, tq, β)
  HS : CoreReadShapes Wk Ev (D x) localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v (.table l s t) U tq β
  Hn : CoreNative Wk Ev ok (D x) localL stripL leafL carries op cls colMap dg (CoreVisit.armCR Wk v (.table l s t) U)
  HW : CoreSegWordTables Wk Ev ok (D x) localL stripL leafL nC carries oc (FoldRel (D x) (fun _ _ => False) (labelsLab W
    Kd.segment F x) pre) Lb idIdx wtIdx repB cls colMap dg (CoreVisit.armCR Wk v (.table l s t) U, tq, β)
  HO : CoreOutputClasses Wk Ev ok (D x) localL stripL leafL nC carries turnsProgram oc outT repO (CoreVisit.armCR Wk v (.table
    l s t) U, tq, β)
  hreach : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v (.table l s t) U, tq, β) (w, tv,
    st) → w.row.node = .tensor f g → coreKind localL stripL leafL (.tensor f g) = .tensor → ∀ col z g₂ r',
    ok w.row.ρ col → D x z → CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk w f g) z col = some (some (g₂, r')) →
      ok (permLift (Wk.outP g) w.row.ρ) (Ev.P.outLeft r')
  hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i
  hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i
  hplace : (pre.drop β).take (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
    (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC (CoreVisit.NzF Wk Ev ok (D x) localL stripL
    leafL) (CoreVisit.DrF Wk Ev ok (D x) localL stripL leafL) (CoreVisit.OcF Wk localL stripL leafL oc) U
    (CoreVisit.armCR Wk v (.table l s t) U)).length = siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP
    carries (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC (coreLocSup readers d Wk Ev
    ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tokOfBlock lhT) (coreLocDir readers d Wk Ev
    ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tokOfBlock lhT) wtIdx repB (coreSLab S H (W.lenP.run x)
    (Kd.readP.run x).length posD) (coreDCode Wk Ev hdir)) (coreBlkT (r₀ := r) localL stripL leafL M.blocks (coreDirN
    Ev.P) nC (fun c _ ρ _ => tensPairsOf Ev.P (Wk.act (coreTensTwist readers d Wk c ρ))) (fun c _ ρ _ => tensDirOf Ev.P
    (Wk.act (coreTensTwist readers d Wk c ρ))) (coreDirOutLeft Ev.P) repO) (coreBlkL (r₀ := r) localL stripL leafL
    M.blocks (coreDirN Ev.P) nC (coreLSup readers d Wk Ev ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ ok
    phT) (coreLDir readers d Wk Ev ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ ok phT) (coreLOut readers
    d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ ok outT) idIdx) U tq (v.row.off + nWord (CExpr.table
    (S := S) l s t)) v.row.ρ 1 β
  hlen : β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk)
    (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC (CoreVisit.NzF Wk Ev ok (D x) localL stripL leafL) (CoreVisit.DrF
    Wk Ev ok (D x) localL stripL leafL) (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v (.table l s t)
    U)).length ≤ pre.length
  σ : (z : Fin (arity x) → Fin q) → (Wk.AL z).Sel
  hsv : ∀ col z, sv col z ↔ ok v.row.ρ col ∧ D x z ∧ ∃ g r', islandHPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws lift (Wk.AL
    z) Ev.P Rd tySel closeL localL stripL (Ev.LH z) (Ev.SH z) (Ev.PH z) (.comp (.table l s t) U) (v.row.y z) v.row.off
    v.row.ρ (σ z) (v.sv z) col = some (some (g, r'))
  inL : (Fin (arity x) → Fin q) → Σ a : Fin n, Fin (readers a)
  hσ : ∀ z, D x z → (Wk.AL z).den (σ z) = [inL z]
  tyL : (Σ a : Fin n, Fin (readers a)) → Σ a : Fin R.letters, Fin (R.readerCount a)
  htyL : ∀ x', tySel [x'] (leftLift lift [x'.1] v.row.ρ) = [tyL x']
  hξin : ξ tin = .inLetter
  hposIn : ∃ dsc, (Kd.readP.run x)[posR tin]? = some dsc ∧ Kd.valsProgram.run dsc = shapeCodes readers d r (ξ tin) ∧ ∀ z, D x
    z → (Kd.labR x dsc z : ℕ) = valueCode readers d (ξ tin) (coreInValue (d := d) (inL z))
  hposCl : ∃ dsc, (Kd.readP.run x)[posR tcl]? = some dsc ∧ Kd.valsProgram.run dsc = shapeCodes readers d r (ξ tcl) ∧ ∀ z, D x
    z → (Kd.labR x dsc z : ℕ) = valueCode readers d (ξ tcl) (coreClosureValue v (.table l s t) (turnsL (.table l s t)
    v.row.off v.row.ρ z) z)
  hξcl : ∃ k : Fin (Kmax + 1), ξ tcl = .closure k ∧ ∀ z, D x z → ((v.row.y z).take (nVars (CExpr.table (S := S) l s t))
    ++ turnsL (.table l s t) v.row.off v.row.ρ z).length = k
  hO : ∀ col K z, ov col K z ↔ D x z ∧ CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armCR Wk v (.table l s t) U)
    col K z
  hblk : blk = (coreLeafBlock (r₀ := r) M.blocks (coreDirN Ev.P) nC (coreTriples Ev.P Rd (shapeValues readers d (ξ tcl))
    (coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tcl) (fun a => lhT (.table l s t)
    v.row.off v.row.ρ 1 (a.1, (Wk.code 1 : ℕ), [])) (readerSlotList readers) (fun s' => coreReadIdx readers d
    ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tin (coreInValue s')) tyL) (β + (walkRels carries
    (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks
    (coreDirN Ev.P) nC (CoreVisit.NzF Wk Ev ok (D x) localL stripL leafL) (CoreVisit.DrF Wk Ev ok (D x) localL stripL
    leafL) (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v (.table l s t) U)).length - coreWidth
    M.blocks (coreDirN Ev.P) nC))

/-- **The block of an island core denotes its support and its output classes** (Lemmas 14.36 and 14.37; the field
`leaves` of the fold of the supports at an island core), from the data of the block (`denotesAt_coreLeafBlock_tables`).
-/
theorem CoreLeafData.denotesAt {W F : LabelSegment bits q r arity} {Kd : DescLabels bits q r arity eΔ eΘ}
    {D : (x : Context) → (Fin (arity x) → Fin q) → Prop} {x : Context} {pre : FoldDefs r} {nC : ℕ}
    {sv : Fin M.blocks → (Fin (arity x) → Fin q) → Prop} {ov : Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop}
    {blk : FoldDefs r}
    (Dt : CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := n) (S := S) (H := H) (readers := readers) (d := d)
      (mv := mv) W F Kd D x pre nC sv ov blk) :
    ∀ (B : ℕ) (rel : ℕ → (Fin (arity x) → Fin q) → Prop), (∀ j < pre.length, rel j = FoldRel (D x) (fun _ _ => False)
      (labelsLab W Kd.segment F x) pre j) → pre.length ≤ B → BlockRel M.blocks nC (rel := rel) B sv ov → DenotesAt (D x)
      (labelsLab W Kd.segment F x) B blk rel := by
  rw [Dt.hblk]
  exact denotesAt_coreLeafBlock_tables (W := W) (F := F) (Kd := Kd) (D := D) (x := x) (pre := pre) (nC := nC)
    (sv := sv) (ov := ov) (hpre := Dt.hpre) (Lb := Dt.Lb) (hLb := Dt.hLb) (Wk := Dt.Wk) (Ev := Dt.Ev) (ok := Dt.ok)
      (closeL := Dt.closeL) (localL := Dt.localL) (stripL := Dt.stripL) (leafL := Dt.leafL) (carries := Dt.carries) (oc
      := Dt.oc) (Tab := Dt.Tab) (Rd := Dt.Rd) (lift := Dt.lift) (tySel := Dt.tySel) (v := Dt.v) (l := Dt.l) (s := Dt.s)
      (t := Dt.t) (U := Dt.U) (hclose := Dt.hclose) (hdisj := Dt.hdisj) (hU := Dt.hU) (tq := Dt.tq) (β := Dt.β) (hL :=
      Dt.hL) (Kmax := Dt.Kmax) (Omax := Dt.Omax) (ξ := Dt.ξ) (posR := Dt.posR) (posD := Dt.posD) (tokOfBlock :=
      Dt.tokOfBlock) (hdir := Dt.hdir) (tin := Dt.tin) (tcl := Dt.tcl) (hcount := Dt.hcount) (turnsL := Dt.turnsL)
      (turnsProgram := Dt.turnsProgram) (lhT := Dt.lhT) (phT := Dt.phT) (outT := Dt.outT) (idIdx := Dt.idIdx) (wtIdx := Dt.wtIdx)
      (repB := Dt.repB) (repO := Dt.repO) (op := Dt.op) (cls := Dt.cls) (colMap := Dt.colMap) (dg := Dt.dg) (HE :=
      Dt.HE) (HP := Dt.HP) (HS := Dt.HS) (Hn := Dt.Hn) (HW := Dt.HW) (HO := Dt.HO) (hreach := Dt.hreach) (hrefs :=
      Dt.hrefs) (hfib := Dt.hfib) (hplace := Dt.hplace) (hlen := Dt.hlen) (σ := Dt.σ) (hsv := Dt.hsv) (inL := Dt.inL)
      (hσ := Dt.hσ) (tyL := Dt.tyL) (htyL := Dt.htyL) (hξin := Dt.hξin) (hposIn := Dt.hposIn) (hposCl := Dt.hposCl)
      (hξcl := Dt.hξcl) (hO := Dt.hO)

end Route

end SymPlGH.Evaluation.Odd.Record
