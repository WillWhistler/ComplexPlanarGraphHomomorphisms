module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafBlock
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHeadReads

/-!
# The data of the block of an island core with its head readings

Lemma 14.36 (the support of the enlarged root row `u_c` is read off the input letter of the
core and the bounded data of its closure), Lemma 14.37, with the quotient lemma of Lemma 12.4.

The data of the block of an island core (`CoreLeafData`) at labels whose readings are those of the visited cores
followed by the readings of the word subdivisions (`withStrips`): the input letter of the core is read at the place of
its root token and the closure at the place of the root token of the closure, with the shape of the input letter at the
root token and the shape of the token elsewhere (`coreHeadShape`); the input letter is the one letter of the input
selection (`coreInLetter`), the selected words are typed at the lifts of the letters (`typedSlot`), and the places of
the two readings are those of their descriptors (`coreHead_pos`): `CoreLeafData.ofHead`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs DenotesAt FoldRel)
open EvenProg (rootAt)

section Head

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Θ : Type} {eΘ : BitEncoding Θ}
  (T : LiftedLetters R n H) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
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

/-- **The data of the block of an island core with its head readings** (Lemmas 14.36 and 14.37): the data of
the block at the labels `withStrips` of the readings of the visited cores, the input letter read at the root token
`pc` of the core and the closure at the root token `tq - 1` of the closure (`coreHead_pos`), the shapes
`coreHeadShape`,
the input letter `coreInLetter` of an input selection of one letter, and the typed slots at the lifts. -/
def CoreLeafData.ofHead (W F : LabelSegment bits q r arity) (D : (x : Context) → (Fin (arity x) → Fin q) → Prop)
    (x : Context) (pre : FoldDefs r) (nC : ℕ) (sv : Fin M.blocks → (Fin (arity x) → Fin q) → Prop)
    (ov : Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop) (blk : FoldDefs r)
    (hpre : fibreDefs id (labelsRds W (𝕂).segment F x) <+: pre)
    (Lb : ℕ)
    (hLb : (fibreDefs id (labelsRds W (𝕂).segment F x)).length ≤ Lb)
    (Wk : CoreWalk R S H d mv (Fin (arity x) → Fin q))
    (Ev : CoreEval Wk M hsize Λ val)
    (ok : H → Fin M.blocks → Prop)
    (closeL : ℕ → Bool)
    (localL : ℕ → Bool)
    (stripL : ℕ → Bool)
    (leafL : ℕ → Bool)
    (carries : Fin S.coupons → Bool)
    (oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop)
    (Tab : EvenTables M hsize Λ val)
    (Rd : ReadTables Ev.P Tab)
    (v : CoreVisit.Of Wk)
    (l : ℕ)
    (s : ℕ × Bool)
    (t : ℕ × Bool)
    (U : CExpr S)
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
    (outT : CExpr S → ℕ → H → CoreValue readers d → Fin M.blocks → Option (Fin nC))
    (idIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ)
    (wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ)
    (repB : Fin nC → Fin M.blocks)
    (repO : Fin nC → Fin M.blocks)
    (op : Fin q → Fin q → Fin q → Fin q)
    (cls : H → Fin M.blocks → Option (Fin nC))
    (colMap : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Fin M.blocks → Option (Fin M.blocks))
    (dg : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Prop)
    (HE : CoreEvalTables Wk Ev (D x) closeL localL stripL leafL turnsL turnsProgram lhT phT)
    (HP : CoreReadPlaces Wk Ev ok (D x) localL stripL leafL nC carries turnsL turnsProgram 𝕩 (descPos ((𝕂).readP.run x) pc)
      posD tokOfBlock ((𝕂).readP.run x) (𝕂).valsProgram.run ((𝕂).labR x) ((𝕂).dirP.run x) ((𝕂).labD x) hdir (CoreVisit.armCR
      Wk v (.table l s t) U, tq, β))
    (HS : CoreReadShapes Wk Ev (D x) localL stripL leafL nC carries turnsL turnsProgram 𝕩 tokOfBlock v (.table l s t) U tq β)
    (Hn : CoreNative Wk Ev ok (D x) localL stripL leafL carries op cls colMap dg (CoreVisit.armCR Wk v (.table l s t)
      U))
    (HW : CoreSegWordTables Wk Ev ok (D x) localL stripL leafL nC carries oc (FoldRel (D x) (fun _ _ => False)
      (labelsLab W (𝕂).segment F x) pre) Lb idIdx wtIdx repB cls colMap dg (CoreVisit.armCR Wk v (.table l s t) U, tq,
      β))
    (HO : CoreOutputClasses Wk Ev ok (D x) localL stripL leafL nC carries turnsProgram oc outT repO (CoreVisit.armCR Wk v
      (.table l s t) U, tq, β))
    (hreach : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v (.table l s t) U, tq, β) (w, tv,
      st) → w.row.node = .tensor f g → coreKind localL stripL leafL (.tensor f g) = .tensor → ∀ col z g₂ r',
      ok w.row.ρ col → D x z → CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk w f g) z col = some (some (g₂, r')) →
        ok (permLift (Wk.outP g) w.row.ρ) (Ev.P.outLeft r'))
    (hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk)
      (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC (CoreVisit.NzF Wk Ev ok (D x) localL stripL
      leafL) (CoreVisit.DrF Wk Ev ok (D x) localL stripL leafL) (CoreVisit.OcF Wk localL stripL leafL oc) U
      (CoreVisit.armCR Wk v (.table l s t) U)).length = siteDefs (coreWidth M.blocks (coreDirN Ev.P) nC) Wk.inProgram Wk.outP
      carries (isLeafC leafL) (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) nC (coreLocSup readers d Wk Ev
      ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 tokOfBlock lhT) (coreLocDir
      readers d Wk Ev ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 tokOfBlock
      lhT) wtIdx repB (coreSLab S H (W.lenP.run x) ((𝕂).readP.run x).length posD) (coreDCode Wk Ev hdir)) (coreBlkT (r₀
      := r) localL stripL leafL M.blocks (coreDirN Ev.P) nC (fun c _ ρ _ => tensPairsOf Ev.P (Wk.act (coreTensTwist
      readers d Wk c ρ))) (fun c _ ρ _ => tensDirOf Ev.P (Wk.act (coreTensTwist readers d Wk c ρ))) (coreDirOutLeft
      Ev.P) repO) (coreBlkL (r₀ := r) localL stripL leafL M.blocks (coreDirN Ev.P) nC (coreLSup readers d Wk Ev
      ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 ok phT) (coreLDir readers d
      Wk Ev ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 ok phT) (coreLOut
      readers d ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x) pc) 𝕩 ok outT) idIdx) U
      tq (v.row.off + nWord (CExpr.table (S := S) l s t)) v.row.ρ 1 β)
    (hlen : β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk)
      (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC (CoreVisit.NzF Wk Ev ok (D x) localL stripL leafL) (CoreVisit.DrF
      Wk Ev ok (D x) localL stripL leafL) (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v (.table l s
      t) U)).length ≤ pre.length)
    (σ : (z : Fin (arity x) → Fin q) → (Wk.AL z).Sel)
    (hsv : ∀ col z, sv col z ↔ ok v.row.ρ col ∧ D x z ∧ ∃ g r', islandHPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws T.σ (Wk.AL
      z) Ev.P Rd (T.selWord readers hreaders) closeL localL stripL (Ev.LH z) (Ev.SH z) (Ev.PH z) (.comp (.table l s t)
      U) (v.row.y z) v.row.off v.row.ρ (σ z) (v.sv z) col = some (some (g, r')))
    (hO : ∀ col K z, ov col K z ↔ D x z ∧ CoreVisit.OcF Wk localL stripL leafL oc (CoreVisit.armCR Wk v (.table l s t)
      U) col K z)
    (hblk : blk = (coreLeafBlock (r₀ := r) M.blocks (coreDirN Ev.P) nC (coreTriples Ev.P Rd (shapeValues readers d (𝕩
      (tq - 1))) (coreReadIdx readers d ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos ((𝕂).readP.run x)
      pc) 𝕩 (tq - 1)) (fun a => lhT (.table l s t) v.row.off v.row.ρ 1 (a.1, (Wk.code 1 : ℕ), [])) (readerSlotList
      readers) (fun s' => coreReadIdx readers d ((secondFibreBaseProgram W).run x) ((𝕂).segment.rdsProgram.run x) (descPos
      ((𝕂).readP.run x) pc) 𝕩 pc (coreInValue s')) (fun x' => typedSlot T readers hreaders (leftLift T.σ [x'.1] v.row.ρ)
      x')) (β + (walkRels carries (isLeafC leafL) (CoreVisit.armCL Wk) (CoreVisit.armCR Wk) (CoreVisit.armTL Wk)
      (CoreVisit.armTR Wk) M.blocks (coreDirN Ev.P) nC (CoreVisit.NzF Wk Ev ok (D x) localL stripL leafL) (CoreVisit.DrF
      Wk Ev ok (D x) localL stripL leafL) (CoreVisit.OcF Wk localL stripL leafL oc) U (CoreVisit.armCR Wk v (.table l s
      t) U)).length - coreWidth M.blocks (coreDirN Ev.P) nC)))
    {inPD outPD : CExpr S → H} {carriesD : Fin S.coupons → Bool} {island islC : CExpr S → Bool} {kindAt : ℕ → ℕ}
    (c : CExpr S) (ρ₀ σ₀ : H)
    (hread : Kd₀.readP.run x = (visitedCores inPD outPD carriesD island c ρ₀ σ₀).flatMap
      (coreReadDescs inPD outPD carriesD islC kindAt shapeAt CoreShape.inLetter))
    (hvals : ∀ dsc, Kd₀.valsProgram.run dsc = shapeCodes readers d r dsc.2.2)
    (hy : (pc, U, tq, ρc) ∈ visitedCores inPD outPD carriesD island c ρ₀ σ₀)
    (s₀ : Σ a : Fin n, Fin (readers a)) (hone : ∀ z, D x z → ∃ s', (Wk.AL z).den (σ z) = [s'])
    (hlabIn : ∀ z, D x z → (Kd₀.labR x (pc, pc, CoreShape.inLetter) z : ℕ) =
      valueCode readers d (CoreShape.inLetter : CoreShape Kmax Omax) (coreInValue (coreInLetter Wk.AL σ s₀ z)))
    (htcl : tq - 1 ≠ pc) (k : Fin (Kmax + 1)) (hclk : shapeAt (tq - 1) ρc = .closure k)
    (hkl : ∀ z, D x z → ((v.row.y z).take (nVars (CExpr.table (S := S) l s t)) ++
      turnsL (.table l s t) v.row.off v.row.ρ z).length = k)
    (hlabCl : ∀ z, D x z → (Kd₀.labR x (pc, tq - 1, .closure k) z : ℕ) =
      valueCode readers d (CoreShape.closure k : CoreShape Kmax Omax)
        (coreClosureValue v (.table l s t) (turnsL (.table l s t) v.row.off v.row.ρ z) z)) :
    CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := n) (S := S) (H := H) (readers := readers) (d := d)
      (mv := mv) W F 𝕂 D x pre nC sv ov blk where
  hpre := hpre
  Lb := Lb
  hLb := hLb
  Wk := Wk
  Ev := Ev
  ok := ok
  closeL := closeL
  localL := localL
  stripL := stripL
  leafL := leafL
  carries := carries
  oc := oc
  Tab := Tab
  Rd := Rd
  v := v
  l := l
  s := s
  t := t
  U := U
  hclose := hclose
  hdisj := hdisj
  hU := hU
  tq := tq
  β := β
  hL := hL
  posD := posD
  tokOfBlock := tokOfBlock
  hdir := hdir
  hcount := hcount
  turnsL := turnsL
  turnsProgram := turnsProgram
  lhT := lhT
  phT := phT
  outT := outT
  idIdx := idIdx
  wtIdx := wtIdx
  repB := repB
  repO := repO
  op := op
  cls := cls
  colMap := colMap
  dg := dg
  HE := HE
  HP := HP
  HS := HS
  Hn := Hn
  HW := HW
  HO := HO
  hreach := hreach
  hrefs := hrefs
  hfib := hfib
  hplace := hplace
  hlen := hlen
  σ := σ
  hsv := hsv
  hO := hO
  hblk := hblk
  Kmax := Kmax
  Omax := Omax
  lift := T.σ
  tySel := T.selWord readers hreaders
  ξ := 𝕩
  posR := descPos ((𝕂).readP.run x) pc
  tin := pc
  tcl := tq - 1
  inL := coreInLetter Wk.AL σ s₀
  hσ := fun z hz => den_coreInLetter Wk.AL σ s₀ z (hone z hz)
  tyL := fun x' => typedSlot T readers hreaders (leftLift T.σ [x'.1] v.row.ρ) x'
  htyL := fun x' => selWord_single T readers hreaders _ x'
  hξin := coreHeadShape_root CoreShape.inLetter pc _
  hposIn := by
    rw [coreHeadShape_root]
    exact coreHead_pos Kd₀ sP valsS stripLab stripQ stripRead x c ρ₀ σ₀ hread (shapeCodes readers d r) hvals hy pc
      CoreShape.inLetter (mem_coreReadDescs_head inPD outPD carriesD islC kindAt shapeAt CoreShape.inLetter
        (pc, U, tq, ρc)).1 (D x) _ hlabIn
  hposCl := by
    have hξ : 𝕩 (tq - 1) = .closure k := by
      rw [coreHeadShape_of_ne _ _ htcl]
      exact hclk
    rw [hξ]
    have hm := (mem_coreReadDescs_head inPD outPD carriesD islC kindAt shapeAt CoreShape.inLetter
      (pc, U, tq, ρc)).2
    dsimp only at hm
    rw [hclk] at hm
    exact coreHead_pos Kd₀ sP valsS stripLab stripQ stripRead x c ρ₀ σ₀ hread (shapeCodes readers d r) hvals hy
      (tq - 1) (.closure k) hm (D x) _ hlabCl
  hξcl := ⟨k, by rw [coreHeadShape_of_ne _ _ htcl]; exact hclk, hkl⟩

end Head

end SymPlGH.Evaluation.Odd.Record
