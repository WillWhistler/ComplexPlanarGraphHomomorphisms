module

public import SymPlGH.Paper.Section14PlusDetachedCrossLetters
public import SymPlGH.Paper.Section14PlusDetachedCrossLaws
public import SymPlGH.Paper.Section14PlusDetachedEqColour
public import SymPlGH.Paper.Section14PlusDiscNodeStepApply
public import SymPlGH.Paper.Section14PlusDiscCupChain
public import SymPlGH.Paper.Section14PlusDiscRotateLifts
public import SymPlGH.Paper.Section14DiscLinkedRot
public import SymPlGH.Paper.Section14RecordPlusClose
public import SymPlGH.Paper.Section14RecordPlusValueTrees

/-!
# The crossing level of the subtrees of a detached tree (Section 14.10, Lemma 14.47)

A crossing of the branch by the string `Y` of a node is, in the expansion,
`(1_A ⊗ cup_Y) ; (crossRight_Y ⊗ 1_{Y^∨}) ; (1_Y ⊗ (c ⊗ 1_{Y^∨}))`, and in the disc of the tree the wraps by the
blocks of `Y` round the disc of the subtree. After cups placed later the disc is, level by level, a wrap round the next
level with cups at the ends (`DetWrapsB`); the disc of the subtree at the bottom has a history from the entries of the
subtree (`Record.detSubLink_child`). The letters of the crossing off the colour wires go to the cups and the left
identities of the wraps of their blocks, where the entries of the crossing stay (`Record.letterMap_crossing`). With
the invariant of the subtree, the crossing is simulated by the disc (`Record.detPartInv_crossing`): the invariant of a
crossing (`Record.detSubInv_crossing`) and of a listed readout with one more absorbed crossing
(`Record.detSubInv_readoutSucc`) follow from that of the subtree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem crossWraps_port (s : Bool) {D : Disc Letter (Section14Composite.Piece P)} (hD : D.port = detPort Cat s) :
    ∀ rs : List (ℕ × Bool), (crossWraps Cat ws s rs D).port = detPort Cat s
  | [] => hD
  | r :: rs => by rw [crossWraps_cons]; rfl

theorem detRead_port (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ) {D : Disc Letter (Section14Composite.Piece P)},
      detRead Cat ws leg i s k d p j G = some D → D.port = detPort Cat s
  | 0, p, j, G, D, h => by
      simp only [detRead, Option.map_eq_some_iff] at h
      obtain ⟨e, -, rfl⟩ := h
      rfl
  | d + 1, p, j, G, D, h => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, D', hD', rfl⟩ := h
      exact crossWraps_port Cat ws s (detRead_port i s k d _ j _ hD') _

mutual
/-- **The port of the disc of a subtree** is the dual colour, the branch and the loop. -/
theorem detTree_port (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) {D : Disc Letter (Section14Composite.Piece P)} {n : ℕ},
      detTree Cat ws leg i s t j G = some (D, n) → D.port = detPort Cat s
  | .equality cs, j, G, _, _, h => by
      simp only [detTree] at h
      exact detForest_port i s cs j G h
  | .crossing _ p inv c, j, G, _, _, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨dc, hdc, he⟩ := h
      cases he
      exact crossWraps_port Cat ws s (detTree_port i s c j _ hdc) _
  | .readout _ k p d, j, G, _, _, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨D, hD, he⟩ := h
      cases he
      exact detRead_port Cat ws leg i s k d p j G hD
  | .corner _, _, _, _, _, h => by simp [detTree] at h

theorem detForest_port (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) {D : Disc Letter (Section14Composite.Piece P)} {n : ℕ},
      detForest Cat ws leg i s cs j G = some (D, n) → D.port = detPort Cat s
  | .nil, _, _, _, _, h => by simp [detForest] at h
  | .cons t .nil, j, G, _, _, h => by
      simp only [detForest] at h
      exact detTree_port i s t j G h
  | .cons t (.cons t' rest), j, G, _, _, h => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, -, tj, -, rj, -, he⟩ := h
      cases he
      rfl
end

variable {Cat ws}

theorem DiscInsE.port_eq {W A π : Type} {K : Kinds W A} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)}
    {cutAt : ℕ → ℕ → π → Option (π × π)} {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))}
    {σ : ℕ → ℕ} (h : DiscInsE K isDisc splitAt cutAt d E F E' σ) : F.port = d.port := by
  induction h with
  | refl => rfl
  | cup n X _ _ _ _ _ ih => rw [Disc.port_insertCup, ih]

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Crossing

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws

variable {s : Bool} {q : ℕ × Bool} {cj : CExpr P.R.signature}

local notation "𝐘d" => ((q.1, !q.2) : ℕ × Bool)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort ws s false)) (.cup q)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight ws s false [q]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity q) (.tensor cj (.identity 𝐘d))

theorem letterBound_crossing : letterBound 𝐖 cj ≤ letterBound 𝐖 (.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)) := by
  simp only [letterBound, leavesFrom, List.map_append, List.sum_append]
  rw [leavesFrom_offset cj (_ + _)]
  simp only [List.map_map, Function.comp_def]
  omega

theorem leafCount_crossing : leafCount (CExpr.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)) = 16 + leafCount cj + 1 := by
  simp only [leafCount, leafCount_crossRight1]; omega

theorem nVars_crossing : nVars (CExpr.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)) = nVars cj := by
  simp [nVars, CExpr.varKinds, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
    PlusCatalogue.crossProgram, PlusCatalogue.idPorts]

theorem detCrossImg_inner_eq {Y : ℕ × Bool} {rs : List (ℕ × Bool)} {pre : List Step} {o nc : ℕ}
    {inner : ℕ × ℕ → Option DImg} {x : ℕ × ℕ} (h1 : o + 16 ≤ x.1) (h2 : x.1 < o + 16 + nc) :
    detCrossImg Cat ws s Y rs pre o nc inner x = inner x := by
  unfold detCrossImg
  dsimp only
  split_ifs <;> first | rfl | omega

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}

local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐈𝐧" => inPC T P.X 𝐖
local notation "𝐰𝐩" w:arg => wordPerm T.σ (List.map P.X.letterOf w)

theorem lift_dualPort (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹) (l : H) :
    permLift (𝐎 (.identity 𝐘d)) l = 𝐰𝐩 (portWordAt 𝐖 q) * l := by
  rw [outPC_identity, portWordAt_flip, rotOut_dual T P.X hσ]
  simp [permLift]

theorem out_dualPort (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹) :
    𝐎 (.identity 𝐘d) = (𝐰𝐩 (portWordAt 𝐖 q))⁻¹ := by
  rw [outPC_identity, portWordAt_flip, rotOut_dual T P.X hσ]

/-- **The move of the arm of `1_Y` into the subtree of a crossing**, written with the top label and the output of the
subtree. -/
theorem crossing_armMove (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hact : ∀ t, act t 1 = 1) (l : H) (y : List (Fin d)) (vb u : ℕ) :
    armMove T code act 𝐈𝐧 𝐎 P.X 𝐖 (.identity q) (.tensor cj (.identity 𝐘d)) l y vb u =
      moveAtOpt (topCL code act 𝐈𝐧 𝐎 cj ((y.drop vb).take (nVars cj)) (𝐰𝐩 (portWordAt 𝐖 q) * l))
        (T.word ((portWordAt 𝐖 q).map P.X.letterOf) ((𝐰𝐩 (portWordAt 𝐖 q))⁻¹ * (𝐎 cj)⁻¹ *
          𝐰𝐩 (portWordAt 𝐖 q) * l))[u]? := by
  unfold armMove
  rw [topCL_tensor_free_right code act 𝐈𝐧 𝐎 hact _ _ rfl, lift_dualPort hσ, outPC_tensor, out_dualPort hσ]
  have hv : nVars (CExpr.tensor cj (CExpr.identity (S := P.R.signature) 𝐘d)) = nVars cj := by
    simp [nVars, CExpr.varKinds]
  have hv0 : nVars (CExpr.identity (S := P.R.signature) q) = 0 := rfl
  rw [hv, hv0, Nat.add_zero, List.take_take, min_self]
  have hi : inLettersC P.X 𝐖 (CExpr.identity (S := P.R.signature) q) = (portWordAt 𝐖 q).map P.X.letterOf := rfl
  rw [hi]
  have hip : 𝐈𝐧 (CExpr.identity (S := P.R.signature) q) = 𝐰𝐩 (portWordAt 𝐖 q) := rfl
  rw [hip]
  simp only [permLift, mul_inv_rev, inv_inv, mul_assoc]

end Crossing

section Inv

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (U : ℕ × ℕ → Prop)
  (yT yD : List (Fin d)) (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)

variable {s : Bool} {q : ℕ × Bool} {cj : CExpr P.R.signature}

local notation "𝐘d" => ((q.1, !q.2) : ℕ × Bool)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort r.program s false)) (.cup q)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight r.program s false [q]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity q) (.tensor cj (.identity 𝐘d))
local notation "𝐭𝐦" => CExpr.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)

variable {Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr}

/-- **The disc of the subtree at the bottom of the levels has its own link**: at the path through all the levels, after
a history from the entries of the subtree, its entries root entries under that path. -/
theorem Record.detSubLink_child {rs : List (ℕ × Bool)} {Dc : Disc Letter (Section14Composite.Piece P)}
    {Ed Ec : List LetterEntry} (hEc : ∀ e ∈ Ec, e ∈ innerEs rs.length Ed) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hl : Record.DetSubLink Cat K r leg cands ext Δr (crossWraps Cat r.program s rs Dc) Ed Pth F σ E')
    {Ws : List (List Step)} {Fc : Disc Letter (Section14Composite.Piece P)} {Ec' : List LetterEntry} {σc : ℕ → ℕ}
    (h : DetWrapsB Cat r.program s Dc rs Ed F E' σ Ws Fc Ec' σc) :
    ∃ E0, Record.DetSubLink Cat K r leg cands ext Δr Dc Ec (Pth ++ wrapsPath Ws) Fc σc E0 := by
  obtain ⟨hfc, hhc, hunc⟩ := h.bottom
  obtain ⟨E0, hE0, hsub0⟩ := DiscInsE.sub hEc hhc
  refine ⟨E0, hl.1.trans' hfc, hE0, fun e he => ?_⟩
  obtain ⟨e1, he1, k1, k2, k3⟩ := hunc e (hsub0 e he)
  obtain ⟨e0, he0, m1, m2, m3⟩ := hl.2.2 e1 he1
  exact ⟨e0, he0, by rw [m1, k1, List.append_assoc], m2.trans k2, m3.trans k3⟩

set_option maxHeartbeats 8000000 in
/-- **A crossing of the branch simulated by the wraps of its blocks** (the crossing by the port `Y = q`, the subtree
`c` written out as `cj` with its disc `Dc`, the blocks `rs` of `Y`): from the invariant of the subtree. -/
theorem Record.detPartInv_crossing (hX : X = P.X) (hinP : inProgram = inPC T X (𝐖)) (houtP : outP = outPC T X (𝐖))
    (hpass : passes = plusPasses (𝐖)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed r.program)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident []))) (hv : Δr.Valid 𝐊)
    (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet (𝐖) (Record.plusD Cat K r) 0 x)
    {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    {rs : List (ℕ × Bool)} {Dc : Disc Letter (Section14Composite.Piece P)} {oT : ℕ}
    {im imc : ℕ × ℕ → Option DImg} (hq : q.1 < Cat.n1 r.program)
    (hrs : ∀ r' ∈ rs, Cat.flatAddr r.program r'.1 < Cat.n1 r.program)
    (hrsW : blocksW Cat r.program rs = portWordAt (𝐖) q) (hport : Dc.port = detPort Cat s)
    (him : ∀ x, im x = detCrossImg Cat r.program s q rs [] oT (leafCount cj)
      (fun x => (imc x).map (dimgPre (p36WrapSteps rs.length))) x)
    (hcjin : ∀ o', (runSrc (𝐖) cj o').length = 1)
    (hc : Record.DetPartInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr cj Dc (oT + 16)
      imc) :
    Record.DetPartInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr 𝐭𝐦
      (crossWraps Cat r.program s rs Dc) oT im := by
  subst hX hinP houtP hpass
  obtain ⟨⟨hlenc, hnvc⟩, hsimc⟩ := hc
  have hYd : (portWordAt (𝐖) 𝐘d).length = (portWordAt (𝐖) q).length := dualPort_length
  have hNn : (blocksW Cat r.program rs).length = (portWordAt (𝐖) q).length := by rw [hrsW]
  have hEc : ∀ e ∈ detSubEntries Cat r cj Dc (oT + 16) imc,
      e ∈ innerEs rs.length (detSubEntries Cat r 𝐭𝐦 (crossWraps Cat r.program s rs Dc) oT im) :=
    detSubEntries_child Cat r _ cj _ Dc oT (oT + 16) rs.length im imc (by omega)
      (by rw [leafCount_crossing]; omega) letterBound_crossing
      (fun x h1 h2 => by rw [him x, detCrossImg_inner_eq h1 h2])
      (fun q' => crossWraps_sub_inner Cat r.program s Dc q' rs)
  have hstep : ∀ Pth F σ E', Record.DetSubLink Cat K r leg cands ext Δr (crossWraps Cat r.program s rs Dc)
      (detSubEntries Cat r 𝐭𝐦 (crossWraps Cat r.program s rs Dc) oT im) Pth F σ E' →
      ∃ Ws Fc Ec' σc E0, DetWrapsB Cat r.program s Dc rs
          (detSubEntries Cat r 𝐭𝐦 (crossWraps Cat r.program s rs Dc) oT im) F E' σ Ws Fc Ec' σc ∧
        Record.DetSubLink Cat K r leg cands ext Δr Dc (detSubEntries Cat r cj Dc (oT + 16) imc)
          (Pth ++ wrapsPath Ws) Fc σc E0 ∧
        (∀ p e, FamDiscAt F p e → ∀ o, (runTgt (𝐖) (𝐅 e) o).length = (e.front 𝐊).length) ∧
        inLen (𝐖) (𝐅 Fc) = 3 := by
    intro Pth F σ E' hl
    obtain ⟨Ws, Fc, Ec', σc, h⟩ := detWrapsB_hist Cat r.program s Dc rs hl.2.1
    obtain ⟨E0, hlc⟩ := Record.detSubLink_child hEc hl h
    refine ⟨Ws, Fc, Ec', σc, E0, h, hlc, fun p e hpe o => (hl.1.trans' hpe).front_length hv hd o, ?_⟩
    have hfam := hlc.1
    rw [← length_runSrc (𝐖) _ 0, partsDen_runSrc_length (hfam.partsDen hd),
      (Disc.term_typed 𝐊 Fc (hfam.valid hv)).2.1, DiscInsE.port_eq hlc.2.1, hport]
    rfl
  refine ⟨⟨fun o => ?_, fun Pth F σ E' hl => ?_⟩, ?_⟩
  · simp only [runTgt, List.length_append, lettersAt, List.length_map, List.length_range, hYd, hlenc,
      crossWraps_front_length, hNn]
    omega
  · obtain ⟨Ws, Fc, Ec', σc, E0, h, hlc, hlenF, hc3⟩ := hstep Pth F σ E' hl
    have hsubF := compressedSub_flatten (Cat := Cat) (ws := r.program) (FamDiscAt.sub (K := 𝐊) hl.1)
    obtain ⟨i0, hF0⟩ := PosAtL.subAt Pth (PosAtL.refl (outP := outPC T P.X (𝐖)) (ρ := (1 : H)) (c := 𝐜𝐃)) hsubF
    have hL := DetWrapsB.levels (cD := 𝐜𝐃) (yD := yD) (code := code) hact hone hσ hW hcup he0 h hrs
      (FamDiscAt.bendsListed hl.1 (BendsListed.of_targets Cat fun a ha => (hd.1 a ha).2.2)) hlenF hc3 _ _ _ _ hF0
    rw [nVars_crossing, hnvc _ _ _ _ hlc]
    simp only [nVars, hL.2.1]
  · intro iT vbT lT hT Pth F σ E' hl iD vbD lD hD hll hvars
    subst hll
    obtain ⟨Ws, Fc, Ec', σc, E0, h, hlc, hlenF, hc3⟩ := hstep Pth F σ E' hl
    have hsubF := compressedSub_flatten (Cat := Cat) (ws := r.program) (FamDiscAt.sub (K := 𝐊) hl.1)
    obtain ⟨⟨ic, hPc⟩, hvk, htop, hout, -, hTM, rightP, hR⟩ :=
      DetWrapsB.levels (cD := 𝐜𝐃) (yD := yD) (code := code) hact hone hσ hW hcup he0 h hrs
        (FamDiscAt.bendsListed hl.1 (BendsListed.of_targets Cat fun a ha => (hd.1 a ha).2.2)) hlenF hc3 _ _ _ _ hD
    rw [← compressedBase_append_of _ _ _ _ _ hsubF, hrsW, ← lift_dualPort hσ] at hPc
    have hT3 := hT.compR.compR.tens_r.tens_l
    have eo : oT + leafCount 𝐂₁ + leafCount 𝐂₂ + leafCount (CExpr.identity (S := P.R.signature) q) = oT + 16 := by
      simp only [leafCount, leafCount_crossRight1]
    have ev : vbT + nVars 𝐂₁ + nVars 𝐂₂ + nVars (CExpr.identity (S := P.R.signature) q) = vbT := by
      simp [nVars, CExpr.varKinds, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
        PlusCatalogue.crossProgram, PlusCatalogue.idPorts]
    rw [eo, ev] at hT3
    have hvars' : (yT.drop vbT).take (nVars cj) = (yD.drop vbD).take (nVars cj) := by
      rw [← nVars_crossing (Cat := Cat) (ws := r.program) (s := s) (q := q)]; exact hvars
    obtain ⟨hJ, hJo⟩ := hsimc _ _ _ hT3 _ _ _ _ hlc _ _ _ hPc rfl hvars'
    have hJ' := hJ.congr_σ_lt (τ := fun g => if g < (Dc.front 𝐊).length then σc g
        else (runTgt (𝐖) (𝐅 Fc) (compressedBase 𝐜𝐃 (Pth ++ wrapsPath Ws) 0)).length)
      (fun k hk => by rw [if_pos (by rw [← hlenc (oT + 16)]; exact hk)])
    have htopJ := hJ.top
    rw [lift_dualPort hσ] at htopJ
    refine ⟨nodeSimS_detCross hact hone hq (Cat.colourLetter_mem s false) hT.posAt hJ' hcjin rfl
      (crossCupP Cat r.program rs Ws (𝐅 F) (compressedBase 𝐜𝐃 Pth 0))
      (crossLeftP Cat r.program s rs Ws (𝐅 F) (compressedBase 𝐜𝐃 Pth 0)) rightP ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
    · intro x hux hx1 hx2
      obtain ⟨x1, x2⟩ := x
      simp only at hx1 hx2
      have hr : x1 < oT + leafCount 𝐭𝐦 := by rw [leafCount_crossing]; omega
      obtain ⟨e, he, he1, hePD, hxe⟩ := leafLet_sub_pos hT.posAt (hUl _ hux) hx1 hr
      rcases crossing_letter_cases hq (Cat.colourLetter_mem s false) he he1 hxe (by simp only; omega) with
        ⟨a, u, hstr, hu⟩ | hcolr
      · refine ⟨a, u, hstr, hu, ?_⟩
        have hu' : u < (blocksW Cat r.program rs).length := by rw [hNn]; exact hu
        obtain ⟨hb, hbi⟩ := crossBlockImg_some (Cat := Cat) (ws := r.program) s rs [] a hu'
        have himx := him (x1, x2)
        rw [detCrossImg_of_strand hstr, hbi, List.nil_append] at himx
        have hat := crossWraps_sub_cup Cat r.program s Dc rs _ hb
        have hLL : LeafLet (𝐖) 𝐭𝐦 oT (x1, x2) := ⟨e, he, he1, hxe⟩
        have hmem := idxEntries_mem (o := oT) (nLeaves := leafCount 𝐭𝐦) (bound := letterBound (𝐖) 𝐭𝐦)
          (idx := fun x => ((im x).filter fun dI => isAtomB (((crossWraps Cat r.program s rs Dc).term 𝐊).sub dI.1)).map
            fun _ => Nat.pair x.1 x.2)
          (tgt := fun j => ((im (Nat.unpair j)).filter fun dI =>
            isAtomB (((crossWraps Cat r.program s rs Dc).term 𝐊).sub dI.1)).getD ([], 0, 0))
          (x := (x1, x2)) (j := Nat.pair x1 x2) (by simp [himx, Option.filter, hat]) hx1 hr (LeafLet.bound _ hLL)
        have ht : ((im (Nat.unpair (Nat.pair x1 x2))).filter fun dI =>
            isAtomB (((crossWraps Cat r.program s rs Dc).term 𝐊).sub dI.1)).getD ([], 0, 0) =
            (p36WrapSteps (lensSplit (blockLens Cat r.program rs) u).1 ++ [Step.compL, Step.tens_r],
              (if a then wrapLeftOff Cat r.program s (rs.getD (lensSplit (blockLens Cat r.program rs) u).1 (0, false)) +
                (lensSplit (blockLens Cat r.program rs) u).2 else 2 * (lensSplit (blockLens Cat r.program rs) u).2), 0) := by
          rw [Nat.unpair_pair, himx]; simp [Option.filter, hat]
        simp only [ht] at hmem
        have hin := mem_innerEs (lensSplit (blockLens Cat r.program rs) u).1 (rest := [Step.compL, Step.tens_r]) hmem rfl
          (by simp [partL])
        obtain ⟨e1, he1m, f1, f2, f3⟩ := DetWrapsB.edge h _ hb _ (underE_of_mem hin) (Or.inl (by simp [partL]))
        obtain ⟨e0, he0, m1, m2, m3⟩ := hl.2.2 e1 he1m
        have hy : letterAtEntry (𝐖) 𝐜𝐃 extMap e0 (x1, x2) =
            some (compressedBase (𝐅 F) (levelPath Ws (lensSplit (blockLens Cat r.program rs) u).1)
              (compressedBase 𝐜𝐃 Pth 0) + 3 +
              (if a then wrapLeftOff Cat r.program s (rs.getD (lensSplit (blockLens Cat r.program rs) u).1 (0, false)) +
                (lensSplit (blockLens Cat r.program rs) u).2 else 2 * (lensSplit (blockLens Cat r.program rs) u).2), 0) := by
          unfold letterAtEntry
          rw [m3, f3]
          simp only [partL]
          rw [m1, f1]
          simp only [List.nil_append]
          rw [compressedBase_append_of _ _ _ _ _ hsubF, DetWrapsB.cupBase h hb]
          exact hg _ _ _ _ _
        rw [letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext 𝐜𝐃 hap he0 hy]
        cases a <;> simp [crossCupP, crossLeftP, Nat.add_assoc]
      · exfalso
        have hc := colAt_of_leaf (Cat := Cat) (r := r) (leavesFrom_nodup _ 0)
          (show (x1, e.2) ∈ leavesFrom (Record.plusD Cat K r) 0 by
            have he1' : e.1 = x1 := he1
            rw [← he1']; exact hePD) x2
        rw [hU _ hux, hcolr] at hc
        simp at hc
    · intro u hu
      have hw := (hR u (by rw [hNn]; exact hu)).1
      unfold crossMove at hw
      rw [hrsW, ← hJo] at hw
      rw [crossing_armMove hσ hact]
      simp only [nVars] at htopJ ⊢
      rw [htopJ]
      exact hw
    · intro u hu; exact (hR u (by rw [hNn]; exact hu)).2.1
    · intro u hu; exact (hR u (by rw [hNn]; exact hu)).2.2.1
    · intro g z hz
      by_cases hg : g < (Dc.front 𝐊).length
      · rw [if_pos hg, compressedBase_append_of _ _ _ _ _ hsubF] at hz
        have := hTM g hg z hz
        rwa [hNn] at this
      · rw [if_neg hg, List.getElem?_eq_none (le_refl _)] at hz
        simp at hz
    · intro v hv
      have := (hR ((portWordAt (𝐖) q).length - 1 - v) (by rw [hNn]; omega)).2.2.2
      rw [hNn, show (portWordAt (𝐖) q).length - 1 - ((portWordAt (𝐖) q).length - 1 - v) = v by omega] at this
      rw [hlenc (oT + 16)]
      exact this
    · have ht := htop (yD.drop vbD)
      rw [lift_dualPort hσ, ← hrsW]
      simp only [nVars] at ht
      exact ht
    · show outPC T P.X (𝐖) 𝐭𝐦 = outPC T P.X (𝐖) (𝐅 F)
      rw [outPC_comp, outPC_comp, outPC_tensor, outPC_tensor, out_dualPort hσ, hJo, hout, hrsW, outPC_identity]

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The invariant of a crossing of the branch** of a detached tree from that of its subtree (Lemma 14.47): the
expansion `(1_A ⊗ cup_Y) ; (crossRight_Y ⊗ 1_{Y^∨}) ; (1_Y ⊗ (c ⊗ 1_{Y^∨}))` is simulated by the wraps by the blocks
of `Y` round the disc of the subtree, after any cups placed later. -/
theorem Record.detSubInv_crossing (hX : X = P.X) (hinP : inProgram = inPC T X (𝐖)) (houtP : outP = outPC T X (𝐖))
    (hpass : passes = plusPasses (𝐖)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed r.program)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident []))) (hv : Δr.Valid 𝐊)
    (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet (𝐖) (Record.plusD Cat K r) 0 x)
    {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    (hB : Backward r.program) {i : ℕ} {s : Bool} {a p : ℕ} {inv : Bool} {c : RTree} {j oT : ℕ} {G : List ℕ}
    (hp : p < r.program.length)
    (hc : Record.DetSubInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s c j (oT + 16)
      (innerGaps (oflat Cat r.program p (!inv)).length G)) :
    Record.DetSubInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s
      (.crossing a p inv c) j oT G := by
  intro tm jt D jd htm hD
  simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at htm
  obtain ⟨⟨cj, jt'⟩, hcj, he⟩ := htm
  simp only [detTree, Option.map_eq_some_iff] at hD
  obtain ⟨⟨Dc, jd'⟩, hDc, hD'⟩ := hD
  simp only [Prod.mk.injEq] at he hD'
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := hD'
  have hci := hc cj jt' Dc jd' hcj hDc
  have hcjin : ∀ o', (runSrc (𝐖) cj o').length = 1 := by
    intro o'
    rw [length_runSrc, ← length_inLettersC P.X, treeMap_in (leg := rleg)
      (legLetters_stdLegS (Cat := Cat) (ws := r.program) _ _ i) s c j hcj]
    rfl
  have hrs : ∀ r' ∈ refsCut Cat r.program (p + 1) p (!inv)
      (wrapCuts (oflat Cat r.program p (!inv)).length (dualItemsLen Cat r.program c.items) G),
      Cat.flatAddr r.program r'.1 < Cat.n1 r.program :=
    fun r' hr' => flatAddr_lt_n1_of (Cat := Cat) (ws := r.program)
      (refsCut_lt (Cat := Cat) (ws := r.program) hB _ _ _ _ hp r' hr')
  have hrsW := pws_refsCut (Cat := Cat) (ws := r.program) hB (p + 1) p (!inv)
    (wrapCuts (oflat Cat r.program p (!inv)).length (dualItemsLen Cat r.program c.items) G) hp
  have hport := detTree_port Cat r.program leg i s c j _ hDc
  have hq : (Cat.flatAddr r.program p, !inv).1 < Cat.n1 r.program := flatAddr_lt_n1_of (Cat := Cat) (ws := r.program) hp
  have him : ∀ x, detTreeImg Cat r.program (rleg) i s (.crossing a p inv c) j oT G [] x =
      detCrossImg Cat r.program s (Cat.flatAddr r.program p, !inv)
        (refsCut Cat r.program (p + 1) p (!inv)
          (wrapCuts (oflat Cat r.program p (!inv)).length (dualItemsLen Cat r.program c.items) G)) [] oT (leafCount cj)
        (fun x => (detTreeImg Cat r.program (rleg) i s c j (oT + 16) (innerGaps (oflat Cat r.program p (!inv)).length G)
          [] x).map (dimgPre (p36WrapSteps (refsCut Cat r.program (p + 1) p (!inv)
            (wrapCuts (oflat Cat r.program p (!inv)).length (dualItemsLen Cat r.program c.items) G)).length))) x := by
    intro x
    simp only [detTreeImg, hcj, Option.map_some, Option.getD_some, List.nil_append]
    congr 1
    funext y
    rw [← detTreeImg_pre, List.append_nil]
  cases inv
  · exact Record.detPartInv_crossing hX hinP houtP hpass hact hone hσ hW hcup he0 hv hd hU hUl hext hap hg hq hrs
      hrsW hport him hcjin hci
  · exact Record.detPartInv_crossing hX hinP houtP hpass hact hone hσ hW hcup he0 hv hd hU hUl hext hap hg hq hrs
      hrsW hport him hcjin hci

/-- **The invariant of a listed readout with one more absorbed crossing** (Lemma 14.47): the crossing of the colour leg
by the string `X^∨` of its last crossing is simulated by the wraps by the blocks of `X^∨` round the disc of the readout
with the other crossings, from the invariant of that readout. -/
theorem Record.detSubInv_readoutSucc (hX : X = P.X) (hinP : inProgram = inPC T X (𝐖))
    (houtP : outP = outPC T X (𝐖)) (hpass : passes = plusPasses (𝐖)) (hact : ∀ t, act t 1 = 1)
    (hone : ∀ a, act 1 a = a) (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed r.program)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident []))) (hv : Δr.Valid 𝐊)
    (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet (𝐖) (Record.plusD Cat K r) 0 x)
    {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    (hB : Backward r.program) {i : ℕ} {s : Bool} {a k p d j oT : ℕ} {G : List ℕ} {xz : ℕ × ℕ}
    (hx : readoutSplit r.program p = some xz)
    (h : Record.DetSubInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s
      (.readout a k xz.2 d) j (oT + 16) (innerGaps (oflat Cat r.program xz.1 true).length G)) :
    Record.DetSubInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s
      (.readout a k p (d + 1)) j oT G := by
  intro tm jt D jd htm hD
  simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at htm
  obtain ⟨e, he, hee⟩ := htm
  simp only [PlusCatalogue.readoutMap, hx, Option.bind_some, Option.map_eq_some_iff] at he
  obtain ⟨inner, hinner, rfl⟩ := he
  simp only [detTree, Option.map_eq_some_iff] at hD
  obtain ⟨D0, hD0, hDD⟩ := hD
  simp only [detRead, hx, Option.bind_some, Option.map_eq_some_iff] at hD0
  obtain ⟨Dc, hDc, rfl⟩ := hD0
  simp only [Prod.mk.injEq] at hee hDD
  obtain ⟨rfl, rfl⟩ := hee
  obtain ⟨rfl, rfl⟩ := hDD
  have htc : Cat.treeMap r.program (rleg) i s (.readout a k xz.2 d) j = some (inner, j + d + 1) := by
    simp [PlusCatalogue.treeMap, hinner]
  have hci := h inner (j + d + 1) Dc (j + d + 1) htc (by simp [detTree, hDc])
  have hx1 := (readoutSplit_lt hB hx).2.1
  have hcjin : ∀ o', (runSrc (𝐖) inner o').length = 1 := by
    intro o'
    rw [length_runSrc, ← length_inLettersC P.X, treeMap_in (leg := rleg)
      (legLetters_stdLegS (Cat := Cat) (ws := r.program) _ _ i) s _ j htc]
    rfl
  have hrs : ∀ r' ∈ refsCut Cat r.program (xz.1 + 1) xz.1 true
      (wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length G),
      Cat.flatAddr r.program r'.1 < Cat.n1 r.program :=
    fun r' hr' => flatAddr_lt_n1_of (Cat := Cat) (ws := r.program)
      (refsCut_lt (Cat := Cat) (ws := r.program) hB _ _ _ _ hx1 r' hr')
  have hrsW := pws_refsCut (Cat := Cat) (ws := r.program) hB (xz.1 + 1) xz.1 true
    (wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length G) hx1
  have hport := detRead_port Cat r.program leg i s k d xz.2 j _ hDc
  have hq : (Cat.flatAddr r.program xz.1, true).1 < Cat.n1 r.program :=
    flatAddr_lt_n1_of (Cat := Cat) (ws := r.program) hx1
  have him : ∀ x, detTreeImg Cat r.program (rleg) i s (.readout a k p (d + 1)) j oT G [] x =
      detCrossImg Cat r.program s (Cat.flatAddr r.program xz.1, true)
        (refsCut Cat r.program (xz.1 + 1) xz.1 true
          (wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length G)) [] oT
        (leafCount inner)
        (fun x => (detTreeImg Cat r.program (rleg) i s (.readout a k xz.2 d) j (oT + 16)
          (innerGaps (oflat Cat r.program xz.1 true).length G) [] x).map
            (dimgPre (p36WrapSteps (refsCut Cat r.program (xz.1 + 1) xz.1 true
              (wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length G)).length))) x := by
    intro x
    simp only [detTreeImg, detReadImg, hx, hinner, Option.map_some, Option.getD_some, List.nil_append]
    congr 1
    funext y
    rw [← detReadImg_pre, List.append_nil]
  exact Record.detPartInv_crossing hX hinP houtP hpass hact hone hσ hW hcup he0 hv hd hU hUl hext hap hg hq hrs
    hrsW hport him hcjin hci

end Inv

end SymPlGH.Paper.Section14Record
