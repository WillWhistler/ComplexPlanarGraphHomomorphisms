module

public import SymPlGH.Paper.Section14PlusDetachedEqLink
public import SymPlGH.Paper.Section14PlusDetachedEqLam
public import SymPlGH.Paper.Section14PlusDetachedEqSim
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapAt
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRun
public import SymPlGH.Paper.Section14PlusDiscFamilyInsSeq
public import SymPlGH.Paper.Section14PlusDiscNodeSimSeg
public import SymPlGH.Paper.Section14PlusDiscNodeWrapListed

/-!
# The equality tensors of a detached tree (Section 14.10, Lemma 14.47)

At an equality tensor of a detached tree with several further subtrees, the expansion is the equality tensor of three
legs followed by the further subtrees and the first, `dup ; (r ⊗ t)` (`PlusCatalogue.forestMap`), and the disc is the
construction (C1) of the local tensor with the equality tensor and the cup of the colour between its further legs,
followed by the discs of the further subtrees and of the first (`eqDisc`). From the invariants of the further subtrees
and of the first, the invariant of the whole (`Record.detForestInv_cons`): the equality tensor is simulated by its
local tensor, none of its letters being followed; the two subtrees by their discs after the cups placed in them, at
their places in the disc of the root; the cups placed around the disc are blank. One subtree is its own forest
(`Record.detForestInv_single`), and an equality tensor is its forest (`Record.detSubInv_equality`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **One subtree is its own forest.** -/
theorem Record.detForestInv_single {i : ℕ} {s : Bool} {t : RTree} {j oT : ℕ} {G : List ℕ}
    (ht : Record.DetSubInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s t j oT G) :
    Record.DetForestInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s
      (.cons t .nil) j oT G := by
  intro tm jt D jd hT hD
  have h := ht tm jt D jd (by simpa [PlusCatalogue.forestMap] using hT) (by simpa [detForest] using hD)
  have him : detForestImg Cat r.program rleg i s (.cons t .nil) j oT G [] =
      detTreeImg Cat r.program rleg i s t j oT G [] := by
    funext x; simp [detForestImg]
  rw [him]; exact h

/-- **An equality tensor is its forest.** -/
theorem Record.detSubInv_equality {i : ℕ} {s : Bool} {cs : RForest} {j oT : ℕ} {G : List ℕ}
    (h : Record.DetForestInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s cs j oT G) :
    Record.DetSubInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s
      (.equality cs) j oT G := by
  intro tm jt D jd hT hD
  have h' := h tm jt D jd (by simpa [PlusCatalogue.treeMap] using hT) (by simpa [detTree] using hD)
  have him : detTreeImg Cat r.program rleg i s (.equality cs) j oT G [] =
      detForestImg Cat r.program rleg i s cs j oT G [] := by
    funext x; simp [detTreeImg]
  rw [him]; exact h'

theorem leafCount_readsAt_rleg {i j : ℕ} : ∀ (w : Word) (off : ℕ),
    leafCount (Cat.readsAt r.program (rleg i j) off w) = w.length + 1
  | [], _ => rfl
  | a :: w, off => by
      simp only [PlusCatalogue.readsAt, leafCount, leafCount_readsAt_rleg w (off + 1), List.length_cons,
        (leavesFrom_leaf (isLeaf_stdLegSD (Cat := Cat) (r := r) (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
          i j off a) 0).2]
      omega

theorem leafCount_eqDup {i j : ℕ} {s : Bool} {dup : CExpr P.R.signature}
    (hdup : Cat.occAt r.program rleg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some dup) : leafCount dup = 6 := by
  obtain ⟨k, rfl⟩ := occAt_eqDup_eq hdup
  simp only [leafCount, leafCount_readsAt_rleg, List.length_cons, List.length_nil]

theorem EndWrap.nVars_eq
    (hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T P.X (𝐖) (𝐅 C))
    (he : Blank T P.X (𝐖) (flatten Cat r.program (.ident [])))
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s)
    (hb : BendsListed Cat (F.term 𝐊)) :
    nVars (𝐅 F) = nVars (𝐅 G) := by
  induction hw with
  | refl => rfl
  | left p C _ hC ih =>
      have ih := ih (bendsListed_endL hb).2
      have h1 := (hcupB C hC (bendsListed_endL hb).1).2.2.1
      have h2 := he.2.2.1
      simp only [Disc.term, Body.term, flatten, nVars, CExpr.varKinds, List.length_append] at h1 h2 ih ⊢
      rw [h1, h2, ih]; simp
  | right p C _ hC ih =>
      have ih := ih (bendsListed_endR hb).2
      have h1 := (hcupB C hC (bendsListed_endR hb).1).2.2.1
      have h2 := he.2.2.1
      simp only [Disc.term, Body.term, flatten, nVars, CExpr.varKinds, List.length_append] at h1 h2 ih ⊢
      rw [h1, h2, ih]; simp

theorem eqDisc_sub_r (s : Bool) (dup : CExpr P.R.signature) (Dr Dt : Disc Letter (Section14Composite.Piece P))
    (p : List Step) :
    ((eqDisc Cat r.program s dup Dr Dt).term 𝐊).sub ([Step.compR, Step.tens_l] ++ p) = (Dr.term 𝐊).sub p := by
  simp [eqDisc, Disc.term, Body.term, Term.sub]

theorem eqDisc_sub_t (s : Bool) (dup : CExpr P.R.signature) (Dr Dt : Disc Letter (Section14Composite.Piece P))
    (p : List Step) :
    ((eqDisc Cat r.program s dup Dr Dt).term 𝐊).sub ([Step.compR, Step.tens_r, Step.tens_l] ++ p) =
      (Dt.term 𝐊).sub p := by
  simp [eqDisc, Disc.term, Body.term, Term.sub]

theorem eqDisc_front (s : Bool) (dup : CExpr P.R.signature) (Dr Dt : Disc Letter (Section14Composite.Piece P)) :
    ((eqDisc Cat r.program s dup Dr Dt).front 𝐊).length = (Dr.front 𝐊).length + (Dt.front 𝐊).length :=
  front_twoS _ _ _ _

theorem flatten_eqDisc (s : Bool) (dup : CExpr P.R.signature) (Fa Fb : Disc Letter (Section14Composite.Piece P)) :
    𝐅 (eqDisc Cat r.program s dup Fa Fb) =
      .comp (eqLam (Cat := Cat) (r := r) s dup) (.tensor (𝐅 Fa) (.tensor (𝐅 Fb) (flatten Cat r.program (.ident [])))) :=
  rfl

set_option maxHeartbeats 4000000 in
/-- **An equality tensor with several further subtrees** (Lemma 14.47, detached trees): from the invariants of the
further subtrees (standing after the equality tensor of three legs, six leaves) and of the first subtree (after them),
the invariant of the whole. -/
theorem Record.detForestInv_cons {i : ℕ} {s : Bool} {t : RTree} {rest : RForest} {j oT : ℕ} {G : List ℕ}
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hX : X = P.X) (hinP : inProgram = inPC T X (𝐖)) (houtP : outP = outPC T X (𝐖))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hv : Δr.Valid 𝐊) (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hrest : Record.DetForestInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s rest
      (((Cat.treeMap r.program rleg i s t (j + 1)).map Prod.snd).getD 0) (oT + 6) G)
    (ht : Record.DetSubInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s t (j + 1)
      (oT + 6 + ((Cat.forestMap r.program rleg i s rest
        (((Cat.treeMap r.program rleg i s t (j + 1)).map Prod.snd).getD 0)).map fun rj => leafCount rj.1).getD 0)
      (innerGaps (dualItemsLen Cat r.program rest.items) G))
    (hne : rest ≠ .nil) :
    Record.DetForestInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s
      (.cons t rest) j oT G := by
  subst hX hinP houtP
  obtain ⟨t', rest', rfl⟩ : ∃ t' rest', rest = .cons t' rest' := by
    cases rest with
    | nil => exact absurd rfl hne
    | cons t' rest' => exact ⟨t', rest', rfl⟩
  intro tm jt D jd hT hD
  simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hT
  obtain ⟨dup, hdup, tjp, htj, rjp, hrj, hE⟩ := hT
  simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
  obtain ⟨dupD, hdupD, dtp, hdt, drp, hdr, hE'⟩ := hD
  have hlegij : leg i j = rleg i j := funext fun o => funext fun a => (hleg j o a).symm
  have hocc : Cat.occAt r.program leg i j = Cat.occAt r.program rleg i j := by
    funext k u v; simp only [PlusCatalogue.occAt, hlegij]
  rw [hocc, hdup, Option.some.injEq] at hdupD
  subst hdupD
  have hcnt : tjp.2 = dtp.2 := treeMap_detTree_snd Cat r.program rleg leg i s t (j + 1) _ htj hdt
  obtain ⟨rm, jr⟩ := rjp
  obtain ⟨tmt, jtt⟩ := tjp
  obtain ⟨Dt, jdt⟩ := dtp
  obtain ⟨Dr, jdr⟩ := drp
  simp only at hcnt hrj hdr hE hE'
  subst hcnt
  simp only [Prod.mk.injEq] at hE hE'
  obtain ⟨rfl, rfl⟩ := hE
  obtain ⟨rfl, rfl⟩ := hE'
  have hjt : ((Cat.treeMap r.program rleg i s t (j + 1)).map Prod.snd).getD 0 = jtt := by rw [htj]; rfl
  rw [hjt] at hrest ht
  have hnr : ((Cat.forestMap r.program rleg i s (.cons t' rest') jtt).map fun rj => leafCount rj.1).getD 0 =
      leafCount rm := by rw [hrj]; rfl
  rw [hnr] at ht
  have hIR := hrest rm jr Dr _ hrj hdr
  have hIT := ht tmt jtt Dt _ htj hdt
  have hlc : leafCount dup = 6 := leafCount_eqDup hdup
  -- the entries of the two subtrees under their paths
  have hEr : ∀ e ∈ detSubEntries Cat r rm Dr (oT + 6)
      (detForestImg Cat r.program rleg i s (.cons t' rest') jtt (oT + 6) G []),
      UnderE [Step.compR, Step.tens_l] e (detSubEntries Cat r (.comp dup (.tensor rm tmt))
        (eqDisc Cat r.program s dup Dr Dt) oT
        (detForestImg Cat r.program rleg i s (.cons t (.cons t' rest')) j oT G [])) := by
    refine detSubEntries_under [Step.compR, Step.tens_l] (by omega) (by simp [leafCount, hlc]; omega)
      (by simp only [letterBound_comp, letterBound_tensor]; omega) (fun x hx1 hx2 => ?_) (eqDisc_sub_r s dup Dr Dt)
    rw [detForestImg.eq_3 _ _ _ _ _ _ _ _ _ _ _ _ (by simp)]
    simp only [htj, hrj, Option.map_some, Option.getD_some]
    rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_left_iff.mpr (fun h => absurd ⟨hx1, hx2⟩ h)]
    simpa using detForestImg_pre Cat r.program rleg i s (.cons t' rest') jtt (oT + 6) G [Step.compR, Step.tens_l] [] x
  have hEt : ∀ e ∈ detSubEntries Cat r tmt Dt (oT + 6 + leafCount rm)
      (detTreeImg Cat r.program rleg i s t (j + 1) (oT + 6 + leafCount rm)
        (innerGaps (dualItemsLen Cat r.program (RForest.cons t' rest').items) G) []),
      UnderE [Step.compR, Step.tens_r, Step.tens_l] e (detSubEntries Cat r (.comp dup (.tensor rm tmt))
        (eqDisc Cat r.program s dup Dr Dt) oT
        (detForestImg Cat r.program rleg i s (.cons t (.cons t' rest')) j oT G [])) := by
    refine detSubEntries_under [Step.compR, Step.tens_r, Step.tens_l] (by omega) (by simp [leafCount, hlc]; omega)
      (by simp only [letterBound_comp, letterBound_tensor]; omega) (fun x hx1 hx2 => ?_) (eqDisc_sub_t s dup Dr Dt)
    rw [detForestImg.eq_3 _ _ _ _ _ _ _ _ _ _ _ _ (by simp)]
    simp only [htj, hrj, Option.map_some, Option.getD_some]
    rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_right_iff.mpr (fun h => by omega)]
    simpa using detTreeImg_pre Cat r.program rleg i s t (j + 1) _ _ [Step.compR, Step.tens_r, Step.tens_l] [] x
  have hl := legLetters_stdLegS (Cat := Cat) (ws := r.program) (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i
  have hlD : LegLetters Cat r.program leg i := fun j' o a ha => by rw [← hleg j' o a]; exact hl j' o a ha
  have hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T P.X (𝐖) (𝐅 C) :=
    fun C hC hb => (hcup C hC hb).1
  have hbr : BendsListed Cat (Δr.term 𝐊) := BendsListed.of_targets Cat fun a ha => (hd.1 a ha).2.2
  have hO0 : outPC T P.X (𝐖) (flatten Cat r.program (.ident [])) = 1 := he0.2.1
  have hfront : ∀ o, (runTgt (𝐖) (.comp dup (.tensor rm tmt)) o).length =
      (Dr.front 𝐊).length + (Dt.front 𝐊).length := by
    intro o
    simp only [runTgt, List.length_append]
    rw [hIR.1.1, hIT.1.1]
  refine ⟨⟨fun o => by rw [eqDisc_front]; exact hfront o, ?_⟩, ?_⟩
  · intro Pth F σ E' hlink
    obtain ⟨Wp, sW, Fa, Fb, τa, τb, Ea, Eb, hw, -, hlr, hlt⟩ := Record.eqLink_split hEr hEt hlink
    rw [EndWrap.nVars_eq hcupB he0 hw (FamDiscAt.bendsListed hlink.1 hbr), flatten_eqDisc]
    have h1 := hIR.1.2 _ _ _ _ hlr
    have h2 := hIT.1.2 _ _ _ _ hlt
    have h3 := he0.2.2.1
    simp only [nVars] at h1 h2 ⊢
    simp only [CExpr.varKinds, List.length_append, varKinds_eqLam, h3, List.length_nil]
    omega
  intro iT vbT lT hTpos Pth F σ E' hlink iD vbD lD hDpos hl0 hseg
  subst hl0
  obtain ⟨Wp, sW, Fa, Fb, τa, τb, Ea, Eb, hw, hσ', hlr, hlt⟩ := Record.eqLink_split hEr hEt hlink
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hlink.1
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 (eqDisc Cat r.program s dup Fa Fb)) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hw
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_L hcupB he0 hw (FamDiscAt.bendsListed hlink.1 hbr) _ _ _ _ hDpos
  rw [← hbaseG, flatten_eqDisc] at hG
  have hbR : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compR, Step.tens_l]) 0 =
      compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (eqLam (Cat := Cat) (r := r) s dup) := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG, flatten_eqDisc]; simp [compressedBase]
  have hbT : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compR, Step.tens_r, Step.tens_l]) 0 =
      compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (eqLam (Cat := Cat) (r := r) s dup) + leafCount (𝐅 Fa) := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG, flatten_eqDisc]; simp [compressedBase]
  have hTr := hTpos.compR.tens_l
  have hTt := hTpos.compR.tens_r
  rw [hlc] at hTr hTt
  have hGr := hG.compR.tens_l
  have hGt := hG.compR.tens_r.tens_l
  rw [← hbR] at hGr
  rw [← hbT] at hGt
  have hnvR := hIR.1.2 _ _ _ _ hlr
  have hnvL : nVars (eqLam (Cat := Cat) (r := r) s dup) = nVars dup := by simp only [nVars, varKinds_eqLam]
  have hseg' : (yT.drop vbT).take (nVars dup + (nVars rm + nVars tmt)) =
      (yD.drop vbD).take (nVars dup + (nVars rm + nVars tmt)) := by
    simpa only [nVars, CExpr.varKinds, List.length_append] using hseg
  have hs1 := seg_right yT yD vbT vbD (nVars dup) (nVars rm + nVars tmt) hseg'
  have hsegD := seg_left yT yD vbT vbD (nVars dup) (nVars rm + nVars tmt) hseg'
  have hsegR := seg_left yT yD (vbT + nVars dup) (vbD + nVars dup) (nVars rm) (nVars tmt) hs1
  have hsegT := seg_right yT yD (vbT + nVars dup) (vbD + nVars dup) (nVars rm) (nVars tmt) hs1
  have hITs := hIT.2 _ _ _ hTt _ Fb τb Eb hlt _ _ _ hGt (by rw [hO0]; simp [permLift])
    (by rw [hnvL, ← hnvR]; exact hsegT)
  have hlift_r : permLift (outPC T P.X (𝐖) tmt) lT =
      permLift (outPC T P.X (𝐖) (.tensor (𝐅 Fb) (flatten Cat r.program (.ident [])))) lT := by
    rw [outPC_tensor, hO0, one_mul, hITs.2]
  have hIRs := hIR.2 _ _ _ hTr _ Fa τa Ea hlr _ _ _ hGr hlift_r (by rw [hnvL]; exact hsegR)
  have hdupS := nodeSim_eqLam (passes := passes) (lm := Record.letterMapD' Cat K r leg cands ext extMap (𝐜𝐃))
    (code := code) (cD := 𝐜𝐃) (yT := yT) (yD := yD) (oD := compressedBase (𝐜𝐃) (Pth ++ Wp) 0) (l := lT) hact hone hσc hU hdup
    hTpos.compL.posAt hsegD
  have hetgt := (dup_srcTgt_notU hU hdup hTpos.compL.posAt).2
  have hI1 : inPC T P.X (𝐖) rm = 1 :=
    inPC_colW hσc (by rw [forestMap_in rleg hl s _ _ hrj]; exact colW_single s false)
  have hdFa := FamDiscAt.partsDen hlr.1 hd
  have hag := hlr.2.1.toAt.forget.agree (code := code) hact hone hσ
    (BendsListed.of_targets Cat (fun a ha => (hdFa.1 a ha).2.2))
  have hI2 : inPC T P.X (𝐖) (𝐅 Fa) = 1 := by
    refine inPC_colW hσc ?_
    rw [← hag.input, detForest_in leg hlD s _ _ G hdr]
    exact colW_letters _ (fun a ha => by
      simp [detPort] at ha; rcases ha with rfl | rfl; exacts [⟨s, true, rfl⟩, ⟨s, false, rfl⟩])
  have hOd : outPC T P.X (𝐖) dup = 1 := outPC_colW hσc (by
    rw [occAt_out hl (listed_colour2 s false false) hdup]; exact colW_colours s [false, false])
  have hIRs1 := hIRs.1
  have hITs1 := hITs.1
  rw [hbR, ← hlc] at hIRs1
  rw [hbT, ← hlc] at hITs1
  have hsim := NodeSimS.compTensorColour (σ := tensorσ (Dr.front 𝐊).length (Fa.front 𝐊).length τa τb)
    hact hdupS hetgt hIRs1 hITs1 he0.2.2.1 (fun _ _ => rfl)
    (by rw [hI1, hI2, hIRs.2, hlift_r])
    (by rw [hOd, outPC_eqLam hσc, outPC_tensor, outPC_tensor, outPC_tensor, hO0, hIRs.2, hITs.2, one_mul])
    (fun k hk => by rw [hIR.1.1] at hk; simp [tensorσ, hk])
    (fun k hk => by
      rw [hIR.1.1] at hk ⊢
      rw [FamDiscAt.front_length hlr.1 hv hd]
      simp [tensorσ, Nat.not_lt.mpr hk])
  have hwrap := EndWrap.nodeSimS_L hact hone hcup he0 hw (FamDiscAt.bendsListed hlink.1 hbr)
    (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG, flatten_eqDisc]; exact hsim)
  obtain ⟨-, hlO⟩ := EndWrap.letters_L hcupB he0 hw (FamDiscAt.bendsListed hlink.1 hbr)
  refine ⟨hwrap.congr_σ_lt fun k hk => (hσ' k (by rw [← hfront oT]; exact hk)).symm, ?_⟩
  rw [hlO, flatten_eqDisc, outPC_comp, outPC_comp, outPC_tensor, outPC_tensor, outPC_tensor, hO0, hIRs.2, hITs.2,
    one_mul]

end SymPlGH.Paper.Section14Record
