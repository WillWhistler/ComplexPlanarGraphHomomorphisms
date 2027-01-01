module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntDet
public import SymPlGH.Paper.Section14PlusDetachedEqLevel
public import SymPlGH.Paper.Section14PlusDiscNodeStepAt

/-! # Typed entries of an equality tensor of a detached tree -/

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
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **One subtree is its own forest.** -/
theorem Record.detForestEnt_single {i : ℕ} {s : Bool} {t : RTree} {j oT : ℕ} {G : List ℕ}
    (ht : Record.DetSubEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s t j oT G) :
    Record.DetForestEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s
      (.cons t .nil) j oT G := by
  intro tm jt D jd hT hD
  have h := ht tm jt D jd (by simpa [PlusCatalogue.forestMap] using hT) (by simpa [detForest] using hD)
  have him : detForestImg Cat r.program rleg i s (.cons t .nil) j oT G [] =
      detTreeImg Cat r.program rleg i s t j oT G [] := by
    funext x; simp [detForestImg]
  rw [him]; exact h

/-- **An equality tensor is its forest.** -/
theorem Record.detSubEnt_equality {i : ℕ} {s : Bool} {cs : RForest} {j oT : ℕ} {G : List ℕ}
    (h : Record.DetForestEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s cs j oT G) :
    Record.DetSubEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s
      (.equality cs) j oT G := by
  intro tm jt D jd hT hD
  have h' := h tm jt D jd (by simpa [PlusCatalogue.treeMap] using hT) (by simpa [detTree] using hD)
  have him : detTreeImg Cat r.program rleg i s (.equality cs) j oT G [] =
      detForestImg Cat r.program rleg i s cs j oT G [] := by
    funext x; simp [detTreeImg]
  rw [him]; exact h'

local notation "𝐋𝐯" => leavesFrom (Record.plusD Cat K r) 0

/-- The coupon itself, as well as its legs, only carries colour letters. -/
private theorem detEnt_eqDup_occ {s : Bool} {k : Fin P.R.signature.coupons} {o : ℕ}
    (hk : Cat.eqDup s = some k) (he : (o, CExpr.occ k) ∈ 𝐋𝐯)
    (x : ℕ × ℕ) (hx : x ∈ leafRunLetters (𝐖) (.occ k) o) :
    colAt Cat r.program 𝐋𝐯 x = true := by
  obtain ⟨hi, ho⟩ := Cat.eqDup_words s k hk
  have hc : colF Cat (P.X.letterOf (Cat.colour s)) = true := colF_colourLetter s false
  simp only [leafRunLetters, runSrc, runTgt, lettersAt, hi, ho] at hx
  change x ∈ [(o,0), (o,1), (o,2)] at hx
  simp at hx
  rcases hx with rfl | rfl | rfl <;>
    rw [colAt_of_leaf (leavesFrom_nodup _ 0) he] <;> simp [leafLetterF, hi, ho, hc]

private theorem detEnt_eqDup_notU {i j o iT vbT : ℕ} {s : Bool} {dup : CExpr P.R.signature}
    (hU : ∀ x, U x → colAt Cat r.program 𝐋𝐯 x = false)
    (hdup : Cat.occAt r.program rleg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some dup)
    (hp : PosAt (Record.plusD Cat K r) dup o iT vbT) :
    ∀ e ∈ leavesFrom dup o, ∀ x ∈ leafRunLetters (𝐖) e.2 e.1, ¬ U x := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff, PlusCatalogue.wrapOcc] at hdup
  obtain ⟨k, hk, rfl⟩ := hdup
  obtain ⟨h₁, h₂⟩ := dup_leaf_notU hU hp
  intro e he x hx
  simp only [leavesFrom, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl | he
  · exact h₁ e he x hx
  · have he := leavesFrom_posAt hp.compR.compL _ (List.mem_singleton_self _)
    exact fun hu => Bool.noConfusion ((hU x hu).symm.trans (detEnt_eqDup_occ hk he x hx))
  · exact h₂ e he x hx

local notation "𝐒" t:arg o:arg l:arg => Record.EntSim Cat K r leg cands ext extMap T inProgram outP X
  (detEntU 𝐖 U t o) Δr t o l

/-- A target of the composite belongs to exactly the child containing that leaf.
No target lies in the preceding equality tensor. -/
private theorem detEnt_eqDup_children {dup a b : CExpr P.R.signature} {l : H} {o : ℕ}
    (hu : ∀ e ∈ leavesFrom dup o, ∀ x ∈ leafRunLetters (𝐖) e.2 e.1, ¬ U x)
    (ha : 𝐒 a (o + leafCount dup) (permLift (outP b) l))
    (hb : 𝐒 b (o + leafCount dup + leafCount a) l) :
    𝐒 (.comp dup (.tensor a b)) o l := by
  refine Record.entSim_comp ?_ (Record.entSim_tensor ?_ ?_)
  · intro x z hx hz
    rcases hx with hx | hx
    · obtain ⟨e, he, k, hk⟩ := hz
      have hem : (e.1,e.2.1) ∈ leavesFrom dup o := by
        rw [leavesFrom_eq_leafInfo (outP := outP) l]
        exact List.mem_map.mpr ⟨e,he,rfl⟩
      apply False.elim
      refine hu _ hem x ?_ hx
      rcases hk with ⟨hy, -⟩ | ⟨hy, -⟩
      · obtain ⟨y,hy₂,rfl⟩ := Option.map_eq_some_iff.mp hy
        exact List.mem_map.mpr ⟨y,List.mem_append_left _ (List.mem_of_getElem? hy₂),rfl⟩
      · obtain ⟨y,hy₂,rfl⟩ := Option.map_eq_some_iff.mp hy
        exact List.mem_map.mpr ⟨y,List.mem_append_right _ (List.mem_of_getElem? hy₂),rfl⟩
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [runTgt] at hy
      exact ((leafEntry_bounds hz).2.not_ge (runTgt_isLetter _ _ _ hy).1).elim
  · intro x z hx hz
    refine ha x z ?_ hz
    simp only [detEntU, runTgt, List.map_append, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ((leafEntry_bounds hz).2.not_ge (runTgt_isLetter _ _ _ hy).1).elim
  · intro x z hx hz
    refine hb x z ?_ hz
    simp only [detEntU, runTgt, List.map_append, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ((runTgt_isLetter _ _ _ hy).2.1.not_ge (leafEntry_bounds hz).1).elim
    · exact Or.inr hx

set_option maxHeartbeats 4000000 in
/-- **An equality tensor with several further subtrees** (Lemma 14.47, detached trees): from the invariants of the
further subtrees (standing after the equality tensor of three legs, six leaves) and of the first subtree (after them),
the invariant of the whole. -/
theorem Record.detForestEnt_cons {d : ℕ} {act : H → RT.Perms → RT.Perms}
    (code : RT.Perms ↪ Fin d) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {i : ℕ} {s : Bool} {t : RTree} {rest : RForest} {j oT : ℕ} {G : List ℕ}
    (hX : X = P.X) (hinP : inProgram = inPC T X (𝐖)) (houtP : outP = outPC T X (𝐖))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hrest : Record.DetForestEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s rest
      (((Cat.treeMap r.program rleg i s t (j + 1)).map Prod.snd).getD 0) (oT + 6) G)
    (ht : Record.DetSubEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s t (j + 1)
      (oT + 6 + ((Cat.forestMap r.program rleg i s rest
        (((Cat.treeMap r.program rleg i s t (j + 1)).map Prod.snd).getD 0)).map fun rj => leafCount rj.1).getD 0)
      (innerGaps (dualItemsLen Cat r.program rest.items) G))
    (hne : rest ≠ .nil) :
    Record.DetForestEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s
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
  have hO0 : outPC T P.X (𝐖) (flatten Cat r.program (.ident [])) = 1 := (blank_emptyId Cat r.program T).2.1
  intro iT vbT lT hTpos Pth F σ E' hlink iD vbD lD hDpos hl0
  subst hl0
  obtain ⟨Wp, sW, Fa, Fb, τa, τb, Ea, Eb, hw, -, hlr, hlt⟩ := Record.eqLink_split hEr hEt hlink
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hlink.1
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 (eqDisc Cat r.program s dup Fa Fb)) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hw
  have hdF := FamDiscAt.partsDen hlink.1 hd
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hw hdF _ _ _ _ hDpos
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
  have hITs := hIT _ _ _ hTt _ Fb τb Eb hlt _ _ _ hGt (by rw [hO0]; simp [permLift])
  have hlift_r : permLift (outPC T P.X (𝐖) tmt) lT =
      permLift (outPC T P.X (𝐖) (.tensor (𝐅 Fb) (flatten Cat r.program (.ident [])))) lT := by
    rw [outPC_tensor, hO0, one_mul, hITs.2]
  have hIRs := hIR _ _ _ hTr _ Fa τa Ea hlr _ _ _ hGr hlift_r
  have hIRs1 := hIRs.1
  have hITs1 := hITs.1
  rw [← hlc] at hIRs1 hITs1
  refine ⟨detEnt_eqDup_children (detEnt_eqDup_notU hU hdup hTpos.compL.posAt) hIRs1 hITs1, ?_⟩
  obtain ⟨-, hlO⟩ := EndWrap.letters_at code hact hone hσ hw hdF
  rw [hlO, flatten_eqDisc, outPC_comp, outPC_comp, outPC_tensor, outPC_tensor, outPC_tensor, hO0, hIRs.2, hITs.2,
    one_mul]


end SymPlGH.Paper.Section14Record
