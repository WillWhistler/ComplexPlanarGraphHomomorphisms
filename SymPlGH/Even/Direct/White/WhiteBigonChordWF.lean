module

public import SymPlGH.Even.Direct.White.WhiteBigonChordNext

/-!
# The drawing after the move on a white bigon read as one chord: well formed, and its words

Theorem 14.10 and Lemma 14.23. The replacement of the old region of the
chord by the unfolded new region keeps every ribbon at two ports: both regions have their summed ribbons twice and the
same boundary (`chordSeg_portsOld`, `chordSeg_portsNew`), the summed ribbons of the old region are distinct and apart
from the boundary, and so are the new ribbons (`tag3WriteChordSeg_names`, `tag3WriteChordSeg_wellFormed`). A ribbon
outside both regions keeps its word; a new ribbon reads the word at its address: the new leg of a corner the word of
the leg it replaces, a host ribbon its own word, a new `Y` ribbon the word `W` (`macroWord_tag3WriteChordSeg_kept`,
`macroWord_tag3WriteChordSeg_fresh` and its instances).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The summed and the new ribbons of the move on a white bigon read as one chord** (Section 14): the summed
ribbons of the old region are distinct, apart from the boundary and ribbons of the drawing; the new ribbons are
distinct, apart from the boundary, and a new ribbon that is a ribbon of the drawing is a summed one. -/
theorem tag3WriteChordSeg_names (m : Macro) (wf : m.WellFormed) (legsX legsY IO : List ℕ)
    (Oold : List MacroVertex) (n : ChordNames) (t₁ : SegTerm) (rest : List SegTerm) (o₁ : t₁.out = n.d)
    (last : segFinish n.a' (t₁ :: rest) = n.c)
    (sub : (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n).Subperm m.2.2)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w])))
    (freshSeg : ∀ t ∈ t₁ :: rest, t.ℓ ∉ m.ribbonNames ∧ t.x ∉ m.ribbonNames ∧ t.yo ∉ m.ribbonNames ∧
      t.y ∉ m.ribbonNames)
    (rxX : n.rx ∈ legsX) (ryY : n.ry ∈ legsY)
    (segNd : (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: rest).flatMap SegTerm.names).Nodup) :
    ((t₁ :: rest).map SegTerm.out ++ n.oldInner IO).Nodup ∧
      (∀ e ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO, e ∉ chordSegBoundary n legsX legsY rest) ∧
      (∀ e ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO, e ∈ m.ribbonNames) ∧
      (∀ e ∈ chordSegBoundary n legsX legsY rest, e ∈ m.ribbonNames) ∧
      (chordUnfoldedInner n IO (t₁ :: rest)).Nodup ∧
      (∀ e ∈ chordUnfoldedInner n IO (t₁ :: rest), e ∈ m.ribbonNames →
        e ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO) ∧
      (∀ e ∈ chordUnfoldedInner n IO (t₁ :: rest), e ∉ chordSegBoundary n legsX legsY rest) ∧
      n.u ∉ IO ∧ n.u ≠ n.w := by
  set ts := t₁ :: rest with hts
  set R := segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n with hR
  set I := ts.map SegTerm.out ++ n.oldInner IO with hI
  set N := chordUnfoldedInner n IO ts with hN
  set Bd := chordSegBoundary n legsX legsY rest with hBd
  have PO : (portList R).Perm (I ++ (I ++ Bd)) :=
    T.chordSeg_portsOld n legsX legsY IO Oold t₁ rest o₁ last rxX ryY Oports
  have portName : ∀ e ∈ portList R, e ∈ m.ribbonNames := by
    intro e he
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (sub.subset hv) p hp'
  have le2 := count_le_two wf sub
  have cnt := List.perm_iff_count.mp PO
  have cnt' : ∀ e, (portList R).count e = I.count e + (I.count e + Bd.count e) := fun e => by
    rw [cnt e,List.count_append (l₁ := I) (l₂ := I ++ Bd),List.count_append (l₁ := I) (l₂ := Bd)]
  have ndI : I.Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun e => ?_
    have := le2 e
    rw [cnt' e] at this
    omega
  have IBd : ∀ e ∈ I, e ∉ Bd := by
    intro e he hb
    have := le2 e
    rw [cnt' e] at this
    have h1 := List.count_pos_iff.mpr he
    have h2 := List.count_pos_iff.mpr hb
    omega
  have inI : ∀ e ∈ I, e ∈ m.ribbonNames := fun e he =>
    portName e (PO.symm.subset (List.mem_append_left _ he))
  have bdName : ∀ e ∈ Bd, e ∈ m.ribbonNames := fun e he =>
    portName e (PO.symm.subset (List.mem_append_right _ (List.mem_append_right _ he)))
  have ndOld : (n.oldInner IO).Nodup := (List.nodup_append.mp ndI).2.1
  have ndOldJ := (List.nodup_append.mp (List.nodup_append.mp ndOld).1).1
  have uw : n.u ≠ n.w := by
    simp only [ChordNames.colourSums,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,
      List.nodup_nil,and_true] at ndOldJ
    exact Ne.symm ndOldJ.1.2.2.1
  have uIO : n.u ∉ IO := fun h =>
    (List.nodup_append.mp (List.nodup_append.mp ndOld).1).2.2 n.u (by simp [ChordNames.colourSums]) n.u h rfl
  -- the names of the segment
  have segNames := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp segNd).2).2).2).2).2
  have outsNd : (ts.map SegTerm.out).Nodup := segNames.sublist (outs_sublist ts)
  have cMem : n.c ∈ ts.map SegTerm.out := last ▸ segFinish_mem n.a' ts (List.cons_ne_nil _ _)
  have memI_out : ∀ e ∈ ts.map SegTerm.out, e ∈ I := fun e he => List.mem_append_left _ he
  have memI_old : ∀ e ∈ n.oldInner IO, e ∈ I := fun e he => List.mem_append_right _ he
  have wIn : n.w ∈ n.oldInner IO := by simp [ChordNames.oldInner,ChordNames.colourSums]
  have IOIn : ∀ e ∈ IO, e ∈ n.oldInner IO := fun e he => by simp [ChordNames.oldInner,he]
  -- every new name is a summed ribbon of the old region or a name outside the drawing
  have newSplit : ∀ e ∈ N, e ∈ I ∨ e ∉ m.ribbonNames := by
    intro e he
    rw [hN] at he
    unfold chordUnfoldedInner at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rw [List.mem_singleton.mp he]; exact Or.inl (memI_old _ wIn)
      · exact Or.inl (memI_old _ (IOIn e he))
    · rcases List.mem_cons.mp he with he | he
      · rw [he]; exact Or.inl (memI_out _ cMem)
      · rcases unfoldInner_fields _ e he with ⟨u,hu,hu'⟩ | ⟨u,hu,hu'⟩
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
          simp only [SegTerm.xOut] at hu'
          rcases hu' with h' | h'
          · exact Or.inr (h' ▸ (freshSeg t ht).1)
          · exact Or.inr (h' ▸ (freshSeg t ht).2.2.1)
        · rw [← List.map_dropLast] at hu
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
          simp only [SegTerm.xOut] at hu'
          rcases hu' with h' | h'
          · rw [h']; exact Or.inl (memI_out _ (List.mem_map_of_mem (List.mem_of_mem_dropLast ht)))
          · exact Or.inr (h' ▸ (freshSeg t (List.mem_of_mem_dropLast ht)).2.2.2)
  have newOut : ∀ e ∈ N, e ∈ m.ribbonNames → e ∈ I := fun e he hn => (newSplit e he).resolve_right (· hn)
  have FBd : ∀ e ∈ N, e ∉ Bd := fun e he hb => by
    rcases newSplit e he with h | h
    · exact IBd e h hb
    · exact h (bdName e hb)
  -- the new ribbons are distinct
  have outsOld : ∀ e ∈ ts.map SegTerm.out, e ∉ n.oldInner IO := fun e he h =>
    (List.nodup_append.mp ndI).2.2 e he e h rfl
  have wIOsub : ([n.w] ++ IO).Sublist (n.oldInner IO) := by
    show (n.w :: IO).Sublist (n.w :: (([n.lx₁,n.ly₂,n.u,n.rx,n.ry] ++ IO) ++ [n.h₁,n.h₂]))
    exact List.Sublist.cons_cons n.w ((List.sublist_append_right [n.lx₁,n.ly₂,n.u,n.rx,n.ry] IO).trans
      (List.sublist_append_left _ [n.h₁,n.h₂]))
  have ndN : N.Nodup := by
    have ndWIO : ([n.w] ++ IO).Nodup := ndOld.sublist wIOsub
    have cOut : n.c ∉ [n.w] ++ IO := fun h => outsOld _ cMem (wIOsub.subset h)
    have unfNd := unfoldInner_xOut_nodup ts segNames
    have unfApart : ∀ e ∈ unfoldInner (ts.map SegTerm.xOut), e ∉ [n.w] ++ IO ∧ e ≠ n.c := by
      intro e he
      have eN : e ∈ N := by
        rw [hN]; unfold chordUnfoldedInner; exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
      refine ⟨fun h => ?_,fun h => ?_⟩
      · rcases newSplit e eN with hI | hn
        · rcases List.mem_append.mp hI with ho | ho
          · exact outsOld e ho (wIOsub.subset h)
          · -- a name of the segment is not a ribbon of the interior
            rcases unfoldInner_fields _ e he with ⟨u,hu,hu'⟩ | ⟨u,hu,hu'⟩
            · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
              simp only [SegTerm.xOut] at hu'
              rcases hu' with h' | h'
              · exact (freshSeg t ht).1 (h' ▸ inI e hI)
              · exact (freshSeg t ht).2.2.1 (h' ▸ inI e hI)
            · rw [← List.map_dropLast] at hu
              obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
              simp only [SegTerm.xOut] at hu'
              rcases hu' with h' | h'
              · exact outsOld e (by rw [h']; exact List.mem_map_of_mem (List.mem_of_mem_dropLast ht))
                  (wIOsub.subset h)
              · exact (freshSeg t (List.mem_of_mem_dropLast ht)).2.2.2 (h' ▸ inI e hI)
        · exact hn (inI e (memI_old e (wIOsub.subset h)))
      · obtain ⟨uc,huc,euc⟩ := List.mem_map.mp cMem
        rcases unfoldInner_fields _ e he with ⟨u,hu,hu'⟩ | ⟨u,hu,hu'⟩
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
          simp only [SegTerm.xOut] at hu'
          rcases hu' with h' | h'
          · exact names_out_apart ts segNames t ht uc huc e (by simp [h']) (h.trans euc.symm)
          · exact names_out_apart ts segNames t ht uc huc e (by simp [h']) (h.trans euc.symm)
        · rw [← List.map_dropLast] at hu
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
          simp only [SegTerm.xOut] at hu'
          rcases hu' with h' | h'
          · exact out_ne_finish n.a' ts outsNd t ht (h'.symm.trans (h.trans last.symm))
          · exact names_out_apart ts segNames t (List.mem_of_mem_dropLast ht) uc huc e (by simp [h'])
              (h.trans euc.symm)
    rw [hN]
    unfold chordUnfoldedInner
    refine List.nodup_append.mpr ⟨ndWIO,List.nodup_cons.mpr ⟨fun h => (unfApart n.c h).2 rfl,unfNd⟩,
      fun a ha b hb e => ?_⟩
    subst e
    rcases List.mem_cons.mp hb with hb | hb
    · exact cOut (hb ▸ ha)
    · exact (unfApart a hb).1 ha
  exact ⟨ndI,IBd,inI,bdName,ndN,newOut,FBd,uIO,uw⟩

/-- **The drawing written by the move on a white bigon read as one chord is well formed** (Section 14), under
the hypotheses of `tag3WriteChordSeg_value` on the names and the ports, with the empty word and the word `W` read at
addresses of the program. -/
theorem tag3WriteChordSeg_wellFormed (m : Macro) (wf : m.WellFormed) (legsX legsY IO : List ℕ)
    (Oold : List MacroVertex) (n : ChordNames) (e₀ aW : ℕ) (he₀ : e₀ < m.1.length) (haW : aW < m.1.length)
    (t₁ : SegTerm) (rest : List SegTerm) (r₁ : t₁.r = n.lx₂) (o₁ : t₁.out = n.d)
    (last : segFinish n.a' (t₁ :: rest) = n.c)
    (sub : (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n).Subperm m.2.2)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w])))
    (freshSeg : ∀ t ∈ t₁ :: rest, t.ℓ ∉ m.ribbonNames ∧ t.x ∉ m.ribbonNames ∧ t.yo ∉ m.ribbonNames ∧
      t.y ∉ m.ribbonNames)
    (rxX : n.rx ∈ legsX) (ryY : n.ry ∈ legsY)
    (segNd : (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: rest).flatMap SegTerm.names).Nodup)
    (rAddr : ∀ t ∈ t₁ :: rest, t.r ∈ m.ribbonNames) :
    (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m).WellFormed := by
  obtain ⟨ndI,IBd,inI,-,ndN,newOut,FBd,uIO,uw⟩ :=
    T.tag3WriteChordSeg_names m wf legsX legsY IO Oold n t₁ rest o₁ last sub Oports freshSeg rxX ryY segNd
  set ts := t₁ :: rest with hts
  set R := segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n with hR
  set I := ts.map SegTerm.out ++ n.oldInner IO with hI
  set N := chordUnfoldedInner n IO ts with hN
  set fresh := chordSegFresh m n IO aW ts with hfresh
  have fn : fresh.map Prod.fst = N := chordSegFresh_fst m n IO aW ts
  set Bd := chordSegBoundary n legsX legsY rest with hBd
  have PO : (portList R).Perm (I ++ (I ++ Bd)) :=
    T.chordSeg_portsOld n legsX legsY IO Oold t₁ rest o₁ last rxX ryY Oports
  have PN : (portList (T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW ts)).Perm (N ++ (N ++ Bd)) :=
    T.chordSeg_portsNew n legsX legsY IO Oold e₀ aW t₁ rest r₁ uIO uw Oports
  have cMem : n.c ∈ ts.map SegTerm.out := last ▸ segFinish_mem n.a' ts (List.cons_ne_nil _ _)
  have memI_out : ∀ e ∈ ts.map SegTerm.out, e ∈ I := fun e he => List.mem_append_left _ he
  have memI_old : ∀ e ∈ n.oldInner IO, e ∈ I := fun e he => List.mem_append_right _ he
  have wIn : n.w ∈ n.oldInner IO := by simp [ChordNames.oldInner,ChordNames.colourSums]
  have IOIn : ∀ e ∈ IO, e ∈ n.oldInner IO := fun e he => by simp [ChordNames.oldInner,he]
  -- the addresses of the new ribbons and the recipes of the new region
  have addrLt : ∀ e ∈ m.ribbonNames, m.address e < m.1.length := by
    intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    have := wf.addresses r hr
    unfold Macro.address
    rw [lookup_of_mem_nodup m.2.1 wf.names r.1 r.2 hr]
    exact this
  have addresses : ∀ r ∈ fresh, r.2 < m.1.length := by
    intro r hr
    rw [hfresh] at hr
    unfold chordSegFresh at hr
    simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.mem_map,List.not_mem_nil,or_false] at hr
    rcases hr with (rfl | ⟨e,he,rfl⟩) | rfl | hr
    · exact addrLt _ (inI _ (memI_old _ wIn))
    · exact addrLt _ (inI _ (memI_old _ (IOIn e he)))
    · exact addrLt _ (inI _ (memI_out _ cMem))
    · obtain ⟨e,a⟩ := r
      rcases mem_unfoldFresh m aW _ e a hr with ⟨t,ht,-,rfl⟩ | ⟨t,ht,-,rfl⟩ | ⟨-,rfl⟩
      · obtain ⟨t',ht',rfl⟩ := List.mem_map.mp ht
        exact addrLt _ (rAddr t' ht')
      · obtain ⟨t',ht',rfl⟩ := List.mem_map.mp ht
        exact addrLt _ (inI _ (memI_out _ (List.mem_map_of_mem ht')))
      · exact haW
  -- the recipes of the new region: the interior and the grouping junctions
  have jw : (junctionRecipe e₀ aW).Within m.1.length := by
    simp [junctionRecipe,Expr.Within,he₀,haW]
  have recipes : ∀ v ∈ T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW ts, ∀ recipe,
      v.1 = .inr recipe → recipe.Within m.1.length := by
    intro v hv recipe hr
    simp only [ReplayTable.chordUnfolded,List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,
      or_false] at hv
    rcases hv with ((rfl | rfl) | hv) | rfl | hv
    · simp [copyNode] at hr
    · simp [copyNode] at hr
    · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv
      have mem : v₀ ∈ m.2.2 := sub.subset (by
        simp only [hR,ReplayTable.chordOld,List.mem_append]
        exact Or.inr (Or.inl (Or.inr hv₀)))
      exact wf.recipes v₀ mem recipe (by simpa [renameNode] using hr)
    · simp [cornerNode] at hr
    · rcases List.mem_append.mp ((unfoldNodes_perm T e₀ aW n.a n.w n.c n.e₃ _).subset hv) with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · -- a strip
          have : ∀ (yIn : ℕ) (l : List SegTerm), ∀ x ∈ unfoldStrips T yIn l, ∃ lab, x.1 = .inl lab := by
            intro yIn l
            induction l generalizing yIn with
            | nil => intro x hx; exact absurd hx List.not_mem_nil
            | cons t l ih =>
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨_,rfl⟩
                · exact ih t.y x hx
          obtain ⟨lab,hl⟩ := this _ _ v hv
          rw [hl] at hr; cases hr
        · -- a grouping junction
          have : ∀ (l : List SegTerm), ∀ x ∈ unfoldJunctions e₀ aW n.e₃ l, x.1 = .inr (junctionRecipe e₀ aW) := by
            intro l
            induction l with
            | nil => intro x hx; exact absurd hx List.not_mem_nil
            | cons t l ih =>
                intro x hx
                cases l with
                | nil =>
                    simp only [unfoldJunctions,List.mem_singleton] at hx
                    subst hx; rfl
                | cons t' l =>
                    simp only [unfoldJunctions,List.mem_cons] at hx
                    rcases hx with rfl | hx
                    · rfl
                    · exact ih x (by simpa [unfoldJunctions] using hx)
          rw [this _ v hv] at hr
          cases hr
          exact jw
      · -- a corner
        have : ∀ (b h : ℕ) (l : List SegTerm), ∀ x ∈ unfoldCorners T.L b h l, ∃ lab, x.1 = .inl lab := by
          intro b h l
          induction l generalizing h with
          | nil => intro x hx; exact absurd hx List.not_mem_nil
          | cons t l ih =>
              intro x hx
              cases l with
              | nil => simp only [unfoldCorners,List.mem_singleton] at hx; subst hx; exact ⟨_,rfl⟩
              | cons t' l =>
                  simp only [unfoldCorners,List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact ⟨_,rfl⟩
                  · exact ih t.x x (by simpa [unfoldCorners] using hx)
        obtain ⟨lab,hl⟩ := this _ _ _ v hv
        rw [hl] at hr; cases hr
  exact Macro.wellFormed_replaceRegion_ports m wf R _ I fresh sub Bd PO (by rw [fn]; exact PN) ndI
    (by rw [fn]; exact ndN) IBd (by rw [fn]; exact FBd) (by rw [fn]; exact newOut) addresses recipes

/-- The ribbons of the written drawing: the ribbons of the drawing outside the summed ones, then the new ones. -/
theorem ribbonNames_tag3WriteChordSeg (m : Macro) (legsX legsY IO : List ℕ) (Oold : List MacroVertex)
    (n : ChordNames) (e₀ aW : ℕ) (t₁ : SegTerm) (rest : List SegTerm) :
    (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m).2.1.map Prod.fst =
      (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO)) ++
        chordUnfoldedInner n IO (t₁ :: rest) := by
  unfold tag3WriteChordSeg Macro.replaceRegion
  simp only [List.map_append,chordSegFresh_fst]
  rw [List.filter_map]
  rfl

/-- **A ribbon outside both regions keeps its word.** -/
theorem macroWord_tag3WriteChordSeg_kept (m : Macro) (legsX legsY IO : List ℕ) (Oold : List MacroVertex)
    (n : ChordNames) (e₀ aW : ℕ) (t₁ : SegTerm) (rest : List SegTerm) (e : ℕ)
    (notI : e ∉ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO) (notN : e ∉ chordUnfoldedInner n IO (t₁ :: rest)) :
    macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m) e = macroWord m e :=
  macroWord_replaceRegion m _ _ _ _ e notI (by rw [chordSegFresh_fst]; exact notN)

/-- **A new ribbon reads the word at its address** (Section 14). -/
theorem macroWord_tag3WriteChordSeg_fresh (m : Macro) (wf : m.WellFormed) (legsX legsY IO : List ℕ)
    (Oold : List MacroVertex) (n : ChordNames) (e₀ aW : ℕ) (t₁ : SegTerm) (rest : List SegTerm) (o₁ : t₁.out = n.d)
    (last : segFinish n.a' (t₁ :: rest) = n.c)
    (sub : (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n).Subperm m.2.2)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w])))
    (freshSeg : ∀ t ∈ t₁ :: rest, t.ℓ ∉ m.ribbonNames ∧ t.x ∉ m.ribbonNames ∧ t.yo ∉ m.ribbonNames ∧
      t.y ∉ m.ribbonNames)
    (rxX : n.rx ∈ legsX) (ryY : n.ry ∈ legsY)
    (segNd : (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: rest).flatMap SegTerm.names).Nodup)
    (e a : ℕ) (mem : (e,a) ∈ chordSegFresh m n IO aW (t₁ :: rest)) :
    macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m) e = m.1.word a := by
  obtain ⟨-,-,-,-,ndN,newOut,-,-,-⟩ :=
    T.tag3WriteChordSeg_names m wf legsX legsY IO Oold n t₁ rest o₁ last sub Oports freshSeg rxX ryY segNd
  have eN : e ∈ chordUnfoldedInner n IO (t₁ :: rest) := by
    rw [← chordSegFresh_fst m n IO aW]; exact List.mem_map_of_mem (f := Prod.fst) mem
  exact macroWord_replaceRegion_fresh m _ _ _ _ (by rw [chordSegFresh_fst]; exact ndN) e a mem (newOut e eN)

/-- **The words of the new ribbons of the move** (Section 14): `w`, the ribbons of the interior and the host
ribbon `c` keep their words; the new leg of every corner of the segment reads the word of the leg the corner read
before, and its outer `Y` ribbon the word `W`; every corner but the last writes its host ribbon with its word again,
and its junction writes the word `W`. -/
theorem macroWord_tag3WriteChordSeg_new (m : Macro) (wf : m.WellFormed) (legsX legsY IO : List ℕ)
    (Oold : List MacroVertex) (n : ChordNames) (e₀ aW : ℕ) (t₁ : SegTerm) (rest : List SegTerm) (o₁ : t₁.out = n.d)
    (last : segFinish n.a' (t₁ :: rest) = n.c)
    (sub : (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n).Subperm m.2.2)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w])))
    (freshSeg : ∀ t ∈ t₁ :: rest, t.ℓ ∉ m.ribbonNames ∧ t.x ∉ m.ribbonNames ∧ t.yo ∉ m.ribbonNames ∧
      t.y ∉ m.ribbonNames)
    (rxX : n.rx ∈ legsX) (ryY : n.ry ∈ legsY)
    (segNd : (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: rest).flatMap SegTerm.names).Nodup) :
    let m' := T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m
    macroWord m' n.w = macroWord m n.w ∧ (∀ e ∈ IO, macroWord m' e = macroWord m e) ∧
      macroWord m' n.c = macroWord m n.c ∧
      (∀ t ∈ t₁ :: rest, macroWord m' t.ℓ = macroWord m t.r ∧ macroWord m' t.yo = m.1.word aW) ∧
      ∀ t ∈ (t₁ :: rest).dropLast, macroWord m' t.out = macroWord m t.out ∧ macroWord m' t.y = m.1.word aW := by
  intro m'
  have fw := T.macroWord_tag3WriteChordSeg_fresh m wf legsX legsY IO Oold n e₀ aW t₁ rest o₁ last sub Oports
    freshSeg rxX ryY segNd
  refine ⟨fw n.w (m.address n.w) (by simp [chordSegFresh]),
    fun e he => fw e (m.address e) (by simp [chordSegFresh,he]),
    fw n.c (m.address n.c) (by simp [chordSegFresh]),fun t ht => ?_,fun t ht => ?_⟩
  · have h := mem_unfoldFresh_ℓyo m aW ((t₁ :: rest).map SegTerm.xOut) t.xOut (List.mem_map_of_mem ht)
    exact ⟨fw t.ℓ (m.address t.r) (List.mem_append_right _ (List.mem_cons_of_mem _ h.1)),
      fw t.yo aW (List.mem_append_right _ (List.mem_cons_of_mem _ h.2))⟩
  · have h := mem_unfoldFresh_xy m aW ((t₁ :: rest).map SegTerm.xOut) t.xOut
      (by rw [← List.map_dropLast]; exact List.mem_map_of_mem ht)
    exact ⟨fw t.out (m.address t.out) (List.mem_append_right _ (List.mem_cons_of_mem _ h.1)),
      fw t.y aW (List.mem_append_right _ (List.mem_cons_of_mem _ h.2))⟩

end ReplayTable

end SymPlGH.Record.Direct
