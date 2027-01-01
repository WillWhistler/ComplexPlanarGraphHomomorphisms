module

public import SymPlGH.Even.Direct.White.WhiteBigonChordWritten

/-!
# The two ends of the old ribbons after the move on a white bigon read as one chord

Theorem 14.10 and Lemma 14.23. Every ribbon of old letters of the drawing
after the move has one end with each flag (`tag3WriteChord_opposite`). A ribbon outside the old region keeps its two
ends. The interior reads the inner ribbon `u` of the deleted `P` stem unflagged and the inner ribbon `w` of the deleted
`Q` stem flagged, and each of its own ribbons with both flags (`chordOold_flags`); so after the move `e₁`, written by
the interior in place of `u`, has its unflagged end in the interior and its flagged end outside the region, and `w` has
its flagged end in the interior and its unflagged end at the first new strip. The outer ribbon `e₃` of the deleted `Q`
stem has one end in the region, the flagged end of the strip (`chordBd_e₃`), so its unflagged end lies outside, and the
last junction writes it flagged. Every new `Y` ribbon is written flagged by one node of the unfolded segment and read
unflagged by the next (`unfoldNodes_flags`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The ribbons of the ports of a list of nodes, read off the flagged ports. -/
theorem flags_map_fst (N : List MacroVertex) : (N.flatMap Prod.snd).map Prod.fst = portList N := by
  simp [portList,List.map_flatMap]

/-- A flagged port of a list of nodes that is not one of a part is one of the rest. -/
theorem flag_of_perm {L A B : List MacroVertex} (h : L.Perm (A ++ B)) {q : ℕ × Bool}
    (hq : q ∈ L.flatMap Prod.snd) (hA : q ∉ A.flatMap Prod.snd) : q ∈ B.flatMap Prod.snd := by
  have := (h.flatMap_right Prod.snd).subset hq
  rw [List.flatMap_append] at this
  exact (List.mem_append.mp this).resolve_left hA

/-- A ribbon with ports of both flags in a list of nodes is a port of it twice. -/
theorem count_two_of_flags (N : List MacroVertex) (e : ℕ) (h₁ : (e,true) ∈ N.flatMap Prod.snd)
    (h₂ : (e,false) ∈ N.flatMap Prod.snd) : 2 ≤ (portList N).count e := by
  have sub : [(e,true),(e,false)].Subperm (N.flatMap Prod.snd) :=
    List.Nodup.subperm (by simp) (by simp [h₁,h₂])
  have := (subperm_map Prod.fst sub).count_le e
  rw [flags_map_fst] at this
  simpa using this

/-- **A flagged port lies in the part of the drawing holding the two ends of its ribbon.** -/
theorem flag_in_part {m : Macro} (wf : m.WellFormed) {N₁ N₂ : List MacroVertex} (sub : (N₁ ++ N₂).Subperm m.2.2)
    {e : ℕ} {fl : Bool} (h : (e,fl) ∈ m.2.2.flatMap Prod.snd) (h₁ : (e,fl) ∉ N₁.flatMap Prod.snd)
    (cnt : 2 ≤ (portList N₁).count e + (portList N₂).count e) : (e,fl) ∈ N₂.flatMap Prod.snd := by
  obtain ⟨l,hl,hsub⟩ := sub
  obtain ⟨rest,hp⟩ := hsub.exists_perm_append
  have hp' : m.2.2.Perm ((N₁ ++ N₂) ++ rest) := hp.trans (hl.append_right rest)
  have he : e ∈ m.2.1.map Prod.fst := by
    obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp h
    exact wf.ports v hv (e,fl) hq
  have two := wf.twice e he
  have total := (hp'.flatMap_right fun v => v.2.map Prod.fst).count_eq e
  rw [two] at total
  simp only [List.flatMap_append,List.count_append] at total
  have r0 : e ∉ rest.flatMap fun v => v.2.map Prod.fst := by
    intro hr
    have := List.count_pos_iff.mpr hr
    simp only [portList] at cnt
    omega
  have hm := (hp'.flatMap_right Prod.snd).subset h
  simp only [List.flatMap_append,List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · exact absurd hm h₁
  · exact hm
  · exfalso
    obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hm
    exact r0 (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨(e,fl),hq,rfl⟩⟩)

/-- **The flagged ports of the unfolded segment** (Theorem 14.10): the first strip reads `yIn`
unflagged, the last junction
writes `yOut` flagged, and every new `Y` ribbon has one port of each flag. -/
theorem unfoldNodes_flags {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (e₀ aW : ℕ) :
    ∀ (h yIn b yOut : ℕ) (ts : List SegTerm), ts ≠ [] →
      (yIn,false) ∈ (T.unfoldNodes e₀ aW h yIn b yOut ts).flatMap Prod.snd ∧
      (yOut,true) ∈ (T.unfoldNodes e₀ aW h yIn b yOut ts).flatMap Prod.snd ∧
      (∀ t ∈ ts, (t.yo,true) ∈ (T.unfoldNodes e₀ aW h yIn b yOut ts).flatMap Prod.snd ∧
        (t.yo,false) ∈ (T.unfoldNodes e₀ aW h yIn b yOut ts).flatMap Prod.snd) ∧
      ∀ t ∈ ts.dropLast, (t.y,true) ∈ (T.unfoldNodes e₀ aW h yIn b yOut ts).flatMap Prod.snd ∧
        (t.y,false) ∈ (T.unfoldNodes e₀ aW h yIn b yOut ts).flatMap Prod.snd
  | _, _, _, _, [], ne => absurd rfl ne
  | h, yIn, b, yOut, [t], _ => by
      refine ⟨by simp [ReplayTable.unfoldNodes,stripNode],by simp [ReplayTable.unfoldNodes,bundleNode],
        fun t' ht' => ?_,fun t' ht' => absurd ht' (by simp)⟩
      rw [List.mem_singleton.mp ht']
      exact ⟨by simp [ReplayTable.unfoldNodes,stripNode],by simp [ReplayTable.unfoldNodes,bundleNode]⟩
  | h, yIn, b, yOut, t :: t' :: ts, _ => by
      obtain ⟨i₁,i₂,i₃,i₄⟩ := unfoldNodes_flags T e₀ aW t.x t.y b yOut (t' :: ts) (List.cons_ne_nil _ _)
      have lift : ∀ q, q ∈ (T.unfoldNodes e₀ aW t.x t.y b yOut (t' :: ts)).flatMap Prod.snd →
          q ∈ (T.unfoldNodes e₀ aW h yIn b yOut (t :: t' :: ts)).flatMap Prod.snd := by
        intro q hq
        simp only [ReplayTable.unfoldNodes,List.flatMap_append,List.mem_append]
        exact Or.inr hq
      have own : ∀ q, q ∈ [stripNode (T.strip t.shore) t.r yIn t.yo t.ℓ,bundleNode e₀ aW t.yo [(t.y,false)]].flatMap
          Prod.snd → q ∈ (T.unfoldNodes e₀ aW h yIn b yOut (t :: t' :: ts)).flatMap Prod.snd := by
        intro q hq
        simp only [ReplayTable.unfoldNodes,List.flatMap_append,List.mem_append]
        left
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at hq ⊢
        rcases hq with hq | hq
        · exact Or.inl hq
        · exact Or.inr (Or.inl hq)
      refine ⟨own _ (by simp [stripNode]),lift _ i₂,fun u hu => ?_,fun u hu => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨own _ (by simp [stripNode]),own _ (by simp [bundleNode])⟩
        · exact ⟨lift _ (i₃ u hu).1,lift _ (i₃ u hu).2⟩
      · rw [List.dropLast_cons_cons] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨own _ (by simp [bundleNode]),lift _ i₁⟩
        · exact ⟨lift _ (i₄ u hu).1,lift _ (i₄ u hu).2⟩

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The ends of the interior** (Theorem 14.10): the interior reads `u` unflagged and `w` flagged, and each of its own
ribbons with both flags, when every old ribbon of the state has ends with opposite flags. -/
theorem chordOold_flags {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (opp : ∀ e ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) →
      (e,false) ∈ m.2.2.flatMap Prod.snd ∧ (e,true) ∈ m.2.2.flatMap Prod.snd)
    (oldP : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    (u,false) ∈ Oold.flatMap Prod.snd ∧ (w,true) ∈ Oold.flatMap Prod.snd ∧
      ∀ e ∈ IO, (e,false) ∈ Oold.flatMap Prod.snd ∧ (e,true) ∈ Oold.flatMap Prod.snd := by
  have col := W.coloured
  obtain ⟨⟨pB,qB,-,-⟩,-,-,-⟩ := b.byShore col W.shored
  obtain ⟨-,sep⟩ := W.slots_nodup T
  have hn := W.nodes
  have inNodes : ∀ v ∈ Oold, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_right _ (C.interior.subset hv))
  -- the physical material of one deleted corner with the interior is a part of the drawing
  have partOf : ∀ i ∈ M.blackDarts, ((linkNodes (T.strip (M.shore i)) (root i) (stem i) ++
      (fringe i).flatMap (FringeLeaf.nodes T)) ++ Oold).Subperm m.2.2 := by
    intro i hi
    have split := written_nodes_split T M m.2.2 hostIn legs physical old root stem fringe hn W.phys [i]
      (List.nodup_singleton _) (by simpa using hi)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at split
    refine List.Subperm.trans ?_ split.symm.subperm
    exact List.Subperm.append ((List.sublist_append_right _ _).subperm)
      (C.interior.trans (List.sublist_append_right _ _).subperm)
  have cntO : ∀ e, (portList Oold).count e = IO.count e + (IO.count e + [u,w].count e) := fun e => by
    rw [C.ports.count_eq e,List.count_append,List.count_append]
  -- the chains of the deleted corners
  have chP := W.chains _ pB
  have chQ := W.chains _ qB
  rw [C.stemP] at chP
  rw [C.stemQ] at chQ
  have lProgram := chP.2 _ List.mem_cons_self
  have lQ := chQ.2 _ List.mem_cons_self
  simp only at lProgram lQ
  have ndP := W.stemYs _ pB
  have ndQ := W.stemYs _ qB
  rw [C.stemP] at ndP
  rw [C.stemQ] at ndQ
  simp [chainYs] at ndP ndQ
  have uOld : u ∉ (shapeSlots M).flatMap (shapePiece M root stem fringe) := fun hs =>
    sep u hs (List.mem_flatMap.mpr ⟨_,pB,List.mem_append_left _ (by rw [C.stemP]; simp [chainYs])⟩)
  have uName : u ∈ m.2.1.map Prod.fst :=
    W.stemNames pB u (List.mem_append_right _ (by rw [C.stemP]; simp [chainYs]))
  have wName : w ∈ m.2.1.map Prod.fst :=
    W.stemNames qB w (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs]))
  refine ⟨?_,?_,fun e he => ?_⟩
  · -- the inner ribbon of the deleted `P` stem
    have hu := (opp u uName (by rw [lProgram.1]; exact lProgram.2.1)).1
    refine flag_in_part W.wf (partOf _ pB) hu (fun h => ?_) ?_
    · rw [C.stemP,C.fringeP] at h
      simp [linkNodes,stripNode] at h
      rcases h with h | h | h
      · exact uOld (h ▸ List.mem_flatMap.mpr ⟨(0,_),mem_shapeSlots M 0 _ (by omega) pB,root_slot M fringe _⟩)
      · exact ndP h.symm
      · exact uOld (h ▸ List.mem_flatMap.mpr ⟨(0,_),mem_shapeSlots M 0 _ (by omega) pB,
          legName_slot M fringe W.ends pB⟩)
    · have c1 : 1 ≤ (portList (linkNodes (T.strip (M.shore (M.bigonP d))) (root (M.bigonP d)) (stem (M.bigonP d)) ++
          (fringe (M.bigonP d)).flatMap (FringeLeaf.nodes T))).count u := by
        refine List.count_pos_iff.mpr ?_
        rw [C.stemP,C.fringeP]
        simp [linkNodes,portList,stripNode]
      have := cntO u
      have : 1 ≤ [u,w].count u := List.count_pos_iff.mpr (by simp)
      omega
  · -- the inner ribbon of the deleted `Q` stem
    have hw := (opp w wName (by exact lQ.2.1)).2
    refine flag_in_part W.wf (partOf _ qB) hw (fun h => ?_) ?_
    · rw [C.stemQ,C.fringeQ] at h
      simp [linkNodes,stripNode] at h
      exact ndQ h
    · have c1 : 1 ≤ (portList (linkNodes (T.strip (M.shore (M.bigonQ d))) (root (M.bigonQ d)) (stem (M.bigonQ d)) ++
          (fringe (M.bigonQ d)).flatMap (FringeLeaf.nodes T))).count w := by
        refine List.count_pos_iff.mpr ?_
        rw [C.stemQ,C.fringeQ]
        simp [linkNodes,portList,stripNode]
      have := cntO w
      have : 1 ≤ [u,w].count w := List.count_pos_iff.mpr (by simp)
      omega
  · -- a ribbon of the interior
    have hp : e ∈ portList Oold := C.ports.symm.subset (List.mem_append_left _ he)
    obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
    obtain ⟨p,hp',hpe⟩ := List.mem_map.mp hpv
    have eName : e ∈ m.2.1.map Prod.fst := hpe ▸ W.wf.ports v (inNodes v hv) p hp'
    have eOld : ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters := hpe ▸ oldP v (C.interior.subset hv) p hp'
    obtain ⟨hf,ht⟩ := opp e eName eOld
    have sub : ([] ++ Oold).Subperm m.2.2 := by
      rw [List.nil_append]
      exact C.interior.trans ((List.sublist_append_right _ old).subperm.trans hn.symm.subperm)
    have cnt : 2 ≤ (portList ([] : List MacroVertex)).count e + (portList Oold).count e := by
      have := cntO e
      have := List.count_pos_iff.mpr he
      simp only [portList_nil,List.count_nil]
      omega
    exact ⟨flag_in_part W.wf sub hf (by simp) cnt,flag_in_part W.wf sub ht (by simp) cnt⟩

include W b in
/-- **Every old ribbon after the move on a white bigon read as one chord has ends with opposite
flags** (Section 14), when every old ribbon of the state has. -/
theorem tag3WriteChord_opposite (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (opp : ∀ e ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) →
      (e,false) ∈ m.2.2.flatMap Prod.snd ∧ (e,true) ∈ m.2.2.flatMap Prod.snd)
    (oldP : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∀ e ∈ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.1.map Prod.fst,
      (∀ a ∈ macroWord (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) e,
        a.1 ∈ T.oldLetters) →
      (e,false) ∈ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.2.flatMap Prod.snd ∧
      (e,true) ∈ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.2.flatMap Prod.snd := by
  have col := W.coloured
  obtain ⟨⟨pB,qB,qSB,-⟩,-,-,⟨-,-,vxy⟩⟩ := b.byShore col W.shored
  obtain ⟨-,-,-,-,-,DB,-,-,-⟩ := chordDarts_facts col W.shored b
  obtain ⟨wf₀,last,sub,freshSeg,rxX,ryY,segNd⟩ := chordSeg_writer T W b base below mod C
  obtain ⟨inj,invol,-,fix,-⟩ := chordRename_written T W b base mod
  obtain ⟨fixOld,fixSlot⟩ := chordRename_fixes T W b base below mod
  obtain ⟨-,sep⟩ := W.slots_nodup T
  obtain ⟨uF,wF,ioF⟩ := chordOold_flags T W b C opp oldP
  have ribbons := tag3WriteChord_ribbons T W b base below mod C
  obtain ⟨wrx,wlx₁,wry,wly₂,-,-,-,-,wh₁,wh₂,wa,wb,wly₁,wts,-,-,-⟩ := chordPrepared_words T W b base below mod C
  have physLetter : ∀ sh : Bool, T.L.strand sh ∉ T.oldLetters := by
    intro sh; cases sh
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  set σ := chordRename M fringe base d with hσ
  set m₀ := chordPrepared M fringe base d m with hm₀
  set n := chordNamesOf M hostIn root d e₁ u w e₃ base with hn
  set t₁ := liveTerm M base 0 (M.face (M.bigonQ d)) with ht₁
  set rest := chordRest M fringe base d with hrest
  set legsX := (legs (M.vertex (M.bigonP d))).map σ with hX
  set legsY := (legs (M.vertex (M.bigonQ d))).map σ with hY
  set R := segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n with hR
  set R' := T.chordUnfolded legsX legsY (chordInterior n Oold) n m.1.length (m.address e₃) (t₁ :: rest) with hR'
  set I := (t₁ :: rest).map SegTerm.out ++ n.oldInner IO with hI
  set Bd := chordSegBoundary n legsX legsY rest with hBd
  obtain ⟨ndI,IBd,-,-,-,-,-,uIO,uw⟩ := T.tag3WriteChordSeg_names m₀ wf₀ legsX legsY IO Oold n t₁ rest
    rfl last sub C.ports freshSeg rxX ryY segNd
  have PO : (portList R).Perm (I ++ (I ++ Bd)) :=
    T.chordSeg_portsOld n legsX legsY IO Oold t₁ rest rfl last rxX ryY C.ports
  have word₀ : ∀ x, macroWord m₀ x = macroWord m (σ x) := macroWord_chordPrepared M fringe base d m W.wf inj invol
  have names₀ : m₀.2.1.map Prod.fst = (m.2.1.map Prod.fst).map σ := by
    simp [hm₀,hσ,chordPrepared,Macro.extendWords,Macro.rename,Function.comp_def]
  have nodesEq : (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.2 =
      eraseAll m₀.2.2 R ++ R' := rfl
  have namesEq : (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.1.map Prod.fst =
      (m₀.2.1.map Prod.fst).filter (fun e => decide (e ∉ I)) ++ chordUnfoldedInner n IO (t₁ :: rest) :=
    T.ribbonNames_tag3WriteChordSeg m₀ legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest
  -- the flagged ports of the prepared drawing
  have prepFlags : m₀.2.2.flatMap Prod.snd = (m.2.2.flatMap Prod.snd).map fun q => (σ q.1,q.2) := by
    simp [hm₀,hσ,chordPrepared,Macro.extendWords,Macro.rename,renameNode,List.flatMap_map,List.map_flatMap]
  -- a flagged port of the drawing outside the region stays
  have keepOut : ∀ e fl, (e,fl) ∈ m.2.2.flatMap Prod.snd → σ e = e → (e,fl) ∉ R.flatMap Prod.snd →
      (e,fl) ∈ (eraseAll m₀.2.2 R ++ R').flatMap Prod.snd := by
    intro e fl h fx hR₀
    have h₀ : (e,fl) ∈ m₀.2.2.flatMap Prod.snd := by
      rw [prepFlags]; exact List.mem_map.mpr ⟨(e,fl),h,by rw [fx]⟩
    have hp := (eraseAll_append_perm m₀.2.2 R sub).symm
    rw [List.flatMap_append,List.mem_append]
    exact Or.inl (flag_of_perm (hp.trans List.perm_append_comm) h₀ hR₀)
  -- the new region
  have inNew : ∀ v ∈ R', ∀ q ∈ v.2, q ∈ (eraseAll m₀.2.2 R ++ R').flatMap Prod.snd := fun v hv q hq =>
    List.mem_flatMap.mpr ⟨v,List.mem_append_right _ hv,hq⟩
  have interiorIn : ∀ q ∈ Oold.flatMap Prod.snd,
      ((if q.1 = u then e₁ else q.1),q.2) ∈ (eraseAll m₀.2.2 R ++ R').flatMap Prod.snd := by
    intro q hq
    obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
    exact inNew (renameNode (fun e => if e = n.u then n.e₁ else e) v)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hv))) _ (List.mem_map.mpr ⟨q,hqv,rfl⟩)
  have unfoldIn : ∀ q ∈ (T.unfoldNodes m.1.length (m.address e₃) n.a n.w n.c n.e₃
      ((t₁ :: rest).map SegTerm.xOut)).flatMap Prod.snd, q ∈ (eraseAll m₀.2.2 R ++ R').flatMap Prod.snd := by
    intro q hq
    obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
    exact inNew v (List.mem_append_right _ (List.mem_cons_of_mem _ hv)) q hqv
  obtain ⟨fw,fe₃,fyo,fy⟩ := unfoldNodes_flags T m.1.length (m.address e₃) n.a n.w n.c n.e₃
    ((t₁ :: rest).map SegTerm.xOut) (by simp)
  -- the `Y` ribbons of the deleted stems
  have stemsYs : e₁ ≠ e₃ := by
    have := W.stemsApart _ pB _ qB vxy e₁ (by rw [C.stemP]; simp [chainYs])
    rw [C.stemQ] at this
    simp only [chainYs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,List.not_mem_nil,
      or_false,not_or] at this
    exact this.2
  have e₁Bd : e₁ ∈ Bd := by simp [hBd,chordSegBoundary,hn,chordNamesOf]
  have e₃Bd : e₃ ∈ Bd := by simp [hBd,chordSegBoundary,hn,chordNamesOf]
  have e₁I : e₁ ∉ I := fun h => IBd _ h e₁Bd
  have e₃I : e₃ ∉ I := fun h => IBd _ h e₃Bd
  have wI : w ∈ I := List.mem_append_right _ (by simp [ChordNames.oldInner,ChordNames.colourSums,hn,chordNamesOf])
  have uI : u ∈ I := List.mem_append_right _ (by simp [ChordNames.oldInner,ChordNames.colourSums,hn,chordNamesOf])
  have IOI : ∀ e ∈ IO, e ∈ I := fun e he => List.mem_append_right _ (by simp [ChordNames.oldInner,he])
  have oldPort : ∀ x ∈ portList Oold, x ∈ I := by
    intro x hx
    rcases List.mem_append.mp (C.ports.subset hx) with h | h
    · exact IOI x h
    · rcases List.mem_append.mp h with h | h
      · exact IOI x h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl
        · exact uI
        · exact wI
  -- the old ribbons of the stems are no slot names
  have ySlot : ∀ i ∈ M.blackDarts, ∀ y ∈ chainYs (stem i), y ∉ (shapeSlots M).flatMap (shapePiece M root stem fringe) :=
    fun i hi y hy hs => sep y hs (List.mem_flatMap.mpr ⟨i,hi,List.mem_append_left _ hy⟩)
  have e₃Q : e₃ ∈ chainYs (stem (M.bigonQ d)) := by rw [C.stemQ]; simp [chainYs]
  have e₃Name : e₃ ∈ m.2.1.map Prod.fst := W.stemNames qB e₃ (List.mem_append_right _ e₃Q)
  have e₃F : σ e₃ = e₃ := fixOld e₃ e₃Name (ySlot _ qB e₃ e₃Q)
  -- `e₃` is read once in the region: by the strip of the deleted `Q`
  have e₃R : (e₃,false) ∉ R.flatMap Prod.snd := by
    intro h
    have hT : (e₃,true) ∈ R.flatMap Prod.snd := by
      refine List.mem_flatMap.mpr ⟨stripNode (T.strip true) n.ly₂ n.w n.e₃ n.ry,?_,by simp [stripNode,hn,chordNamesOf]⟩
      simp [hR,ReplayTable.chordOld,ReplayTable.chordFrame]
    have two := count_two_of_flags R e₃ hT h
    have cnt := PO.count_eq e₃
    simp only [List.count_append] at cnt
    rw [List.count_eq_zero_of_not_mem e₃I] at cnt
    -- the boundary names `e₃` once
    have notLeg : ∀ l ∈ legs (M.vertex (M.bigonP d)) ++ legs (M.vertex (M.bigonQ d)), σ l ≠ e₃ := by
      intro l hl e
      have l₃ : l = e₃ := by rw [← invol l,e,e₃F]
      rw [l₃] at hl
      rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨o,ho,e'⟩ := List.mem_map.mp ((W.copyLegs _ (col.vertex_mem_reps _ ((M.mem_blackDarts _).mp pB).1)).subset hl)
        exact ySlot _ qB _ e₃Q (e' ▸ List.mem_flatMap.mpr ⟨(0,o),mem_shapeSlots M 0 o (by omega) (List.mem_filter.mp ho).1,
          root_slot M fringe o⟩)
      · obtain ⟨o,ho,e'⟩ := List.mem_map.mp ((W.copyLegs _ (col.vertex_mem_reps _ ((M.mem_blackDarts _).mp qB).1)).subset hl)
        exact ySlot _ qB _ e₃Q (e' ▸ List.mem_flatMap.mpr ⟨(0,o),mem_shapeSlots M 0 o (by omega) (List.mem_filter.mp ho).1,
          root_slot M fringe o⟩)
    have e₃a := (List.nodup_cons.mp (List.nodup_cons.mp segNd).2).1
    have hBdc : Bd.count e₃ = 1 := by
      have lX : (legsX.erase n.rx).count e₃ = 0 := List.count_eq_zero_of_not_mem fun h => by
        obtain ⟨l,hl,e⟩ := List.mem_map.mp (List.mem_of_mem_erase h)
        exact notLeg l (List.mem_append_left _ hl) e
      have lY : (legsY.erase n.ry).count e₃ = 0 := List.count_eq_zero_of_not_mem fun h => by
        obtain ⟨l,hl,e⟩ := List.mem_map.mp (List.mem_of_mem_erase h)
        exact notLeg l (List.mem_append_right _ hl) e
      have lR : (rest.map SegTerm.r).count e₃ = 0 := List.count_eq_zero_of_not_mem fun h => by
        obtain ⟨t,ht,e⟩ := List.mem_map.mp h
        refine e₃a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨t,List.mem_cons_of_mem _ ht,?_⟩))))
        rw [← e]; simp [SegTerm.names]
      have hb : hostName (M.name (M.face (M.bigonP d))) ≠ e₃ := fun e => ySlot _ qB _ e₃Q (by
        rw [← e]; exact List.mem_flatMap.mpr ⟨(1,_),mem_shapeSlots M 1 _ (by omega) qSB,hostName_slot M fringe _⟩)
      have hly : legName (M.name (M.face (M.bigonP d))) ≠ e₃ := fun e => ySlot _ qB _ e₃Q (by
        rw [← e]; exact List.mem_flatMap.mpr ⟨(0,_),mem_shapeSlots M 0 _ (by omega) qSB,legName_slot M fringe W.ends qSB⟩)
      have hlx : chordFresh base 0 4 ≠ e₃ := fun e => by
        have := below e₃ e₃Name
        have := chordFresh_ge base 0 4
        omega
      have ha : hostIn (M.bigonP d) ≠ e₃ := fun e => e₃a (by rw [← e]; exact List.mem_cons_self)
      simp only [hBd,chordSegBoundary,List.count_append]
      rw [lX,lY,lR]
      simp [hb,hly,hlx,ha,stemsYs,hn,chordNamesOf]
    omega
  -- `e₁` is written unflagged in the region only, by the strip of the deleted `P`
  have e₁R : (e₁,true) ∉ R.flatMap Prod.snd := by
    intro h
    obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp h
    have hv' := hv
    simp only [hR,ReplayTable.chordOld,ReplayTable.chordFrame,ReplayTable.chordCorners,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false] at hv'
    rcases hv' with hv' | (((rfl | rfl | rfl | rfl) | hv') | (rfl | rfl | rfl | rfl))
    · -- the corners of the segment read and write unflagged
      have : ∀ (start : ℕ) (ts : List SegTerm), ∀ x ∈ segCorners T.L start ts, ∀ q ∈ x.2, q.2 = false := by
        intro start ts
        induction ts generalizing start with
        | nil => intro x hx; exact absurd hx List.not_mem_nil
        | cons t ts ih =>
            intro x hx q hq
            rcases List.mem_cons.mp hx with rfl | hx
            · simp [cornerNode] at hq; rcases hq with rfl | rfl | rfl <;> rfl
            · exact ih t.out x hx q hq
      exact absurd (this _ _ v hv' _ hq) (by simp)
    · simp [copyNode] at hq
    · simp [copyNode] at hq
    · simp [stripNode] at hq
      exact (show e₁ ≠ u by
        have := W.stemYs _ pB
        rw [C.stemP] at this
        simpa [chainYs] using this) hq
    · simp [stripNode] at hq
      exact stemsYs hq
    · exact e₁I (oldPort e₁ (List.mem_flatMap.mpr ⟨v,hv',List.mem_map.mpr ⟨_,hq,rfl⟩⟩))
    all_goals simp [cornerNode] at hq
  intro e he hold
  rw [nodesEq]
  rcases ribbons e he with ⟨lt,em,hw⟩ | ⟨-,hy,-⟩ | ⟨-,sh,hw⟩
  · -- a ribbon below the base
    have hold' : ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters := by rw [← hw]; exact hold
    obtain ⟨of,ot⟩ := opp e em hold'
    have fx : σ e = e := by
      by_contra h
      have legOf : ∃ o ∈ M.chordDarts d, e = legName (M.name o) := by
        by_contra h'
        exact h (fix e (fun o ho e' => h' ⟨o,ho,e'⟩) (fun k e' => by have := chordFresh_ge base k 4; omega))
      obtain ⟨o,ho,rfl⟩ := legOf
      exact physLetter _ (hold' _ (by rw [W.legWord T (DB o ho)]; exact List.mem_singleton_self _))
    have hold₀ : ∀ a ∈ macroWord m₀ e, a.1 ∈ T.oldLetters := by rw [word₀,fx]; exact hold'
    have notPhys : ∀ p, macroWord m₀ e = [(p,false)] → p ∉ T.oldLetters → False := fun p h hp =>
      hp (hold₀ _ (by rw [h]; exact List.mem_singleton_self _))
    have seg : t₁ :: rest = chordSeg M fringe base d := (chordSeg_eq M fringe base d).symm
    have uw' : u ≠ w := uw
    by_cases ePR : e ∈ portList R
    · -- a ribbon of the region: `w`, a ribbon of the interior, `e₁` or `e₃`
      have eIB : e ∈ I ∨ e ∈ Bd := by
        rcases List.mem_append.mp (PO.subset ePR) with h | h
        · exact Or.inl h
        · exact List.mem_append.mp h
      rcases eIB with eI | eB
      · -- a summed ribbon: a new ribbon of the drawing
        have eN : e ∈ chordUnfoldedInner n IO (t₁ :: rest) := by
          rw [namesEq] at he
          rcases List.mem_append.mp he with h | h
          · exact absurd eI (by simpa using (List.mem_filter.mp h).2)
          · exact h
        rcases List.mem_append.mp eI with eO | eO
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp eO
          exact (notPhys _ (wts t (seg ▸ ht)).2 T.physicalLetters.2.2).elim
        · simp only [ChordNames.oldInner,ChordNames.colourSums,List.mem_append,List.mem_cons,List.not_mem_nil,
            or_false] at eO
          rcases eO with ((h | h | h | h | h | h) | eIO) | (h | h)
          · -- `w`: flagged in the interior, unflagged at the first new strip
            subst e
            show (w,false) ∈ _ ∧ (w,true) ∈ _
            exact ⟨unfoldIn _ fw,by simpa [Ne.symm uw'] using interiorIn _ wF⟩
          · subst e; exact (notPhys _ wlx₁ (physLetter false)).elim
          · subst e; exact (notPhys _ wly₂ (physLetter true)).elim
          · -- `u` is no ribbon of the drawing after the move
            subst e
            exfalso
            unfold chordUnfoldedInner at eN
            rcases List.mem_append.mp eN with eN | eN
            · rcases List.mem_append.mp eN with eN | eN
              · exact uw (List.mem_singleton.mp eN)
              · exact uIO eN
            · rcases List.mem_cons.mp eN with eN | eN
              · -- the host ribbon `c` is written by a corner of the segment
                have cO : n.c ∈ (t₁ :: rest).map SegTerm.out := by
                  have := segFinish_mem base (t₁ :: rest) (List.cons_ne_nil _ _)
                  rw [last] at this
                  exact this
                exact (List.nodup_append.mp ndI).2.2 _ cO n.u (by simp [ChordNames.oldInner,ChordNames.colourSums])
                  eN.symm
              · have uName : n.u ∈ m₀.2.1.map Prod.fst := by
                  rw [names₀]
                  have uMem : u ∈ m.2.1.map Prod.fst :=
                    W.stemNames pB u (List.mem_append_right _ (by rw [C.stemP]; simp [chainYs]))
                  have uσ : σ u = u := fixOld u uMem (ySlot _ pB u (by rw [C.stemP]; simp [chainYs]))
                  exact List.mem_map.mpr ⟨u,uMem,uσ⟩
                rcases unfoldInner_fields _ _ eN with ⟨t,ht,h⟩ | ⟨t,ht,h⟩
                · obtain ⟨t,ht',rfl⟩ := List.mem_map.mp ht
                  simp only [SegTerm.xOut] at h
                  rcases h with h | h
                  · exact (freshSeg t ht').1 (h ▸ uName)
                  · exact (freshSeg t ht').2.2.1 (h ▸ uName)
                · rw [← List.map_dropLast] at ht
                  obtain ⟨t,ht',rfl⟩ := List.mem_map.mp ht
                  simp only [SegTerm.xOut] at h
                  rcases h with h | h
                  · exact (List.nodup_append.mp ndI).2.2 _ (List.mem_map_of_mem (List.mem_of_mem_dropLast ht'))
                      n.u (by simp [ChordNames.oldInner,ChordNames.colourSums]) h.symm
                  · exact (freshSeg t (List.mem_of_mem_dropLast ht')).2.2.2 (h ▸ uName)
          · subst e; exact (notPhys _ wrx (physLetter false)).elim
          · subst e; exact (notPhys _ wry (physLetter true)).elim
          · -- a ribbon of the interior keeps its two ends in it
            obtain ⟨f,t⟩ := ioF e eIO
            have eu : e ≠ u := fun h => uIO (show u ∈ IO from h ▸ eIO)
            exact ⟨by simpa [eu] using interiorIn _ f,by simpa [eu] using interiorIn _ t⟩
          · subst e; exact (notPhys _ wh₁ T.physicalLetters.2.2).elim
          · subst e; exact (notPhys _ wh₂ T.physicalLetters.2.2).elim
      · -- a boundary ribbon: `e₁` or `e₃`
        simp only [hBd,chordSegBoundary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at eB
        rcases eB with ((eL | eL) | (h | h | h | h | h | h)) | eR
        · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase eL)
          rw [word₀,invol] at hold₀
          exact (physLetter _ (hold₀ _ (by rw [W.copy_leg_word pB l hl]; exact List.mem_singleton_self _))).elim
        · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase eL)
          rw [word₀,invol] at hold₀
          exact (physLetter _ (hold₀ _ (by rw [W.copy_leg_word qB l hl]; exact List.mem_singleton_self _))).elim
        · -- `e₁`: unflagged in the interior in place of `u`, flagged outside the region
          subst e
          show (e₁,false) ∈ _ ∧ (e₁,true) ∈ _
          exact ⟨by simpa using interiorIn _ uF,keepOut _ true ot fx e₁R⟩
        · -- `e₃`: unflagged outside the region, flagged at the last junction
          subst e
          show (e₃,false) ∈ _ ∧ (e₃,true) ∈ _
          exact ⟨keepOut _ false of fx e₃R,unfoldIn _ fe₃⟩
        · subst e; exact (notPhys _ wa T.physicalLetters.2.2).elim
        · subst e; exact (notPhys _ wb T.physicalLetters.2.2).elim
        · subst e; exact (notPhys _ wly₁ (physLetter true)).elim
        · subst e; exact (notPhys _ (wts t₁ (seg ▸ List.mem_cons_self)).1 (physLetter _)).elim
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp eR
          exact (notPhys _ (wts t (seg ▸ List.mem_cons_of_mem _ ht)).1 (physLetter _)).elim
    · -- a ribbon outside the region keeps its two ends
      have notR : ∀ fl, (e,fl) ∉ R.flatMap Prod.snd := fun fl h => ePR (by
        rw [← flags_map_fst]; exact List.mem_map.mpr ⟨(e,fl),h,rfl⟩)
      exact ⟨keepOut e false of fx (notR false),keepOut e true ot fx (notR true)⟩
  · -- a new `Y` ribbon: written flagged by one node of the segment, read unflagged by the next
    unfold chordNewYs at hy
    rw [chordSeg_eq] at hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
      obtain ⟨h₁,h₂⟩ := fyo t.xOut (List.mem_map_of_mem ht)
      exact ⟨unfoldIn _ h₂,unfoldIn _ h₁⟩
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
      obtain ⟨h₁,h₂⟩ := fy t.xOut (by rw [← List.map_dropLast]; exact List.mem_map_of_mem ht)
      exact ⟨unfoldIn _ h₂,unfoldIn _ h₁⟩
  · -- a new leg carries a strand letter, not old
    exact (physLetter sh (hold _ (by rw [hw]; exact List.mem_singleton_self _))).elim

end Chord

end SymPlGH.Record.Direct
