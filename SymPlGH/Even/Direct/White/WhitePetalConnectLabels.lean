module

public import SymPlGH.Even.Direct.White.WhitePetalLoopLabels
public import SymPlGH.Even.Direct.White.WhitePetalHyps
public import SymPlGH.Even.Direct.White.WhitePetalConnect

/-!
# The labels through the connection of a white petal

Lemmas 14.11, 14.23 and 14.34. The
connection of a white petal (`ReplayTable.petalConnect`) passes the corner `P_i` over the interval `F`, clears the stem
of `P_j` through the other hub legs and fuses the two corners of the hub into the loop, or, at a bare petal, lets the
corner of the hub leave the root. Its events (`ReplayTable.petalConnectEvents`) are those of the pass, named at the
steps `0` and `1` of a base above every ribbon of the drawing, and of the clearing, named at the step `2`. Each step
carries the labels and the owner labels and keeps the replay facts, so the connection does
(`ReplayTable.PetalConnectHyps.labelStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The events of the connection of a petal** (Section 14): none at a bare petal; else those of the corner pass at the
step `0` of the base `b`, with its auxiliary ribbons at the step `1`, if `F` has leaves, then those of the clearing of
the stem of `P_j` at the step `2`, read off the drawing after the pass. -/
def petalConnectEvents (m : Macro) (s : Bool) (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ) (fs : List FringeLeaf)
    (bx : ℕ) (Ob : List ℕ) (Lb : List StripLink) (σ : ℕ → ℕ) (b e₀ : ℕ) : List WiringEvent :=
  if PetalBare fs Lx Lb then [] else
    (if fs = [] then [] else passEvents (fun e => (macroWord m e).length) (fun j => sweepName b 1 (3 + j)) σ fs
      (sweepName b 0 1) (sweepName b 0 2)) ++
    clearStepEvents (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2) e₀) b 2 Ob Lb

variable {T}

/-- **The host ribbon and the internal ribbons of the path are ribbons of the drawing, distinct from each other and
from the fresh names of the pass** (Lemma 14.11): from the hypotheses of the connection of a petal. -/
theorem PetalConnectHyps.passNodup {m : Macro} {s : Bool} {rx : ℕ} {Lx : List StripLink} {ax hx : ℕ}
    {fs : List FringeLeaf} {bx rb : ℕ} {Ob : List ℕ} {Lb : List StripLink} {hb : ℕ} {σ : ℕ → ℕ} {g B B' : ℕ}
    {tb : List (ℕ × ℕ × ℕ)} {Bc Bc' e₀ : ℕ} {X₀ : List MacroVertex}
    (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀) :
    (∀ e ∈ hx :: pathInternal fs, e ∈ m.2.1.map Prod.fst) ∧
      ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs))).Nodup := by
  have FA := List.nodup_append.mp H.fresh
  have ndPass : ((fs.flatMap leafOld).map σ ++ [g,B,B']).Nodup := by
    have := FA.1; simpa only [List.append_assoc] using this
  have sub : (cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans H.hn.symm.subperm
  have inI : ∀ e ∈ hx :: pathInternal fs, e ∈ m.2.1.map Prod.fst := by
    intro x hy
    refine m.portList_mem H.wf sub ?_
    rw [portList_cons]
    rcases List.mem_cons.mp hy with h | h
    · rw [h]; exact List.mem_append_left _ (by simp [cornerNode])
    · refine List.mem_append_right _ ?_
      obtain ⟨f,hf,hr⟩ := List.mem_flatMap.mp ((pathInternal_sublist fs).subset h)
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hr)
      exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩
  refine ⟨inI, ?_⟩
  have e : (fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs)) =
      ((fs.flatMap leafOld).map σ ++ [g,B,B']) ++ (hx :: pathInternal fs) := by simp
  rw [e]
  refine List.nodup_append.mpr ⟨ndPass,?_,fun x hx₁ y hy e' => ?_⟩
  · exact (List.nodup_cons.mp H.ndPath).2.sublist (pathInternal_sublist fs) |>.cons (fun h =>
      (List.nodup_cons.mp H.ndPath).1 ((pathInternal_sublist fs).subset h))
  · exact H.freshOut x (List.mem_append_left _ hx₁) (by rw [e']; exact inI y hy)

variable (T)

/-- **The connection of a petal carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.11, 14.23 and 14.34), named at the steps `0` to `2` of a base above every ribbon of the
drawing: the corner pass, whose
renamed old ribbons are named at the step `0`, the clearing of the stem of `P_j` and the fusion of the two corners into
the loop, or the corner of the hub leaving the root at a bare petal, on replay facts whose labelled letters are empty
on the names of the move. -/
theorem PetalConnectHyps.labelStep {st : MacroState} {s : Bool} {rx : ℕ} {Lx : List StripLink} {ax hx : ℕ}
    {fs : List FringeLeaf} {bx rb : ℕ} {Ob : List ℕ} {Lb : List StripLink} {hb : ℕ} {σ : ℕ → ℕ} {b e₀ : ℕ}
    {X₀ : List MacroVertex}
    (H : T.PetalConnectHyps st.1 s rx Lx ax hx fs bx rb Ob Lb hb σ (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2) (clearChain b 2 Ob 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0))
      e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters st.1)
    (below : ∀ e ∈ st.1.2.1.map Prod.fst, e < b) (σname : ∀ e, ∃ j, σ e = sweepName b 0 j)
    (rec : WiringWellFormed (st.wiring ++ T.petalConnectEvents st.1 s rx Lx ax hx fs bx Ob Lb σ b e₀))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ k j, L (sweepName b k j) = []) :
    LabelStep T listOne tsrc st (st.afterMove (T.petalConnect st.1 s rx Lx ax hx fs bx rb Ob Lb hb σ
        (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ob 0) (sweepName b 2 0)
        (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0)) e₀)
      (T.petalConnectEvents st.1 s rx Lx ax hx fs bx Ob Lb σ b e₀))
      (replayRecord L (T.petalConnectEvents st.1 s rx Lx ax hx fs bx Ob Lb σ b e₀)) := by
  have hPN := H.passNodup
  obtain ⟨inI, ndFresh⟩ := hPN
  obtain ⟨wf,hn,rxOb,path,ndPath,shapes,hostsOld,inputsBased,wax,whx,wbx,whb,cwx,cwb,wOb,ndb,ndx,phys,ysPhys,fresh,
    freshOut,tbO,tbOut,empty,helen⟩ := H
  have cnt : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → 1 ≤ l.count a := fun h => List.count_pos_iff.mpr h
  have PIsub : ∀ e ∈ pathInternal fs, e ∈ fs.flatMap leafRibbons := fun e he => (pathInternal_sublist fs).subset he
  -- the names of the region
  have subA : (cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)).Subperm
      st.1.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have subLx : (linkNodes (T.strip s) rx Lx).Subperm st.1.2.2 :=
    ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).subperm.trans hn.symm.subperm
  have subB : (copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb).Subperm st.1.2.2 :=
    (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).subperm.trans hn.symm.subperm
  have subCb : [cornerNode (T.L.corner s) (linkEnd rb Lb) bx hb].Subperm st.1.2.2 :=
    ((((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).subperm.trans hn.symm.subperm
  have namesB := T.stemNames st.1 wf s rb Ob Lb subB
  have rxIn : rx ∈ st.1.2.1.map Prod.fst := namesB rx (List.mem_append_left _ rxOb)
  have namesX : ∀ e ∈ linkLegs rx Lx ++ chainYs Lx, e ∈ st.1.2.1.map Prod.fst := by
    intro e he
    by_cases hl : Lx = []
    · subst hl
      simp only [linkLegs,chainYs,List.flatMap_nil,List.append_nil,List.mem_singleton] at he
      rw [he]; exact rxIn
    · rcases List.mem_append.mp he with h | h
      · exact st.1.portList_mem wf subLx (linkLegs_mem_portList _ _ _ hl e h)
      · exact st.1.portList_mem wf subLx ((linkNodes_portList (T.strip s) rx Lx).symm.subset
          (List.mem_append_right _ (List.mem_append_right _ h)))
  have hxIn : hx ∈ st.1.2.1.map Prod.fst := st.1.portList_mem wf subA (by simp [portList,cornerNode])
  have axIn : ax ∈ st.1.2.1.map Prod.fst := st.1.portList_mem wf subA (by simp [portList,cornerNode])
  have bxIn : bx ∈ st.1.2.1.map Prod.fst := st.1.portList_mem wf subCb (by simp [portList,cornerNode])
  have hbIn : hb ∈ st.1.2.1.map Prod.fst := st.1.portList_mem wf subCb (by simp [portList,cornerNode])
  -- the legs of the stem of `P_i`
  have legsX : ∀ e ∈ linkLegs rx Lx, e = rx ∨ e ∈ (linkLegs rx Lx).tail := by
    intro e he
    rw [linkLegs_eq_cons_tail] at he
    rcases List.mem_cons.mp he with h | h
    · exact Or.inl h
    · exact Or.inr h
  by_cases bare : PetalBare fs Lx Lb
  · -- the bare petal: the corner of the hub leaves the root
    have bare' := bare
    obtain ⟨hfs,hLx,hLb⟩ := bare'
    subst hfs; subst hLx; subst hLb
    have pathEq : bx = hx := path
    subst pathEq
    have split := take_idxOf_append_drop rxOb
    have hE : T.petalConnectEvents st.1 s rx [] ax bx [] bx Ob [] σ b e₀ = [] := by
      simp [petalConnectEvents,PetalBare]
    have hW : T.petalConnect st.1 s rx [] ax bx [] bx rb Ob [] hb σ (sweepName b 0 0) (sweepName b 0 1)
        (sweepName b 0 2) (clearChain b 2 Ob 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0))
        e₀ = T.bareLoop st.1 s rx rb bx ax hb (Ob.take (Ob.idxOf rx)) (Ob.drop (Ob.idxOf rx + 1)) := by
      simp only [petalConnect,PetalBare,and_self,↓reduceIte]
    rw [hE,hW]
    have hn' : st.1.2.2.Perm ([copyNode T.L (rb :: (Ob.take (Ob.idxOf rx) ++ rx :: Ob.drop (Ob.idxOf rx + 1))),
        cornerNode (T.L.corner s) rx ax bx,cornerNode (T.L.corner s) rb bx hb] ++ X₀) := by
      rw [← split]
      refine hn.trans ?_
      simp only [linkEnd,linkNodes,List.flatMap_nil,List.nil_append,List.cons_append]
      rw [List.perm_iff_count]; intro v
      simp only [List.count_cons,List.count_append,List.count_nil]
      omega
    have big : (Ob ++ ([rb] ++ [ax,bx,hb])).Nodup := by
      have e : Ob ++ linkLegs rb [] ++ (linkLegs rx []).tail ++
          (ax :: bx :: ([] : List FringeLeaf).flatMap leafRibbons ++ [hb]) = Ob ++ ([rb] ++ [ax,bx,hb]) := by
        simp [linkLegs]
      rw [← e]; exact phys
    obtain ⟨ndOb,ndRest,disOb⟩ := List.nodup_append.mp big
    have notOb : ∀ e ∈ [rb,ax,bx,hb], e ∉ Ob := fun e he hOb => disOb e hOb e (by simpa using he) rfl
    have distinct : [rx,rb,bx,ax,hb].Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_,?_⟩
      · have : rx ∈ [rb,ax,bx,hb] := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
          rcases h with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
        exact notOb rx this rxOb
      · have p : ([rb] ++ [ax,bx,hb]).Perm [rb,bx,ax,hb] := by
          rw [List.perm_iff_count]; intro v
          simp only [List.count_cons,List.count_append,List.count_nil,List.singleton_append]; omega
        exact p.nodup_iff.mp ndRest
    have eOb : ∀ e ∈ Ob.take (Ob.idxOf rx) ++ Ob.drop (Ob.idxOf rx + 1), e ∈ Ob := fun e he => split ▸ (by
      rcases List.mem_append.mp he with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have apart : ∀ e ∈ Ob.take (Ob.idxOf rx) ++ Ob.drop (Ob.idxOf rx + 1), e ∉ [rx,rb,bx] := by
      have ndS : (Ob.take (Ob.idxOf rx) ++ rx :: Ob.drop (Ob.idxOf rx + 1)).Nodup := split ▸ ndOb
      intro e he hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl | rfl
      · rcases List.mem_append.mp he with h | h
        · exact List.disjoint_of_nodup_append ndS h List.mem_cons_self
        · exact (List.nodup_cons.mp (List.nodup_append.mp ndS).2.1).1 h
      · exact notOb e (by simp) (eOb e he)
      · exact notOb e (by simp) (eOb e he)
    have w₁ : macroWord st.1 rx = [(T.L.strand s,false)] := wOb rx rxOb
    have w₂ : macroWord st.1 rb = [(T.L.strand s,false)] := cwb.1 rb (by simp [linkLegs])
    have rec₀ : WiringWellFormed st.wiring := by
      have r := rec
      rw [hE,List.append_nil] at r
      exact r
    exact T.bareLoop_labelStep listOne tsrc st wf s rx rb bx ax hb _ _ X₀ hn' distinct apart w₁ w₂
      (fun o ho => wOb o (eOb o ho)) wbx wax whb rec₀ lr
  -- the pass
  have FA := List.nodup_append.mp fresh
  have freshPass : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2],
      x ∉ st.1.2.1.map Prod.fst := fun x hx₁ => freshOut x (List.mem_append_left _ hx₁)
  have ndPass : ((fs.flatMap leafOld).map σ ++ [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2]).Nodup := FA.1
  have physApart : ∀ e, e ∈ Ob ++ linkLegs rb Lb ++ (linkLegs rx Lx).tail →
      e ∉ ax :: hx :: fs.flatMap leafRibbons ++ [hb] :=
    fun e he h => List.disjoint_of_nodup_append phys he h
  have legsOut : ∀ e ∈ linkLegs rx Lx, e ∉ hx :: fs.flatMap leafRibbons := by
    intro e he h
    refine physApart e ?_ (List.mem_append_left _ (List.mem_cons_of_mem _ h))
    rcases legsX e he with rfl | h'
    · exact List.mem_append_left _ (List.mem_append_left _ rxOb)
    · exact List.mem_append_right _ h'
  have axOut : ax ∉ hx :: fs.flatMap leafRibbons := by
    intro h
    refine nodup_two phys ax ?_
    have := cnt h
    simp only [List.count_append,List.count_cons,beq_self_eq_true,↓reduceIte] at this ⊢; omega
  have legsYs : ∀ e ∈ linkLegs rx Lx ++ chainYs Lx, e ∉ hx :: pathInternal fs := by
    intro e he h
    rcases List.mem_append.mp he with he | he
    · refine legsOut e he ?_
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (PIsub e h)
    · exact ysPhys e (List.mem_append_left _ he) (List.mem_append_right _ h)
  set Y₀ := linkNodes (T.strip s) rx Lx ++ ((copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb) ++
    ([cornerNode (T.L.corner s) (linkEnd rb Lb) bx hb] ++ X₀)) with hY₀
  have hP := T.passOpt_spec st.1 wf s σ fs rx Lx ax hx bx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀
    Y₀ hn path ndPath shapes hostsOld inputsBased whx wax (legsOut _ (linkEnd_mem rx Lx)) axOut freshPass ndPass cwx
    namesX legsYs empty helen mates
  set m₁ := T.passOpt st.1 s σ fs (linkEnd rx Lx) ax bx hx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀
    with hm₁
  set Lx₁ := passLinks fs Lx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLx₁
  obtain ⟨-,wf₁,nodes₁,keep₁,names₁,cw₁,wcin₁,len₁,word₁⟩ := hP
  set P := (if fs = [] then [] else passEvents (fun e => (macroWord st.1 e).length) (fun j => sweepName b 1 (3 + j))
    σ fs (sweepName b 0 1) (sweepName b 0 2)) with hPdef
  have hE : T.petalConnectEvents st.1 s rx Lx ax hx fs bx Ob Lb σ b e₀ = P ++ clearStepEvents m₁ b 2 Ob Lb := by
    simp only [petalConnectEvents,bare,↓reduceIte]
    rfl
  rw [hE] at rec ⊢
  -- the pass carries the labels
  have leafIn : ∀ f ∈ fs, ∀ x ∈ leafRibbons f, x ∈ st.1.2.1.map Prod.fst := fun f hf x hx₁ => by
    refine st.1.portList_mem wf subA ?_
    rw [portList_cons]
    refine List.mem_append_right _ ?_
    obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx₁)
    exact List.mem_flatMap.mpr ⟨v, List.mem_flatMap.mpr ⟨f, hf, hv⟩, hp⟩
  have oldIn : ∀ e ∈ fs.flatMap leafOld, e ∈ st.1.2.1.map Prod.fst := fun e he => by
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp he
    exact leafIn f hf e (leafOld_mem_ribbons f e he)
  have ℓIn : linkEnd rx Lx ∈ st.1.2.1.map Prod.fst := st.1.portList_mem wf subA (by
    rw [portList_cons]; exact List.mem_append_left _ (by simp [cornerNode]))
  have oldOld := leafOld_old T (macroWord st.1) fs shapes
  have wℓ : macroWord st.1 (linkEnd rx Lx) = [(T.L.strand s,false)] := cwx.1 _ (linkEnd_mem _ _)
  have tmpInj : Function.Injective fun j => sweepName b 1 (3 + j) := fun a c h => by
    have := (sweepName_injective b h).2; omega
  have tmpNew : ∀ j, sweepName b 1 (3 + j) ∉ st.1.ribbonNames := fun j h => by
    have := below _ h; have := sweepName_ge b 1 (3 + j); omega
  have tmpNe : ∀ j, sweepName b 1 (3 + j) ≠ sweepName b 0 1 ∧ sweepName b 1 (3 + j) ≠ sweepName b 0 2 ∧
      sweepName b 1 (3 + j) ≠ sweepName b 0 0 ∧ ∀ x ∈ fs.flatMap leafOld, sweepName b 1 (3 + j) ≠ σ x :=
    fun j => ⟨fun h => by have := (sweepName_injective b h).1; omega,
      fun h => by have := (sweepName_injective b h).1; omega,
      fun h => by have := (sweepName_injective b h).1; omega,
      fun x _ h => by
        obtain ⟨j', hj'⟩ := σname x
        rw [hj'] at h
        have := (sweepName_injective b h).1; omega⟩
  have freshσ : ∀ e ∈ fs.flatMap leafOld, L (σ e) = [] := fun e _ => by
    obtain ⟨j, hj⟩ := σname e
    rw [hj]; exact emptyL 0 j
  have hRP := T.replaysOn_passOpt st.1 (NamesOK.of_wellFormed wf) s σ fs (linkEnd rx Lx) ax bx hx
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀ freshPass ndFresh inI oldIn ℓIn
    ⟨_, by rw [wℓ]; exact List.mem_cons_self, T.strand_not_old s⟩ oldOld
    (fun j => sweepName b 1 (3 + j)) tmpInj L lr.replays (fun j => emptyL 1 (3 + j)) (emptyL 0 1) (emptyL 0 2) freshσ
    (fun j => ⟨tmpNew j, (tmpNe j).1, (tmpNe j).2.1, (tmpNe j).2.2.2⟩)
  obtain ⟨rep₁, off₁⟩ := hRP
  have hostsIn : ∀ f ∈ fs, macroWord st.1 f.hostIn = [(T.L.host,false)] := fun f hf => by
    rcases hostPath_hostIn_outs fs _ _ path f hf with h | h
    · rw [h]; exact whx
    · obtain ⟨g, hg, hgo⟩ := List.mem_map.mp h
      rw [← hgo]; exact hostsOld g hg
  have inputs : ∀ f ∈ fs, (f.input, true) ∈ st.1.2.2.flatMap Prod.snd := fun f hf =>
    (opp f.input (leafIn f hf f.input (by simp [leafRibbons])) (shapes f hf).oldInput).2
  have rec₀ : WiringWellFormed (st.wiring ++ P) := by
    rw [← List.append_assoc] at rec
    exact wiringWellFormed_of_append_left rec
  have hS₁ := T.passOpt_carriesOwners listOne tsrc st s σ fs (linkEnd rx Lx) ax bx hx
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀ (fun j => sweepName b 1 (3 + j)) _ wf hn path
    ndPath shapes hostsOld hostsIn whx wax (legsOut _ (linkEnd_mem rx Lx)) axOut freshPass ndFresh wℓ empty helen
    (fun e he => mates _ (oldOld e he)) tmpInj tmpNew tmpNe rec₀ inputs lr
    (fun j => emptyL 1 (3 + j)) (emptyL 0 1) (emptyL 0 2) freshσ rep₁
  obtain ⟨⟨c₁, lr₁⟩, o₁⟩ := hS₁
  -- the pass keeps the other ribbons
  have notBare : fs ≠ [] ∨ Lx ≠ [] ∨ Lb ≠ [] := by
    by_contra h
    simp only [not_or,not_not] at h
    exact bare ⟨h.1,h.2.1,h.2.2⟩
  have ndAll : (Ob ++ (linkLegs rb Lb ++ ((linkLegs rx Lx).tail ++ (ax :: hx :: fs.flatMap leafRibbons ++ [hb])))).Nodup
      := by simpa only [List.append_assoc] using phys
  have dOb := List.nodup_append.mp ndAll
  have dB := List.nodup_append.mp dOb.2.1
  have dX := List.nodup_append.mp dB.2.1
  set Last := ax :: hx :: fs.flatMap leafRibbons ++ [hb] with hLast
  have segOb : ∀ e ∈ Ob, ∀ f, f ∈ linkLegs rb Lb ∨ f ∈ (linkLegs rx Lx).tail ∨ f ∈ Last → e ≠ f := by
    intro e he f hf
    refine dOb.2.2 e he f ?_
    rcases hf with h | h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (List.mem_append_right _ h)
  have segB : ∀ e ∈ linkLegs rb Lb, ∀ f, f ∈ (linkLegs rx Lx).tail ∨ f ∈ Last → e ≠ f := by
    intro e he f hf
    refine dB.2.2 e he f ?_
    rcases hf with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h
  have segX : ∀ e ∈ (linkLegs rx Lx).tail, ∀ f ∈ Last, e ≠ f := fun e he f hf => dX.2.2 e he f hf
  have ndLast : Last.Nodup := dX.2.1
  have legsBNd : (linkLegs rb Lb).Nodup := (List.nodup_append.mp (List.nodup_append.mp ndb).2.1).1
  have pathIn : ∀ e ∈ pathInternal fs, e ∈ Last := fun e he =>
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (PIsub e he)))
  have hxLast : hx ∈ Last := List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have axLast : ax ∈ Last := List.mem_append_left _ List.mem_cons_self
  have hbLast : hb ∈ Last := List.mem_append_right _ (List.mem_singleton_self _)
  have bxLast : bx ∈ Last := by
    by_cases hfs : fs = []
    · subst hfs; have : bx = hx := path; rw [this]; exact hxLast
    · have perm := leafRibbons_perm fs hx hfs
      rw [pathFinish_of_hostPath fs hx bx path] at perm
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (perm.symm.subset List.mem_cons_self)))
  have hbApart : ∀ e ∈ ax :: hx :: fs.flatMap leafRibbons, e ≠ hb := fun e he =>
    (List.nodup_append.mp ndLast).2.2 e he hb (List.mem_singleton_self _)
  have bxHb : bx ≠ hb := by
    by_cases hfs : fs = []
    · subst hfs; have : bx = hx := path; rw [this]; exact hbApart hx (by simp)
    · have perm := leafRibbons_perm fs hx hfs
      rw [pathFinish_of_hostPath fs hx bx path] at perm
      exact hbApart bx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (perm.symm.subset List.mem_cons_self)))
  have m₁eq : fs = [] → m₁ = st.1 := fun h => by simp [hm₁,passOpt,h]
  have keepP : ∀ e ∈ st.1.2.1.map Prod.fst, (fs ≠ [] → e ∉ hx :: pathInternal fs) →
      e ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ e = macroWord st.1 e := by
    intro e he h
    by_cases hfs : fs = []
    · rw [m₁eq hfs]; exact ⟨he,rfl⟩
    · exact keep₁ e he (h hfs)
  have outPath : ∀ e, e ∉ Last → e ∉ hx :: pathInternal fs := fun e he h => by
    rcases List.mem_cons.mp h with h | h
    · exact he (h ▸ hxLast)
    · exact he (pathIn e h)
  have legsBOut : ∀ e ∈ linkLegs rb Lb, e ∉ hx :: pathInternal fs := fun e he =>
    outPath e fun h => segB e he e (Or.inr h) rfl
  have ysBOut : ∀ y ∈ chainYs Lb, y ∉ hx :: pathInternal fs := fun y hy h =>
    ysPhys y (List.mem_append_right _ hy) (List.mem_append_right _ h)
  have ObOut : ∀ o ∈ Ob, o ∉ hx :: pathInternal fs := fun o ho =>
    outPath o fun h => segOb o ho o (Or.inr (Or.inr h)) rfl
  have hbOut : hb ∉ hx :: pathInternal fs := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hbApart hx (by simp) h.symm
    · exact hbApart hb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (PIsub hb h))) rfl
  have bxOutP : fs ≠ [] → bx ∉ hx :: pathInternal fs := by
    intro hfs
    have perm := leafRibbons_perm fs hx hfs
    rw [pathFinish_of_hostPath fs hx bx path] at perm
    have nd' := List.nodup_cons.mp ndPath
    have bxLR : bx ∈ fs.flatMap leafRibbons := perm.symm.subset List.mem_cons_self
    have ndP := perm.nodup_iff.mp nd'.2
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact nd'.1 (h ▸ bxLR)
    · exact (List.nodup_cons.mp ndP).1 (List.mem_append_left _ h)
  have namesBl : ∀ e ∈ linkLegs rb Lb, e ∈ st.1.2.1.map Prod.fst := fun e he =>
    namesB e (List.mem_append_right _ (List.mem_append_left _ he))
  have namesBy : ∀ e ∈ chainYs Lb, e ∈ st.1.2.1.map Prod.fst := fun e he =>
    namesB e (List.mem_append_right _ (List.mem_append_right _ he))
  have namesOb : ∀ e ∈ Ob, e ∈ st.1.2.1.map Prod.fst := fun e he => namesB e (List.mem_append_left _ he)
  have cwb₁ : ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand s) rb Lb := by
    refine ⟨fun e he => by rw [(keepP e (namesBl e he) fun _ => legsBOut e he).2]; exact cwb.1 e he,fun l hl => ?_⟩
    have y₁ : l.1 ∈ chainYs Lb := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have y₂ : l.2.1 ∈ chainYs Lb := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    rw [(keepP _ (namesBy _ y₁) fun _ => ysBOut _ y₁).2,(keepP _ (namesBy _ y₂) fun _ => ysBOut _ y₂).2]
    exact cwb.2 l hl
  have wOb₁ : ∀ o ∈ Ob, macroWord m₁ o = [(T.L.strand s,false)] := fun o ho => by
    rw [(keepP o (namesOb o ho) fun _ => ObOut o ho).2]; exact wOb o ho
  have wbx₁ : macroWord m₁ bx = [(T.L.host,false)] := by
    by_cases hfs : fs = []
    · rw [m₁eq hfs]; exact wbx
    · rw [(keep₁ bx bxIn (bxOutP hfs)).2]; exact wbx
  have whb₁ : macroWord m₁ hb = [(T.L.host,false)] := by
    rw [(keepP hb hbIn fun _ => hbOut).2]; exact whb
  -- the clearing of the stem of `P_j`
  set X₁ := linkNodes (T.strip s) rx Lx ++ ([cornerNode (T.L.corner s) (linkEnd rb Lb) bx hb] ++ X₀) ++
    (T.passExtra st.1 σ fs ax hx (sweepName b 0 1) (sweepName b 0 2) e₀ ++
      (T.passStrip s fs (linkEnd rx Lx) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) ++
      [cornerNode (T.L.corner s) (linkEnd rx Lx₁) (passIn fs ax hx) bx])) with hX₁
  have hn₁ : m₁.2.2.Perm ((copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb) ++ X₁) := by
    refine nodes₁.trans ?_
    rw [hY₀,hX₁,List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append]
    omega
  have one : Ob ≠ [] := fun h => by rw [h] at rxOb; exact absurd rxOb List.not_mem_nil
  have fresh₁ : ∀ e ∈ m₁.2.1.map Prod.fst, e < b ∨ ∃ k' j, k' < 2 ∧ e = sweepName b k' j := by
    intro e he
    rcases T.passOpt_names_sub st.1 s σ fs (linkEnd rx Lx) ax bx hx _ _ _ e₀ e he with h | h | h | h
    · exact Or.inl (below e h)
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
      obtain ⟨j, hj⟩ := σname x
      exact Or.inr ⟨0, j, by omega, hj⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr ⟨0, 0, by omega, rfl⟩
      · exact Or.inr ⟨0, 1, by omega, rfl⟩
      · exact Or.inr ⟨0, 2, by omega, rfl⟩
    · exact Or.inl (below e (inI e h))
  have emptyL₁ : ∀ j, replayRecord L P (sweepName b 2 j) = [] := fun j => by
    rw [off₁ _ (fun h => by have := (sweepName_injective b h).1; omega)
      (fun h => by have := (sweepName_injective b h).1; omega)
      (fun h => by
        obtain ⟨x, -, hx₁⟩ := List.mem_map.mp h
        obtain ⟨j', hj'⟩ := σname x
        rw [hj'] at hx₁
        have := (sweepName_injective b hx₁).1; omega)
      (fun j' h => by have := (sweepName_injective b h).1; omega)]
    exact emptyL 2 j
  have empty₁ : m₁.1.word e₀ = [] := by rw [word₁ e₀ helen]; exact empty
  have helen₁ : e₀ < m₁.1.length := lt_of_lt_of_le helen len₁
  have rec₁ : WiringWellFormed ((st.afterMove m₁ P).wiring ++ clearStepEvents m₁ b 2 Ob Lb) := by
    rw [MacroState.wiring_afterMove, List.append_assoc]
    exact rec
  have hS₂ := T.clearStepOpt_carriesOwners listOne tsrc (st.afterMove m₁ P) wf₁ s rb Ob Lb X₁ b 2 e₀ one hn₁ ndb
    cwb₁ wOb₁ fresh₁ empty₁ helen₁ mates rec₁ lr₁ emptyL₁
  obtain ⟨⟨c₂, lr₂, -⟩, o₂⟩ := hS₂
  -- the clearing on the drawing
  have freshC : ∀ x ∈ sweepName b 2 0 :: chainOut (sweepName b 2 0) (clearChain b 2 Ob 0) ::
      ((clearChain b 2 Ob 0).map (·.2.1) ++ chainMiddles (clearChain b 2 Ob 0)), x ∉ m₁.2.1.map Prod.fst := by
    intro x hx h
    rcases names₁ x h with h | h
    · exact freshOut x (List.mem_append_right _ hx) h
    · exact FA.2.2 x h x hx rfl
  have ndC := List.nodup_cons.mp FA.2.1
  have ndC' := List.nodup_cons.mp ndC.2
  have tbne : clearChain b 2 Ob 0 ≠ [] := by
    intro h
    have e : Ob = [] := by rw [← tbO,h]; rfl
    exact one e
  have HC : T.ClearOptHyps m₁ s rb Ob Lb X₁ (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0)) e₀
      (clearChain b 2 Ob 0) :=
    ⟨wf₁, hn₁, ndb, cwb₁, wOb₁, freshC _ List.mem_cons_self, freshC _ (List.mem_cons_of_mem _ List.mem_cons_self),
      fun h => ndC.1 (h ▸ List.mem_cons_self), empty₁, helen₁, tbne, tbO, tbOut,
      fun x hx => ⟨freshC x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
        fun h => ndC.1 (h ▸ List.mem_cons_of_mem _ hx),fun h => ndC'.1 (h ▸ hx)⟩, ndC'.2⟩
  have hC := T.clearOpt_spec m₁ wf₁ s rb Ob Lb X₁ hn₁ ndb cwb₁ wOb₁ _ _ e₀ HC.BNew HC.B'New HC.BB' empty₁ helen₁ mates
    _ tbne tbO tbOut HC.tsFresh HC.ndts
  set m₂ := T.clearOpt m₁ s rb Lb (clearChain b 2 Ob 0) (sweepName b 2 0)
    (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0)) e₀ with hm₂
  obtain ⟨-,wf₂,nodes₂,keep₂,-,-,-⟩ := hC
  have wXc := T.clearOpt_otherWords m₁ wf₁ s rb Ob Lb (clearChain b 2 Ob 0) _ _ e₀ _ HC
  -- the loop
  set ℓ₁ := linkEnd rx Lx₁ with hℓ₁
  set ℓ₂ := linkEnd rb Lb with hℓ₂
  set a' := passIn fs ax hx with ha'
  set Xc := clearOthers Lb Ob (clearChain b 2 Ob 0) with hXc
  have ℓ₂legs : ℓ₂ ∈ linkLegs rb Lb := linkEnd_mem rb Lb
  have ℓ₁eq : ℓ₁ = if fs = [] then linkEnd rx Lx else sweepName b 0 0 :=
    linkEnd_passLinks fs rx Lx (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  have a'eq : a' = if fs = [] then ax else hx := rfl
  have gNew : sweepName b 0 0 ∉ st.1.2.1.map Prod.fst := freshPass (sweepName b 0 0) (by simp)
  have ℓ₁mem : fs = [] → (Lx = [] ∧ ℓ₁ = rx ∨ Lx ≠ [] ∧ ℓ₁ ∈ (linkLegs rx Lx).tail) := by
    intro hfs
    rw [ℓ₁eq]; simp only [hfs,↓reduceIte]
    by_cases hl : Lx = []
    · subst hl; exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨hl,by rw [linkLegs_tail_map]; exact linkEnd_mem_tail rx Lx hl⟩
  have ℓ₁old : fs = [] → ℓ₁ ∈ st.1.2.1.map Prod.fst := fun hfs => by
    rcases ℓ₁mem hfs with ⟨-,e⟩ | ⟨-,h⟩
    · rw [e]; exact rxIn
    · exact namesX ℓ₁ (List.mem_append_left _ (List.mem_of_mem_tail h))
  have cornerA₁ : [cornerNode (T.L.corner s) ℓ₁ a' bx].Subperm m₁.2.2 :=
    (List.singleton_sublist.mpr (nodes₁.symm.subset (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_singleton_self _)))))).subperm
  have ℓ₁In₁ : ℓ₁ ∈ m₁.2.1.map Prod.fst := m₁.portList_mem wf₁ cornerA₁ (by simp [portList,cornerNode])
  have ℓ₁notB : ℓ₁ ∉ linkLegs rb Lb := by
    intro h
    by_cases hfs : fs = []
    · rcases ℓ₁mem hfs with ⟨-,e⟩ | ⟨-,h'⟩
      · rw [e] at h; exact segOb rx rxOb rx (Or.inl h) rfl
      · exact segB ℓ₁ h ℓ₁ (Or.inl h') rfl
    · rw [ℓ₁eq] at h; simp only [hfs,↓reduceIte] at h; exact gNew (namesBl _ h)
  have ℓ₁notRem : ℓ₁ ∉ clearRemoved rb Lb := fun h => ℓ₁notB (clearRemoved_sub rb Lb ℓ₁ h)
  have ℓ₂notRem : ℓ₂ ∉ clearRemoved rb Lb := linkEnd_not_clearRemoved rb Lb legsBNd
  have keepC : ∀ e ∈ m₁.2.1.map Prod.fst, e ∉ linkLegs rb Lb →
      e ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ e = macroWord m₁ e :=
    fun e he hL => keep₂ e he fun h => hL (clearRemoved_sub rb Lb e h)
  have w₁ : macroWord m₂ ℓ₁ = [(T.L.strand s,false)] := by
    rw [(keep₂ ℓ₁ ℓ₁In₁ ℓ₁notRem).2]; exact cw₁.1 ℓ₁ (linkEnd_mem rx Lx₁)
  have ℓ₂In₁ := (keepP ℓ₂ (namesBl ℓ₂ ℓ₂legs) fun _ => legsBOut ℓ₂ ℓ₂legs)
  have w₂ : macroWord m₂ ℓ₂ = [(T.L.strand s,false)] := by
    rw [(keep₂ ℓ₂ ℓ₂In₁.1 ℓ₂notRem).2,ℓ₂In₁.2]; exact cwb.1 ℓ₂ ℓ₂legs
  have bxNotB : bx ∉ linkLegs rb Lb := fun h => segB bx h bx (Or.inr bxLast) rfl
  have hbNotB : hb ∉ linkLegs rb Lb := fun h => segB hb h hb (Or.inr hbLast) rfl
  have a'In : a' ∈ Last := by rw [a'eq]; split <;> assumption
  have a'NotB : a' ∉ linkLegs rb Lb := fun h => segB a' h a' (Or.inr a'In) rfl
  have bxIn₁ : bx ∈ m₁.2.1.map Prod.fst := by
    by_cases hfs : fs = []
    · rw [m₁eq hfs]; exact bxIn
    · exact (keep₁ bx bxIn (bxOutP hfs)).1
  have hbIn₁ := keepP hb hbIn fun _ => hbOut
  have a'In₁ : a' ∈ m₁.2.1.map Prod.fst := m₁.portList_mem wf₁ cornerA₁ (by simp [portList,cornerNode])
  have wbx₂ : macroWord m₂ bx = [(T.L.host,false)] := by rw [(keepC bx bxIn₁ bxNotB).2]; exact wbx₁
  have whb₂ : macroWord m₂ hb = [(T.L.host,false)] := by rw [(keepC hb hbIn₁.1 hbNotB).2]; exact whb₁
  have wa₂ : macroWord m₂ a' = [(T.L.host,false)] := by rw [(keepC a' a'In₁ a'NotB).2]; exact wcin₁
  have bxA' : bx ≠ a' := by
    rw [a'eq]
    by_cases hfs : fs = []
    · simp only [hfs,↓reduceIte]
      subst hfs
      have pathEq : bx = hx := path
      rw [pathEq]
      intro e
      exact (List.nodup_cons.mp ndLast).1 (by rw [e]; exact List.mem_append_left _ List.mem_cons_self)
    · simp only [hfs,↓reduceIte]
      intro e
      exact bxOutP hfs (by rw [e]; exact List.mem_cons_self)
  have a'Hb : a' ≠ hb := by
    rw [a'eq]; split
    · exact hbApart ax List.mem_cons_self
    · exact hbApart hx (List.mem_cons_of_mem _ List.mem_cons_self)
  have ℓ₁Last : ∀ e ∈ Last, ℓ₁ ≠ e := by
    intro e he h
    by_cases hfs : fs = []
    · rcases ℓ₁mem hfs with ⟨-,e'⟩ | ⟨-,h'⟩
      · rw [e'] at h; exact segOb rx rxOb e (Or.inr (Or.inr he)) h
      · exact segX ℓ₁ h' e he h
    · rw [ℓ₁eq] at h; simp only [hfs,↓reduceIte] at h
      refine gNew ?_
      rw [h]
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_cons.mp he with he | he
        · rw [he]; exact axIn
        · rcases List.mem_cons.mp he with he | he
          · rw [he]; exact hxIn
          · obtain ⟨f,hf,hr⟩ := List.mem_flatMap.mp he
            exact st.1.portList_mem wf subA (by
              rw [portList_cons]
              refine List.mem_append_right _ ?_
              obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f e hr)
              exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩)
      · rw [List.mem_singleton.mp he]; exact hbIn
  have distinct : [ℓ₁,ℓ₂,bx,a',hb].Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr
      ⟨?_,List.nodup_singleton _⟩⟩⟩⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (h | h | h | h)
      · exact ℓ₁notB (h ▸ ℓ₂legs)
      · exact ℓ₁Last bx bxLast h
      · exact ℓ₁Last a' a'In h
      · exact ℓ₁Last hb hbLast h
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (h | h | h)
      · exact bxNotB (h ▸ ℓ₂legs)
      · exact a'NotB (h ▸ ℓ₂legs)
      · exact hbNotB (h ▸ ℓ₂legs)
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (h | h)
      · exact bxA' h
      · exact bxHb h
    · simp only [List.mem_singleton]
      exact a'Hb
  have apart : ∀ e ∈ Xc, e ∉ [ℓ₁,ℓ₂,bx] := by
    intro e he hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    by_cases hLb : Lb = []
    · have eOb : e ∈ Ob := by rw [hXc] at he; simpa [clearOthers,hLb] using he
      rcases hm with h | h | h
      · by_cases hfs : fs = []
        · rcases ℓ₁mem hfs with ⟨hl,-⟩ | ⟨-,h'⟩
          · exact absurd ⟨hfs,hl,hLb⟩ bare
          · exact segOb e eOb ℓ₁ (Or.inr (Or.inl h')) h
        · rw [h,ℓ₁eq] at eOb; simp only [hfs,↓reduceIte] at eOb; exact gNew (namesOb _ eOb)
      · exact segOb e eOb ℓ₂ (Or.inl ℓ₂legs) h
      · exact segOb e eOb bx (Or.inr (Or.inr bxLast)) h
    · have eNew : e ∈ (clearChain b 2 Ob 0).map (·.2.1) := by rw [hXc] at he; simpa [clearOthers,hLb] using he
      have eFresh := freshOut e (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ eNew))))
      rcases hm with h | h | h
      · by_cases hfs : fs = []
        · exact eFresh (h ▸ ℓ₁old hfs)
        · rw [h,ℓ₁eq] at eNew; simp only [hfs,↓reduceIte] at eNew
          exact FA.2.2 (sweepName b 0 0) (by simp) (sweepName b 0 0)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ eNew))) rfl
      · exact eFresh (h ▸ namesBl ℓ₂ ℓ₂legs)
      · exact eFresh (h ▸ bxIn)
  set Y₂ := X₀ ++ linkNodes (T.strip s) rx Lx ++
    T.passExtra st.1 σ fs ax hx (sweepName b 0 1) (sweepName b 0 2) e₀ ++
    T.passStrip s fs (linkEnd rx Lx) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) ++
    T.clearExtra m₁ s Lb (clearChain b 2 Ob 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0))
      e₀ with hY₂
  have hn₂ : m₂.2.2.Perm ([copyNode T.L (ℓ₂ :: Xc),cornerNode (T.L.corner s) ℓ₁ a' bx,
      cornerNode (T.L.corner s) ℓ₂ bx hb] ++ Y₂) := by
    refine nodes₂.trans ?_
    rw [hX₁,hY₂,List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append]
    omega
  have rec₂ : WiringWellFormed ((st.afterMove m₁ P).afterMove m₂ (clearStepEvents m₁ b 2 Ob Lb)).wiring := by
    rw [MacroState.wiring_afterMove, MacroState.wiring_afterMove, List.append_assoc]
    exact rec
  have hS₃ := T.loopFuse_labelStep listOne tsrc ((st.afterMove m₁ P).afterMove m₂ (clearStepEvents m₁ b 2 Ob Lb))
    wf₂ s ℓ₁ ℓ₂ bx a' hb Xc Y₂ hn₂ distinct apart w₁ w₂ wXc wbx₂ wa₂ whb₂ rec₂ lr₂
  -- the composition
  have hW : T.petalConnect st.1 s rx Lx ax hx fs bx rb Ob Lb hb σ (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2) (clearChain b 2 Ob 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0))
      e₀ = T.loopFuse m₂ s ℓ₁ ℓ₂ bx a' hb Xc := by
    simp only [petalConnect,bare,↓reduceIte]
    rfl
  have e : ((st.afterMove m₁ P).afterMove m₂ (clearStepEvents m₁ b 2 Ob Lb)).afterMove
      (T.loopFuse m₂ s ℓ₁ ℓ₂ bx a' hb Xc) [] =
      st.afterMove (T.petalConnect st.1 s rx Lx ax hx fs bx rb Ob Lb hb σ (sweepName b 0 0) (sweepName b 0 1)
        (sweepName b 0 2) (clearChain b 2 Ob 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0))
        e₀) (P ++ clearStepEvents m₁ b 2 Ob Lb) := by
    rw [hW, MacroState.afterMove_afterMove, MacroState.afterMove_afterMove, List.append_nil]
  have hL : replayRecord (replayRecord L P) (clearStepEvents m₁ b 2 Ob Lb) =
      replayRecord L (P ++ clearStepEvents m₁ b 2 Ob Lb) := (replayRecord_append L P _).symm
  have h₁ : LabelStep T listOne tsrc st (st.afterMove m₁ P) (replayRecord L P) := ⟨⟨c₁, lr₁⟩, o₁⟩
  have h₂ : LabelStep T listOne tsrc (st.afterMove m₁ P) ((st.afterMove m₁ P).afterMove m₂
      (clearStepEvents m₁ b 2 Ob Lb)) (replayRecord (replayRecord L P) (clearStepEvents m₁ b 2 Ob Lb)) :=
    ⟨⟨c₂, lr₂⟩, o₂⟩
  exact (((h₁.trans h₂).trans hS₃).of_eq e).of_eqL hL

end ReplayTable

end SymPlGH.Record.Direct
