module

public import SymPlGH.Even.Direct.White.WhitePetalConnect
public import SymPlGH.Even.Direct.White.WhitePetalBundle
public import SymPlGH.Even.Direct.Bigon.BigonTypedClear

/-!
# The loop passage of the petal keeps the typing of the route

Lemmas 14.11 and 14.34. The corner pass, the clearing of the
stem of `P_j` and the fusion of `P_i` into the hub COPY node (or the bare loop) are typed steps (`typedStep_passOpt`,
`typedStep_clearOpt`, and the fusion writes a COPY node and a corner of list `1`), so the loop passage keeps the typing
of the route (`petalConnect_typed`). The bundling of the loop appends the concatenated word of its crossings and writes
the bundled strip and the two grouping junctions at the listed types (`petalBundle_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The loop passage keeps the typing of the route** (Lemmas 14.11 and 14.34), under the hypotheses of
`petalConnect_spec` and with the physical labels of list `1`. -/
theorem petalConnect_typed (R : RouteTyping) (Pone : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool) (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ)
    (fs : List FringeLeaf) (bx : ℕ) (rb : ℕ) (Ob : List ℕ) (Lb : List StripLink) (hb : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tb : List (ℕ × ℕ × ℕ)) (Bc Bc' e₀ : ℕ) (X₀ : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)) ++
      (linkNodes (T.strip s) rx Lx ++ ((copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb) ++
        ([cornerNode (T.L.corner s) (linkEnd rb Lb) bx hb] ++ X₀)))))
    (rxOb : rx ∈ Ob)
    (path : HostPath hx fs bx) (ndPath : (hx :: fs.flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f)
    (hostsOld : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)])
    (inputsBased : ∀ f ∈ fs, PathChain T.letterPath 1 (macroWord m f.input))
    (wax : macroWord m ax = [(T.L.host,false)]) (whx : macroWord m hx = [(T.L.host,false)])
    (wbx : macroWord m bx = [(T.L.host,false)]) (whb : macroWord m hb = [(T.L.host,false)])
    (cwx : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx)
    (cwb : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rb Lb)
    (wOb : ∀ o ∈ Ob, macroWord m o = [(T.L.strand s,false)])
    (ndb : (Ob ++ (linkLegs rb Lb ++ chainYs Lb)).Nodup)
    (ndx : ((linkLegs rx Lx).tail ++ chainYs Lx).Nodup)
    (phys : (Ob ++ linkLegs rb Lb ++ (linkLegs rx Lx).tail ++ (ax :: hx :: fs.flatMap leafRibbons ++ [hb])).Nodup)
    (ysPhys : ∀ y ∈ chainYs Lx ++ chainYs Lb,
      y ∉ Ob ++ linkLegs rb Lb ++ (linkLegs rx Lx).tail ++ hx :: pathInternal fs)
    (fresh : ((fs.flatMap leafOld).map σ ++ [g,B,B'] ++ (Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb))).Nodup)
    (freshOut : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'] ++ (Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb)),
      x ∉ m.2.1.map Prod.fst)
    (tbO : tb.map (·.1) = Ob) (tbOut : chainOut Bc tb = Bc')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    TypedStep T R m (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) := by
  have tbne : tb ≠ [] := by
    intro h
    have e : Ob = [] := by rw [← tbO,h]; rfl
    rw [e] at rxOb; exact absurd rxOb List.not_mem_nil
  have cnt : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → 1 ≤ l.count a := fun h => List.count_pos_iff.mpr h
  have PIsub : ∀ e ∈ pathInternal fs, e ∈ fs.flatMap leafRibbons := fun e he => (pathInternal_sublist fs).subset he
  -- the names of the region
  have subA : (cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have subLx : (linkNodes (T.strip s) rx Lx).Subperm m.2.2 :=
    ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).subperm.trans hn.symm.subperm
  have subB : (copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb).Subperm m.2.2 :=
    (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).subperm.trans hn.symm.subperm
  have subCb : [cornerNode (T.L.corner s) (linkEnd rb Lb) bx hb].Subperm m.2.2 :=
    ((((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).subperm.trans hn.symm.subperm
  have namesB := T.stemNames m wf s rb Ob Lb subB
  have rxIn : rx ∈ m.2.1.map Prod.fst := namesB rx (List.mem_append_left _ rxOb)
  have namesX : ∀ e ∈ linkLegs rx Lx ++ chainYs Lx, e ∈ m.2.1.map Prod.fst := by
    intro e he
    by_cases hl : Lx = []
    · subst hl
      simp only [linkLegs,chainYs,List.flatMap_nil,List.append_nil,List.mem_singleton] at he
      rw [he]; exact rxIn
    · rcases List.mem_append.mp he with h | h
      · exact m.portList_mem wf subLx (linkLegs_mem_portList _ _ _ hl e h)
      · exact m.portList_mem wf subLx ((linkNodes_portList (T.strip s) rx Lx).symm.subset
          (List.mem_append_right _ (List.mem_append_right _ h)))
  have hxIn : hx ∈ m.2.1.map Prod.fst := m.portList_mem wf subA (by simp [portList,cornerNode])
  have axIn : ax ∈ m.2.1.map Prod.fst := m.portList_mem wf subA (by simp [portList,cornerNode])
  have bxIn : bx ∈ m.2.1.map Prod.fst := m.portList_mem wf subCb (by simp [portList,cornerNode])
  have hbIn : hb ∈ m.2.1.map Prod.fst := m.portList_mem wf subCb (by simp [portList,cornerNode])
  -- the legs of the stem of `P_i`
  have legsX : ∀ e ∈ linkLegs rx Lx, e = rx ∨ e ∈ (linkLegs rx Lx).tail := by
    intro e he
    rw [linkLegs_eq_cons_tail] at he
    rcases List.mem_cons.mp he with h | h
    · exact Or.inl h
    · exact Or.inr h
  -- the bare case
  by_cases bare : PetalBare fs Lx Lb
  · obtain ⟨hfs,hLx,hLb⟩ := bare
    subst hfs; subst hLx; subst hLb
    have pathEq : bx = hx := path
    subst pathEq
    have split := take_idxOf_append_drop rxOb
    set X₁ := Ob.take (Ob.idxOf rx) with hX₁
    set X₂ := Ob.drop (Ob.idxOf rx + 1) with hX₂
    simp only [petalConnect,PetalBare,and_self,↓reduceIte]
    have hn' : m.2.2.Perm ([copyNode T.L (rb :: (X₁ ++ rx :: X₂)),cornerNode (T.L.corner s) rx ax bx,
        cornerNode (T.L.corner s) rb bx hb] ++ X₀) := by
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
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢; tauto
        exact notOb rx this rxOb
      · have p : ([rb] ++ [ax,bx,hb]).Perm [rb,bx,ax,hb] := by
          rw [List.perm_iff_count]; intro v
          simp only [List.count_cons,List.count_append,List.count_nil,List.singleton_append]; omega
        exact p.nodup_iff.mp ndRest
    have apart : ∀ e ∈ X₁ ++ X₂, e ∉ [rx,rb,bx] := by
      have ndS : (X₁ ++ rx :: X₂).Nodup := split ▸ ndOb
      have eOb : ∀ e ∈ X₁ ++ X₂, e ∈ Ob := fun e he => split ▸ (by
        rcases List.mem_append.mp he with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
      intro e he hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl | rfl
      · rcases List.mem_append.mp he with h | h
        · exact List.disjoint_of_nodup_append ndS h List.mem_cons_self
        · exact (List.nodup_cons.mp (List.nodup_append.mp ndS).2.1).1 h
      · exact notOb e (by simp) (eOb e he)
      · exact notOb e (by simp) (eOb e he)
    unfold bareLoop
    rw [← hX₁,← hX₂]
    have sub : [copyNode T.L (rb :: (X₁ ++ rx :: X₂)),cornerNode (T.L.corner s) rx ax bx,
        cornerNode (T.L.corner s) rb bx hb].Subperm m.2.2 :=
      (List.sublist_append_left _ _).subperm.trans hn'.symm.subperm
    refine typedStep_replaceRegion T R m wf _ _ [rx,bx] [] sub (fun e he => ?_) (by simp) (fun v hv => ?_)
    · have rxX₁ : rx ∉ X₁ := fun h => apart rx (List.mem_append_left _ h) (by simp)
      have rxX₂ : rx ∉ X₂ := fun h => apart rx (List.mem_append_right _ h) (by simp)
      have bxX₁ : bx ∉ X₁ := fun h => apart bx (List.mem_append_left _ h) (by simp)
      have bxX₂ : bx ∉ X₂ := fun h => apart bx (List.mem_append_right _ h) (by simp)
      have n₁ : rb ≠ rx := fun e => by simp [e] at distinct
      have n₂ : ax ≠ rx := fun e => by simp [e] at distinct
      have n₃ : bx ≠ rx := fun e => by simp [e] at distinct
      have n₄ : hb ≠ rx := fun e => by simp [e] at distinct
      have n₅ : rb ≠ bx := fun e => by simp [e] at distinct
      have n₆ : ax ≠ bx := fun e => by simp [e] at distinct
      have n₇ : hb ≠ bx := fun e => by simp [e] at distinct
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with h | h
      · rw [h]
        simp [portList,copyNode,cornerNode,List.count_cons,List.count_append,List.count_eq_zero_of_not_mem rxX₁,
          List.count_eq_zero_of_not_mem rxX₂,n₁,n₂,n₃,n₄,Function.comp_def]
      · rw [h]
        simp [portList,copyNode,cornerNode,List.count_cons,List.count_append,List.count_eq_zero_of_not_mem bxX₁,
          List.count_eq_zero_of_not_mem bxX₂,n₅,n₆,n₇,Ne.symm n₃,Function.comp_def]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact Pone.copy _ _
      · exact Pone.corner _ s _ _ _
  -- the pass
  have FA := List.nodup_append.mp fresh
  have freshPass : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst := fun x hx =>
    freshOut x (List.mem_append_left _ hx)
  have ndPass : ((fs.flatMap leafOld).map σ ++ [g,B,B']).Nodup := FA.1
  have physApart : ∀ e, e ∈ Ob ++ linkLegs rb Lb ++ (linkLegs rx Lx).tail → e ∉ ax :: hx :: fs.flatMap leafRibbons ++ [hb] :=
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
  have P := T.passOpt_spec m wf s σ fs rx Lx ax hx bx g B B' e₀ Y₀ hn path ndPath shapes hostsOld inputsBased whx wax
    (legsOut _ (linkEnd_mem rx Lx)) axOut freshPass ndPass cwx namesX legsYs empty helen mates
  set m₁ := T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ with hm₁
  set Lx₁ := passLinks fs Lx g B B' with hLx₁
  obtain ⟨v₁,wf₁,nodes₁,keep₁,names₁,cw₁,wcin₁,len₁,word₁⟩ := P
  -- the general case
  simp only [petalConnect,bare,↓reduceIte]
  have notBare : fs ≠ [] ∨ Lx ≠ [] ∨ Lb ≠ [] := by
    by_contra h
    simp only [not_or,not_not] at h
    exact bare ⟨h.1,h.2.1,h.2.2⟩
  -- the segments of the separation list
  have ndAll : (Ob ++ (linkLegs rb Lb ++ ((linkLegs rx Lx).tail ++ (ax :: hx :: fs.flatMap leafRibbons ++ [hb])))).Nodup := by
    simpa only [List.append_assoc] using phys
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
  -- in the last segment `hb` comes after everything else
  have hbApart : ∀ e ∈ ax :: hx :: fs.flatMap leafRibbons, e ≠ hb := fun e he =>
    (List.nodup_append.mp ndLast).2.2 e he hb (List.mem_singleton_self _)
  have bxHb : bx ≠ hb := by
    by_cases hfs : fs = []
    · subst hfs; have : bx = hx := path; rw [this]; exact hbApart hx (by simp)
    · have perm := leafRibbons_perm fs hx hfs
      rw [pathFinish_of_hostPath fs hx bx path] at perm
      exact hbApart bx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (perm.symm.subset List.mem_cons_self)))
  -- the pass keeps the other ribbons
  have m₁eq : fs = [] → m₁ = m := fun h => by simp [hm₁,passOpt,h]
  have keepP : ∀ e ∈ m.2.1.map Prod.fst, (fs ≠ [] → e ∉ hx :: pathInternal fs) →
      e ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ e = macroWord m e := by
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
  have namesBl : ∀ e ∈ linkLegs rb Lb, e ∈ m.2.1.map Prod.fst := fun e he =>
    namesB e (List.mem_append_right _ (List.mem_append_left _ he))
  have namesBy : ∀ e ∈ chainYs Lb, e ∈ m.2.1.map Prod.fst := fun e he =>
    namesB e (List.mem_append_right _ (List.mem_append_right _ he))
  have namesOb : ∀ e ∈ Ob, e ∈ m.2.1.map Prod.fst := fun e he => namesB e (List.mem_append_left _ he)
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
    (T.passExtra m σ fs ax hx B B' e₀ ++ (T.passStrip s fs (linkEnd rx Lx) g B B' ++
      [cornerNode (T.L.corner s) (linkEnd rx Lx₁) (passIn fs ax hx) bx])) with hX₁
  have hn₁ : m₁.2.2.Perm ((copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb) ++ X₁) := by
    refine nodes₁.trans ?_
    rw [hY₀,hX₁,List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append]
    omega
  have freshC : ∀ x ∈ Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb), x ∉ m₁.2.1.map Prod.fst := by
    intro x hx h
    rcases names₁ x h with h | h
    · exact freshOut x (List.mem_append_right _ hx) h
    · exact FA.2.2 x h x hx rfl
  have ndC := List.nodup_cons.mp FA.2.1
  have ndC' := List.nodup_cons.mp ndC.2
  have C := T.clearOpt_spec m₁ wf₁ s rb Ob Lb X₁ hn₁ ndb cwb₁ wOb₁ Bc Bc' e₀ (freshC Bc List.mem_cons_self)
    (freshC Bc' (List.mem_cons_of_mem _ List.mem_cons_self)) (fun h => ndC.1 (h ▸ List.mem_cons_self))
    (by rw [word₁ e₀ helen]; exact empty) (lt_of_lt_of_le helen len₁) mates tb tbne tbO tbOut
    (fun x hx => ⟨freshC x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
      fun h => ndC.1 (h ▸ List.mem_cons_of_mem _ hx),fun h => ndC'.1 (h ▸ hx)⟩) ndC'.2
  set m₂ := T.clearOpt m₁ s rb Lb tb Bc Bc' e₀ with hm₂
  obtain ⟨v₂,wf₂,nodes₂,keep₂,names₂,len₂,word₂⟩ := C
  -- the loop
  set ℓ₁ := linkEnd rx Lx₁ with hℓ₁
  set ℓ₂ := linkEnd rb Lb with hℓ₂
  set a' := passIn fs ax hx with ha'
  set Xc := clearOthers Lb Ob tb with hXc
  have ℓ₂legs : ℓ₂ ∈ linkLegs rb Lb := linkEnd_mem rb Lb
  have ℓ₁eq : ℓ₁ = if fs = [] then linkEnd rx Lx else g := linkEnd_passLinks fs rx Lx g B B'
  have a'eq : a' = if fs = [] then ax else hx := rfl
  have gNew : g ∉ m.2.1.map Prod.fst := freshPass g (by simp)
  have ℓ₁mem : fs = [] → (Lx = [] ∧ ℓ₁ = rx ∨ Lx ≠ [] ∧ ℓ₁ ∈ (linkLegs rx Lx).tail) := by
    intro hfs
    rw [ℓ₁eq]; simp only [hfs,↓reduceIte]
    by_cases hl : Lx = []
    · subst hl; exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨hl,by rw [linkLegs_tail_map]; exact linkEnd_mem_tail rx Lx hl⟩
  have ℓ₁old : fs = [] → ℓ₁ ∈ m.2.1.map Prod.fst := fun hfs => by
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
    · rw [ℓ₁eq] at h; simp only [hfs,↓reduceIte] at h; exact gNew (namesBl g h)
  have ℓ₁notRem : ℓ₁ ∉ clearRemoved rb Lb := fun h => ℓ₁notB (clearRemoved_sub rb Lb ℓ₁ h)
  have ℓ₂notRem : ℓ₂ ∉ clearRemoved rb Lb := linkEnd_not_clearRemoved rb Lb legsBNd
  have keepC : ∀ e ∈ m₁.2.1.map Prod.fst, e ∉ linkLegs rb Lb → e ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ e = macroWord m₁ e :=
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
  -- the five ribbons of the loop fusion are distinct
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
            exact m.portList_mem wf subA (by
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
        · rw [h,ℓ₁eq] at eOb; simp only [hfs,↓reduceIte] at eOb; exact gNew (namesOb g eOb)
      · exact segOb e eOb ℓ₂ (Or.inl ℓ₂legs) h
      · exact segOb e eOb bx (Or.inr (Or.inr bxLast)) h
    · have eNew : e ∈ tb.map (·.2.1) := by rw [hXc] at he; simpa [clearOthers,hLb] using he
      have eFresh := freshOut e (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ eNew))))
      rcases hm with h | h | h
      · by_cases hfs : fs = []
        · exact eFresh (h ▸ ℓ₁old hfs)
        · rw [h,ℓ₁eq] at eNew; simp only [hfs,↓reduceIte] at eNew
          exact FA.2.2 g (by simp) g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ eNew))) rfl
      · exact eFresh (h ▸ namesBl ℓ₂ ℓ₂legs)
      · exact eFresh (h ▸ bxIn)
  set Y₂ := X₀ ++ linkNodes (T.strip s) rx Lx ++ T.passExtra m σ fs ax hx B B' e₀ ++
    T.passStrip s fs (linkEnd rx Lx) g B B' ++ T.clearExtra m₁ s Lb tb Bc Bc' e₀ with hY₂
  have hn₂ : m₂.2.2.Perm ([copyNode T.L (ℓ₂ :: Xc),cornerNode (T.L.corner s) ℓ₁ a' bx,
      cornerNode (T.L.corner s) ℓ₂ bx hb] ++ Y₂) := by
    refine nodes₂.trans ?_
    rw [hX₁,hY₂,List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append]
    omega
  -- the three steps are typed
  have ndPassPath : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs))).Nodup := by
    have e : (fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs)) =
        ((fs.flatMap leafOld).map σ ++ [g,B,B']) ++ (hx :: pathInternal fs) := by simp
    rw [e]
    refine List.nodup_append.mpr ⟨ndPass,?_,fun x hx' y hy e' => ?_⟩
    · exact (List.nodup_cons.mp ndPath).2.sublist (pathInternal_sublist fs) |>.cons (fun h =>
        (List.nodup_cons.mp ndPath).1 ((pathInternal_sublist fs).subset h))
    · subst e'
      refine freshPass x hx' ?_
      rcases List.mem_cons.mp hy with h | h
      · rw [h]; exact hxIn
      · exact m.portList_mem wf subA (by
          rw [portList_cons]
          refine List.mem_append_right _ ?_
          obtain ⟨f,hf,hr⟩ := List.mem_flatMap.mp (PIsub x h)
          obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hr)
          exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩)
  have T₁ := T.typedStep_passOpt R Pone m wf s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ Y₀ hn path ndPath
    (fun f hf => (shapes f hf).member) (legsOut _ (linkEnd_mem rx Lx)) axOut freshPass ndPassPath empty helen
  have T₂ := T.typedStep_clearOpt R Pone m₁ wf₁ s rb Ob Lb X₁ hn₁ ndb cwb₁ Bc Bc' e₀ (freshC Bc List.mem_cons_self)
    (freshC Bc' (List.mem_cons_of_mem _ List.mem_cons_self)) (fun h => ndC.1 (h ▸ List.mem_cons_self))
    (by rw [word₁ e₀ helen]; exact empty) (lt_of_lt_of_le helen len₁) tb tbO tbOut
    (fun x hx => ⟨freshC x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
      fun h => ndC.1 (h ▸ List.mem_cons_of_mem _ hx),fun h => ndC'.1 (h ▸ hx)⟩)
  have T₃ : TypedStep T R m₂ (T.loopFuse m₂ s ℓ₁ ℓ₂ bx a' hb Xc) := by
    unfold loopFuse
    refine typedStep_replaceRegion T R m₂ wf₂ _ _ [bx] [] ((List.sublist_append_left _ _).subperm.trans hn₂.symm.subperm)
      (fun e he => ?_) (by simp) (fun v hv => ?_)
    · rw [List.mem_singleton] at he
      rw [he]
      have bXc : bx ∉ Xc := fun h => apart bx h (by simp)
      have n₁ : ℓ₁ ≠ bx := fun e => by simp [e] at distinct
      have n₂ : ℓ₂ ≠ bx := fun e => by simp [e] at distinct
      have n₃ : a' ≠ bx := fun e => by simp [e] at distinct
      have n₄ : hb ≠ bx := fun e => by simp [e] at distinct
      simp [portList,copyNode,cornerNode,List.count_cons,List.count_append,List.count_eq_zero_of_not_mem bXc,
        n₁,n₂,n₃,n₄,Function.comp_def]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact Pone.copy _ _
      · exact Pone.corner _ s _ _ _
  exact T₁.trans T (T₂.trans T T₃)

/-- **The bundling of the loop keeps the typing of the route** (Lemmas 14.11 and 14.23 and
Theorem 14.1): the concatenated word is
appended to the word program, and the bundled strip and the two grouping junctions are written at the listed types. -/
theorem petalBundle_typed (R : RouteTyping) (Pone : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (root : ℕ) (links : List StripLink) (ne : links ≠ []) (B B' e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (linkNodes (T.strip s) root links ++ X))
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ l ∈ links, T.MatesOn (macroWord m l.1)) :
    TypedStep T R m (T.bundleChainStep m s root links B B' e₀) := by
  obtain ⟨-,-,-,-,-,words',wB,wB'⟩ := T.petalBundle_spec m wf s root links ne B B' e₀ X hn nd cw BNew B'New BB'
    empty helen mates
  set ξ := chainCross links with hξ
  set m₀ := m.withCross ξ with hm₀
  set w := m.crossAt ξ with hw
  set L := linkLegs root links with hL
  set I := L.tail.dropLast with hI
  set d := T.bundleChainStep m s root links B B' e₀ with hd
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords wf _
  have subR : (linkNodes (T.strip s) root links).Subperm m₀.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have ysIn : ∀ x ∈ chainYs links, x ∈ m.2.1.map Prod.fst := fun x hx =>
    m₀.portList_mem wf₀ subR ((linkNodes_portList (T.strip s) root links).symm.subset
      (List.mem_append_right _ (List.mem_append_right _ hx)))
  have lY : ∀ l ∈ links, l.1 ∈ chainYs links ∧ l.2.1 ∈ chainYs links := fun l hl =>
    ⟨List.mem_flatMap.mpr ⟨l,hl,by simp⟩,List.mem_flatMap.mpr ⟨l,hl,by simp⟩⟩
  obtain ⟨ndL,ndY,-⟩ := List.nodup_append.mp nd
  have disLY := nodup_append_disj nd
  -- the `Y` ribbons are not inner legs, so they keep their words
  have yKeep : ∀ y ∈ chainYs links, macroWord d y = macroWord m y := fun y hy =>
    words' y (ysIn y hy) fun h => disLY (List.mem_of_mem_tail (List.dropLast_subset _ h)) hy rfl
  have inY : ∀ l ∈ links, ∀ x, (x = l.1 ∨ x = l.2.1) → x ∈ chainYs links := fun l hl x hx => by
    rcases hx with h | h
    · rw [h]; exact (lY l hl).1
    · rw [h]; exact (lY l hl).2
  have outerY : ∀ l ∈ links, linkOuter l ∈ chainYs links ∧ linkInner l ∈ chainYs links := fun l hl =>
    ⟨inY l hl _ (linkOuter_mem l),inY l hl _ (linkInner_mem l)⟩
  have crossIn : ∀ e ∈ ξ.map Prod.fst, e ∈ chainYs links := by
    intro e he
    simp only [hξ,chainCross,List.map_map,Function.comp_def,List.mem_map] at he
    obtain ⟨l,hl,rfl⟩ := he
    exact (outerY l hl).1
  have crossEq : crossWord (macroWord d) ξ = crossWord (macroWord m) ξ :=
    crossWord_congr _ _ _ fun e he => yKeep e (crossIn e he)
  have wordW : d.1.word w = crossWord (macroWord d) ξ := by
    rw [crossEq]
    show m₀.1.word w = _
    exact m.word_crossAt wf _ fun e he => ysIn e (crossIn e he)
  have dlen : m₀.1.length = d.1.length := rfl
  have emptyD : d.1.word e₀ = [] := by
    show m₀.1.word e₀ = []
    rw [m.word_withCross_lt _ e₀ helen]; exact empty
  have heD : e₀ < d.1.length := lt_of_lt_of_le helen (m.length_le_withCross _)
  have hwD : w < d.1.length := m.crossAt_lt _
  have Ltail : L = root :: L.tail := linkLegs_eq_cons_tail root links
  have tailNe : L.tail ≠ [] := by rw [hL,linkLegs_tail_map]; simpa using ne
  have dropEq : L.dropLast = root :: L.tail.dropLast := by
    conv_lhs => rw [Ltail]
    exact List.dropLast_cons_of_ne_nil tailNe
  have two : ∀ e ∈ I, (portList (linkNodes (T.strip s) root links)).count e = 2 := by
    intro e he
    have hp := List.perm_iff_count.mp (linkNodes_portList (T.strip s) root links) e
    have hxTail : e ∈ L.tail := List.dropLast_subset _ he
    have hxDrop : e ∈ L.dropLast := by rw [dropEq]; exact List.mem_cons_of_mem _ he
    have ndDrop : L.dropLast.Nodup := ndL.sublist (List.dropLast_sublist _)
    have ndTail : L.tail.Nodup := ndL.sublist (List.tail_sublist _)
    have notY : e ∉ chainYs links := fun h => disLY (List.mem_of_mem_tail hxTail) h rfl
    rw [hp,List.count_append,List.count_append,List.count_eq_one_of_mem ndDrop hxDrop,
      List.count_eq_one_of_mem ndTail hxTail]
    rw [List.count_eq_zero_of_not_mem (show e ∉ links.flatMap (fun l => [l.1,l.2.1]) from notY)]
  have ndO : (links.map linkOuter).Nodup := by
    have p := chainYs_outer_inner links
    exact (List.nodup_append.mp (p.nodup_iff.mp ndY)).1
  have T₂ : TypedStep T R m₀ d := by
    refine typedStep_replaceRegion T R m₀ wf₀ _ _ I [(B,w),(B',w)] subR two (fun e he hN => ?_) (fun v hv => ?_)
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact absurd hN BNew
      · exact absurd hN B'New
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact nodeTypedIn_bundle T R d e₀ w B' ξ emptyD heD hwD wordW (by rw [wB',crossEq])
      · exact Pone.strip d s _ _ _ _
      · refine nodeTypedIn_unbundle T R d e₀ w B (chainPartner links) ξ emptyD heD hwD wordW (by rw [wB,crossEq])
          fun e he => ?_
        simp only [hξ,chainCross,List.map_map,Function.comp_def,List.mem_map] at he
        obtain ⟨l,hl,rfl⟩ := he
        rw [chainPartner_outer links ndO l hl,yKeep _ (outerY l hl).2,yKeep _ (outerY l hl).1]
        have c := (cw.2 l hl).1
        rcases linkOuter_mem l with h | h <;> rcases linkInner_mem l with h' | h' <;> rw [h,h'] <;>
          first | exact c | exact c.symm
  exact (typedStep_extendWords T R m wf _).trans T T₂

end ReplayTable

end SymPlGH.Record.Direct
