module

public import SymPlGH.Even.Direct.White.WhitePetalConnectSteps

/-!
# The pass stage of the loop passage

Lemmas 14.11 and 14.23. Under the hypotheses of the loop passage,
the drawing at the pass of `P_i` over `F` and the drawing after it carry the hypotheses of the replay of the pass and of
the clearing of the stem of `P_j` (`PetalConnectHyps.passStage`): the ribbons read by the pass are ribbons of the
drawing, the new names are fresh and distinct, the corner leg carries no old letter, the passed old ribbons carry old
letters; after the pass the root of the stem of `P_j` and the crossings of its chain are ribbons, the names of the
clearing are fresh and distinct, the root carries no old letter and the crossings carry old letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}
  {m : Macro} {s : Bool} {rx : ℕ} {Lx : List StripLink} {ax hx : ℕ} {fs : List FringeLeaf} {bx rb : ℕ}
  {Ob : List ℕ} {Lb : List StripLink} {hb : ℕ} {σ : ℕ → ℕ} {g B B' : ℕ} {tb : List (ℕ × ℕ × ℕ)} {Bc Bc' e₀ : ℕ}
  {X₀ : List MacroVertex}

/-- **The pass stage of the loop passage** (Section 14): the hypotheses of the replay of the pass at the
drawing and of the clearing of the stem of `P_j` after the pass. -/
theorem PetalConnectHyps.passStage (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    NamesOK (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) ∧
      rb ∈ (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).2.1.map Prod.fst ∧
      rb ∉ (linkLegs rb Lb).tail.dropLast ∧
      (∀ e ∈ (chainCross Lb).map Prod.fst,
        e ∈ (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).2.1.map Prod.fst) ∧
      Bc ∉ (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).2.1.map Prod.fst ∧
      Bc' ∉ (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).2.1.map Prod.fst ∧ Bc ≠ Bc' ∧
      (∀ x ∈ tb.map (·.2.1) ++ chainMiddles tb,
        x ∉ (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).2.1.map Prod.fst ∧ x ≠ Bc ∧ x ≠ Bc') ∧
      (tb.map (·.2.1) ++ chainMiddles tb).Nodup ∧
      (∃ a ∈ macroWord (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) rb, a.1 ∉ T.oldLetters) ∧
      (∀ e ∈ (chainCross Lb).map Prod.fst,
        ∀ a ∈ macroWord (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) e, a.1 ∈ T.oldLetters) ∧
      ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs))).Nodup ∧
      (∀ e ∈ hx :: pathInternal fs, e ∈ m.2.1.map Prod.fst) ∧
      (∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst) ∧ linkEnd rx Lx ∈ m.2.1.map Prod.fst ∧
      (∃ a ∈ macroWord m (linkEnd rx Lx), a.1 ∉ T.oldLetters) ∧
      (∀ e ∈ fs.flatMap leafOld, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) := by
  obtain ⟨wf,hn,rxOb,path,ndPath,shapes,hostsOld,inputsBased,wax,whx,wbx,whb,cwx,cwb,wOb,ndb,ndx,phys,ysPhys,fresh,
    freshOut,tbO,tbOut,empty,helen⟩ := H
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
  -- the pass
  have FA := List.nodup_append.mp fresh
  have freshPass : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst := fun x hx =>
    freshOut x (List.mem_append_left _ hx)
  have ndPass : ((fs.flatMap leafOld).map σ ++ [g,B,B']).Nodup := FA.1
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
  have P := T.passOpt_spec m wf s σ fs rx Lx ax hx bx g B B' e₀ Y₀ hn path ndPath shapes hostsOld inputsBased whx wax
    (legsOut _ (linkEnd_mem rx Lx)) axOut freshPass ndPass cwx namesX legsYs empty helen mates
  set m₁ := T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ with hm₁
  set Lx₁ := passLinks fs Lx g B B' with hLx₁
  obtain ⟨v₁,wf₁,nodes₁,keep₁,names₁,cw₁,wcin₁,len₁,word₁⟩ := P
  -- the segments of the separation list
  have ndAll : (Ob ++ (linkLegs rb Lb ++ ((linkLegs rx Lx).tail ++
      (ax :: hx :: fs.flatMap leafRibbons ++ [hb])))).Nodup := by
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
  -- the facts of the two stages
  have ribIn : ∀ e ∈ fs.flatMap leafRibbons, e ∈ m.2.1.map Prod.fst := by
    intro e he
    obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f e he')
    exact m.portList_mem wf subA (List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,hv⟩),hp⟩)
  have inI : ∀ e ∈ hx :: pathInternal fs, e ∈ m.2.1.map Prod.fst := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hxIn
    · exact ribIn e (PIsub e he)
  have ndHP : (hx :: pathInternal fs).Nodup :=
    ((List.nodup_cons.mp ndPath).2.sublist (pathInternal_sublist fs)).cons (fun h =>
      (List.nodup_cons.mp ndPath).1 ((pathInternal_sublist fs).subset h))
  have sNot : T.L.strand s ∉ T.oldLetters := by
    obtain ⟨n₁,n₂,-⟩ := T.physicalLetters
    unfold PhysicalLabels.strand
    cases s
    · exact n₁
    · exact n₂
  have strandNot : ∀ (x : ℕ) (mm : Macro), macroWord mm x = [(T.L.strand s,false)] →
      ∃ a ∈ macroWord mm x, a.1 ∉ T.oldLetters := fun x mm h =>
    ⟨(T.L.strand s,false),by rw [h]; exact List.mem_singleton_self _,sNot⟩
  have rbLegs : rb ∈ linkLegs rb Lb := by rw [linkLegs_eq_cons_tail]; exact List.mem_cons_self
  have crossYs : ∀ e ∈ (chainCross Lb).map Prod.fst, ∃ l ∈ Lb, e = linkOuter l := by
    intro e he
    have hc : (chainCross Lb).map Prod.fst = Lb.map linkOuter := by simp [chainCross,Function.comp_def]
    rw [hc] at he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    exact ⟨l,hl,rfl⟩
  have outerY : ∀ l ∈ Lb, linkOuter l ∈ chainYs Lb := by
    intro l hl
    rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  refine ⟨NamesOK.of_wellFormed wf₁,(keepP rb (namesBl rb rbLegs) fun _ => legsBOut rb rbLegs).1,fun h => ?_,
    fun e he => ?_,freshC Bc List.mem_cons_self,freshC Bc' (List.mem_cons_of_mem _ List.mem_cons_self),
    fun h => ndC.1 (h ▸ List.mem_cons_self),
    fun x hx => ⟨freshC x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
      fun h => ndC.1 (h ▸ List.mem_cons_of_mem _ hx),fun h => ndC'.1 (h ▸ hx)⟩,ndC'.2,
    strandNot rb _ (cwb₁.1 rb rbLegs),fun e he a ha => ?_,?_,inI,fun e he => ?_,
    namesX _ (List.mem_append_left _ (linkEnd_mem _ _)),strandNot _ _ (cwx.1 _ (linkEnd_mem _ _)),fun e he a ha => ?_⟩
  · rw [linkLegs_eq_cons_tail] at legsBNd
    exact (List.nodup_cons.mp legsBNd).1 ((List.dropLast_sublist _).subset h)
  · obtain ⟨l,hl,rfl⟩ := crossYs e he
    exact (keepP _ (namesBy _ (outerY l hl)) fun _ => ysBOut _ (outerY l hl)).1
  · obtain ⟨l,hl,rfl⟩ := crossYs e he
    obtain ⟨e₁,o₁,-⟩ := cwb₁.2 l hl
    rcases linkOuter_mem l with h | h <;> rw [h] at ha
    · exact o₁ a ha
    · rw [e₁] at ha; exact o₁ a ha
  · have e : (fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs)) =
        ((fs.flatMap leafOld).map σ ++ [g,B,B']) ++ (hx :: pathInternal fs) := by simp
    rw [e]
    exact List.nodup_append.mpr ⟨ndPass,ndHP,fun x hx₁ y hy e' => freshPass x hx₁ (by rw [e']; exact inI y hy)⟩
  · obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
    exact ribIn e (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩)
  · obtain ⟨f,hf,hef⟩ := List.mem_flatMap.mp he
    have S := shapes f hf
    simp only [leafOld,List.mem_cons,List.mem_flatMap] at hef
    rcases hef with rfl | ⟨l,hl,hel⟩
    · exact S.oldInput a ha
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
      obtain ⟨e₁,o₁,-⟩ := S.chain.2 l hl
      rcases hel with rfl | rfl
      · exact o₁ a ha
      · rw [e₁] at ha; exact o₁ a ha

end ReplayTable

end SymPlGH.Record.Direct
