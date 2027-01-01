module

public import SymPlGH.Even.Direct.Bigon.BigonSweepSpec

/-!
# The frame of the sweep

See Lemma 14.9. A ribbon of a state of the sweep that is none of the named ribbons of
the two endpoints and of the leaves of the interval keeps its name and its word through the whole sweep
(`sweep_frame`): every slide replaces a region whose internal ribbons are named ribbons of the state and renames only
its fresh ribbon and one host ribbon of a bare corner, the junction after its visit keeps every ribbon, and every pass
replaces a region whose internal ribbons are ribbons of the leaves of the interval. In particular the other legs of the
two COPY nodes keep their words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A ribbon outside the region of a slide, other than the two renamed ones, keeps its name and its word. -/
theorem slide_keep (m : Macro) (R R' : List MacroVertex) (f : FringeLeaf) (nA rB ℓA ym y₂ b₀ hmid g bout x : ℕ)
    (hx : x ∈ m.2.1.map Prod.fst) (hI : x ∉ nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
    (ymNew : ym ∉ m.2.1.map Prod.fst) (b₀New : b₀ ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (hbout : x ≠ bout) :
    let m' := (m.replaceRegion R R' (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
      (slideFresh m f nA rB ℓA ym y₂ b₀ hmid g)).rename (Equiv.swap b₀ bout)
    x ∈ m'.2.1.map Prod.fst ∧ macroWord m' x = macroWord m x := by
  intro m'
  have hb₀ : x ≠ b₀ := fun h => b₀New (h ▸ hx)
  have hF : x ∉ (slideFresh m f nA rB ℓA ym y₂ b₀ hmid g).map Prod.fst := by
    rw [slideFresh_names,linkLegs_append_single]
    intro h
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h | h
    · exact hI (by simp [h])
    · exact hI (by simp [h])
    · exact hI (by simp [h])
    · exact ymNew (h ▸ hx)
    · exact hb₀ h
    · exact hI (by simp [h])
    · exact gNew (h ▸ hx)
  have k := Macro.keep_replaceRegion m R R' _ _ x hx hI hF
  have sw : Equiv.swap b₀ bout x = x := Equiv.swap_apply_of_ne_of_ne hb₀ hbout
  refine ⟨?_,?_⟩
  · simp only [m',Macro.rename,List.map_map,List.mem_map,Function.comp_def]
    obtain ⟨r,hr,e⟩ := List.mem_map.mp k.1
    exact ⟨r,hr,by rw [e,sw]⟩
  · rw [macroWord_rename_swap,sw]; exact k.2

/-- **The frame of the sweep** (Lemma 14.9): a ribbon of a state of the sweep outside its named ribbons keeps its name
and its word to the end of the sweep. -/
theorem sweep_frame (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      ∀ x ∈ m.2.1.map Prod.fst, x ∉ sideNames U V uIn ++ (uOut :: fs.flatMap leafRibbons) →
        x ∈ (T.sweep s base e₀ n k fs m U V uIn vIn).2.1.map Prod.fst ∧
          macroWord (T.sweep s base e₀ n k fs m U V uIn vIn) x = macroWord m x := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _ x hx _; exact ⟨hx,rfl⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St x hx hL
      rcases fs with _ | ⟨f,rest⟩
      · exact ⟨hx,rfl⟩
      have lenRest : rest.length ≤ n := by simpa using len
      have new := sweepName_not_mem m base k St.fresh
      have newK₁ : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst :=
        sweepName_not_mem m base (k+1) fun e he => (St.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
      have xne : ∀ y, y ∉ m.2.1.map Prod.fst → x ≠ y := fun y hy h => hy (h ▸ hx)
      have inL : ∀ y, y ∈ sideNames U V uIn ++ (uOut :: (f :: rest).flatMap leafRibbons) → x ≠ y :=
        fun y hy h => hL (h ▸ hy)
      obtain ⟨hin,path⟩ := St.path
      simp only [sweep]
      split_ifs with hf
      · -- a slide after the first corner
        have k₁ := slide_keep m (T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others)
          (T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
            (sweepName base k 1) (sweepName base k 2) U.others) f U.n U.r U.ℓ (sweepName base k 0) U.y₁
          (sweepName base k 1) f.hostIn (sweepName base k 2) U.bin x hx (fun h => by
            simp only [List.mem_cons] at h
            rcases h with h | h | h | h | h
            · exact inL _ (by simp [sideNames]) h
            · exact inL _ (by simp [sideNames]) h
            · exact inL _ (by simp [sideNames]) h
            · exact inL _ (by rw [hin]; simp) h
            · exact inL x (by simp [leafRibbons,h]) rfl) (new 0) (new 1) (new 2) (inL _ (by simp [sideNames]))
        have jk := Macro.junctionAfter_keep (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) (T.strip f.shore)
          (linkEnd f.leg f.links) U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 3) e₀ x k₁.1
          (T.sweepCore_afterJ_new m s U _ _ _ uIn uOut vIn f rest base e₀ k X (St.toCore T))
        have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        have r := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' x jk.1 (fun h => by
          simp only [sideNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with h | h | h
          · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
            all_goals first
              | exact xne _ (new 0) h
              | exact inL x (by simp [sideNames,h]) rfl
          · exact inL x (by simp [leafRibbons,h]) rfl
          · exact inL x (by simp [h]) rfl)
        exact ⟨r.1,r.2.trans (jk.2.trans k₁.2)⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        -- the slide before the second corner and its junction, from a state whose last leaf is `g`
        have before : ∀ (m₁ : Macro) (fs₁ : List FringeLeaf) (g : FringeLeaf) (X₁ : List MacroVertex) (uOut₁ : ℕ),
            T.SweepState m₁ s U V uIn uOut₁ g.hostOut (fs₁ ++ [g]) base e₀ (k+1) X₁ → g.shore = !s → fs₁.length ≤ n →
            sweepName base k 0 ∉ m₁.2.1.map Prod.fst →
            x ∈ m₁.2.1.map Prod.fst → x ∉ sideNames U V uIn ++ (uOut₁ :: (fs₁ ++ [g]).flatMap leafRibbons) →
            x ∈ (T.sweep s base e₀ n (k+2) fs₁ (T.slideBeforeJ m₁ s g V uIn g.hostOut base k e₀) U
              { V with y₂ := sweepName base (k+1) 0 } uIn g.hostIn).2.1.map Prod.fst ∧
            macroWord (T.sweep s base e₀ n (k+2) fs₁ (T.slideBeforeJ m₁ s g V uIn g.hostOut base k e₀) U
              { V with y₂ := sweepName base (k+1) 0 } uIn g.hostIn) x = macroWord m₁ x := by
          intro m₁ fs₁ g X₁ uOut₁ St₁ hg len₁ yoNew hx₁ hL₁
          have new₁ := sweepName_not_mem m₁ base (k+1) St₁.fresh
          have inL₁ : ∀ y, y ∈ sideNames U V uIn ++ (uOut₁ :: (fs₁ ++ [g]).flatMap leafRibbons) → x ≠ y :=
            fun y hy h => hL₁ (h ▸ hy)
          have gR : ∀ y ∈ leafRibbons g, y ∈ sideNames U V uIn ++ (uOut₁ :: (fs₁ ++ [g]).flatMap leafRibbons) :=
            fun y hy => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
              ⟨g,List.mem_append_right _ List.mem_cons_self,hy⟩))
          have k₁ := slide_keep m₁ (T.slideBeforeOldPlane (!s) g V.ℓ V.n V.r V.y₁ V.y₂ g.hostOut uIn V.bin V.bout
              V.others)
            (T.slideNewNodesPlane (!s) g V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) g.hostIn uIn V.bin V.bout
              (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others) g V.n V.r V.ℓ (sweepName base (k+1) 0) V.y₂
            (sweepName base (k+1) 1) g.hostOut (sweepName base (k+1) 2) V.bout x hx₁ (fun h => by
              simp only [List.mem_cons] at h
              rcases h with h | h | h | h | h
              · exact inL₁ _ (by simp [sideNames]) h
              · exact inL₁ _ (by simp [sideNames]) h
              · exact inL₁ _ (by simp [sideNames]) h
              · exact inL₁ _ (gR _ (by simp [leafRibbons])) h
              · exact inL₁ x (gR _ (by simp [leafRibbons,h])) rfl) (new₁ 0) (new₁ 1) (new₁ 2)
            (inL₁ _ (by simp [sideNames]))
          have jk := Macro.junctionAfter_keep (T.slideBeforePlane m₁ (!s) g V.ℓ V.n V.r V.y₁ V.y₂
            (sweepName base (k+1) 0) g.hostIn g.hostOut uIn V.bin V.bout (sweepName base (k+1) 1)
            (sweepName base (k+1) 2) V.others) (T.strip g.shore) (linkEnd g.leg g.links) (sweepName base (k+1) 0) V.y₂
            (sweepName base (k+1) 2) (sweepName base k 0) e₀ x k₁.1
            (T.sweepState_beforeJ_new m₁ s U V uIn uOut₁ g.hostOut fs₁ g base e₀ k X₁ St₁ yoNew)
          have St₂ := T.sweepState_beforeJ_next m₁ s U V uIn uOut₁ g.hostOut fs₁ g base e₀ k X₁ St₁ hg yoNew
          have r := ih (k+2) fs₁ _ U _ uIn uOut₁ g.hostIn _ len₁ St₂ x jk.1 (fun h => by
            simp only [sideNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
            rcases h with h | h | h
            · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
              all_goals first
                | exact absurd hx₁ (by rw [h]; exact new₁ 0)
                | exact inL₁ x (by simp [sideNames,h]) rfl
            · exact inL₁ x (by simp [h]) rfl
            · exact inL₁ x (by simp [h]) rfl)
          exact ⟨r.1,r.2.trans (jk.2.trans k₁.2)⟩
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := path
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepState m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          exact before m [] f X uOut St₁ hf' (Nat.zero_le _) (new 0) hx (by simpa using hL)
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          subst hin
          obtain ⟨-,-,-,-,freshNew,ndFresh⟩ := T.sweepState_pass_data m s U V uIn vIn f rest base e₀ k X St hf'
          have names := St.namesIn T
          have ribs : ∀ y ∈ (f :: rest).flatMap leafRibbons, y ∈ m.2.1.map Prod.fst := fun y hy =>
            names y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
          have inOld : ∀ y ∈ (f :: rest).flatMap leafRibbons, x ≠ y := fun y hy =>
            inL y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
          have fR : ∀ y ∈ leafRibbons f, y ∈ (f :: rest).flatMap leafRibbons := fun y hy =>
            List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hy⟩
          have rR : ∀ y ∈ rest.flatMap leafRibbons, y ∈ (f :: rest).flatMap leafRibbons := fun y hy => by
            simp only [List.flatMap_cons]; exact List.mem_append_right _ hy
          have intR : ∀ y ∈ f.hostOut :: pathInternal rest, y ∈ (f :: rest).flatMap leafRibbons := by
            intro y hy
            rcases List.mem_cons.mp hy with h | h
            · rw [h]; exact fR _ (by simp [leafRibbons])
            · exact rR _ ((pathInternal_sublist rest).subset h)
          obtain ⟨-,-,-,kp⟩ := T.passStep_words m St.wf (!s) (sweepPassName base k rest) rest
            (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4)
            (sweepName base k 5) e₀ ndFresh freshNew (fun y hy => ribs y (intR y hy))
            (ribs _ (fR _ (by simp [leafRibbons,linkEnd_mem])))
            (fun y hy => by
              obtain ⟨g,hg,hy'⟩ := List.mem_flatMap.mp hy
              exact ribs y (rR _ (List.mem_flatMap.mpr ⟨g,hg,leafOld_mem_ribbons g y hy'⟩)))
          have xI : x ∉ f.hostOut :: pathInternal rest := fun h => inOld x (intR x h) rfl
          have xIn₁ : x ∈ (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn
              vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).2.1.map Prod.fst :=
            (mem_names_replaceRegion _ _ _ _ _ x).mpr (Or.inl ⟨hx,xI⟩)
          have St₁ := T.sweepState_pass_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf' ne mates
          have vInR : vIn ∈ (f :: rest).flatMap leafRibbons := by
            rcases hostPath_last' rest f.hostOut vIn path with h | h
            · rw [h]; exact fR _ (by simp [leafRibbons])
            · exact rR _ h
          have sp := shift_ribbons_perm (sweepPassName base k rest) f.hostOut f.hostIn rest ne
          have pl : ∀ y ∈ leafRibbons (passedLeaf rest f (sweepName base k 3) (sweepName base k 4)
              (sweepName base k 5) vIn), y = vIn ∨ y ∈ leafRibbons f ∨ y = sweepName base k 3 ∨
              y = sweepName base k 4 ∨ y = sweepName base k 5 := by
            intro y hy
            simp only [passedLeaf,passLinks,ne,↓reduceIte,leafRibbons,linkLegs_append_single,List.mem_cons,
              List.mem_append,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
              List.mem_singleton,List.not_mem_nil,or_false] at hy ⊢
            (first | (clear * -; tauto) | tauto)
          have yoNew := T.sweepState_pass_yoNew m s U V uIn f.hostIn vIn f rest base e₀ k X St
          rw [p0] at yoNew
          have r := before _ (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) _ f.hostIn St₁ hf'
            (by rw [shiftPath_length,List.length_map]; exact lenRest) yoNew xIn₁
            (fun h => by
              simp only [List.mem_append,List.mem_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
                List.append_nil] at h
              rcases h with h | h | h | h
              · exact hL (List.mem_append_left _ h)
              · exact inL _ (by simp) h
              · rcases List.mem_cons.mp (sp.subset h) with h' | h'
                · exact inOld _ (fR _ (by simp [leafRibbons])) h'
                · rcases List.mem_append.mp h' with h' | h'
                  · exact inOld _ (rR _ ((pathInternal_sublist rest).subset h')) rfl
                  · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h'
                    exact new (6 + (rest.flatMap leafOld).idxOf y) hx
              · rcases pl x h with h | h | h | h | h
                · exact inOld _ vInR h
                · exact inOld _ (fR _ h) rfl
                · exact new 3 (h ▸ hx)
                · exact new 4 (h ▸ hx)
                · exact new 5 (h ▸ hx))
          exact ⟨r.1,r.2.trans (kp x hx xI)⟩

end ReplayTable

end SymPlGH.Record.Direct
