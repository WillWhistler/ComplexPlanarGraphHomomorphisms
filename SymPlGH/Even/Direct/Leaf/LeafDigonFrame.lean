module

public import SymPlGH.Even.Direct.Leaf.LeafDigonSweepSpec
public import SymPlGH.Even.Direct.Leaf.LeafPetalTrack
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextADrawing

/-!
# The frame of the sweep of the digon

See Lemmas 14.9 and 14.11. Along the sweep of a black leaf petal whose hub has degree
two, a ribbon of a state of the sweep keeps its name and its word to the end of the sweep unless it is a COPY leg or a
corner leg of one of the two endpoints, one of the two host ribbons at the ends of the interval, or the outgoing host
ribbon or a leg of a leaf of the interval (`sweepT_frame`): a graft cuts the wire of the strip of its endpoint and keeps
its two pieces and the old ribbons of its leaf, and a pass reads the host path and the legs of the leaves after the
passing one, whose old ribbons it hands over to new names.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A ribbon outside the region of a graft after the corner of `A`, other than the two created ones, keeps its name and
its word. -/
theorem graftAfter_keep (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (x : ℕ) (hx : x ∈ m.2.1.map Prod.fst) (hI : x ∉ nA :: ℓA :: hmid :: linkLegs f.leg f.links)
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst) :
    x ∈ (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others).2.1.map Prod.fst ∧
      macroWord (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) x = macroWord m x := by
  have hF : x ∉ (graftFresh m f nA ℓA ym y₁ g).map Prod.fst := by
    rw [graftFresh_names]
    intro h
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h
    · exact hI (by simp [h])
    · exact hI (by simp [h])
    · exact ymNew (h ▸ hx)
    · exact hI (by simp [h])
    · exact gNew (h ▸ hx)
  exact Macro.keep_replaceRegion m _ _ _ _ x hx hI hF

/-- The ribbons of a state of the sweep of the digon that the sweep may rename or rewrite: the COPY legs and the corner
legs of the two endpoints, the two host ribbons at the ends of the interval, and the outgoing host ribbons and the legs
of its leaves. -/
def digonFrameNames (U V : GraftSide) (uOut vIn : ℕ) (fs : List FringeLeaf) : List ℕ :=
  [U.n,U.ℓ,V.n,V.ℓ,uOut,vIn] ++ fs.flatMap fun f => f.hostOut :: linkLegs f.leg f.links

/-- **The frame of the sweep of the digon** (Lemma 14.9): a ribbon of a state of the sweep outside `digonFrameNames`
keeps its name and its word to the end of the sweep. -/
theorem sweepT_frame (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepStateT m s U V uIn uOut vIn fs base e₀ k X →
      ∀ x ∈ m.2.1.map Prod.fst, x ∉ digonFrameNames U V uOut vIn fs →
        x ∈ (T.sweepT s base e₀ n k fs m U V uIn vIn).2.1.map Prod.fst ∧
          macroWord (T.sweepT s base e₀ n k fs m U V uIn vIn) x = macroWord m x := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _ x hx _; exact ⟨hx,rfl⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St x hx hL
      rcases fs with _ | ⟨f,rest⟩
      · exact ⟨hx,rfl⟩
      have lenRest : rest.length ≤ n := by simpa using len
      have C := St.core
      have new := sweepName_not_mem m base k C.fresh
      have xne : ∀ y, y ∉ m.2.1.map Prod.fst → x ≠ y := fun y hy h => hy (h ▸ hx)
      have inL : ∀ y, y ∈ digonFrameNames U V uOut vIn (f :: rest) → x ≠ y := fun y hy h => hL (h ▸ hy)
      have fR : ∀ y ∈ f.hostOut :: linkLegs f.leg f.links, y ∈ digonFrameNames U V uOut vIn (f :: rest) :=
        fun y hy => List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hy⟩)
      obtain ⟨hin,path⟩ := C.path
      simp only [sweepT]
      split_ifs with hf
      · -- a leaf of the shore of the hub grafted just after the corner of the hub
        have k₁ := T.graftAfter_keep m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
          (sweepName base k 1) U.others x hx (fun h => by
            simp only [List.mem_cons] at h
            rcases h with h | h | h | h
            · exact inL _ (by simp [digonFrameNames]) h
            · exact inL _ (by simp [digonFrameNames]) h
            · exact inL _ (by rw [hin]; simp [digonFrameNames]) h
            · exact inL x (fR _ (List.mem_cons_of_mem _ h)) rfl) (new 0) (new 1)
        have St' := T.sweepStateT_after_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        have r := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' x k₁.1 (fun h => by
          simp only [digonFrameNames,graftNextAfter,List.mem_append,List.mem_cons,List.not_mem_nil,
            or_false] at h
          rcases h with (h | h | h | h | h | h) | h
          · exact inL _ (by simp [digonFrameNames]) h
          · exact inL _ (by simp [digonFrameNames]) h
          · exact inL _ (by simp [digonFrameNames]) h
          · exact inL _ (by simp [digonFrameNames]) h
          · exact inL _ (fR _ List.mem_cons_self) h
          · exact inL _ (by simp [digonFrameNames]) h
          · exact hL (List.mem_append_right _ (by simp only [List.flatMap_cons]; exact List.mem_append_right _ h)))
        exact ⟨r.1,r.2.trans k₁.2⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        -- the graft of a last leaf `g`, from a state whose last leaf is `g`
        have graft : ∀ (m₁ : Macro) (fs₁ : List FringeLeaf) (g : FringeLeaf) (X₁ : List MacroVertex) (uOut₁ : ℕ),
            T.SweepStateT m₁ s U V uIn uOut₁ g.hostOut (fs₁ ++ [g]) base e₀ (k+1) X₁ → g.shore = !s →
            fs₁.length ≤ n → x ∈ m₁.2.1.map Prod.fst → x ∉ digonFrameNames U V uOut₁ g.hostOut (fs₁ ++ [g]) →
            x ∈ (T.sweepT s base e₀ n (k+2) fs₁ (T.graftBefore m₁ (!s) g V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0)
              g.hostIn g.hostOut uIn (sweepName base (k+1) 1) V.others) U
              { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] }
              uIn g.hostIn).2.1.map Prod.fst ∧
            macroWord (T.sweepT s base e₀ n (k+2) fs₁ (T.graftBefore m₁ (!s) g V.ℓ V.n V.y₁ V.y₂
              (sweepName base (k+1) 0) g.hostIn g.hostOut uIn (sweepName base (k+1) 1) V.others) U
              { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn g.hostIn) x =
              macroWord m₁ x := by
          intro m₁ fs₁ g X₁ uOut₁ St₁ hg len₁ hx₁ hL₁
          have new₁ := sweepName_not_mem m₁ base (k+1) St₁.core.fresh
          have inL₁ : ∀ y, y ∈ digonFrameNames U V uOut₁ g.hostOut (fs₁ ++ [g]) → x ≠ y := fun y hy h => hL₁ (h ▸ hy)
          have gR : ∀ y ∈ g.hostOut :: linkLegs g.leg g.links, y ∈ digonFrameNames U V uOut₁ g.hostOut (fs₁ ++ [g]) :=
            fun y hy => List.mem_append_right _ (List.mem_flatMap.mpr
              ⟨g,List.mem_append_right _ List.mem_cons_self,hy⟩)
          have k₁ := T.graft_keep m₁ (!s) g V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0) g.hostIn g.hostOut uIn
            (sweepName base (k+1) 1) V.others x hx₁ (fun h => by
              simp only [List.mem_cons] at h
              rcases h with h | h | h | h
              · exact inL₁ _ (by simp [digonFrameNames]) h
              · exact inL₁ _ (by simp [digonFrameNames]) h
              · exact inL₁ _ (gR _ List.mem_cons_self) h
              · exact inL₁ x (gR _ (List.mem_cons_of_mem _ h)) rfl) (new₁ 0) (new₁ 1)
          have St₂ := T.sweepStateT_graft_next m₁ s U V uIn uOut₁ g.hostOut fs₁ g base e₀ (k+1) X₁ St₁ hg
          have r := ih (k+2) fs₁ _ U _ uIn uOut₁ g.hostIn _ len₁ St₂ x k₁.1 (fun h => by
            simp only [digonFrameNames,graftNext,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
            rcases h with (h | h | h | h | h | h) | h
            · exact inL₁ _ (by simp [digonFrameNames]) h
            · exact inL₁ _ (by simp [digonFrameNames]) h
            · exact inL₁ _ (by simp [digonFrameNames]) h
            · exact inL₁ _ (by simp [digonFrameNames]) h
            · exact inL₁ _ (by simp [digonFrameNames]) h
            · -- the host ribbon before `g`: the start of the path or the outgoing host ribbon of a leaf before `g`
              have pth := ((hostPath_append_single fs₁ g uOut₁ g.hostOut).mp St₁.core.path).1
              rcases hostPath_end fs₁ uOut₁ g.hostIn pth with e | ⟨r,hr,e⟩
              · exact inL₁ _ (by simp [digonFrameNames]) (h.trans e)
              · exact inL₁ _ (List.mem_append_right _ (by
                  simp only [List.flatMap_append]
                  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r,hr,by simp⟩))) (h.trans e)
            · exact hL₁ (List.mem_append_right _ (by
                simp only [List.flatMap_append]; exact List.mem_append_left _ h)))
          exact ⟨r.1,r.2.trans k₁.2⟩
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := path
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepStateT m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X :=
            St.mono T (Nat.le_succ k)
          exact graft m [] f X uOut St₁ hf' (Nat.zero_le _) hx (by simpa using hL)
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          subst hin
          obtain ⟨-,-,-,-,freshNew,ndFresh⟩ := T.sweepEnds_pass_data m (!s) _ _ _ vIn f rest base e₀ k X C hf'
          have names := C.namesIn T
          have ribs : ∀ y ∈ (f :: rest).flatMap leafRibbons, y ∈ m.2.1.map Prod.fst := fun y hy =>
            names y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
          have inOld : ∀ y ∈ (f :: rest).flatMap (fun g => g.hostOut :: linkLegs g.leg g.links), x ≠ y :=
            fun y hy => inL y (List.mem_append_right _ hy)
          have fK : ∀ y ∈ f.hostOut :: linkLegs f.leg f.links,
              y ∈ (f :: rest).flatMap (fun g => g.hostOut :: linkLegs g.leg g.links) := fun y hy =>
            List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hy⟩
          have intK : ∀ y ∈ f.hostOut :: pathInternal rest,
              y ∈ (f :: rest).flatMap (fun g => g.hostOut :: linkLegs g.leg g.links) := by
            intro y hy
            rcases List.mem_cons.mp hy with h | h
            · rw [h]; exact fK _ List.mem_cons_self
            · simp only [List.flatMap_cons,List.mem_append]
              right
              rcases pathInternal_mem rest h with h | h
              · obtain ⟨r,hr,e⟩ := List.mem_map.mp h
                exact List.mem_flatMap.mpr ⟨r,hr,by rw [← e]; exact List.mem_cons_self⟩
              · obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
                exact List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_of_mem _ h⟩
          have fR' : ∀ y ∈ leafRibbons f, y ∈ (f :: rest).flatMap leafRibbons := fun y hy =>
            List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hy⟩
          have rR : ∀ y ∈ rest.flatMap leafRibbons, y ∈ (f :: rest).flatMap leafRibbons := fun y hy => by
            simp only [List.flatMap_cons]; exact List.mem_append_right _ hy
          have intR : ∀ y ∈ f.hostOut :: pathInternal rest, y ∈ (f :: rest).flatMap leafRibbons := by
            intro y hy
            rcases List.mem_cons.mp hy with h | h
            · rw [h]; exact fR' _ (by simp [leafRibbons])
            · exact rR _ ((pathInternal_sublist rest).subset h)
          obtain ⟨-,-,-,kp⟩ := T.passStep_words m C.wf (!s) (sweepPassName base k rest) rest
            (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4)
            (sweepName base k 5) e₀ ndFresh freshNew (fun y hy => ribs y (intR y hy))
            (ribs _ (fR' _ (by simp [leafRibbons,linkEnd_mem])))
            (fun y hy => by
              obtain ⟨g,hg,hy'⟩ := List.mem_flatMap.mp hy
              exact ribs y (rR _ (List.mem_flatMap.mpr ⟨g,hg,leafOld_mem_ribbons g y hy'⟩)))
          have xI : x ∉ f.hostOut :: pathInternal rest := fun h => inOld x (intK x h) rfl
          have xIn₁ : x ∈ (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn
              vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).2.1.map Prod.fst :=
            (mem_names_replaceRegion _ _ _ _ _ x).mpr (Or.inl ⟨hx,xI⟩)
          obtain ⟨-,St₁⟩ := T.sweepStateT_pass_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf' ne mates
          have sp := shift_ribbons_perm (sweepPassName base k rest) f.hostOut f.hostIn rest ne
          have pl : ∀ y ∈ (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
              vIn).hostOut :: linkLegs (passedLeaf rest f (sweepName base k 3) (sweepName base k 4)
              (sweepName base k 5) vIn).leg (passedLeaf rest f (sweepName base k 3) (sweepName base k 4)
              (sweepName base k 5) vIn).links, y = vIn ∨ y ∈ linkLegs f.leg f.links ∨ y = sweepName base k 3 := by
            intro y hy
            simp only [passedLeaf,passLinks,ne,↓reduceIte,linkLegs_append_single,List.mem_cons,
              List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hy ⊢
            tauto
          have r := graft _ (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) _ f.hostIn St₁ hf'
            (by rw [shiftPath_length,List.length_map]; exact lenRest) xIn₁
            (fun h => by
              simp only [digonFrameNames,List.mem_append,List.mem_cons,List.flatMap_append,List.flatMap_cons,
                List.flatMap_nil,List.append_nil,List.not_mem_nil,or_false] at h
              rcases h with (h | h | h | h | h | h) | h | h
              · exact inL _ (by simp [digonFrameNames]) h
              · exact inL _ (by simp [digonFrameNames]) h
              · exact inL _ (by simp [digonFrameNames]) h
              · exact inL _ (by simp [digonFrameNames]) h
              · exact inL _ (by simp [digonFrameNames]) h
              · exact inL _ (by simp [digonFrameNames]) (show x = vIn from h)
              · have h₁ : x ∈ (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).flatMap
                    leafRibbons := by
                  obtain ⟨r,hr,hx'⟩ := List.mem_flatMap.mp h
                  refine List.mem_flatMap.mpr ⟨r,hr,?_⟩
                  rcases List.mem_cons.mp hx' with e | e
                  · rw [e]; simp [leafRibbons]
                  · simp [leafRibbons,e]
                rcases List.mem_cons.mp (sp.subset h₁) with h' | h'
                · exact inOld _ (fK _ List.mem_cons_self) h'
                · rcases List.mem_append.mp h' with h' | h'
                  · exact inOld _ (intK _ (List.mem_cons_of_mem _ h')) rfl
                  · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h'
                    exact new (6 + (rest.flatMap leafOld).idxOf y) hx
              · rcases pl x (List.mem_cons.mpr h) with h' | h' | h'
                · exact inL _ (by simp [digonFrameNames]) h'
                · exact inOld _ (fK _ (List.mem_cons_of_mem _ h')) rfl
                · exact new 3 (h' ▸ hx))
          exact ⟨r.1,r.2.trans (kp x hx xI)⟩

end ReplayTable

end SymPlGH.Record.Direct
