module

public import SymPlGH.Even.Direct.Leaf.LeafPetalGraft
public import SymPlGH.Even.Direct.Bigon.BigonTrack

/-!
# The nodes carried along the sweep of the black leaf petal

See Lemma 14.9. The other nodes of a state of the sweep of the black leaf petal are
carried along the sweep, renamed as `sweepTrack2` computes: a slide at the hub exchanges its fresh host ribbon with the
host ribbon read by the bare corner of the hub; the junction after its visit, a pass and a graft rename nothing. A port of
such a node never lies on a
ribbon with both ports on the named nodes of the state (`SweepState2.xPorts`), so the word at the renamed port at the
end of the sweep is the word at the port at the start (`sweep2_trackWord`); the sweep ends in the state with an empty
interval on the sides computed by `sweepEnd2` (`sweep2_end`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A node of the other nodes of a state of the sweep of the black leaf petal at the end of the sweep: a slide at the hub
renames it through the swap of its fresh name with the host ribbon read by the bare corner of the hub. -/
def sweepTrack2 (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → GraftSide → MacroVertex → MacroVertex
  | 0, _, _, _, _, v => v
  | _ + 1, _, [], _, _, v => v
  | n + 1, k, f :: rest, U, V, v =>
    if f.shore = s then
      sweepTrack2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V
        (renameNode (Equiv.swap (sweepName base k 1) U.bin) v)
    else sweepTrack2 s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
      U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } v

/-- **`sweepTrack2` renames the ports by `sweepTrackName2`.** -/
theorem sweepTrack2_eq (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (v : MacroVertex), sweepTrack2 s base n k fs U V v = renameNode (sweepTrackName2 s base n k fs U V) v
  | 0, _, _, _, _, v => by
      obtain ⟨l,ps⟩ := v
      simp [sweepTrack2,sweepTrackName2,renameNode]
  | _ + 1, _, [], _, _, v => by
      obtain ⟨l,ps⟩ := v
      simp [sweepTrack2,sweepTrackName2,renameNode]
  | n + 1, k, f :: rest, U, V, v => by
      by_cases hf : f.shore = s
      · have e : sweepTrack2 s base (n+1) k (f :: rest) U V v = sweepTrack2 s base n (k+1) rest
            { U with y₁ := sweepName base k 0 } V (renameNode (Equiv.swap (sweepName base k 1) U.bin) v) := by
          simp only [sweepTrack2,hf,↓reduceIte]
        rw [e,sweepTrack2_eq s base n (k+1) rest _ V]
        simp only [renameNode,List.map_map,Function.comp_def,sweepTrackName2,hf,↓reduceIte]
      · have e : sweepTrack2 s base (n+1) k (f :: rest) U V v = sweepTrack2 s base n (k+2)
            (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
            { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } v := by
          simp only [sweepTrack2,hf,↓reduceIte]
        rw [e,sweepTrack2_eq s base n (k+2) _ U _]
        simp only [sweepTrackName2,hf,↓reduceIte]

/-- **The renaming along the sweep of the black leaf petal fixes the names no slide exchanges**: a name other than the
fresh host ribbons of the steps from `k` on and the host ribbon read by the bare corner of the hub. -/
theorem sweepTrackName2_fix (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (x : ℕ), (∀ k', k ≤ k' → x ≠ sweepName base k' 1) → x ≠ U.bin → sweepTrackName2 s base n k fs U V x = x
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _, _, _ => rfl
  | n + 1, k, f :: rest, U, V, x, hk, hU => by
      by_cases hf : f.shore = s
      · simp only [sweepTrackName2,hf,↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne (hk k le_rfl) hU]
        exact sweepTrackName2_fix s base n (k+1) rest _ V x (fun k' h => hk k' (by omega)) hU
      · simp only [sweepTrackName2,hf,↓reduceIte]
        exact sweepTrackName2_fix s base n (k+2) _ U _ x (fun k' h => hk k' (by omega)) hU

/-- **The renaming along the sweep of the black leaf petal is injective**: it composes exchanges of two names. -/
theorem sweepTrackName2_injective (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide)
    (V : GraftSide), Function.Injective (sweepTrackName2 s base n k fs U V)
  | 0, _, _, _, _ => fun _ _ h => h
  | _ + 1, _, [], _, _ => fun _ _ h => h
  | n + 1, k, f :: rest, U, V => by
      intro x y h
      by_cases hf : f.shore = s
      · simp only [sweepTrackName2,hf,↓reduceIte] at h
        exact (Equiv.swap (sweepName base k 1) U.bin).injective
          (sweepTrackName2_injective s base n (k+1) rest _ V h)
      · simp only [sweepTrackName2,hf,↓reduceIte] at h
        exact sweepTrackName2_injective s base n (k+2) _ U _ h

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The other nodes of a state of the sweep of the black leaf petal touch no ribbon with both ports on the named
nodes** (Lemma 14.9). -/
theorem SweepState2.xPorts {m : Macro} {s : Bool} {U : SlideSide} {V : GraftSide} {uIn uOut vIn : ℕ}
    {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X) :
    ∀ v ∈ X, ∀ p ∈ v.2, p.1 ∉ [U.n,U.r,U.ℓ,V.n,V.ℓ,uIn,uOut,vIn] ++ pathInternal fs := by
  intro v hv p hp hJ
  have C := St.core
  set A := T.sideNodes s U uIn uOut ++ T.graftSideNodes (!s) V vIn uIn ++ fs.flatMap (FringeLeaf.nodes T) with hA
  have total : (portList m.2.2).count p.1 = (portList A).count p.1 + (portList X).count p.1 := by
    have := (C.nodes.flatMap_right (fun v : MacroVertex => v.2.map Prod.fst)).count_eq p.1
    simp only [List.flatMap_append,List.count_append] at this
    simp only [portList,hA,List.flatMap_append,List.count_append]
    omega
  have twice : (portList m.2.2).count p.1 = 2 :=
    C.wf.twice p.1 (C.wf.ports v (C.nodes.symm.subset (List.mem_append_right _ hv)) p hp)
  have pos : 1 ≤ (portList X).count p.1 := one_le_count (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩)
  have splitA : (portList A).count p.1 = (portList (T.sideNodes s U uIn uOut)).count p.1 +
      (portList (T.graftSideNodes (!s) V vIn uIn)).count p.1 +
        (portList (fs.flatMap (FringeLeaf.nodes T))).count p.1 := by
    simp only [hA,portList_append,List.count_append]
  rw [T.sideNodes_portList,T.portList_graftSideNodes] at splitA
  have two : 2 ≤ (portList A).count p.1 := by
    rw [splitA]
    rcases List.mem_append.mp hJ with hJ | hJ
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hJ
      rcases hJ with h | h | h | h | h | h | h | h <;> rw [h]
      · simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,↓reduceIte]; omega
      · simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,↓reduceIte]; omega
      · simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,↓reduceIte]; omega
      · simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,↓reduceIte]; omega
      · simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,↓reduceIte]; omega
      · simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,↓reduceIte]; omega
      · have u1 : 1 ≤ (U.n :: U.r :: (U.others ++ [U.ℓ,U.y₁,U.n,U.y₂,U.r,U.bin,U.bout,U.ℓ,uIn,uOut])).count uOut :=
          one_le_count (by simp)
        by_cases hfs : fs = []
        · subst hfs
          have hv : vIn = uOut := C.path
          have v1 : 1 ≤ (V.n :: (V.others ++ [V.ℓ,V.y₁,V.n,V.y₂,V.ℓ,vIn,uIn])).count uOut :=
            one_le_count (by rw [hv]; simp)
          omega
        · have pp := (List.perm_iff_count.mp (pathNodes_portList T fs uOut vIn C.path hfs)) uOut
          have : 1 ≤ (uOut :: vIn :: (pathInternal fs ++ (pathInternal fs ++ fs.flatMap leafOld))).count uOut :=
            one_le_count List.mem_cons_self
          omega
      · have v1 : 1 ≤ (V.n :: (V.others ++ [V.ℓ,V.y₁,V.n,V.y₂,V.ℓ,vIn,uIn])).count vIn :=
          one_le_count (by simp)
        by_cases hfs : fs = []
        · subst hfs
          have hv : vIn = uOut := C.path
          have u1 : 1 ≤ (U.n :: U.r :: (U.others ++ [U.ℓ,U.y₁,U.n,U.y₂,U.r,U.bin,U.bout,U.ℓ,uIn,uOut])).count vIn :=
            one_le_count (by rw [hv]; simp)
          omega
        · have pp := (List.perm_iff_count.mp (pathNodes_portList T fs uOut vIn C.path hfs)) vIn
          have : 1 ≤ (uOut :: vIn :: (pathInternal fs ++ (pathInternal fs ++ fs.flatMap leafOld))).count vIn :=
            one_le_count (List.mem_cons_of_mem _ List.mem_cons_self)
          omega
    · have hfs : fs ≠ [] := fun h => by subst h; simp [pathInternal] at hJ
      have pp := (List.perm_iff_count.mp (pathNodes_portList T fs uOut vIn C.path hfs)) p.1
      have c1 : 1 ≤ (pathInternal fs).count p.1 := one_le_count hJ
      simp only [List.count_cons,List.count_append] at pp
      omega
  omega

/-- The port of a node among the other nodes of a state of the sweep of the black leaf petal is a ribbon of the
drawing. -/
theorem SweepState2.xName {m : Macro} {s : Bool} {U : SlideSide} {V : GraftSide} {uIn uOut vIn : ℕ}
    {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X) :
    ∀ v ∈ X, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp =>
  St.core.wf.ports v (St.core.nodes.symm.subset (List.mem_append_right _ hv)) p hp

/-- **The word at a renamed port after a slide at the hub** (Lemma 14.9). -/
theorem sweepState2_after_track (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (f :: rest) base e₀ k X) :
    ∀ v ∈ X, ∀ p ∈ v.2, macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
      f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others)
      (Equiv.swap (sweepName base k 1) U.bin p.1) = macroWord m p.1 := by
  intro v hv p hp
  have new := sweepName_not_mem m base k St.core.fresh
  have out := St.xPorts T v hv p hp
  have hin : f.hostIn = uOut := St.core.path.1
  exact slide_trackWord m _ _ f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn
    (sweepName base k 2) U.bin p.1 (St.xName T v hv p hp) (fun h => out (by
      simp only [List.mem_cons] at h
      rcases h with h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · rw [hin] at h; simp [h]
      · exact List.mem_append_right _ (legs_internal (f :: rest) f List.mem_cons_self _ h))) (new 0) (new 1) (new 2)

/-- **The word at a port of the other nodes after a pass** (Lemma 14.9). -/
theorem sweepState2_pass_track (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ []) :
    ∀ v ∈ X, ∀ p ∈ v.2, macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links)
      f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) p.1 = macroWord m p.1 := by
  intro v hv p hp
  have C := St.core
  have out := St.xPorts T v hv p hp
  have hin : f.hostIn = uOut := C.path.1
  subst hin
  obtain ⟨-,-,-,-,freshNew,ndFresh⟩ := T.sweepCore_pass_data m s U _ _ _ uIn vIn f rest base e₀ k X C hf
  have names := C.namesIn T
  have ribs : ∀ y ∈ (f :: rest).flatMap leafRibbons, y ∈ m.2.1.map Prod.fst := fun y hy =>
    names y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  have fR : ∀ y ∈ leafRibbons f, y ∈ (f :: rest).flatMap leafRibbons := fun y hy =>
    List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hy⟩
  have rR : ∀ y ∈ rest.flatMap leafRibbons, y ∈ (f :: rest).flatMap leafRibbons := fun y hy => by
    simp only [List.flatMap_cons]; exact List.mem_append_right _ hy
  have intR : ∀ y ∈ f.hostOut :: pathInternal rest, y ∈ (f :: rest).flatMap leafRibbons := by
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · rw [h]; exact fR _ (by simp [leafRibbons])
    · exact rR _ ((pathInternal_sublist rest).subset h)
  obtain ⟨-,-,-,kp⟩ := T.passStep_words m C.wf (!s) (sweepPassName base k rest) rest
    (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4)
    (sweepName base k 5) e₀ ndFresh freshNew (fun y hy => ribs y (intR y hy))
    (ribs _ (fR _ (by simp [leafRibbons,linkEnd_mem])))
    (fun y hy => by
      obtain ⟨g,hg,hy'⟩ := List.mem_flatMap.mp hy
      exact ribs y (rR _ (List.mem_flatMap.mpr ⟨g,hg,leafOld_mem_ribbons g y hy'⟩)))
  exact kp p.1 (St.xName T v hv p hp) fun h =>
    out (List.mem_append_right _ (pathInternal_cons_sub f rest ne _ h))

/-- **The word at a port of the other nodes after a graft** (Lemma 14.9): the graft renames nothing. -/
theorem sweepState2_graft_track (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) :
    ∀ v ∈ X, ∀ p ∈ v.2, macroWord (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn
      (sweepName base k 1) V.others) p.1 = macroWord m p.1 := by
  intro v hv p hp
  have C := St.core
  have hv' := ((hostPath_append_single fs f uOut vIn).mp C.path).2
  subst hv'
  have new := sweepName_not_mem m base k C.fresh
  have out := St.xPorts T v hv p hp
  have pn := St.xName T v hv p hp
  have hI : p.1 ∉ V.n :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h | h | h
    · exact out (by simp [h])
    · exact out (by simp [h])
    · exact out (by simp [h])
    · exact out (List.mem_append_right _ (legs_internal (fs ++ [f]) f (List.mem_append_right _ List.mem_cons_self) _ h))
  show macroWord (m.replaceRegion _ _ (V.n :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links)
    (graftFresh m f V.n V.ℓ (sweepName base k 0) V.y₂ (sweepName base k 1))) p.1 = _
  refine macroWord_replaceRegion m _ _ _ _ p.1 hI ?_
  rw [graftFresh_names]
  intro h
  simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h
  · exact hI (by simp [h])
  · exact hI (by simp [h])
  · exact new 0 (h ▸ pn)
  · exact hI (by simp [h])
  · exact new 1 (h ▸ pn)

/-- **The end of the sweep of the black leaf petal** (Lemma 14.9): the sweep of the interval of a
state ends in the state
of the sweep with an empty interval on the sides computed by `sweepEnd2`, its fresh names below the step `k + 2n`, and
every other node is carried, renamed by `sweepTrack2`. -/
theorem sweep2_end (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      ∃ X' : List MacroVertex, T.SweepState2 (T.sweep2 s base e₀ n k fs m U V uIn vIn) s
        (sweepEnd2 s base n k fs U V vIn).1 (sweepEnd2 s base n k fs U V vIn).2.1 uIn
        (sweepEnd2 s base n k fs U V vIn).2.2 (sweepEnd2 s base n k fs U V vIn).2.2 [] base e₀ (k + 2 * n) X' ∧
        ∀ v ∈ X, sweepTrack2 s base n k fs U V v ∈ X' := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X len St
      have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have hv : vIn = uOut := St.core.path
      subst hv
      exact ⟨X,St.mono T (by omega),fun v hv => hv⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · have hv : vIn = uOut := St.core.path
        subst hv
        exact ⟨X,St.mono T (by omega),fun v hv => hv⟩
      have lenRest : rest.length ≤ n := by simpa using len
      simp only [sweep2,sweepEnd2,sweepTrack2]
      split_ifs with hf
      · have St' := T.sweepState2_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨X',St'',tr⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
        exact ⟨X',St''.mono T (by omega),fun v hv => tr _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem hv)))⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.core.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepState2 m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          have St₂ := T.sweepState2_graft_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          obtain ⟨X',St'',tr⟩ := ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂
          exact ⟨X',St''.mono T (by omega),fun v hv => tr _ (List.mem_append_left _ hv)⟩
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have St₁ := T.sweepState2_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf'
          obtain ⟨X',St'',tr⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          exact ⟨X',St''.mono T (by omega),fun v hv => tr _ (List.mem_append_left _ (List.mem_append_left _ hv))⟩

/-- A ribbon outside the region of a graft, other than the two created ones, keeps its name and its word. -/
theorem graft_keep (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (x : ℕ) (hx : x ∈ m.2.1.map Prod.fst) (hI : x ∉ nA :: ℓA :: hmid :: linkLegs f.leg f.links)
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst) :
    x ∈ (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others).2.1.map Prod.fst ∧
      macroWord (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) x = macroWord m x := by
  have hF : x ∉ (graftFresh m f nA ℓA ym y₂ g).map Prod.fst := by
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

/-- **The finer frame of the sweep of the black leaf petal** (Lemma 14.9): a ribbon of a state of the sweep outside its
named ribbons other than the second wire of the strip of the leaf keeps its name and its word to the end of the sweep;
a graft cuts that wire into a fresh piece and keeps its word. -/
theorem sweep2_frameY (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      ∀ x ∈ m.2.1.map Prod.fst, x ∉ coreNames U [V.n,V.ℓ,V.y₁] uIn ++ (uOut :: fs.flatMap leafRibbons) →
        x ∈ (T.sweep2 s base e₀ n k fs m U V uIn vIn).2.1.map Prod.fst ∧
          macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn) x = macroWord m x := by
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
      have inL : ∀ y, y ∈ coreNames U [V.n,V.ℓ,V.y₁] uIn ++ (uOut :: (f :: rest).flatMap leafRibbons) → x ≠ y :=
        fun y hy h => hL (h ▸ hy)
      obtain ⟨hin,path⟩ := C.path
      simp only [sweep2]
      split_ifs with hf
      · -- a slide at the hub
        have k₁ := slide_keep m (T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others)
          (T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
            (sweepName base k 1) (sweepName base k 2) U.others) f U.n U.r U.ℓ (sweepName base k 0) U.y₁
          (sweepName base k 1) f.hostIn (sweepName base k 2) U.bin x hx (fun h => by
            simp only [List.mem_cons] at h
            rcases h with h | h | h | h | h
            · exact inL _ (by simp [coreNames]) h
            · exact inL _ (by simp [coreNames]) h
            · exact inL _ (by simp [coreNames]) h
            · exact inL _ (by rw [hin]; simp) h
            · exact inL x (by simp [leafRibbons,h]) rfl) (new 0) (new 1) (new 2) (inL _ (by simp [coreNames]))
        have jk := Macro.junctionAfter_keep (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) (T.strip f.shore)
          (linkEnd f.leg f.links) U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 3) e₀ x k₁.1
          (T.sweepCore_afterJ_new m s U _ _ _ uIn uOut vIn f rest base e₀ k X C)
        have St' := T.sweepState2_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        have cnt : ∀ y, (coreNames { U with y₁ := sweepName base k 0 } [V.n,V.ℓ,V.y₁] uIn ++
            (f.hostOut :: rest.flatMap leafRibbons)).count y ≤
            (sweepName base k 0 :: (coreNames U [V.n,V.ℓ,V.y₁] uIn ++
              (uOut :: (f :: rest).flatMap leafRibbons))).count y :=
          fun y => by
            simp only [coreNames,leafRibbons,List.flatMap_cons,List.count_cons,List.count_append,
              List.count_nil]
            omega
        have r := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' x jk.1 (fun h => by
          rcases List.mem_cons.mp (mem_of_count_le cnt x h) with h | h
          · exact xne _ (new 0) h
          · exact hL h)
        exact ⟨r.1,r.2.trans (jk.2.trans k₁.2)⟩
      · have hf' : f.shore = !s := Bool.eq_not_iff.mpr hf
        -- the graft of a last leaf `g`, from a state whose last leaf is `g`
        have graft : ∀ (m₁ : Macro) (fs₁ : List FringeLeaf) (g : FringeLeaf) (X₁ : List MacroVertex) (uOut₁ : ℕ),
            T.SweepState2 m₁ s U V uIn uOut₁ g.hostOut (fs₁ ++ [g]) base e₀ (k+1) X₁ → g.shore = !s →
            fs₁.length ≤ n → x ∈ m₁.2.1.map Prod.fst →
            x ∉ coreNames U [V.n,V.ℓ,V.y₁] uIn ++ (uOut₁ :: (fs₁ ++ [g]).flatMap leafRibbons) →
            x ∈ (T.sweep2 s base e₀ n (k+2) fs₁ (T.graftBefore m₁ (!s) g V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0)
              g.hostIn g.hostOut uIn (sweepName base (k+1) 1) V.others) U
              { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] }
              uIn g.hostIn).2.1.map Prod.fst ∧
            macroWord (T.sweep2 s base e₀ n (k+2) fs₁ (T.graftBefore m₁ (!s) g V.ℓ V.n V.y₁ V.y₂
              (sweepName base (k+1) 0) g.hostIn g.hostOut uIn (sweepName base (k+1) 1) V.others) U
              { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn g.hostIn) x =
              macroWord m₁ x := by
          intro m₁ fs₁ g X₁ uOut₁ St₁ hg len₁ hx₁ hL₁
          have new₁ := sweepName_not_mem m₁ base (k+1) St₁.core.fresh
          have inL₁ : ∀ y, y ∈ coreNames U [V.n,V.ℓ,V.y₁] uIn ++ (uOut₁ :: (fs₁ ++ [g]).flatMap leafRibbons) →
              x ≠ y := fun y hy h => hL₁ (h ▸ hy)
          have gR : ∀ y ∈ leafRibbons g, y ∈ coreNames U [V.n,V.ℓ,V.y₁] uIn ++
              (uOut₁ :: (fs₁ ++ [g]).flatMap leafRibbons) :=
            fun y hy => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
              ⟨g,List.mem_append_right _ List.mem_cons_self,hy⟩))
          have k₁ := T.graft_keep m₁ (!s) g V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0) g.hostIn g.hostOut uIn
            (sweepName base (k+1) 1) V.others x hx₁ (fun h => by
              simp only [List.mem_cons] at h
              rcases h with h | h | h | h
              · exact inL₁ _ (by simp [coreNames]) h
              · exact inL₁ _ (by simp [coreNames]) h
              · exact inL₁ _ (gR _ (by simp [leafRibbons])) h
              · exact inL₁ x (gR _ (by simp [leafRibbons,h])) rfl) (new₁ 0) (new₁ 1)
          have St₂ := T.sweepState2_graft_next m₁ s U V uIn uOut₁ g.hostOut fs₁ g base e₀ (k+1) X₁ St₁ hg
          have cnt : ∀ y, (coreNames U [(graftNext V base (k+1)).n,(graftNext V base (k+1)).ℓ,
              (graftNext V base (k+1)).y₁] uIn ++ (uOut₁ :: fs₁.flatMap leafRibbons)).count y ≤
              (coreNames U [V.n,V.ℓ,V.y₁] uIn ++ (uOut₁ :: (fs₁ ++ [g]).flatMap leafRibbons)).count y := fun y => by
            simp only [coreNames,graftNext,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
              List.append_nil,List.count_cons,List.count_append,List.count_nil]
            omega
          have r := ih (k+2) fs₁ _ U _ uIn uOut₁ g.hostIn _ len₁ St₂ x k₁.1 (fun h => hL₁ (mem_of_count_le cnt x h))
          exact ⟨r.1,r.2.trans k₁.2⟩
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := path
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepState2 m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          exact graft m [] f X uOut St₁ hf' (Nat.zero_le _) hx (by simpa using hL)
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          subst hin
          obtain ⟨-,-,-,-,freshNew,ndFresh⟩ := T.sweepCore_pass_data m s U _ _ _ uIn vIn f rest base e₀ k X C hf'
          have names := C.namesIn T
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
          obtain ⟨-,-,-,kp⟩ := T.passStep_words m C.wf (!s) (sweepPassName base k rest) rest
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
          have St₁ := T.sweepState2_pass_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf' ne mates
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
          have r := graft _ (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) _ f.hostIn St₁ hf'
            (by rw [shiftPath_length,List.length_map]; exact lenRest) xIn₁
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


/-- **The frame of the sweep of the black leaf petal** (Lemma 14.9): a ribbon of a state of the sweep outside its named
ribbons keeps its name and its word to the end of the sweep. -/
theorem sweep2_frame (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      ∀ x ∈ m.2.1.map Prod.fst, x ∉ coreNames U (graftNames V) uIn ++ (uOut :: fs.flatMap leafRibbons) →
        x ∈ (T.sweep2 s base e₀ n k fs m U V uIn vIn).2.1.map Prod.fst ∧
          macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn) x = macroWord m x :=
  fun n k fs m U V uIn uOut vIn X len St x hx hL =>
    T.sweep2_frameY s base e₀ mates n k fs m U V uIn uOut vIn X len St x hx fun h => hL (by
      rcases List.mem_append.mp h with h | h
      · refine List.mem_append_left _ ?_
        simp only [coreNames, graftNames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        (first | (clear * -; tauto) | tauto)
      · exact List.mem_append_right _ h)

/-- **The words at the ports of the other nodes are carried along the sweep of the black leaf petal** (Lemma 14.9). -/
theorem sweep2_trackWord (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      ∀ v ∈ X, ∀ p ∈ v.2, macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn) (sweepTrackName2 s base n k fs U V p.1) =
        macroWord m p.1 := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _ v _ p _; rfl
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St v hv p hp
      rcases fs with _ | ⟨f,rest⟩
      · rfl
      have lenRest : rest.length ≤ n := by simpa using len
      simp only [sweep2,sweepTrackName2]
      split_ifs with hf
      · have St' := T.sweepState2_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        have r := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
          (renameNode (Equiv.swap (sweepName base k 1) U.bin) v)
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
          (Equiv.swap (sweepName base k 1) U.bin p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
        have xIn := (T.sweepState2_after_next m s U V uIn uOut vIn f rest base e₀ k X St hf).xName T _
          (List.mem_append_left _ (List.mem_map_of_mem hv)) (Equiv.swap (sweepName base k 1) U.bin p.1,p.2)
          (List.mem_map.mpr ⟨p,hp,rfl⟩)
        have new := T.sweepCore_afterJ_new m s U _ _ _ uIn uOut vIn f rest base e₀ k X St.core
        have jw := Macro.junctionAfter_word (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) (T.strip f.shore)
          (linkEnd f.leg f.links) U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 3) e₀
          (Equiv.swap (sweepName base k 1) U.bin p.1) fun e => new (by rw [← e]; exact xIn)
        exact r.trans (jw.trans (T.sweepState2_after_track m s U V uIn uOut vIn f rest base e₀ k X St v hv p hp))
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        by_cases ne : rest = []
        · subst ne
          have hv' : vIn = f.hostOut := St.core.path.2
          subst hv'
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepState2 m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          have St₂ := T.sweepState2_graft_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          have r := ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂ v (List.mem_append_left _ hv) p hp
          exact r.trans (T.sweepState2_graft_track m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ v hv p hp)
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have St₁ := T.sweepState2_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf'
          have hv₁ : v ∈ X ++ [bundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 5) (pathCrossings rest),
              unbundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 4) (sweepPassName base k rest)
                (pathCrossings rest)] := List.mem_append_left _ hv
          have r := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by rw [shiftPath_length,List.length_map]; exact lenRest) St₂
            v (List.mem_append_left _ hv₁) p hp
          refine r.trans ((T.sweepState2_graft_track _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ v hv₁ p hp).trans ?_)
          exact T.sweepState2_pass_track m s U V uIn uOut vIn f rest base e₀ k X St hf' ne v hv p hp

end ReplayTable

end SymPlGH.Record.Direct
