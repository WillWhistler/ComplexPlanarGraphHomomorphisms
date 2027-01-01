module

public import SymPlGH.Even.Direct.Bigon.BigonSweepFrame
public import SymPlGH.Even.Direct.Bigon.BigonSweepEnd

/-!
# The nodes carried along the sweep

See Lemma 14.9. The other nodes of a state of the sweep are carried along the sweep,
renamed as `sweepTrack` computes: a slide at `U` exchanges its fresh host ribbon with the host ribbon read by the bare
corner of `U`, a slide at `V` exchanges it with the host ribbon written by the bare corner of `V`; the junction after a
visit renames nothing and writes a ribbon that no such node reads. A port of such a node
never lies on a ribbon with both ports on the named nodes of the state (`SweepState.xPorts`), so the word at the renamed
port at the end of the sweep is the word at the port at the start (`sweep_trackWord`). On names the renaming is
`sweepTrackName` (`sweepTrack_eq`), a bijection (`sweepTrackName_injective`); it fixes every name that no slide
exchanges (`sweepTrackName_fix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The renaming of names along the sweep, by the recursion of the sweep: a slide at `U` exchanges its fresh name with
the host ribbon read by the bare corner of `U`, a slide at `V` with the host ribbon written by the bare corner of `V`. -/
def sweepTrackName (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → SlideSide → ℕ → ℕ
  | 0, _, _, _, _, x => x
  | _ + 1, _, [], _, _, x => x
  | n + 1, k, f :: rest, U, V, x =>
    if f.shore = s then
      sweepTrackName s base n (k+1) rest { U with y₁ := sweepName base k 0 } V (Equiv.swap (sweepName base k 1) U.bin x)
    else sweepTrackName s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
      U { V with y₂ := sweepName base (k+1) 0 } (Equiv.swap (sweepName base (k+1) 1) V.bout x)

/-- **`sweepTrack` renames the ports by `sweepTrackName`.** -/
theorem sweepTrack_eq (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (v : MacroVertex),
    sweepTrack s base n k fs U V v = renameNode (sweepTrackName s base n k fs U V) v
  | 0, _, _, _, _, v => by
      obtain ⟨l,ps⟩ := v
      simp [sweepTrack,sweepTrackName,renameNode]
  | _ + 1, _, [], _, _, v => by
      obtain ⟨l,ps⟩ := v
      simp [sweepTrack,sweepTrackName,renameNode]
  | n + 1, k, f :: rest, U, V, v => by
      by_cases hf : f.shore = s
      · have e : sweepTrack s base (n+1) k (f :: rest) U V v = sweepTrack s base n (k+1) rest
            { U with y₁ := sweepName base k 0 } V (renameNode (Equiv.swap (sweepName base k 1) U.bin) v) := by
          simp only [sweepTrack,hf,↓reduceIte]
        rw [e,sweepTrack_eq s base n (k+1) rest _ V]
        simp only [renameNode,List.map_map,Function.comp_def,sweepTrackName,hf,↓reduceIte]
      · have e : sweepTrack s base (n+1) k (f :: rest) U V v = sweepTrack s base n (k+2)
            (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
            { V with y₂ := sweepName base (k+1) 0 } (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout) v) := by
          simp only [sweepTrack,hf,↓reduceIte]
        rw [e,sweepTrack_eq s base n (k+2) _ U _]
        simp only [renameNode,List.map_map,Function.comp_def,sweepTrackName,hf,↓reduceIte]

/-- **The renaming along the sweep fixes the names no slide exchanges**: a name other than the fresh host ribbons of
the steps from `k` on, the host ribbon read by the bare corner of `U` and the host ribbon written by the bare corner of
`V`. -/
theorem sweepTrackName_fix (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (x : ℕ),
    (∀ k', k ≤ k' → x ≠ sweepName base k' 1) → x ≠ U.bin → x ≠ V.bout → sweepTrackName s base n k fs U V x = x
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _, _, _, _ => rfl
  | n + 1, k, f :: rest, U, V, x, hk, hU, hV => by
      by_cases hf : f.shore = s
      · simp only [sweepTrackName,hf,↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne (hk k le_rfl) hU]
        exact sweepTrackName_fix s base n (k+1) rest _ V x (fun k' h => hk k' (by omega)) hU hV
      · simp only [sweepTrackName,hf,↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne (hk (k+1) (by omega)) hV]
        exact sweepTrackName_fix s base n (k+2) _ U _ x (fun k' h => hk k' (by omega)) hU hV

/-- **The renaming along the sweep is injective**: it composes exchanges of two names. -/
theorem sweepTrackName_injective (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide),
    Function.Injective (sweepTrackName s base n k fs U V)
  | 0, _, _, _, _ => fun _ _ h => h
  | _ + 1, _, [], _, _ => fun _ _ h => h
  | n + 1, k, f :: rest, U, V => by
      intro x y h
      by_cases hf : f.shore = s
      · simp only [sweepTrackName,hf,↓reduceIte] at h
        exact (Equiv.swap (sweepName base k 1) U.bin).injective
          (sweepTrackName_injective s base n (k+1) rest _ V h)
      · simp only [sweepTrackName,hf,↓reduceIte] at h
        exact (Equiv.swap (sweepName base (k+1) 1) V.bout).injective
          (sweepTrackName_injective s base n (k+2) _ U _ h)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The host output and the internal ribbons of the rest are internal ribbons of the extended path. -/
theorem pathInternal_cons_sub (f : FringeLeaf) (rest : List FringeLeaf) (ne : rest ≠ []) :
    ∀ x ∈ f.hostOut :: pathInternal rest, x ∈ pathInternal (f :: rest) := by
  obtain ⟨g,rest',rfl⟩ := List.exists_cons_of_ne_nil ne
  intro x hx
  simp only [pathInternal,List.mem_cons,List.mem_append] at hx ⊢
  (first | (clear * -; tauto) | tauto)

/-- The port list of the side nodes, written out. -/
alias sideNodes_portList := SymPlGH.Record.Direct.ReplayTable.portList_sideNodes_eq

/-- The port list of the side nodes on the `V` side, written out. -/
alias sideNodesV_portList := SymPlGH.Record.Direct.ReplayTable.portList_sideNodesV_eq

/-- **The other nodes of a state of the sweep touch no ribbon with both ports on the named nodes** (Lemma 14.9): the
COPY legs and strip legs of the two endpoints, the host ribbons of the two corners of the face and the internal
ribbons of the interval. -/
theorem SweepState.xPorts {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) :
    ∀ v ∈ X, ∀ p ∈ v.2, p.1 ∉ [U.n,U.r,U.ℓ,V.n,V.r,V.ℓ,uIn,uOut,vIn] ++ pathInternal fs := by
  intro v hv p hp hJ
  set A := T.sideNodes s U uIn uOut ++ T.sideNodesV (!s) V vIn uIn ++ fs.flatMap (FringeLeaf.nodes T) with hA
  have total : (portList m.2.2).count p.1 = (portList A).count p.1 + (portList X).count p.1 := by
    have := (St.nodes.flatMap_right (fun v : MacroVertex => v.2.map Prod.fst)).count_eq p.1
    simp only [List.flatMap_append,List.count_append] at this
    simp only [portList,hA,List.flatMap_append,List.count_append]
    omega
  have twice : (portList m.2.2).count p.1 = 2 :=
    St.wf.twice p.1 (St.wf.ports v (St.nodes.symm.subset (List.mem_append_right _ hv)) p hp)
  have pos : 1 ≤ (portList X).count p.1 := one_le_count (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩)
  have splitA : (portList A).count p.1 = (portList (T.sideNodes s U uIn uOut)).count p.1 +
      (portList (T.sideNodesV (!s) V vIn uIn)).count p.1 + (portList (fs.flatMap (FringeLeaf.nodes T))).count p.1 := by
    simp only [hA,portList_append,List.count_append]
  rw [T.sideNodes_portList,T.sideNodesV_portList] at splitA
  have two : 2 ≤ (portList A).count p.1 := by
    rw [splitA]
    rcases List.mem_append.mp hJ with hJ | hJ
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hJ
      rcases hJ with h | h | h | h | h | h | h | h | h <;> rw [h]
      · simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,↓reduceIte]; omega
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
          have hv : vIn = uOut := St.path
          have v1 : 1 ≤ (V.n :: (V.others ++ [V.r,V.ℓ,V.y₁,V.n,V.y₂,V.r,V.bin,V.bout,V.ℓ,vIn,uIn])).count uOut :=
            one_le_count (by rw [hv]; simp)
          omega
        · have pp := (List.perm_iff_count.mp (pathNodes_portList T fs uOut vIn St.path hfs)) uOut
          have : 1 ≤ (uOut :: vIn :: (pathInternal fs ++ (pathInternal fs ++ fs.flatMap leafOld))).count uOut :=
            one_le_count List.mem_cons_self
          omega
      · have v1 : 1 ≤ (V.n :: (V.others ++ [V.r,V.ℓ,V.y₁,V.n,V.y₂,V.r,V.bin,V.bout,V.ℓ,vIn,uIn])).count vIn :=
          one_le_count (by simp)
        by_cases hfs : fs = []
        · subst hfs
          have hv : vIn = uOut := St.path
          have u1 : 1 ≤ (U.n :: U.r :: (U.others ++ [U.ℓ,U.y₁,U.n,U.y₂,U.r,U.bin,U.bout,U.ℓ,uIn,uOut])).count vIn :=
            one_le_count (by rw [hv]; simp)
          omega
        · have pp := (List.perm_iff_count.mp (pathNodes_portList T fs uOut vIn St.path hfs)) vIn
          have : 1 ≤ (uOut :: vIn :: (pathInternal fs ++ (pathInternal fs ++ fs.flatMap leafOld))).count vIn :=
            one_le_count (List.mem_cons_of_mem _ List.mem_cons_self)
          omega
    · have hfs : fs ≠ [] := fun h => by subst h; simp [pathInternal] at hJ
      have pp := (List.perm_iff_count.mp (pathNodes_portList T fs uOut vIn St.path hfs)) p.1
      have c1 : 1 ≤ (pathInternal fs).count p.1 := one_le_count hJ
      simp only [List.count_cons,List.count_append] at pp
      omega
  omega

/-- **A slide carries the word at a renamed port** (Lemma 14.9): a ribbon of the drawing outside the internal ribbons
of the region of a slide reads, under the exchange of the fresh host ribbon `b₀` with `bout`, the word it read. -/
theorem slide_trackWord (m : Macro) (R R' : List MacroVertex) (f : FringeLeaf) (nA rB ℓA ym y₂ b₀ hmid g bout x : ℕ)
    (hx : x ∈ m.2.1.map Prod.fst) (hI : x ∉ nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
    (ymNew : ym ∉ m.2.1.map Prod.fst) (b₀New : b₀ ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst) :
    macroWord ((m.replaceRegion R R' (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
      (slideFresh m f nA rB ℓA ym y₂ b₀ hmid g)).rename (Equiv.swap b₀ bout)) (Equiv.swap b₀ bout x) =
      macroWord m x := by
  rw [macroWord_rename_swap,Equiv.swap_apply_self]
  refine macroWord_replaceRegion m R R' _ _ x hI ?_
  rw [slideFresh_names,linkLegs_append_single]
  intro h
  simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h
  · exact hI (by simp [h])
  · exact hI (by simp [h])
  · exact hI (by simp [h])
  · exact ymNew (h ▸ hx)
  · exact b₀New (h ▸ hx)
  · exact hI (by simp [h])
  · exact gNew (h ▸ hx)

/-- The port of a node among the other nodes of a state of the sweep is a ribbon of the drawing. -/
theorem SweepState.xName {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) :
    ∀ v ∈ X, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp =>
  St.wf.ports v (St.nodes.symm.subset (List.mem_append_right _ hv)) p hp

/-- **The word at a renamed port after a slide after the first corner** (Lemma 14.9). -/
theorem sweepState_after_track (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) :
    ∀ v ∈ X, ∀ p ∈ v.2, macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
      f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others)
      (Equiv.swap (sweepName base k 1) U.bin p.1) = macroWord m p.1 := by
  intro v hv p hp
  have new := sweepName_not_mem m base k St.fresh
  have out := St.xPorts T v hv p hp
  have hin : f.hostIn = uOut := St.path.1
  exact slide_trackWord m _ _ f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn (sweepName base k 2)
    U.bin p.1 (St.xName T v hv p hp) (fun h => out (by
      simp only [List.mem_cons] at h
      rcases h with h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · rw [hin] at h; simp [h]
      · exact List.mem_append_right _ (legs_internal (f :: rest) f List.mem_cons_self _ h))) (new 0) (new 1) (new 2)

/-- **The word at a renamed port after a slide before the second corner** (Lemma 14.9). -/
theorem sweepState_before_track (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) :
    ∀ v ∈ X, ∀ p ∈ v.2, macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn
      uIn V.bin V.bout (sweepName base k 1) (sweepName base k 2) V.others) (Equiv.swap (sweepName base k 1) V.bout p.1) =
      macroWord m p.1 := by
  intro v hv p hp
  have new := sweepName_not_mem m base k St.fresh
  have out := St.xPorts T v hv p hp
  exact slide_trackWord m _ _ f V.n V.r V.ℓ (sweepName base k 0) V.y₂ (sweepName base k 1) vIn (sweepName base k 2)
    V.bout p.1 (St.xName T v hv p hp) (fun h => out (by
      simp only [List.mem_cons] at h
      rcases h with h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · exact List.mem_append_right _ (legs_internal (fs ++ [f]) f (List.mem_append_right _ List.mem_cons_self) _ h)))
    (new 0) (new 1) (new 2)

/-- **The word at a port of the other nodes after a pass** (Lemma 14.9). -/
theorem sweepState_pass_track (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ []) :
    ∀ v ∈ X, ∀ p ∈ v.2, macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links)
      f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) p.1 = macroWord m p.1 := by
  intro v hv p hp
  have out := St.xPorts T v hv p hp
  have hin : f.hostIn = uOut := St.path.1
  subst hin
  obtain ⟨-,-,-,-,freshNew,ndFresh⟩ := T.sweepState_pass_data m s U V uIn vIn f rest base e₀ k X St hf
  have names := St.namesIn T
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
  obtain ⟨-,-,-,kp⟩ := T.passStep_words m St.wf (!s) (sweepPassName base k rest) rest
    (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4)
    (sweepName base k 5) e₀ ndFresh freshNew (fun y hy => ribs y (intR y hy))
    (ribs _ (fR _ (by simp [leafRibbons,linkEnd_mem])))
    (fun y hy => by
      obtain ⟨g,hg,hy'⟩ := List.mem_flatMap.mp hy
      exact ribs y (rR _ (List.mem_flatMap.mpr ⟨g,hg,leafOld_mem_ribbons g y hy'⟩)))
  exact kp p.1 (St.xName T v hv p hp) fun h =>
    out (List.mem_append_right _ (pathInternal_cons_sub f rest ne _ h))

/-- **The words at the ports of the other nodes are carried along the sweep** (Lemma 14.9): at the end of the sweep the
renamed port of a node of the other nodes reads the word its port read in the state. -/
theorem sweep_trackWord (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      ∀ v ∈ X, ∀ p ∈ v.2, macroWord (T.sweep s base e₀ n k fs m U V uIn vIn) (sweepTrackName s base n k fs U V p.1) =
        macroWord m p.1 := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _ v _ p _; rfl
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St v hv p hp
      rcases fs with _ | ⟨f,rest⟩
      · rfl
      have lenRest : rest.length ≤ n := by simpa using len
      simp only [sweep,sweepTrackName]
      split_ifs with hf
      · have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        have r := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
          (renameNode (Equiv.swap (sweepName base k 1) U.bin) v)
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
          (Equiv.swap (sweepName base k 1) U.bin p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
        have xIn := (T.sweepState_after_next m s U V uIn uOut vIn f rest base e₀ k X St hf).xName T _
          (List.mem_append_left _ (List.mem_map_of_mem hv)) (Equiv.swap (sweepName base k 1) U.bin p.1,p.2)
          (List.mem_map.mpr ⟨p,hp,rfl⟩)
        have new := T.sweepCore_afterJ_new m s U _ _ _ uIn uOut vIn f rest base e₀ k X (St.toCore T)
        have jw := Macro.junctionAfter_word (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) (T.strip f.shore)
          (linkEnd f.leg f.links) U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 3) e₀
          (Equiv.swap (sweepName base k 1) U.bin p.1) fun e => new (by rw [← e]; exact xIn)
        exact r.trans (jw.trans (T.sweepState_after_track m s U V uIn uOut vIn f rest base e₀ k X St v hv p hp))
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        by_cases ne : rest = []
        · subst ne
          have hv' : vIn = f.hostOut := St.path.2
          subst hv'
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepState m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          have yoNew := sweepName_not_mem m base k St.fresh 0
          have St₂ := T.sweepState_beforeJ_next m s U V uIn uOut f.hostOut [] f base e₀ k X St₁ hf' yoNew
          have r := ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂
            (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout) v)
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
            (Equiv.swap (sweepName base (k+1) 1) V.bout p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
          have xIn := (T.sweepState_before_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf').xName T _
            (List.mem_append_left _ (List.mem_map_of_mem hv)) (Equiv.swap (sweepName base (k+1) 1) V.bout p.1,p.2)
            (List.mem_map.mpr ⟨p,hp,rfl⟩)
          have new := T.sweepState_beforeJ_new m s U V uIn uOut f.hostOut [] f base e₀ k X St₁ yoNew
          have jw := Macro.junctionAfter_word (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂
            (sweepName base (k+1) 0) f.hostIn f.hostOut uIn V.bin V.bout (sweepName base (k+1) 1)
            (sweepName base (k+1) 2) V.others) (T.strip f.shore) (linkEnd f.leg f.links) (sweepName base (k+1) 0) V.y₂
            (sweepName base (k+1) 2) (sweepName base k 0) e₀ (Equiv.swap (sweepName base (k+1) 1) V.bout p.1)
            fun e => new (by rw [← e]; exact xIn)
          exact r.trans (jw.trans
            (T.sweepState_before_track m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ v hv p hp))
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have hu : f.hostIn = uOut := St.path.1
          have St₁ := T.sweepState_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have yoNew := T.sweepState_pass_yoNew m s U V uIn uOut vIn f rest base e₀ k X St
          rw [p0] at yoNew
          have St₂ := T.sweepState_beforeJ_next _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ hf' yoNew
          have hv₁ : v ∈ X ++ [bundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 5) (pathCrossings rest),
              unbundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 4) (sweepPassName base k rest)
                (pathCrossings rest)] := List.mem_append_left _ hv
          have r := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by rw [shiftPath_length,List.length_map]; exact lenRest) St₂
            (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout) v)
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hv₁)))
            (Equiv.swap (sweepName base (k+1) 1) V.bout p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
          have xIn := (T.sweepState_before_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf').xName T _
            (List.mem_append_left _ (List.mem_map_of_mem hv₁)) (Equiv.swap (sweepName base (k+1) 1) V.bout p.1,p.2)
            (List.mem_map.mpr ⟨p,hp,rfl⟩)
          have new := T.sweepState_beforeJ_new _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ yoNew
          refine r.trans ((Macro.junctionAfter_word _ _ _ _ _ _ _ _ _ ?_).trans ((T.sweepState_before_track _ s U V uIn
            f.hostIn vIn _ _ base e₀ (k+1) _ St₁ v hv₁ p hp).trans ?_))
          · exact fun e => new (by rw [← e]; exact xIn)
          · exact T.sweepState_pass_track m s U V uIn uOut vIn f rest base e₀ k X St hf' ne v hv p hp

end ReplayTable

end SymPlGH.Record.Direct
