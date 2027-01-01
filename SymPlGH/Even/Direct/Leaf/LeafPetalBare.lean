module

public import SymPlGH.Even.Direct.Leaf.LeafPetalWrite
public import SymPlGH.Even.Direct.Leaf.LeafPetalDelete

/-!
# The black leaf petal without grafts

See Lemma 14.9. When no fringe leaf of the shore of the leaf lies on the black
petal, every leaf of the interval slides to the hub and the endpoint of degree two receives no graft. Its one-leg COPY
node with its strip and its corner is the host identity (`mergeStem_spec`): the host ribbon written by the corner of
`d` is merged into the one it reads. The corner of `e` then reads the host ribbon it writes; with the stem of the hub
cleared it is deleted with its COPY leg (`macroDenote_deleteLoop`, the trace of a corner projector is one), and the
root tree of the leaf leaves no node (`closeBare`, `tag2WriteBare`, `tag2WriteBare_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **Without a leaf of the other shore the sweep grafts nothing**: the endpoint of degree two at the end of the sweep
is the one at the start. -/
theorem sweepEnd2_bare (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (vIn : ℕ), (∀ f ∈ fs, f.shore = s) → (sweepEnd2 s base n k fs U V vIn).2.1 = V
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _, _ => rfl
  | n + 1, k, f :: rest, U, V, vIn, h => by
      simp only [sweepEnd2,h f List.mem_cons_self,↓reduceIte]
      exact sweepEnd2_bare s base n (k+1) rest _ V vIn fun g hg => h g (List.mem_cons_of_mem _ hg)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The closing of the black leaf petal without grafts** (Lemma 14.9): the endpoint of degree two (its one-leg COPY
node, its strip and its corner) is merged into the host identity, the stem of the hub is cleared onto its other legs
and the corner of `e`, which then reads the host ribbon it writes, is deleted with its COPY leg. -/
def closeBare (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) : Macro :=
  T.deleteLoop (T.clearOpt (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
      (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]))
      s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base k (U.r :: U.others) 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (U.r :: U.others) 0)) e₀)
    s U.ℓ w ((clearChain base k (U.r :: U.others) 0).map (·.2.1))

/-- **The closing of the black leaf petal without grafts, on the drawing** (Lemma 14.9): from a state of the sweep with
an empty interval and no grafted decoder, the closed drawing has the value of the state and is well formed; it holds the
bare corner of the hub, the other nodes renamed by the merge, the nodes of the clearing and the COPY node on the new
legs
of the hub; a ribbon other than the merged ones and the legs of the face keeps its name and its word; the closing is a
typed step. -/
theorem closeBare_spec (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (hq : (T.q : K) ≠ 0)
    (ndOU : (U.r :: U.others).Nodup) (bare : V.others = [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)]) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.closeBare m s U V uIn w base k e₀) ∧
      (T.closeBare m s U V uIn w base k e₀).WellFormed ∧
      (∃ J, (T.closeBare m s U V uIn w base k e₀).2.2.Perm ([cornerNode (T.L.corner s) U.r U.bin U.bout] ++
        X.map (renameNode (mergeRename (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]))) ++ J ++
        [copyNode T.L ((clearChain base k (U.r :: U.others) 0).map (·.2.1))])) ∧
      (∀ x ∈ m.2.1.map Prod.fst, x ∉ [V.n,V.ℓ,uIn,V.y₂,U.n,U.ℓ,w] →
        x ∈ (T.closeBare m s U V uIn w base k e₀).2.1.map Prod.fst ∧
          macroWord (T.closeBare m s U V uIn w base k e₀) x = macroWord m x) ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.closeBare m s U V uIn w base k e₀) := by
  have C := St.core
  obtain ⟨uℓ,un,ur,uy,uold,ubased,-,-⟩ := C.wordsU
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := St.wordsV
  have names : ∀ x ∈ coreNames U (graftNames V) uIn ++ [w], x ∈ m.2.1.map Prod.fst := fun x hx =>
    C.namesIn T x (by simpa using hx)
  have ndAll : (coreNames U (graftNames V) uIn ++ [w]).Nodup := by simpa using C.nd
  have othOut : ∀ o ∈ U.others ++ V.others, o ∉ coreNames U (graftNames V) uIn ++ [w] := fun o ho h =>
    C.others o ho (by simpa using h)
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (coreNames U (graftNames V) uIn ++ [w]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have inCore : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,V.n,V.ℓ,V.y₁,V.y₂,uIn,w],
      x ∈ coreNames U (graftNames V) uIn ++ [w] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp [coreNames,graftNames]
  -- the merge of the endpoint of degree two
  set ρ := mergeRename (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]) with hρ
  have stemEq : T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)] = T.graftSideNodes (!s) V w uIn := by
    simp [stemRegion,graftSideNodes,bare,linkNodes,linkEnd]
  have hn₀ : m.2.2.Perm (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)] ++ (T.sideNodes s U uIn w ++ X)) := by
    rw [stemEq]
    refine C.nodes.trans ?_
    simp only [List.flatMap_nil,List.append_nil]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append]; omega
  have nd₀ : (w :: uIn :: (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)] ++
      [(V.y₁,V.y₂,V.ℓ,false)].flatMap fun l => [l.1,l.2.1])).Nodup :=
    sub _ fun x => by
      simp only [linkLegs,List.flatMap_cons,List.flatMap_nil,List.append_nil,coreNames,graftNames,List.count_cons,
        List.count_append,List.count_nil]
      omega
  have cw₀ : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) V.n [(V.y₁,V.y₂,V.ℓ,false)] := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · simp only [linkLegs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact vn
      · exact vℓ
    · rw [List.mem_singleton.mp hl]; exact ⟨vy,vold,vbased⟩
  have hw : macroWord m w = [(T.L.host,false)] := C.hosts w (by simp)
  have huIn : macroWord m uIn = [(T.L.host,false)] := C.hosts uIn (by simp)
  obtain ⟨v₀,wf₀,n₀⟩ := T.mergeStem_spec m C.wf (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)] _ hn₀ nd₀ cw₀ hw huIn
  set m₁ := m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
    (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]) with hm₁
  have ndP : ((stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]).map Prod.fst ++
      (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]).map Prod.snd).Nodup :=
    sub _ fun x => by
      simp only [stemPairs,List.map_cons,List.map_nil,coreNames,graftNames,List.count_cons,List.count_append,
        List.count_nil]
      omega
  have ρu : ρ uIn = w := mergeRename_snd _ ndP (w,uIn) (by simp [stemPairs])
  have sndEq : (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]).map Prod.snd = [uIn,V.y₂] := by simp [stemPairs]
  have ρfix : ∀ x, x ≠ uIn → x ≠ V.y₂ → ρ x = x := fun x h₁ h₂ =>
    mergeRename_off_snd _ x (by rw [sndEq]; simp [h₁,h₂])
  -- the named ribbons of the hub and `w` are apart from the merged ribbons of the leaf
  have nd12 : ([U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,w] ++ [V.n,V.ℓ,uIn,V.y₂]).Nodup := sub _ fun x => by
    simp only [coreNames,graftNames,List.cons_append,List.nil_append,List.count_cons,List.count_append,
      List.count_nil]
    omega
  have apart : ∀ a ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,w], ∀ c ∈ [V.n,V.ℓ,uIn,V.y₂], a ≠ c :=
    fun a ha c hc e => List.disjoint_of_nodup_append nd12 ha (e ▸ hc)
  have nd6 : ([V.n,V.ℓ] ++ [V.y₁,V.y₂,w,uIn]).Nodup := sub _ fun x => by
    simp only [coreNames,graftNames,List.cons_append,List.nil_append,List.count_cons,List.count_append,
      List.count_nil]
    omega
  have nd3 : [U.n,U.ℓ,w].Nodup := sub _ fun x => by
    simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd3
  obtain ⟨⟨nℓ,nw⟩,ℓw⟩ := nd3
  have othNe : ∀ o ∈ U.others, o ≠ uIn ∧ o ≠ V.y₂ := fun o ho =>
    ⟨fun e => othOut o (List.mem_append_left _ ho) (e ▸ inCore uIn (by simp)),
      fun e => othOut o (List.mem_append_left _ ho) (e ▸ inCore V.y₂ (by simp))⟩
  have fixU : ∀ a ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,w], ρ a = a := fun a ha =>
    ρfix a (apart a ha uIn (by simp)) (apart a ha V.y₂ (by simp))
  have sideRen : (T.sideNodes s U uIn w).map (renameNode ρ) =
      [copyNode T.L (U.n :: U.r :: U.others),stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n,
        cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ w w] := by
    have hO : ∀ o ∈ U.others, ρ o = o := fun o ho => ρfix o (othNe o ho).1 (othNe o ho).2
    have e₁ : renameNode ρ (copyNode T.L (U.n :: U.r :: U.others)) = copyNode T.L (U.n :: U.r :: U.others) :=
      renameNode_eq_self ρ _ fun p hp => by
        simp only [copyNode,List.mem_map,List.mem_cons] at hp
        obtain ⟨x,hx,rfl⟩ := hp
        rcases hx with rfl | rfl | hx
        · exact fixU _ (by simp)
        · exact fixU _ (by simp)
        · exact hO x hx
    have e₂ : renameNode ρ (stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n) = stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n :=
      renameNode_eq_self ρ _ fun p hp => by
        simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact fixU _ (by simp)
    have e₃ : renameNode ρ (cornerNode (T.L.corner s) U.r U.bin U.bout) = cornerNode (T.L.corner s) U.r U.bin U.bout :=
      renameNode_eq_self ρ _ fun p hp => by
        simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact fixU _ (by simp)
    have e₄ : renameNode ρ (cornerNode (T.L.corner s) U.ℓ uIn w) = cornerNode (T.L.corner s) U.ℓ w w := by
      simp only [renameNode,cornerNode,List.map_cons,List.map_nil,ρu,fixU U.ℓ (by simp),fixU w (by simp)]
    simp only [sideNodes,List.map_cons,List.map_nil,e₁,e₂,e₃,e₄]
  have hn₁ : m₁.2.2.Perm ([copyNode T.L (U.n :: U.r :: U.others),stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n] ++
      ([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ w w] ++ X.map (renameNode ρ))) := by
    refine n₀.trans ?_
    rw [List.map_append,sideRen]
    simp only [List.cons_append,List.nil_append]
    exact List.Perm.refl _
  -- the words through the merge
  have notI : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,w], x ∉ linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)] ∧
      x ∉ (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]).map Prod.snd := by
    intro x hx
    rw [sndEq]
    refine ⟨fun h => ?_,fun h => ?_⟩
    · simp only [linkLegs,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h
      · exact apart x hx V.n (by simp) h
      · exact apart x hx V.ℓ (by simp) h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h
      · exact apart x hx uIn (by simp) h
      · exact apart x hx V.y₂ (by simp) h
  have inCore' : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,w], x ∈ coreNames U (graftNames V) uIn ++ [w] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h <;> rw [h] <;> simp [coreNames]
  have k₁ : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x :=
    fun x hx => ⟨(Macro.mem_names_mergeRegion m _ _ _ x).mpr ⟨names x (inCore' x hx),(notI x hx).1,(notI x hx).2⟩,
      Macro.macroWord_mergeRegion m _ _ _ x (notI x hx).1 (notI x hx).2⟩
  have kO₁ : ∀ o ∈ U.others, o ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ o = macroWord m o := fun o ho => by
    have h₁ : o ∉ linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)] := by
      simp only [linkLegs,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨fun e => othOut o (List.mem_append_left _ ho) (e ▸ inCore V.n (by simp)),
        fun e => othOut o (List.mem_append_left _ ho) (e ▸ inCore V.ℓ (by simp))⟩
    have h₂ : o ∉ (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]).map Prod.snd := by
      rw [sndEq]; simp [(othNe o ho).1,(othNe o ho).2]
    exact ⟨(Macro.mem_names_mergeRegion m _ _ _ o).mpr ⟨C.othersIn T o (List.mem_append_left _ ho),h₁,h₂⟩,
      Macro.macroWord_mergeRegion m _ _ _ o h₁ h₂⟩
  have w₁ := fun x hx => (k₁ x hx).2
  -- the clearing of the stem of the hub
  have ndU : (U.r :: U.others ++ [U.n,U.ℓ,U.y₁,U.y₂]).Nodup := by
    have h₁ := sub [U.r,U.n,U.ℓ,U.y₁,U.y₂] fun x => by
      simp only [coreNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOU,(List.nodup_cons.mp h₁).2,fun a ha b hb e => ?_⟩
    subst e
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (List.nodup_cons.mp h₁).1 hb
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      exact othOut a (List.mem_append_left _ ha) (by rcases hb with rfl | rfl | rfl | rfl <;> simp [coreNames])
  have wOU' : ∀ o ∈ U.r :: U.others, macroWord m₁ o = [(T.L.strand s,false)] := fun o ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · rw [w₁ _ (by simp)]; exact ur
    · rw [(kO₁ o ho).2]; exact wOU o ho
  have fresh₁ : ∀ e ∈ m₁.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j := fun e he =>
    C.fresh e ((Macro.mem_names_mergeRegion m _ _ _ e).mp he).1
  have spec₂ := T.clearSide_spec m₁ wf₀ s U (U.r :: U.others) _ base k e₀ (List.cons_ne_nil _ _) hn₁ ndU
    (by rw [w₁ U.ℓ (by simp)]; exact uℓ) (by rw [w₁ U.n (by simp)]; exact un) wOU'
    (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
    (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ C.empty.1 C.empty.2 mates
  obtain ⟨v₂,wf₂,⟨J₂,n₂⟩,keep₂,-,legs₂,legsJ₂,ndoy,legsNe₂,-,-⟩ := spec₂
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base k (U.r :: U.others) 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (U.r :: U.others) 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₂] at v₂ wf₂ n₂ keep₂ legs₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base k (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂ legs₂ legsJ₂ legsNe₂ ndoy
  -- the deletion of the loop
  have newK : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k C.fresh
  have unIn : U.n ∈ m.2.1.map Prod.fst := names U.n (inCore U.n (by simp))
  have kℓ : U.ℓ ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ U.ℓ = macroWord m U.ℓ := by
    have a := keep₂ U.ℓ (k₁ U.ℓ (by simp)).1 (fun e => nℓ e.symm)
    exact ⟨a.1,a.2.trans (w₁ U.ℓ (by simp))⟩
  have kw : w ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ w = macroWord m w := by
    have a := keep₂ w (k₁ w (by simp)).1 (fun e => nw e.symm)
    exact ⟨a.1,a.2.trans (w₁ w (by simp))⟩
  have oyIn : ∀ x ∈ oy, x ∈ m₂.2.1.map Prod.fst := fun x hx => by
    have hv : copyNode T.L (U.ℓ :: oy) ∈ m₂.2.2 :=
      n₂.symm.subset (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
    have hx' : x ∈ (copyNode T.L (U.ℓ :: oy)).2.map Prod.fst := by
      rw [ports_copyNode]; exact List.mem_cons_of_mem _ hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx'
    exact wf₂.ports _ hv p hp
  have away : ∀ o ∈ oy, o ≠ U.ℓ ∧ o ≠ w := fun o ho => by
    obtain ⟨j,hj⟩ := legsJ₂ o ho
    refine ⟨fun e => newK j (hj ▸ e ▸ names U.ℓ (inCore U.ℓ (by simp))),
      fun e => newK j (hj ▸ e ▸ names w (inCore w (by simp)))⟩
  have subL : [copyNode T.L (U.ℓ :: oy),cornerNode (T.L.corner s) U.ℓ w w].Subperm m₂.2.2 := by
    have p : m₂.2.2.Perm ([copyNode T.L (U.ℓ :: oy),cornerNode (T.L.corner s) U.ℓ w w] ++
        ([cornerNode (T.L.corner s) U.r U.bin U.bout] ++ X.map (renameNode ρ) ++ J₂)) := by
      refine n₂.trans ?_
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
      omega
    exact (List.sublist_append_left _ _).subperm.trans p.symm.subperm
  obtain ⟨v₃,wf₃⟩ := T.macroDenote_deleteLoop m₂ wf₂ hq s U.ℓ w oy legsNe₂ subL ℓw away
    (by rw [kℓ.2]; exact uℓ) (by rw [kw.2]; exact hw) legs₂
  have e : T.closeBare m s U V uIn w base k e₀ = T.deleteLoop m₂ s U.ℓ w oy := by
    rw [hm₂,hoy]; rfl
  rw [e]
  refine ⟨v₀.trans (v₂.trans v₃),wf₃,⟨J₂,?_⟩,fun x hx hI => ?_,fun R P => ?_⟩
  · -- the nodes
    have p : m₂.2.2.Perm ([copyNode T.L (U.ℓ :: oy),cornerNode (T.L.corner s) U.ℓ w w] ++
        ([cornerNode (T.L.corner s) U.r U.bin U.bout] ++ X.map (renameNode ρ) ++ J₂)) := by
      refine n₂.trans ?_
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
      omega
    have er := eraseAll_perm [copyNode T.L (U.ℓ :: oy),cornerNode (T.L.corner s) U.ℓ w w] p
    rw [eraseAll_append_left] at er
    show (eraseAll m₂.2.2 [copyNode T.L (U.ℓ :: oy),cornerNode (T.L.corner s) U.ℓ w w] ++ [copyNode T.L oy]).Perm _
    refine (er.append_right _).trans ?_
    simp only [List.append_assoc]
    exact hoy ▸ List.Perm.refl _
  · -- the kept words
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hI
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hI
    have a₀ : x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x := by
      have nI : x ∉ linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)] := by
        simp only [linkLegs,List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨h₁,h₂⟩
      have nS : x ∉ (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]).map Prod.snd := by
        rw [sndEq]; simp [h₃,h₄]
      exact ⟨(Macro.mem_names_mergeRegion m _ _ _ x).mpr ⟨hx,nI,nS⟩,Macro.macroWord_mergeRegion m _ _ _ x nI nS⟩
    have a₂ := keep₂ x a₀.1 h₅
    have xI : x ∉ [U.ℓ,w] := by simp [h₆,h₇]
    refine ⟨(mem_names_replaceRegion m₂ _ _ _ _ x).mpr (Or.inl ⟨a₂.1,xI⟩),?_⟩
    rw [show T.deleteLoop m₂ s U.ℓ w oy = m₂.replaceRegion [copyNode T.L (U.ℓ :: oy),cornerNode (T.L.corner s) U.ℓ w w]
      [copyNode T.L oy] [U.ℓ,w] [] from rfl,macroWord_replaceRegion m₂ _ _ _ [] x xI (by simp),a₂.2,a₀.2]
  · -- the typing
    have portsR : (portList (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])).Perm
        ([V.n,V.ℓ] ++ ([V.n,V.ℓ] ++ [V.y₁,V.y₂,w,uIn])) := by
      rw [stemEq,T.portList_graftSideNodes,bare,List.perm_iff_count]; intro v
      simp only [List.nil_append,List.cons_append,List.count_cons,List.count_nil]
      omega
    have nd2 : [V.n,V.ℓ].Nodup := nd6.sublist (List.sublist_append_left _ _)
    have out2 : ∀ x ∈ [V.n,V.ℓ], x ∉ [V.y₁,V.y₂,w,uIn] := fun x hx hb =>
      List.disjoint_of_nodup_append nd6 hx hb
    have notIS : ∀ x ∈ [V.y₁,V.y₂,w,uIn], x ∉ [V.n,V.ℓ] := fun x hx hb =>
      List.disjoint_of_nodup_append nd6 hb hx
    have nd4 : [V.y₁,V.y₂,w,uIn].Nodup := (List.nodup_append.mp nd6).2.1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true] at nd4
    have t₁ : TypedStep T R m m₁ := typedStep_mergeRegion T R m C.wf _ _ _
      ((List.sublist_append_left _ _).subperm.trans hn₀.symm.subperm) (count_two_of_perm portsR nd2 out2)
      (fun p hp => by
        simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl
        · exact huIn.trans hw.symm
        · exact vy)
      (fun p hp => by
        rw [sndEq]
        simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨notIS w (by simp),?_⟩
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
          exact ⟨nd4.2.2,Ne.symm nd4.2.1.1⟩
        · refine ⟨notIS V.y₁ (by simp),?_⟩
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
          exact ⟨nd4.1.2.2,nd4.1.1⟩)
      ndP
    have t₂ : TypedStep T R m₁ m₂ := by
      rw [hm₂]
      exact T.clearSide_typed R P m₁ wf₀ s U (U.r :: U.others) _ base k e₀ (List.cons_ne_nil _ _) hn₁ ndU
        (by rw [w₁ U.ℓ (by simp)]; exact uℓ) (by rw [w₁ U.n (by simp)]; exact un)
        (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
        (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ C.empty.1 C.empty.2
    have t₃ : TypedStep T R m₂ (T.deleteLoop m₂ s U.ℓ w oy) := by
      refine typedStep_replaceRegion T R m₂ wf₂ _ _ [U.ℓ,w] [] subL (fun x hx => ?_)
        (fun e he => absurd he List.not_mem_nil) (fun v hv => ?_)
      · have c0 : ∀ y ∈ [U.ℓ,w], oy.count y = 0 := fun y hy => List.count_eq_zero_of_not_mem fun hm => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
          rcases hy with rfl | rfl
          · exact (away _ hm).1 rfl
          · exact (away _ hm).2 rfl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        have cU := c0 U.ℓ (by simp)
        have cw := c0 w (by simp)
        rcases hx with rfl | rfl <;>
          simp [portList,ports_copyNode,cornerNode,List.count_cons,List.count_nil,cU,cw,ℓw,Ne.symm ℓw]
      · simp only [List.mem_singleton] at hv
        subst hv
        exact P.copy _ _
    exact t₁.trans T (t₂.trans T t₃)

/-- **The writer of the black leaf petal without grafts** (tag 2, Lemma 14.9), the hub of degree at least three: the
preparation and the sweep of `tag2Write`, the closing `closeBare`, and the merge of the two-leg COPY node of the bare
corner of the hub. -/
def tag2WriteBare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  let e := M.face d
  let ay := M.rot (M.rot e)
  let se := M.shore e
  let e₀ := m.1.length
  let U := tag1SideY M legs root stem d b
  let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  let V := leafSide (root d) La b 1
  let fs := tag1Interval M hostIn fringe d b
  let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
  let n := fs.length
  let m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m
  let E := sweepEnd2 se b n 8 fs U V vIn
  let m₁₀ := T.closeBare (T.sweep2 se b e₀ n 8 fs m₈ U V (hostIn e) vIn) se E.1 E.2.1 (hostIn e) E.2.2 b (8 + 2 * n)
    e₀
  let hy := sweepTrackName2 se b n 8 fs U V (hostIn ay)
  let hy' := sweepTrackName2 se b n 8 fs U V U.bin
  m₁₀.mergeRegion [copyNode T.L [hy,hy']] [] [(hy,hy')]

/-- **The closing of the black leaf petal without grafts after the preparation and the sweep** (Lemma 14.9): the sweep
ends in a state with an empty interval, carrying the other nodes of the prepared state; the closing keeps the value
and the well-formedness, holds the carried nodes renamed by the merge, keeps the words of the other ribbons and is a
typed step. -/
theorem tag2BareClose_data (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (hq : (T.q : K) ≠ 0) (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d))
    (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd2 se b n 8 fs U V vIn
    let mS := T.sweep2 se b m.1.length n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    ∃ X', T.SweepState2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' ∧
      (∀ v ∈ X, sweepTrack2 se b n 8 fs U V v ∈ X') ∧ E.2.1 = V ∧
      macroDenote T.alphabet mS = macroDenote T.alphabet mC ∧ mC.WellFormed ∧
      (∃ J, mC.2.2.Perm ([cornerNode (T.L.corner se) E.1.r E.1.bin E.1.bout] ++
        X'.map (renameNode (mergeRename (stemPairs E.2.2 (hostIn (M.face d)) [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)]))) ++
        J ++ [copyNode T.L ((clearChain b (8 + 2 * n) (E.1.r :: E.1.others) 0).map (·.2.1))])) ∧
      (∀ x ∈ mS.2.1.map Prod.fst, x ∉ [E.2.1.n,E.2.1.ℓ,hostIn (M.face d),E.2.1.y₂,E.1.n,E.1.ℓ,E.2.2] →
        x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x) ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R mS mC := by
  intro se U V fs vIn n E mS mC
  have hU : U = tag1SideY M legs root stem d b := rfl
  have Ys := T.tag2_yStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  dsimp only at Ys
  obtain ⟨-,-,-,-,-,words₈,-,-,-,othJ,othNd,-,-,-⟩ := Ys
  obtain ⟨X',Sf,tr⟩ := T.sweep2_end se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  obtain ⟨en,er,eℓ,eo,eb,-,vn,vℓ⟩ := sweepEnd2_sides se b n 8 fs U V vIn
  have eV : E.2.1 = V := sweepEnd2_bare se b n 8 fs U V vIn bare
  have frame := T.sweep2_frame se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  have C := St.core
  have oIn : ∀ o ∈ U.others, o ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst :=
    fun o ho => C.othersIn T o (List.mem_append_left _ ho)
  have oF : ∀ o ∈ U.others, macroWord mS o =
      macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) o := fun o ho =>
    (frame o (oIn o ho) (C.others o (List.mem_append_left _ ho))).2
  have ndOU : (E.1.r :: E.1.others).Nodup := by
    rw [er,eo]
    refine List.nodup_cons.mpr ⟨fun h => C.others _ (List.mem_append_left _ h) (by simp [coreNames,hU]),othNd⟩
  have wOU : ∀ o ∈ E.1.others, macroWord mS o = [(T.L.strand se,false)] := by
    rw [eo]
    intro o ho
    rw [oF o ho]
    exact words₈ o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)))
  have bareV : E.2.1.others = [] := by rw [eV]; rfl
  obtain ⟨val,wf,perm,keep,typ⟩ := T.closeBare_spec mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length
    (8 + 2 * n) X' Sf mates hq ndOU bareV wOU
  exact ⟨X',Sf,tr,eV,val,wf,perm,keep,typ⟩

/-- **The host identity of the bare corner of the hub after the closing without grafts** (Lemma 14.9): its two-leg COPY
node, on the names given by the renaming of the sweep, lies in the closed drawing, its two legs carry the host letter
and are distinct. -/
theorem tag2BareMerge_data (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (hq : (T.q : K) ≠ 0) (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) :
    let ay := M.rot (M.rot (M.face d))
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd2 se b n 8 fs U V vIn
    let mS := T.sweep2 se b m.1.length n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    let hy := sweepTrackName2 se b n 8 fs U V (hostIn ay)
    let hy' := sweepTrackName2 se b n 8 fs U V U.bin
    copyNode T.L [hy,hy'] ∈ mC.2.2 ∧ macroWord mC hy = [(T.L.host,false)] ∧
      macroWord mC hy' = [(T.L.host,false)] ∧ hy ≠ hy' := by
  obtain ⟨nd3,inB,vby,vde,fe,se',sby,vx,vy,only⟩ :=
    blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have byB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have col := W.coloured
  have hostInIn : ∀ i ∈ M.blackDarts, hostIn i ∈ m.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode])
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  have notS : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j h => by
    have := sweepName_ge b k j; omega
  obtain ⟨ap₁,ap₂,ap₃,ap₄⟩ := leaf_hostIn_apart T m hostIn legs physical old root stem fringe W d bl hub
  -- the word of the host ribbon of the bare corner in the prepared drawing
  have P := T.tag2_passStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have Kf := T.tag2Prepare_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  dsimp only at P Kf
  obtain ⟨-,-,-,keep₄,-,-,-,-,-,-,-,-,-⟩ := P
  set ay := M.rot (M.rot (M.face d)) with hay
  have w₈ : macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) (hostIn ay) = [(T.L.host,false)] := by
    have lt := hb _ (hostInIn ay byB)
    have k₄ := keep₄ _ (hostInIn ay byB) ap₁
    have k₈ := Kf _ k₄.1 (fun h => by
      unfold passLinks at h
      split_ifs at h
      · exact ap₂ (by simp only [List.mem_append]; exact Or.inl (Or.inl (List.dropLast_subset _ h)))
      · rw [linkLegs_append_single] at h
        rcases List.mem_append.mp (List.dropLast_subset _ h) with h | h
        · exact ap₂ (by simp only [List.mem_append]; exact Or.inl (Or.inl h))
        · exact notS _ lt 0 0 (List.mem_singleton.mp h)) (fun h => by
      simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at h
      obtain ⟨l,hl,e⟩ := h
      unfold passLinks at hl
      split_ifs at hl
      · exact ap₃ (e ▸ List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
      · rcases List.mem_append.mp hl with hl | hl
        · exact ap₃ (e ▸ List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
        · rw [List.mem_singleton] at hl
          rw [hl] at e
          exact notS _ lt 0 2 e.symm) (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact ap₂ (by simp only [List.mem_append]; exact Or.inl (Or.inr h))
      · rcases List.mem_cons.mp h with h | h
        · exact notS _ lt 5 _ h
        · exact ap₂ (by simp only [List.mem_append]; exact Or.inr h))
    rw [k₈.2,k₄.2]; exact hostIn' ay byB
  -- the state, the sweep and the closing
  obtain ⟨val₈,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have hX₂ := T.tag2Prepare_identityX M m hostIn legs physical old root stem fringe W d bl hub b hb X St
  have D := T.tag2BareClose_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry hq bare X St
  dsimp only at D
  obtain ⟨X',Sf,tr,eV,valC,wfC,⟨J,perm⟩,keepC,typC⟩ := D
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
    b 1 with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set mS := T.sweep2 se b m.1.length n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V
    (hostIn (M.face d)) vIn with hmS
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mC := T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  have τinj : Function.Injective τ := sweepTrackName2_injective se b n 8 fs U V
  set hy := τ (hostIn ay) with hhy
  set hy' := τ U.bin with hhy'
  have hw : T.tag2WriteBare M hostIn legs root stem fringe d b m = mC.mergeRegion [copyNode T.L [hy,hy']] []
      [(hy,hy')] := rfl
  -- the identity node in the swept drawing and its words
  have ecy : sweepTrack2 se b n 8 fs U V (copyNode T.L [hostIn ay,sweepName b 0 4]) = copyNode T.L [hy,hy'] := by
    rw [sweepTrack2_eq,renameNode_copyNode_two]; rfl
  have c₂ : copyNode T.L [hy,hy'] ∈ X' := ecy ▸ tr _ hX₂
  have trW : ∀ v ∈ X, ∀ p ∈ v.2, macroWord mS (τ p.1) =
      macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) p.1 :=
    T.sweep2_trackWord se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  have wSy : macroWord mS hy = [(T.L.host,false)] := by
    rw [hhy,trW _ hX₂ (hostIn ay,false) List.mem_cons_self]; exact w₈
  have wSy' : macroWord mS hy' = [(T.L.host,false)] := by
    show macroWord mS (τ (sweepName b 0 4)) = _
    rw [trW _ hX₂ (sweepName b 0 4,false) (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact St.core.wordsU.2.2.2.2.2.2.1
  -- the merge of the closing fixes the identity node
  have oldNe : ∀ j, hostIn ay ≠ sweepName b 0 j := fun j h => by
    have := hb _ (hostInIn ay byB); have := sweepName_ge b 0 j; omega
  have fixEIn : τ (hostIn (M.face d)) = hostIn (M.face d) :=
    sweepTrackName2_fix se b n 8 fs U V _ (fun k' _ h => notS _ (hb _ (hostInIn _ eB)) k' 1 h)
      (fun h => notS _ (hb _ (hostInIn _ eB)) 0 4 h)
  have fixY₂ : τ (sweepName b 1 2) = sweepName b 1 2 :=
    sweepTrackName2_fix se b n 8 fs U V _ (fun k' hk h => by have := (sweepName_injective b h).1; omega)
      (fun h => by have := (sweepName_injective b h).1; omega)
  have y₂Eq : E.2.1.y₂ = sweepName b 1 2 := by rw [eV]; rfl
  have hyNe : hy ≠ hostIn (M.face d) ∧ hy ≠ E.2.1.y₂ := by
    rw [y₂Eq]
    exact ⟨fun h => ap₄ (τinj (h.trans fixEIn.symm)),
      fun h => notS _ (hb _ (hostInIn ay byB)) 1 2 (τinj (h.trans fixY₂.symm))⟩
  have hy'Ne : hy' ≠ hostIn (M.face d) ∧ hy' ≠ E.2.1.y₂ := by
    rw [y₂Eq]
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have := τinj (h.trans fixEIn.symm)
      exact notS _ (hb _ (hostInIn _ eB)) 0 4 this.symm
    · have := τinj (h.trans fixY₂.symm)
      have := (sweepName_injective b this).1; omega
  have ρc : renameNode (mergeRename (stemPairs E.2.2 (hostIn (M.face d)) [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)]))
      (copyNode T.L [hy,hy']) = copyNode T.L [hy,hy'] := by
    rw [renameNode_copyNode_two,mergeRename_off_snd _ hy (by simp [stemPairs,hyNe.1,hyNe.2]),
      mergeRename_off_snd _ hy' (by simp [stemPairs,hy'Ne.1,hy'Ne.2])]
  have cC : copyNode T.L [hy,hy'] ∈ mC.2.2 := perm.symm.subset (by
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (ρc ▸ List.mem_map_of_mem c₂))))
  -- the words of the identity legs in the closed drawing
  have outX : ∀ x ∈ [hy,hy'], x ∉ [E.2.1.n,E.2.1.ℓ,hostIn (M.face d),E.2.1.y₂,E.1.n,E.1.ℓ,E.2.2] := by
    intro x hx h
    have xp : ∀ p ∈ (copyNode T.L [hy,hy']).2, p.1 ∉ [E.1.n,E.1.r,E.1.ℓ,E.2.1.n,E.2.1.ℓ,hostIn (M.face d),E.2.2,E.2.2]
        ++ pathInternal [] := fun p hp => Sf.xPorts T _ c₂ p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx h
    rcases hx with rfl | rfl
    · rcases h with h | h | h | h | h | h | h
      · exact xp (hy,false) List.mem_cons_self (by simp [h])
      · exact xp (hy,false) List.mem_cons_self (by simp [h])
      · exact hyNe.1 h
      · exact hyNe.2 h
      · exact xp (hy,false) List.mem_cons_self (by simp [h])
      · exact xp (hy,false) List.mem_cons_self (by simp [h])
      · exact xp (hy,false) List.mem_cons_self (by simp [h])
    · rcases h with h | h | h | h | h | h | h
      · exact xp (hy',false) (List.mem_cons_of_mem _ List.mem_cons_self) (by simp [h])
      · exact xp (hy',false) (List.mem_cons_of_mem _ List.mem_cons_self) (by simp [h])
      · exact hy'Ne.1 h
      · exact hy'Ne.2 h
      · exact xp (hy',false) (List.mem_cons_of_mem _ List.mem_cons_self) (by simp [h])
      · exact xp (hy',false) (List.mem_cons_of_mem _ List.mem_cons_self) (by simp [h])
      · exact xp (hy',false) (List.mem_cons_of_mem _ List.mem_cons_self) (by simp [h])
  have yIn : hy ∈ mS.2.1.map Prod.fst := Sf.xName T _ c₂ (hy,false) List.mem_cons_self
  have y'In : hy' ∈ mS.2.1.map Prod.fst := Sf.xName T _ c₂ (hy',false) (List.mem_cons_of_mem _ List.mem_cons_self)
  have wy : macroWord mC hy = [(T.L.host,false)] := (keepC hy yIn (outX hy (by simp))).2.trans wSy
  have w₂ : macroWord mC hy' = [(T.L.host,false)] := (keepC hy' y'In (outX hy' (by simp))).2.trans wSy'
  have a₂ : hy ≠ hy' := fun h => oldNe 4 (τinj h)
  intro ay₀ se₀ U₀ V₀ fs₀ vIn₀ n₀ E₀ mS₀ mC₀ hy₀ hy'₀
  exact ⟨cC,wy,w₂,a₂⟩

/-- **The writer of the black leaf petal without grafts** (tag 2, Lemma 14.9): on a written state at a black leaf petal
whose hub has degree at least three and whose interval holds only fringe leaves of the shore of the hub, with a base
above every name of the drawing, the written drawing has the value of the state and is well formed, and every typing of
the route with physical labels of list `1` is kept. -/
theorem tag2WriteBare_value (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (hq : (T.q : K) ≠ 0) (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag2WriteBare M hostIn legs root stem fringe d b m) ∧
      (T.tag2WriteBare M hostIn legs root stem fringe d b m).WellFormed ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m
          (T.tag2WriteBare M hostIn legs root stem fringe d b m) := by
  have Dm := T.tag2BareMerge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry hq bare
  obtain ⟨val₈,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have D := T.tag2BareClose_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry hq bare X St
  dsimp only at Dm D
  obtain ⟨cC,wy,w₂,a₂⟩ := Dm
  obtain ⟨-,-,-,-,valC,wfC,-,-,typC⟩ := D
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
    b 1 with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set mS := T.sweep2 se b m.1.length n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V
    (hostIn (M.face d)) vIn with hmS
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mC := T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  set hy := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := τ U.bin with hhy'
  have hw : T.tag2WriteBare M hostIn legs root stem fringe d b m = mC.mergeRegion [copyNode T.L [hy,hy']] []
      [(hy,hy')] := rfl
  rw [hw]
  obtain ⟨v₂,wf₂,-,-⟩ := T.removeHostCopy_spec mC wfC hy hy' _ (List.perm_cons_erase cC) wy w₂ a₂
  refine ⟨val₈.trans ((T.sweep2_spec se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St).1.trans
    (valC.trans v₂)),wf₂,fun R P => ?_⟩
  have t₂ := typedStep_mergeRegion T R mC wfC [copyNode T.L [hy,hy']] [] [(hy,hy')]
    (List.singleton_sublist.mpr cC).subperm (fun e he => absurd he List.not_mem_nil)
    (fun p hp => by rw [List.mem_singleton.mp hp]; exact w₂.trans wy.symm)
    (fun p hp => by
      rw [List.mem_singleton.mp hp]
      exact ⟨List.not_mem_nil,by simpa using a₂⟩)
    (by simpa using a₂)
  exact (T.tag2Prepare_typed M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry R P).trans T
    ((T.sweep2_typed R P se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St).trans T ((typC R P).trans T t₂))

end ReplayTable

end SymPlGH.Record.Direct
