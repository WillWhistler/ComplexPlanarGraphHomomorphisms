module

public import SymPlGH.Even.Direct.Leaf.LeafHubPrepFacts
public import SymPlGH.Even.Direct.Leaf.LeafPetalHub
public import SymPlGH.Even.Direct.Bigon.BigonTag1Opposite
public import SymPlGH.Even.Direct.Leaf.LeafDigonState

/-!
# The facts of the writer of the black leaf petal

See Section 14. The closing of a black leaf petal whose hub
has degree at least three clears the two stems and deletes the face when a leaf of the shore of the leaf was grafted
(`close2_facts`), and otherwise merges the endpoint of degree two into the host identity, clears the stem of the hub and
deletes the corner of `e` on its host loop (`closeBare_facts`); the writer ends with the merge of the two-leg COPY node
of the bare corner of the hub (`writerFacts_mergeHostCopy`). With the preparation and the sweep, the writer keeps the
facts of `WriterFacts` (`tag2Write_facts`, `tag2WriteBare_facts`, `tag2WriteHub_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The merge of a two-leg COPY node on two host ribbons** writes no name, with no event. -/
theorem writerFacts_mergeHostCopy (ws : WordProgram) (e₀ : ℕ) (A : ℕ → Prop) (m : Macro) (wf : m.WellFormed)
    (a u : ℕ) (hc : copyNode T.L [a,u] ∈ m.2.2) (wa : macroWord m a = [(T.L.host,false)])
    (wu : macroWord m u = [(T.L.host,false)]) (au : a ≠ u) :
    T.WriterFacts ws e₀ A A m (m.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]) [] :=
  ⟨⟨_,T.oldSteps_mergeRegion ws e₀ m _ [] _ fun v hv => by rw [List.mem_singleton.mp hv]; exact T.physNode_copy _⟩,
    T.removeHostCopy_isPlanar m wf a u _ (List.perm_cons_erase hc) au,
    fun b => b.mergeRegion _ _ _,
    fun o => o.merge_host_copy T.L a u (List.singleton_sublist.mpr hc).subperm
      ⟨_,by rw [wa]; exact List.mem_singleton_self _,T.host_not_old⟩
      ⟨_,by rw [wu]; exact List.mem_singleton_self _,T.host_not_old⟩,
    fun _ rep hA => ⟨rep.mergeRegion _ _ _,hA⟩,fun _ rep hA => ⟨rep.mergeRegion _ _ _,hA⟩⟩

/-- **The closing of the black leaf petal with grafts keeps the facts of `WriterFacts`** (Lemma 14.9): from a state of
the sweep with an empty interval and at least one grafted decoder, the clearing of the stem of the leaf at the step `k`,
that of the stem of the hub at the step `k + 1` and the deletion of the face. -/
theorem close2_facts (ws : WordProgram) (A₀ : ℕ → Prop) (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide)
    (uIn w base e₀ k : ℕ) (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (pre : ∃ more, m.1 = ws ++ more)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : V.others.Nodup) (oneV : V.others ≠ [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)])
    (AK : ∀ k' j, k ≤ k' → A₀ (sweepName base k' j)) :
    T.WriterFacts ws e₀ A₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') m
      (T.close2 m s U V uIn w base k e₀)
      (clearStepEvents m base k V.others [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) base (k+1)
          (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)]) := by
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
  have ndV : (V.others ++ [V.n,V.ℓ,V.y₁,V.y₂]).Nodup := by
    have h₁ := sub [V.n,V.ℓ,V.y₁,V.y₂] fun x => by
      simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOV,h₁,fun a ha b hb e => ?_⟩
    subst e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    exact othOut a (List.mem_append_right _ ha) (by
      rcases hb with rfl | rfl | rfl | rfl <;> simp [coreNames,graftNames])
  have ndU : (U.r :: U.others ++ [U.n,U.ℓ,U.y₁,U.y₂]).Nodup := by
    have h₁ := sub [U.r,U.n,U.ℓ,U.y₁,U.y₂] fun x => by
      simp only [coreNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOU,(List.nodup_cons.mp h₁).2,fun a ha b hb e => ?_⟩
    subst e
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (List.nodup_cons.mp h₁).1 hb
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      exact othOut a (List.mem_append_left _ ha) (by rcases hb with rfl | rfl | rfl | rfl <;> simp [coreNames])
  -- the clearing of the stem of `V`
  have hnV : m.2.2.Perm ([copyNode T.L ((GraftSide.asSide V).n :: V.others),
      stripNode (T.strip (!s)) (GraftSide.asSide V).ℓ (GraftSide.asSide V).y₁ (GraftSide.asSide V).y₂
        (GraftSide.asSide V).n] ++ (T.sideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X)) := by
    refine C.nodes.trans ?_
    simp only [sideNodes,graftSideNodes,GraftSide.asSide,List.flatMap_nil,List.append_nil,List.cons_append,
      List.nil_append]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]; omega
  have spec₁ := T.clearSide_spec m C.wf (!s) (GraftSide.asSide V) V.others _ base k e₀ oneV hnV ndV vℓ vn
    St.othersWords vy vold vbased C.fresh C.empty.1 C.empty.2 mates
  simp only [GraftSide.asSide] at spec₁
  have val₁ := spec₁.1
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,-,legsNe₁,emp₁,len₁⟩ := spec₁
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁ val₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁ legsNe₁
  have newK : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k C.fresh
  have newK₁ : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst :=
    sweepName_not_mem m base (k+1) fun e he => (C.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have vnOut : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ≠ V.n := by
    have h₁ := sub [V.n,U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] fun x => by
      simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₁ : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x :=
    fun x hx => keep₁ x (names x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [coreNames,graftNames])) (vnOut x hx)
  have kO₁ : ∀ o ∈ U.others, macroWord m₁ o = macroWord m o := fun o ho =>
    (keep₁ o (C.othersIn T o (List.mem_append_left _ ho)) fun e => othOut o (List.mem_append_left _ ho)
      (by rw [e]; simp [coreNames,graftNames])).2
  -- the clearing of the stem of `U`
  have hnU : m₁.2.2.Perm ([copyNode T.L (U.n :: U.r :: U.others),stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n] ++
      ([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ uIn w,
        cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X ++ (J₁ ++ [copyNode T.L (V.ℓ :: ox)]))) := by
    refine n₁.trans ?_
    simp only [sideNodes,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
  have w₁ := fun x hx => (k₁ x hx).2
  have wOU' : ∀ o ∈ U.r :: U.others, macroWord m₁ o = [(T.L.strand s,false)] := fun o ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · rw [w₁ _ (by simp)]; exact ur
    · rw [kO₁ o ho]; exact wOU o ho
  have spec₂ := T.clearSide_spec m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
    (by rw [w₁ U.ℓ (by simp)]; exact uℓ) (by rw [w₁ U.n (by simp)]; exact un) wOU'
    (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
    (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ emp₁ len₁ mates
  have val₂ := spec₂.1
  obtain ⟨-,wf₂,⟨J₂,n₂⟩,keep₂,-,legs₂,legsJ₂,-,legsNe₂,-,-⟩ := spec₂
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at wf₂ n₂ keep₂ legs₂ val₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂ legs₂ legsJ₂ legsNe₂
  -- the deletion of the face
  have unOut : ∀ x ∈ [V.ℓ,uIn,w], x ≠ U.n := by
    have h₁ := sub [U.n,V.ℓ,uIn,w] fun x => by
      simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₂ : ∀ x ∈ [V.ℓ,uIn,w], macroWord m₂ x = macroWord m x := fun x hx => by
    have hx' : x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto
    rw [(keep₂ x (k₁ x hx').1 (unOut x hx)).2,(k₁ x hx').2]
  have kℓU : macroWord m₂ U.ℓ = macroWord m U.ℓ := by
    have h₁ := sub [U.n,U.ℓ] fun x => by
      simp only [coreNames,List.count_cons,List.count_append,List.count_nil]; omega
    rw [(keep₂ U.ℓ (k₁ U.ℓ (by simp)).1 fun e => (List.nodup_cons.mp h₁).1 (by simp [e])).2,(k₁ U.ℓ (by simp)).2]
  have oxIn : ∀ x ∈ ox, x ∈ m₁.2.1.map Prod.fst := fun x hx => by
    have hv : copyNode T.L (V.ℓ :: ox) ∈ m₁.2.2 :=
      n₁.symm.subset (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
    have hx' : x ∈ (copyNode T.L (V.ℓ :: ox)).2.map Prod.fst := by
      rw [ports_copyNode]; exact List.mem_cons_of_mem _ hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx'
    exact wf₁.ports _ hv p hp
  have unIn : U.n ∈ m.2.1.map Prod.fst := names U.n (by simp [coreNames])
  have wox : ∀ o ∈ ox, macroWord m₂ o = [(T.L.strand (!s),false)] := fun o ho => by
    rw [(keep₂ o (oxIn o ho) fun e => by
      obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ e ▸ unIn)).2]
    exact legs₁ o ho
  have woy : ∀ o ∈ oy, macroWord m₂ o = [(T.L.strand (!!s),false)] := fun o ho => by
    rw [Bool.not_not]; exact legs₂ o ho
  have four : ∀ x ∈ [V.ℓ,U.ℓ,uIn,w], x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [coreNames,graftNames])
  have away : ∀ o ∈ ox ++ oy, o ∉ [V.ℓ,U.ℓ,uIn,w] := fun o ho h => by
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ four o h)
    · obtain ⟨j,hj⟩ := legsJ₂ o ho
      exact newK₁ j (hj ▸ four o h)
  have nd4 : [V.ℓ,U.ℓ,uIn,w].Nodup := sub _ fun x => by
    simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  have subp : (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy).Subperm m₂.2.2 := by
    have p : m₂.2.2.Perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy ++
        ([cornerNode (T.L.corner s) U.r U.bin U.bout] ++ X ++ J₁ ++ J₂)) := by
      refine n₂.trans ?_
      simp only [deleteFaceNodes,Bool.not_not,List.cons_append,List.nil_append,List.append_assoc]
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil]; omega
    exact (List.sublist_append_left _ _).subperm.trans p.symm.subperm
  have pDel : m₂.2.2.Perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy ++
      ([cornerNode (T.L.corner s) U.r U.bin U.bout] ++ X ++ J₁ ++ J₂)) := by
    refine n₂.trans ?_
    simp only [deleteFaceNodes,Bool.not_not,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]; omega
  -- the facts of the three steps
  have F₁ := T.writerFacts_clearSide ws A₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 1 ≤ k') m C.wf pre (!s) V
    V.others _ base k e₀ oneV hnV ndV vℓ vn St.othersWords vy vold vbased C.fresh C.empty.1 C.empty.2 mates
    (fun j => AK k j le_rfl) (by
      rintro x ⟨k',j,rfl,hk⟩
      exact ⟨AK k' j (by omega),fun j' h => by have := (sweepName_injective base h).1; omega⟩)
  rw [← hm₁] at F₁
  have pre₁ : ∃ more, m₁.1 = ws ++ more := by
    obtain ⟨σ,o⟩ := F₁.old
    exact o.pre T pre
  have F₂ := T.writerFacts_clearSide ws (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 1 ≤ k')
    (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') m₁ wf₁ pre₁ s ⟨U.n,U.ℓ,U.y₁,U.y₂,[]⟩ (U.r :: U.others) _
    base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU (by rw [w₁ U.ℓ (by simp)]; exact uℓ)
    (by rw [w₁ U.n (by simp)]; exact un) wOU' (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
    (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ emp₁ len₁ mates
    (fun j => ⟨k+1,j,rfl,le_rfl⟩) (by
      rintro x ⟨k',j,rfl,hk⟩
      exact ⟨⟨k',j,rfl,by omega⟩,fun j' h => by have := (sweepName_injective base h).1; omega⟩)
  dsimp only at F₂
  rw [← hm₂] at F₂
  have F₃ := T.writerFacts_deleteFace ws e₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') m₂ wf₂ (!s) V.ℓ
    U.ℓ uIn w ox oy _ pDel legsNe₁ legsNe₂
  have e : T.close2 m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  rw [e]
  exact WriterFacts.congrE ((F₁.trans F₂).trans F₃) (by rw [hm₁,List.append_nil])

/-- **The closing of the black leaf petal without grafts keeps the facts of `WriterFacts`**
(Lemma 14.9): from a state of
the sweep with an empty interval and no grafted decoder, the merge of the endpoint of degree two into the host
identity, the clearing of the stem of the hub at the step `k` and the deletion of the corner of `e` on its host loop. -/
theorem closeBare_facts (ws : WordProgram) (A₀ : ℕ → Prop) (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide)
    (uIn w base e₀ k : ℕ) (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (pre : ∃ more, m.1 = ws ++ more)
    (ndOU : (U.r :: U.others).Nodup) (bare : V.others = [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)])
    (AK : ∀ k' j, k ≤ k' → A₀ (sweepName base k' j)) :
    T.WriterFacts ws e₀ A₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 1 ≤ k') m
      (T.closeBare m s U V uIn w base k e₀)
      (clearStepEvents (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
        (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) base k (U.r :: U.others)
        [(U.y₁,U.y₂,U.ℓ,false)]) := by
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
  -- the facts of the three steps
  have F₁ := T.writerFacts_mergeStem ws e₀ A₀ m C.wf (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)] _ hn₀ nd₀ cw₀ hw
  have pre₁ : ∃ more, m₁.1 = ws ++ more := by
    obtain ⟨σ,o⟩ := F₁.old
    exact o.pre T pre
  have F₂ := T.writerFacts_clearSide ws A₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 1 ≤ k') m₁ wf₀ pre₁ s
    ⟨U.n,U.ℓ,U.y₁,U.y₂,[]⟩ (U.r :: U.others) _ base k e₀ (List.cons_ne_nil _ _) hn₁ ndU
    (by rw [w₁ U.ℓ (by simp)]; exact uℓ) (by rw [w₁ U.n (by simp)]; exact un) wOU'
    (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
    (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ C.empty.1 C.empty.2 mates
    (fun j => AK k j le_rfl) (by
      rintro x ⟨k',j,rfl,hk⟩
      exact ⟨AK k' j (by omega),fun j' h => by have := (sweepName_injective base h).1; omega⟩)
  dsimp only at F₂
  rw [← hm₂] at F₂
  have F₃ := T.writerFacts_deleteLoop ws e₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 1 ≤ k') m₂ wf₂ s U.ℓ w oy
    subL
  have e : T.closeBare m s U V uIn w base k e₀ = T.deleteLoop m₂ s U.ℓ w oy := by
    rw [hm₂,hoy]; rfl
  rw [e]
  exact WriterFacts.congrE ((F₁.trans F₂).trans F₃) (by simp only [List.nil_append,List.append_nil])

/-- **The writer of the black leaf petal with grafts keeps the facts of `WriterFacts`** (Section 14):
on a written state at a black leaf petal whose hub has degree at least three and whose interval holds a leaf of the
shore of the leaf, with a base above every name of the drawing, the drawing written by `tag2Write` has old steps from
the word program of the state, is plane, based and with opposite old ends when the state is, and the events of
`tag2Events` replay its old ribbons from labelled words empty on the names of the steps above the base, ending empty on
the names of the steps after the closing. -/
theorem tag2Write_facts (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) :
    T.WriterFacts m.1 m.1.length (fun x => ∃ k j, x = sweepName b k j)
      (fun x => ∃ k j, x = sweepName b k j ∧ 8 + 2 * (tag1Interval M hostIn fringe d b).length + 2 ≤ k) m
      (T.tag2Write M hostIn legs root stem fringe d b m) (T.tag2Events M hostIn legs root stem fringe d b m) := by
  have F₁ := T.tag2Prepare_facts M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have pre₈ : ∃ more, (T.tag2Prepare M hostIn legs root stem fringe d b m).1 = m.1 ++ more := by
    obtain ⟨σ,o⟩ := F₁.old
    exact o.pre T ⟨[],(List.append_nil _).symm⟩
  have F₂ := T.sweep2_facts (M.shore (M.face d)) b m.1.length mates m.1 (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) _ _ _ _ _ _ X le_rfl St pre₈
  have F₁₂ := F₁.trans (F₂.weaken (fun x ⟨k',j,e,hk⟩ => ⟨k',j,e,by omega⟩) (fun _ h => h))
  have K := T.tag2Close_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft X St
  have Cl := T.tag2Close_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  have D := T.tag2Merge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  dsimp only at K Cl D
  obtain ⟨X',Sf,-,-,-,ndOU,ndOV,oneV,wOU⟩ := K
  obtain ⟨-,wfC,-⟩ := Cl
  obtain ⟨c₂,wy,w₂,a₂⟩ := D
  have preS : ∃ more, (T.sweep2 (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (T.tag2Prepare M hostIn legs root stem fringe d b m)
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1 = m.1 ++ more := by
    obtain ⟨σ,o⟩ := F₁₂.old
    exact o.pre T ⟨[],(List.append_nil _).symm⟩
  have F₃ := T.close2_facts m.1
    (fun x => ∃ k' j, x = sweepName b k' j ∧ 8 + 2 * (tag1Interval M hostIn fringe d b).length ≤ k') _ _ _ _ _ _ b
    m.1.length _ X' Sf mates preS ndOU ndOV oneV wOU (fun k' j hk => ⟨k',j,rfl,hk⟩)
  have F₄ := T.writerFacts_mergeHostCopy m.1 m.1.length
    (fun x => ∃ k j, x = sweepName b k j ∧ 8 + 2 * (tag1Interval M hostIn fringe d b).length + 2 ≤ k) _ wfC _ _ c₂ wy
    w₂ a₂
  exact WriterFacts.congrE ((F₁₂.trans F₃).trans F₄) (by
    simp only [tag2Events,tag2SweptEvents,List.append_assoc,List.append_nil])

/-- **The writer of the black leaf petal without grafts keeps the facts of `WriterFacts`**
(Section 14): as `tag2Write_facts`, when every leaf of the interval has the shore of the hub. -/
theorem tag2WriteBare_facts (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) :
    T.WriterFacts m.1 m.1.length (fun x => ∃ k j, x = sweepName b k j)
      (fun x => ∃ k j, x = sweepName b k j ∧ 8 + 2 * (tag1Interval M hostIn fringe d b).length + 1 ≤ k) m
      (T.tag2WriteBare M hostIn legs root stem fringe d b m)
      (T.tag2EventsBare M hostIn legs root stem fringe d b m) := by
  have F₁ := T.tag2Prepare_facts M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have pre₈ : ∃ more, (T.tag2Prepare M hostIn legs root stem fringe d b m).1 = m.1 ++ more := by
    obtain ⟨σ,o⟩ := F₁.old
    exact o.pre T ⟨[],(List.append_nil _).symm⟩
  have F₂ := T.sweep2_facts (M.shore (M.face d)) b m.1.length mates m.1 (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) _ _ _ _ _ _ X le_rfl St pre₈
  have F₁₂ := F₁.trans (F₂.weaken (fun x ⟨k',j,e,hk⟩ => ⟨k',j,e,by omega⟩) (fun _ h => h))
  have Dm := T.tag2BareMerge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry T.q_nonzero
    bare
  have D := T.tag2BareClose_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry T.q_nonzero
    bare X St
  dsimp only at Dm D
  obtain ⟨cC,wy,w₂,a₂⟩ := Dm
  obtain ⟨X',Sf,-,eV,-,wfC,-,-,-⟩ := D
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
  -- the other legs of the COPY node of the hub at the end of the sweep
  have Ys := T.tag2_yStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  dsimp only at Ys
  obtain ⟨-,-,-,-,-,words₈,-,-,-,-,othNd,-,-,-⟩ := Ys
  obtain ⟨-,er,-,eo,-,-,-,-⟩ := sweepEnd2_sides se b n 8 fs U V vIn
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
  have preS : ∃ more, mS.1 = m.1 ++ more := by
    obtain ⟨σ,o⟩ := F₁₂.old
    exact o.pre T ⟨[],(List.append_nil _).symm⟩
  have F₃ := T.closeBare_facts m.1 (fun x => ∃ k' j, x = sweepName b k' j ∧ 8 + 2 * n ≤ k') mS se E.1 E.2.1
    (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates preS ndOU bareV wOU (fun k' j hk => ⟨k',j,rfl,hk⟩)
  have F₄ := T.writerFacts_mergeHostCopy m.1 m.1.length
    (fun x => ∃ k j, x = sweepName b k j ∧ 8 + 2 * n + 1 ≤ k) _ wfC _ _ cC wy w₂ a₂
  exact WriterFacts.congrE ((F₁₂.trans F₃).trans F₄) (by
    simp only [tag2EventsBare,tag2SweptEvents,List.append_assoc,List.append_nil]
    rfl)

/-- **The writer of the black leaf petal with a hub of degree at least three keeps the facts of `WriterFacts`**
(for Lemma 14.13): `tag2WriteBare_facts` or `tag2Write_facts`, by the leaves of the interval; the labels
end empty on the names of the steps from `8 + 2n + 2` on. -/
theorem tag2WriteHub_facts (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.WriterFacts m.1 m.1.length (fun x => ∃ k j, x = sweepName b k j)
      (fun x => ∃ k j, x = sweepName b k j ∧ 8 + 2 * (tag1Interval M hostIn fringe d b).length + 2 ≤ k) m
      (T.tag2WriteHub M hostIn legs root stem fringe d b m) (T.tag2EventsHub M hostIn legs root stem fringe d b m) := by
  have hry := W.tag2_hry bl hub
  unfold tag2WriteHub tag2EventsHub
  split_ifs with h
  · exact (T.tag2WriteBare_facts M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry h).weaken
      (fun _ h => h) fun x ⟨k,j,e,hk⟩ => ⟨k,j,e,by omega⟩
  · push Not at h
    exact T.tag2Write_facts M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry h

end ReplayTable

end SymPlGH.Record.Direct
