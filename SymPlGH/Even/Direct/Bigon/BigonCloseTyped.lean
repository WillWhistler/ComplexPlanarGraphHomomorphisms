module

public import SymPlGH.Even.Direct.Bigon.BigonSweepTyped

/-!
# The closing of the black face keeps the route typing

See Section 14. The clearing of the one strip of a side
(`clearSide_typed`) and the closing of the face after the sweep (`closeFace_typed`: two clearings and the deletion of
the face) are typed steps. No step writes an owner recipe with a coupon, so the one-strand clause of COPY holds with
nothing to check.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The clearing of the one strip of a side is a typed step** (Section 14). -/
theorem clearSide_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (t : Bool)
    (W : SlideSide) (os : List ℕ) (Y : List MacroVertex) (base K e₀ : ℕ) (one : os ≠ [])
    (hn : m.2.2.Perm ([copyNode T.L (W.n :: os),stripNode (T.strip t) W.ℓ W.y₁ W.y₂ W.n] ++ Y))
    (nd : (os ++ [W.n,W.ℓ,W.y₁,W.y₂]).Nodup)
    (wℓ : macroWord m W.ℓ = [(T.L.strand t,false)]) (wn : macroWord m W.n = [(T.L.strand t,false)])
    (wy : macroWord m W.y₂ = macroWord m W.y₁) (oldY : ∀ a ∈ macroWord m W.y₁, a.1 ∈ T.oldLetters)
    (basedY : PathChain T.letterPath 1 (macroWord m W.y₁))
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    TypedStep T R m (T.clearOpt m t W.n [(W.y₁,W.y₂,W.ℓ,false)] (clearChain base K os 0)
      (sweepName base K 0) (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀) := by
  obtain ⟨tsne,tsO,BB',tsNe,ndts,tsJ,outJ⟩ := clearChain_props base K os one
  have new : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have B'New : chainOut (sweepName base K 0) (clearChain base K os 0) ∉ m.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJ; rw [e]; exact new j
  obtain ⟨nd',cw⟩ := T.clearSide_link m t W os nd wℓ wn wy oldY basedY
  exact T.typedStep_clearOpt R P m wf t W.n os [(W.y₁,W.y₂,W.ℓ,false)] Y hn nd' cw
    (sweepName base K 0) _ e₀ (new 0) B'New BB'.symm empty helen _ tsO rfl fun x hx =>
      ⟨by obtain ⟨j,e⟩ := tsJ x hx; rw [e]; exact new j,(tsNe x hx).1,(tsNe x hx).2⟩

/-- **The closing of the black face after the sweep is a typed step** (Lemma 14.9). -/
theorem closeFace_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U V : SlideSide)
    (uIn w base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : (V.r :: V.others).Nodup)
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)])
    (wOV : ∀ o ∈ V.others, macroWord m o = [(T.L.strand (!s),false)]) :
    TypedStep T R m (T.closeFace m s U V uIn w base k e₀) := by
  obtain ⟨uℓ,un,ur,uy,uold,ubased,-,-⟩ := St.wordsU
  obtain ⟨vℓ,vn,vr,vy,vold,vbased,-,-⟩ := St.wordsV
  have names : ∀ x ∈ sideNames U V uIn ++ [w], x ∈ m.2.1.map Prod.fst := fun x hx =>
    St.namesIn T x (by simpa using hx)
  have ndAll : (sideNames U V uIn ++ [w]).Nodup := by simpa using St.nd
  have othOut : ∀ o ∈ U.others ++ V.others, o ∉ sideNames U V uIn ++ [w] := fun o ho h =>
    St.others o ho (by simpa using h)
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (sideNames U V uIn ++ [w]).count x) → l.Nodup := fun l h =>
    nodup_of_count_le ndAll h
  have ndV₀ : (V.r :: V.others ++ [V.n,V.ℓ,V.y₁,V.y₂]).Nodup := by
    have h₁ := sub [V.r,V.n,V.ℓ,V.y₁,V.y₂] fun x => by
      simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOV,(List.nodup_cons.mp h₁).2,fun a ha b hb e => ?_⟩
    subst e
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (List.nodup_cons.mp h₁).1 hb
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      exact othOut a (List.mem_append_right _ ha) (by rcases hb with rfl | rfl | rfl | rfl <;> simp [sideNames])
  have ndV : ((V.others ++ [V.r]) ++ [V.n,V.ℓ,V.y₁,V.y₂]).Nodup :=
    (((List.perm_append_singleton V.r V.others).append_right _).nodup_iff).mpr ndV₀
  have ndU : (U.r :: U.others ++ [U.n,U.ℓ,U.y₁,U.y₂]).Nodup := by
    have h₁ := sub [U.r,U.n,U.ℓ,U.y₁,U.y₂] fun x => by
      simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOU,(List.nodup_cons.mp h₁).2,fun a ha b hb e => ?_⟩
    subst e
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (List.nodup_cons.mp h₁).1 hb
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      exact othOut a (List.mem_append_left _ ha) (by rcases hb with rfl | rfl | rfl | rfl <;> simp [sideNames])
  -- the clearing of the stem of `V`
  have hnV : m.2.2.Perm ([copyNode T.L (V.n :: (V.others ++ [V.r])),stripNode (T.strip (!s)) V.ℓ V.y₁ V.y₂ V.n] ++
      (T.sideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.r V.bin V.bout,
        cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X)) := by
    refine St.nodes.trans ?_
    simp only [sideNodes,sideNodesV,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil] ; omega
  have wOV' : ∀ o ∈ V.others ++ [V.r], macroWord m o = [(T.L.strand (!s),false)] := fun o ho => by
    rcases List.mem_append.mp ho with ho | ho
    · exact wOV o ho
    · rw [List.mem_singleton.mp ho]; exact vr
  have oneV : V.others ++ [V.r] ≠ [] := by simp
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,ndox,legsNe₁,emp₁,len₁⟩ :=
    T.clearSide_spec m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ oneV hnV ndV vℓ vn wOV' vy vold vbased St.fresh
      St.empty.1 St.empty.2 mates
  have val₁ := (T.clearSide_spec m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ oneV hnV ndV vℓ vn wOV' vy vold vbased
    St.fresh St.empty.1 St.empty.2 mates).1
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁ val₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k (V.others ++ [V.r]) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁ legsNe₁ ndox
  have newK : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k St.fresh
  have newK₁ : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst :=
    sweepName_not_mem m base (k+1) fun e he => (St.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have vnOut : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ≠ V.n := by
    have h₁ := sub [V.n,U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] fun x => by
      simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₁ : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x :=
    fun x hx => keep₁ x (names x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sideNames])) (vnOut x hx)
  have kO₁ : ∀ o ∈ U.others, macroWord m₁ o = macroWord m o := fun o ho =>
    (keep₁ o (St.portNames T o (by
      rw [portList_append,portList_append,portList_append]
      simp [sideNodes,sideNodesV,portList,ports_copyNode,ho])) fun e => othOut o (List.mem_append_left _ ho)
        (by rw [e]; simp [sideNames])).2
  -- the clearing of the stem of `U`
  have hnU : m₁.2.2.Perm ([copyNode T.L (U.n :: U.r :: U.others),stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n] ++
      ([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ uIn w,
        cornerNode (T.L.corner (!s)) V.r V.bin V.bout,cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X ++
        (J₁ ++ [copyNode T.L (V.ℓ :: ox)]))) := by
    refine n₁.trans ?_
    simp only [sideNodes,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
  have w₁ := fun x hx => (k₁ x hx).2
  have wOU' : ∀ o ∈ U.r :: U.others, macroWord m₁ o = [(T.L.strand s,false)] := fun o ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · rw [w₁ _ (by simp)]; exact ur
    · rw [kO₁ o ho]; exact wOU o ho
  obtain ⟨-,wf₂,⟨J₂,n₂⟩,keep₂,-,legs₂,legsJ₂,ndoy,legsNe₂,-,-⟩ :=
    T.clearSide_spec m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
      (by rw [w₁ U.ℓ (by simp)]; exact uℓ) (by rw [w₁ U.n (by simp)]; exact un) wOU'
      (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
      (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ emp₁ len₁ mates
  have val₂ := (T.clearSide_spec m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
      (by rw [w₁ U.ℓ (by simp)]; exact uℓ) (by rw [w₁ U.n (by simp)]; exact un) wOU'
      (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
      (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ emp₁ len₁ mates).1
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at wf₂ n₂ keep₂ legs₂ val₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂ legs₂ legsJ₂ legsNe₂ ndoy
  -- the deletion of the face
  have unOut : ∀ x ∈ [V.ℓ,uIn,w], x ≠ U.n := by
    have h₁ := sub [U.n,V.ℓ,uIn,w] fun x => by
      simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₂ : ∀ x ∈ [V.ℓ,uIn,w], macroWord m₂ x = macroWord m x := fun x hx => by
    have hx' : x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto
    rw [(keep₂ x (k₁ x hx').1 (unOut x hx)).2,(k₁ x hx').2]
  have kℓU : macroWord m₂ U.ℓ = macroWord m U.ℓ := by
    have h₁ := sub [U.n,U.ℓ] fun x => by
      simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
    rw [(keep₂ U.ℓ (k₁ U.ℓ (by simp)).1 fun e => (List.nodup_cons.mp h₁).1 (by simp [e])).2,(k₁ U.ℓ (by simp)).2]
  have oxIn : ∀ x ∈ ox, x ∈ m₁.2.1.map Prod.fst := fun x hx => by
    have hv : copyNode T.L (V.ℓ :: ox) ∈ m₁.2.2 :=
      n₁.symm.subset (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
    have hx' : x ∈ (copyNode T.L (V.ℓ :: ox)).2.map Prod.fst := by
      rw [ports_copyNode]; exact List.mem_cons_of_mem _ hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx'
    exact wf₁.ports _ hv p hp
  have unIn : U.n ∈ m.2.1.map Prod.fst := names U.n (by simp [sideNames])
  have wox : ∀ o ∈ ox, macroWord m₂ o = [(T.L.strand (!s),false)] := fun o ho => by
    rw [(keep₂ o (oxIn o ho) fun e => by
      obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ e ▸ unIn)).2]
    exact legs₁ o ho
  have woy : ∀ o ∈ oy, macroWord m₂ o = [(T.L.strand (!!s),false)] := fun o ho => by
    rw [Bool.not_not]; exact legs₂ o ho
  have four : ∀ x ∈ [V.ℓ,U.ℓ,uIn,w], x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [sideNames])
  have away : ∀ o ∈ ox ++ oy, o ∉ [V.ℓ,U.ℓ,uIn,w] := fun o ho h => by
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ four o h)
    · obtain ⟨j,hj⟩ := legsJ₂ o ho
      exact newK₁ j (hj ▸ four o h)
  have nd4 : [V.ℓ,U.ℓ,uIn,w].Nodup := sub _ fun x => by
    simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
  have subp : (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy).Subperm m₂.2.2 := by
    have p : m₂.2.2.Perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy ++
        ([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner (!s)) V.r V.bin V.bout] ++ X ++ J₁ ++
          J₂)) := by
      refine n₂.trans ?_
      simp only [deleteFaceNodes,Bool.not_not,List.cons_append,List.nil_append,List.append_assoc]
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil] ; omega
    exact (List.sublist_append_left _ _).subperm.trans p.symm.subperm
  have st₁ : TypedStep T R m m₁ := by
    rw [hm₁]
    exact T.clearSide_typed R P m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ oneV hnV ndV vℓ vn vy vold vbased
      St.fresh St.empty.1 St.empty.2
  have st₂ : TypedStep T R m₁ m₂ := by
    rw [hm₂]
    exact T.clearSide_typed R P m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
      (by rw [w₁ U.ℓ (by simp)]; exact uℓ)
      (by rw [w₁ U.n (by simp)]; exact un) (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
      (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ emp₁ len₁
  have disj : ∀ a ∈ ox, ∀ b ∈ oy, a ≠ b := fun a ha b hb e => by
    obtain ⟨j,hj⟩ := legsJ₁ a ha
    obtain ⟨j',hj'⟩ := legsJ₂ b hb
    have := (sweepName_injective base (hj.symm.trans (e.trans hj'))).1
    omega
  have ndAll' : ([V.ℓ,U.ℓ,uIn,w] ++ (ox ++ oy)).Nodup :=
    List.nodup_append.mpr ⟨nd4,List.nodup_append.mpr ⟨ndox,ndoy,disj⟩,fun a ha b hb e => away b hb (e ▸ ha)⟩
  have e : T.closeFace m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  rw [e]
  exact (st₁.trans T st₂).trans T (T.typedStep_deleteFace R P m₂ wf₂ (!s) V.ℓ U.ℓ uIn w ox oy subp
    (by simpa using ndAll'))

end ReplayTable

end SymPlGH.Record.Direct
