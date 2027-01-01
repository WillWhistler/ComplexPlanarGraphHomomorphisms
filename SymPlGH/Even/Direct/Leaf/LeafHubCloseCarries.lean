module

public import SymPlGH.Even.Direct.Leaf.LeafDeleteLabels
public import SymPlGH.Even.Direct.Leaf.LeafDropChainLabels
public import SymPlGH.Even.Direct.Leaf.LeafHubCloseFacts

/-!
# The closings of the black leaf petal carry the label invariants

Lemmas 14.7, 14.9, 14.23 and 14.34. After the sweep of a
black leaf petal whose hub has degree at least three, the closing with grafts clears the stem of the leaf and the stem
of the hub and deletes the face (`ReplayTable.close2_carriesOwners`); the closing without grafts merges the endpoint of
degree two into the host identity, clears the stem of the hub and deletes the corner of `e` on its host loop
(`ReplayTable.closeBare_carriesOwners`). Each carries the labels on states whose strips carry equal replays, keeps the
replay facts and carries the owner labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The closing of the black leaf petal with grafts carries the labels and the owner labels and keeps the replay
facts** (Lemmas 14.7, 14.9, 14.23 and 14.34): from a state of the sweep with an empty interval and at least one
grafted decoder, the clearing of the stem of the leaf at the step `k`, that of the stem of the hub at the step `k + 1`
and the deletion of the face, with the labelled letters empty on the names of the steps from `k` on. -/
theorem close2_carriesOwners (st : MacroState) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 st.1 s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : V.others.Nodup) (oneV : V.others ≠ [])
    (wOU : ∀ o ∈ U.others, macroWord st.1 o = [(T.L.strand s,false)])
    (rec : WiringWellFormed (st.wiring ++
      (clearStepEvents st.1 base k V.others [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) base (k+1)
          (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)])))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ k' j, k ≤ k' → L (sweepName base k' j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.close2 st.1 s U V uIn w base k e₀)
      (clearStepEvents st.1 base k V.others [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) base (k+1)
          (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)])) ∧
    LabelReplay T (st.afterMove (T.close2 st.1 s U V uIn w base k e₀)
      (clearStepEvents st.1 base k V.others [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) base (k+1)
          (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)]))
      (replayRecord L (clearStepEvents st.1 base k V.others [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) base (k+1)
          (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)]))) ∧
    CarriesOwners T listOne tsrc st (st.afterMove (T.close2 st.1 s U V uIn w base k e₀)
      (clearStepEvents st.1 base k V.others [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) base (k+1)
          (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)])) := by
  have C := St.core
  obtain ⟨uℓ,un,ur,uy,uold,ubased,-,-⟩ := C.wordsU
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := St.wordsV
  have names : ∀ x ∈ coreNames U (graftNames V) uIn ++ [w], x ∈ st.1.2.1.map Prod.fst := fun x hx =>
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
  have hnV : st.1.2.2.Perm ([copyNode T.L ((GraftSide.asSide V).n :: V.others),
      stripNode (T.strip (!s)) (GraftSide.asSide V).ℓ (GraftSide.asSide V).y₁ (GraftSide.asSide V).y₂
        (GraftSide.asSide V).n] ++ (T.sideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X)) := by
    refine C.nodes.trans ?_
    simp only [sideNodes,graftSideNodes,GraftSide.asSide,List.flatMap_nil,List.append_nil,List.cons_append,
      List.nil_append]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]; omega
  have spec₁ := T.clearSide_spec st.1 C.wf (!s) (GraftSide.asSide V) V.others _ base k e₀ oneV hnV ndV vℓ vn
    St.othersWords vy vold vbased C.fresh C.empty.1 C.empty.2 mates
  simp only [GraftSide.asSide] at spec₁
  have val₁ := spec₁.1
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,-,legsNe₁,emp₁,len₁⟩ := spec₁
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁ val₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁ legsNe₁
  have newK : ∀ j, sweepName base k j ∉ st.1.2.1.map Prod.fst := sweepName_not_mem st.1 base k C.fresh
  have newK₁ : ∀ j, sweepName base (k+1) j ∉ st.1.2.1.map Prod.fst :=
    sweepName_not_mem st.1 base (k+1) fun e he => (C.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have vnOut : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ≠ V.n := by
    have h₁ := sub [V.n,U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] fun x => by
      simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₁ : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord st.1 x :=
    fun x hx => keep₁ x (names x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [coreNames,graftNames])) (vnOut x hx)
  have kO₁ : ∀ o ∈ U.others, macroWord m₁ o = macroWord st.1 o := fun o ho =>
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
  have k₂ : ∀ x ∈ [V.ℓ,uIn,w], macroWord m₂ x = macroWord st.1 x := fun x hx => by
    have hx' : x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto
    rw [(keep₂ x (k₁ x hx').1 (unOut x hx)).2,(k₁ x hx').2]
  have kℓU : macroWord m₂ U.ℓ = macroWord st.1 U.ℓ := by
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
  have unIn : U.n ∈ st.1.2.1.map Prod.fst := names U.n (by simp [coreNames])
  have wox : ∀ o ∈ ox, macroWord m₂ o = [(T.L.strand (!s),false)] := fun o ho => by
    rw [(keep₂ o (oxIn o ho) fun e => by
      obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ e ▸ unIn)).2]
    exact legs₁ o ho
  have woy : ∀ o ∈ oy, macroWord m₂ o = [(T.L.strand (!!s),false)] := fun o ho => by
    rw [Bool.not_not]; exact legs₂ o ho
  have four : ∀ x ∈ [V.ℓ,U.ℓ,uIn,w], x ∈ st.1.2.1.map Prod.fst := fun x hx => names x (by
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
  -- the words of the hub after the first clearing
  have uℓ₁ : macroWord m₁ U.ℓ = [(T.L.strand s,false)] := by rw [w₁ U.ℓ (by simp)]; exact uℓ
  have un₁ : macroWord m₁ U.n = [(T.L.strand s,false)] := by rw [w₁ U.n (by simp)]; exact un
  have uy₁ : macroWord m₁ U.y₂ = macroWord m₁ U.y₁ := by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy
  have uold₁ : ∀ a ∈ macroWord m₁ U.y₁, a.1 ∈ T.oldLetters := by rw [w₁ U.y₁ (by simp)]; exact uold
  have ubased₁ : PathChain T.letterPath 1 (macroWord m₁ U.y₁) := by rw [w₁ U.y₁ (by simp)]; exact ubased
  have wℓA : macroWord m₂ V.ℓ = [(T.L.strand (!s),false)] := by rw [k₂ V.ℓ (by simp)]; exact vℓ
  have wℓQ : macroWord m₂ U.ℓ = [(T.L.strand (!!s),false)] := by rw [kℓU,Bool.not_not]; exact uℓ
  have wh₁ : macroWord m₂ uIn = [(T.L.host,false)] := by rw [k₂ uIn (by simp)]; exact C.hosts uIn (by simp)
  have wh₂ : macroWord m₂ w = [(T.L.host,false)] := by rw [k₂ w (by simp)]; exact C.hosts w (by simp)
  have e : T.close2 st.1 s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  subst hoy hm₂ hox hm₁
  set M₁ := T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0) (sweepName base k 0)
    (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ with hM₁
  set E₁ := clearStepEvents st.1 base k V.others [(V.y₁,V.y₂,V.ℓ,false)] with hE₁
  set M₂ := T.clearOpt M₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
    (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀
    with hM₂
  set E₂ := clearStepEvents M₁ base (k+1) (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)] with hE₂
  rw [← List.append_assoc] at rec
  -- the clearing of the stem of the leaf
  obtain ⟨⟨c₁,lr₁,off₁⟩,ow₁⟩ := T.clearSide_carriesOwners listOne tsrc st C.wf (!s) (GraftSide.asSide V) V.others _
    base k e₀ oneV hnV ndV vℓ vn St.othersWords vy vold vbased C.fresh C.empty.1 C.empty.2 mates
    (wiringWellFormed_of_append_left rec) lr (fun j => emptyL k j le_rfl)
  simp only [GraftSide.asSide] at c₁ lr₁ off₁ ow₁
  -- the clearing of the stem of the hub
  obtain ⟨⟨c₂,lr₂,-⟩,ow₂⟩ := T.clearSide_carriesOwners listOne tsrc (st.afterMove M₁ E₁) wf₁ s U (U.r :: U.others) _
    base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU uℓ₁ un₁ wOU' uy₁ uold₁ ubased₁ fresh₁ emp₁ len₁ mates rec lr₁
    (fun j => by
      rw [off₁ _ fun j' h => by have := (sweepName_injective base h).1; omega]
      exact emptyL (k+1) j (by omega))
  -- the deletion of the face
  obtain ⟨⟨c₃,lr₃⟩,ow₃⟩ := T.deleteFace_carriesOwners listOne tsrc ((st.afterMove M₁ E₁).afterMove M₂ E₂) (!s) V.ℓ
    U.ℓ uIn w _ _ rec wf₂ legsNe₁ legsNe₂ subp nd4 away wℓA wℓQ wh₁ wh₂ wox woy lr₂
  refine ⟨⟨((c₁.trans c₂).trans c₃).of_eq (by
    rw [e]; simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil]), ?_⟩,
    (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ ow₁ ow₂) ow₃).of_eq (by
      rw [e]; simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil])⟩
  rw [replayRecord_append]
  exact lr₃.of_eq (by rw [e]; simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil])

/-- **The closing of the black leaf petal without grafts carries the labels on states whose strips carry equal
replays, keeps the replay facts and carries the owner labels** (Lemmas 14.7, 14.9, 14.23 and 14.34): from a state
of the sweep with an empty interval and no grafted decoder, the merge of the endpoint of degree two into the host
identity, the clearing of the stem of the hub at the step `k` and the deletion of the corner of `e` on its host loop,
with the labelled letters empty on the names of the steps from `k` on. -/
theorem closeBare_carriesOwners (st : MacroState) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 st.1 s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (bare : V.others = [])
    (wOU : ∀ o ∈ U.others, macroWord st.1 o = [(T.L.strand s,false)])
    (rec : WiringWellFormed (st.wiring ++
      (clearStepEvents (st.1.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
        (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) base k (U.r :: U.others)
        [(U.y₁,U.y₂,U.ℓ,false)])))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ k' j, k ≤ k' → L (sweepName base k' j) = []) :
    (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.closeBare st.1 s U V uIn w base k e₀)
      (clearStepEvents (st.1.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
        (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) base k (U.r :: U.others)
        [(U.y₁,U.y₂,U.ℓ,false)])) ∧
    LabelReplay T (st.afterMove (T.closeBare st.1 s U V uIn w base k e₀)
      (clearStepEvents (st.1.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
        (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) base k (U.r :: U.others)
        [(U.y₁,U.y₂,U.ℓ,false)]))
      (replayRecord L (clearStepEvents (st.1.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
        (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) base k (U.r :: U.others)
        [(U.y₁,U.y₂,U.ℓ,false)]))) ∧
    CarriesOwners T listOne tsrc st (st.afterMove (T.closeBare st.1 s U V uIn w base k e₀)
      (clearStepEvents (st.1.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
        (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) base k (U.r :: U.others)
        [(U.y₁,U.y₂,U.ℓ,false)])) := by
  have C := St.core
  obtain ⟨uℓ,un,ur,uy,uold,ubased,-,-⟩ := C.wordsU
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := St.wordsV
  have names : ∀ x ∈ coreNames U (graftNames V) uIn ++ [w], x ∈ st.1.2.1.map Prod.fst := fun x hx =>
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
  have hn₀ : st.1.2.2.Perm (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)] ++ (T.sideNodes s U uIn w ++ X)) := by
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
  have cw₀ : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand (!s)) V.n [(V.y₁,V.y₂,V.ℓ,false)] := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · simp only [linkLegs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact vn
      · exact vℓ
    · rw [List.mem_singleton.mp hl]; exact ⟨vy,vold,vbased⟩
  have hw : macroWord st.1 w = [(T.L.host,false)] := C.hosts w (by simp)
  have huIn : macroWord st.1 uIn = [(T.L.host,false)] := C.hosts uIn (by simp)
  obtain ⟨v₀,wf₀,n₀⟩ := T.mergeStem_spec st.1 C.wf (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)] _ hn₀ nd₀ cw₀ hw huIn
  set m₁ := st.1.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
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
  have k₁ : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord st.1 x :=
    fun x hx => ⟨(Macro.mem_names_mergeRegion st.1 _ _ _ x).mpr ⟨names x (inCore' x hx),(notI x hx).1,(notI x hx).2⟩,
      Macro.macroWord_mergeRegion st.1 _ _ _ x (notI x hx).1 (notI x hx).2⟩
  have kO₁ : ∀ o ∈ U.others, o ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ o = macroWord st.1 o := fun o ho => by
    have h₁ : o ∉ linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)] := by
      simp only [linkLegs,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨fun e => othOut o (List.mem_append_left _ ho) (e ▸ inCore V.n (by simp)),
        fun e => othOut o (List.mem_append_left _ ho) (e ▸ inCore V.ℓ (by simp))⟩
    have h₂ : o ∉ (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]).map Prod.snd := by
      rw [sndEq]; simp [(othNe o ho).1,(othNe o ho).2]
    exact ⟨(Macro.mem_names_mergeRegion st.1 _ _ _ o).mpr ⟨C.othersIn T o (List.mem_append_left _ ho),h₁,h₂⟩,
      Macro.macroWord_mergeRegion st.1 _ _ _ o h₁ h₂⟩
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
    C.fresh e ((Macro.mem_names_mergeRegion st.1 _ _ _ e).mp he).1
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
  have newK : ∀ j, sweepName base k j ∉ st.1.2.1.map Prod.fst := sweepName_not_mem st.1 base k C.fresh
  have unIn : U.n ∈ st.1.2.1.map Prod.fst := names U.n (inCore U.n (by simp))
  have kℓ : U.ℓ ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ U.ℓ = macroWord st.1 U.ℓ := by
    have a := keep₂ U.ℓ (k₁ U.ℓ (by simp)).1 (fun e => nℓ e.symm)
    exact ⟨a.1,a.2.trans (w₁ U.ℓ (by simp))⟩
  have kw : w ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ w = macroWord st.1 w := by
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
  -- the words of the hub after the merge
  have uℓ₁ : macroWord m₁ U.ℓ = [(T.L.strand s,false)] := by rw [w₁ U.ℓ (by simp)]; exact uℓ
  have un₁ : macroWord m₁ U.n = [(T.L.strand s,false)] := by rw [w₁ U.n (by simp)]; exact un
  have uy₁ : macroWord m₁ U.y₂ = macroWord m₁ U.y₁ := by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy
  have uold₁ : ∀ a ∈ macroWord m₁ U.y₁, a.1 ∈ T.oldLetters := by rw [w₁ U.y₁ (by simp)]; exact uold
  have ubased₁ : PathChain T.letterPath 1 (macroWord m₁ U.y₁) := by rw [w₁ U.y₁ (by simp)]; exact ubased
  have e : T.closeBare st.1 s U V uIn w base k e₀ = T.deleteLoop m₂ s U.ℓ w oy := by
    rw [hm₂,hoy]; rfl
  subst hoy hm₂
  -- the merge of the endpoint of degree two
  obtain ⟨⟨c₁,lr₁⟩,ow₁⟩ := T.mergeStem_carriesOwners listOne tsrc st C.wf (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)] _ hn₀
    nd₀ cw₀ hw huIn lr
  -- the clearing of the stem of the hub
  have rec₁ : WiringWellFormed ((st.afterMove m₁ []).wiring ++
      clearStepEvents m₁ base k (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)]) := by
    rw [MacroState.wiring_afterMove, List.append_nil]; exact rec
  obtain ⟨⟨c₂,lr₂,-⟩,ow₂⟩ := T.clearSide_carriesOwners listOne tsrc (st.afterMove m₁ []) wf₀ s U (U.r :: U.others) _
    base k e₀ (List.cons_ne_nil _ _) hn₁ ndU uℓ₁ un₁ wOU' uy₁ uold₁ ubased₁ fresh₁ C.empty.1 C.empty.2 mates rec₁ lr₁
    (fun j => emptyL k j le_rfl)
  -- the deletion of the corner of `e` on its host loop
  obtain ⟨⟨c₃,lr₃⟩,ow₃⟩ := T.deleteLoop_carriesOwners listOne tsrc ((st.afterMove m₁ []).afterMove
    (T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base k (U.r :: U.others) 0) (sweepName base k 0)
      (chainOut (sweepName base k 0) (clearChain base k (U.r :: U.others) 0)) e₀)
    (clearStepEvents m₁ base k (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)])) s U.ℓ w _ rec₁ wf₂ subL ℓw away legs₂ lr₂
  refine ⟨⟨((c₁.trans c₂.on).trans c₃.on).of_eq (by
    rw [e]; simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil, List.nil_append]),
    lr₃.of_eq (by
      rw [e]; simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil, List.nil_append])⟩,
    (CarriesOwners.trans_on (c₁.trans c₂.on) (CarriesOwners.trans_on c₁ ow₁ ow₂) ow₃).of_eq (by
      rw [e]; simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil, List.nil_append])⟩

end ReplayTable

end SymPlGH.Record.Direct
