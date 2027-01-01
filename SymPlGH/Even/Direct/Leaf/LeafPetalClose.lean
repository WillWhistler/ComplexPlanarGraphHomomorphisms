module

public import SymPlGH.Even.Direct.Leaf.LeafPetalGraft
public import SymPlGH.Even.Direct.Bigon.BigonCloseKeep

/-!
# The closing of the black leaf petal

See Lemma 14.9. After the sweep of the black leaf petal the face is bounded by the
two corners alone. The stem of the corner at the endpoint of degree two is cleared onto the legs of the grafted
decoders, the stem of the corner at the hub onto its other legs (`close2_steps`), and the face is deleted
(`close2_value`, when at least one decoder is grafted).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The endpoint of degree two as a side of a clearing: its COPY leg, corner leg and strip. -/
def GraftSide.asSide (V : GraftSide) : SlideSide := ⟨V.n,V.n,V.ℓ,V.y₁,V.y₂,V.n,V.n,V.others⟩

/-- **The two clearings of the closing with grafts** (Section 14): from a state of the sweep with an empty
interval and at least one grafted decoder, the clearing of the stem of the leaf onto the legs of the grafted decoders,
then that of the strip of the hub onto its other legs (`clearSide_spec`); each keeps the value, the well-formedness and
the other ribbons and writes its new legs, and the first keeps the named ribbons of the hub and of the face. -/
theorem close2_steps (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : V.others.Nodup) (oneV : V.others ≠ [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)]) :
    let m₁ := T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀
    let m₂ := T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀
    let ox := (clearChain base k V.others 0).map (·.2.1)
    let oy := (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1)
    macroDenote T.alphabet m = macroDenote T.alphabet m₁ ∧ m₁.WellFormed ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ≠ V.n → e ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ e = macroWord m e) ∧
      (∀ e ∈ m₁.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k + 1 ∧ e = sweepName base k' j) ∧
      (∀ x ∈ ox, macroWord m₁ x = [(T.L.strand (!s),false)]) ∧ (∀ x ∈ ox, ∃ j, x = sweepName base k j) ∧ ox ≠ [] ∧
      (∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x) ∧
      macroDenote T.alphabet m₁ = macroDenote T.alphabet m₂ ∧ m₂.WellFormed ∧
      (∀ e ∈ m₁.2.1.map Prod.fst, e ≠ U.n → e ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ e = macroWord m₁ e) ∧
      (∀ x ∈ oy, macroWord m₂ x = [(T.L.strand s,false)]) ∧ (∀ x ∈ oy, ∃ j, x = sweepName base (k+1) j) ∧ oy ≠ [] ∧
      ∃ J₁ J₂, m₁.2.2.Perm (T.sideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X ++
          (J₁ ++ [copyNode T.L (V.ℓ :: ox)])) ∧
        m₂.2.2.Perm ([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ uIn w,
          cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X ++ (J₁ ++ [copyNode T.L (V.ℓ :: ox)]) ++
          (J₂ ++ [copyNode T.L (U.ℓ :: oy)])) := by
  intro m₁' m₂' ox' oy'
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
  obtain ⟨val₁,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,-,legsNe₁,emp₁,len₁⟩ := spec₁
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁ val₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁ legsNe₁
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
  obtain ⟨val₂,wf₂,⟨J₂,n₂⟩,keep₂,-,legs₂,legsJ₂,-,legsNe₂,-,-⟩ := spec₂
  subst hm₁ hox
  exact ⟨val₁,wf₁,keep₁,fresh₁,legs₁,legsJ₁,legsNe₁,k₁,val₂,wf₂,keep₂,legs₂,legsJ₂,legsNe₂,J₁,J₂,n₁,n₂⟩

/-- **The value of the closing of the black leaf petal** (Lemma 14.9): from a state of the sweep with an empty interval
and at least one grafted decoder, the closed drawing is `q⁻¹` times the value and is well formed. -/
theorem close2_value (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : V.others.Nodup) (oneV : V.others ≠ [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)]) :
    macroDenote T.alphabet m = (T.q : K)⁻¹ * macroDenote T.alphabet (T.close2 m s U V uIn w base k e₀) ∧
      (T.close2 m s U V uIn w base k e₀).WellFormed := by
  have C := St.core
  obtain ⟨uℓ,-,-,-,-,-,-,-⟩ := C.wordsU
  obtain ⟨vℓ,-,-,-,-⟩ := St.wordsV
  have names : ∀ x ∈ coreNames U (graftNames V) uIn ++ [w], x ∈ m.2.1.map Prod.fst := fun x hx =>
    C.namesIn T x (by simpa using hx)
  have ndAll : (coreNames U (graftNames V) uIn ++ [w]).Nodup := by simpa using C.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (coreNames U (graftNames V) uIn ++ [w]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  obtain ⟨val₁,wf₁,-,-,legs₁,legsJ₁,legsNe₁,k₁,val₂,wf₂,keep₂,legs₂,legsJ₂,legsNe₂,J₁,J₂,n₁,n₂⟩ :=
    T.close2_steps m s U V uIn w base e₀ k X St mates ndOU ndOV oneV wOU
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at val₁ wf₁ legs₁ k₁ val₂ wf₂ keep₂ legs₂ n₁ n₂
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at legs₁ legsJ₁ legsNe₁ n₁ n₂
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at val₂ wf₂ keep₂ legs₂ n₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at legs₂ legsJ₂ legsNe₂ n₂
  have newK : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k C.fresh
  have newK₁ : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst :=
    sweepName_not_mem m base (k+1) fun e he => (C.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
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
  have del := T.macroDenote_deleteFace m₂ wf₂ (!s) V.ℓ U.ℓ uIn w ox oy legsNe₁ legsNe₂ subp nd4 away
    (by rw [k₂ V.ℓ (by simp)]; exact vℓ) (by rw [kℓU,Bool.not_not]; exact uℓ)
    (by rw [k₂ uIn (by simp)]; exact C.hosts uIn (by simp)) (by rw [k₂ w (by simp)]; exact C.hosts w (by simp))
    wox woy
  have e : T.close2 m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  rw [e]
  exact ⟨val₁.trans (val₂.trans del.1),del.2⟩

/-- **The closing of the black leaf petal keeps the other nodes and the words of the other ribbons**
(Lemma 14.9): from a
state of the sweep with an empty interval and at least one grafted decoder, the closed drawing holds the bare corner of
the hub, the other nodes `X`, the nodes `J` written by the two clearings and the two COPY nodes on the new legs (the
detached COPY node of the leaf first); a ribbon other than `U.n`, `V.n`, `V.ℓ`, `U.ℓ` and the two host ribbons of the
face keeps its name and its word. -/
theorem close2_keep (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : V.others.Nodup) (oneV : V.others ≠ [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)]) :
    (∃ J, (T.close2 m s U V uIn w base k e₀).2.2.Perm ([cornerNode (T.L.corner s) U.r U.bin U.bout] ++ X ++ J ++
      [copyNode T.L ((clearChain base k V.others 0).map (·.2.1)),
        copyNode T.L ((clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1))])) ∧
    ∀ x ∈ m.2.1.map Prod.fst, x ∉ [U.n,V.n,V.ℓ,U.ℓ,uIn,w] →
      x ∈ (T.close2 m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.close2 m s U V uIn w base k e₀) x = macroWord m x := by
  obtain ⟨-,-,keep₁,-,-,-,-,-,-,-,keep₂,-,-,-,J₁,J₂,-,n₂⟩ :=
    T.close2_steps m s U V uIn w base e₀ k X St mates ndOU ndOV oneV wOU
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at keep₁ keep₂ n₂
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₂
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at keep₂ n₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂
  -- the deletion of the face
  have p : m₂.2.2.Perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy ++
      ([cornerNode (T.L.corner s) U.r U.bin U.bout] ++ X ++ J₁ ++ J₂)) := by
    refine n₂.trans ?_
    simp only [deleteFaceNodes,Bool.not_not,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]; omega
  have e : T.close2 m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  rw [e,← hox,← hoy]
  refine ⟨⟨J₁ ++ J₂,?_⟩,fun x hx hI => ?_⟩
  · have er := eraseAll_perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy) p
    rw [eraseAll_append_left] at er
    show (eraseAll m₂.2.2 (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy) ++ [copyNode T.L ox,copyNode T.L oy]).Perm _
    refine (er.append_right _).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.refl _
  · have hn : x ≠ U.n := fun h => hI (by simp [h])
    have hv : x ≠ V.n := fun h => hI (by simp [h])
    have a₁ := keep₁ x hx hv
    have a₂ := keep₂ x a₁.1 hn
    have xI : x ∉ [V.ℓ,U.ℓ,uIn,w] := fun h => hI (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢; tauto)
    refine ⟨(mem_names_replaceRegion m₂ _ _ _ _ x).mpr (Or.inl ⟨a₂.1,xI⟩),?_⟩
    rw [show T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy = m₂.replaceRegion (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy)
      [copyNode T.L ox,copyNode T.L oy] [V.ℓ,U.ℓ,uIn,w] [] from rfl,
      macroWord_replaceRegion m₂ _ _ _ [] x xI (by simp),a₂.2,a₁.2]

end ReplayTable

end SymPlGH.Record.Direct
