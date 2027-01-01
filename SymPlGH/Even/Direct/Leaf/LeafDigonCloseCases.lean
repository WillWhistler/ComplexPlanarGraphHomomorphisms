module

public import SymPlGH.Even.Direct.Leaf.LeafDigonClose

/-!
# The four closings of a black leaf petal whose hub has degree two

See Lemmas 14.9 and 14.11. At the end of the sweep of the digon the closing
(`closeDigon`) depends on the endpoints that received grafts: both (`closeDigonBoth`, the closing of `tag2WriteT`: both
stems cleared, the face deleted, the factor `q⁻¹`), only the hub (`closeDigonV`: the endpoint of the leaf merged into
the
host identity, the endpoint of the hub closed on its host loop, the factor `1`), only the leaf (`closeDigonU`, the
mirror), none (`closeDigonNone`: the endpoint of the leaf merged into the host identity, the chain of the hub contracted
and its lone corner deleted, the factor `q`). The closing keeps the value up to `q` to the power `digonClosingExp`, the
drawing well formed and the route typing (`closeDigon_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The exponent of `q` in the factor of the closing of the digon: `-1` when both endpoints received grafts, `0` when
one did, `1` when neither did. -/
def digonClosingExp (U V : GraftSide) : ℤ :=
  if U.others = [] then (if V.others = [] then 1 else 0) else if V.others = [] then 0 else -1

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Both endpoints grafted: the stem of the leaf cleared onto its grafts at the step `k`, that of the hub at the step
`k + 1`, and the face deleted. -/
def closeDigonBoth (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) : Macro :=
  T.deleteFace (T.clearOpt (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀)
    s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) U.others 0) (sweepName base (k+1) 0)
      (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) U.others 0)) e₀)
    (!s) V.ℓ U.ℓ uIn w ((clearChain base k V.others 0).map (·.2.1)) ((clearChain base (k+1) U.others 0).map (·.2.1))

/-- The endpoint of the leaf without graft: merged into the host identity; the endpoint of the hub closed on its host
loop. -/
def closeDigonV (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) : Macro :=
  T.closeLoopSide (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
    (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) s U w base k e₀

/-- The endpoint of the hub without graft: merged into the host identity; the endpoint of the leaf closed on its host
loop. -/
def closeDigonU (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) : Macro :=
  T.closeLoopSide (m.mergeRegion (T.stemRegion s U.n uIn w [(U.y₁,U.y₂,U.ℓ,false)])
    (linkLegs U.n [(U.y₁,U.y₂,U.ℓ,false)]) (stemPairs uIn w [(U.y₁,U.y₂,U.ℓ,false)])) (!s) V uIn base k e₀

/-- Neither endpoint grafted: the endpoint of the leaf merged into the host identity, the chain of the hub contracted
at its one-leg COPY node, and the lone corner of the hub deleted with its COPY node. -/
def closeDigonNone (m : Macro) (s : Bool) (U V : GraftSide) (uIn w : ℕ) : Macro :=
  T.deleteLoneCorner (T.dropChain (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
    (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) s U.n
      [(U.y₁,U.y₂,U.ℓ,false)]) s U.ℓ w

/-- **The closing of the digon** (Lemmas 14.9 and 14.11), by the endpoints that received grafts. -/
def closeDigon (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) : Macro :=
  if U.others = [] then
    (if V.others = [] then T.closeDigonNone m s U V uIn w else T.closeDigonU m s U V uIn w base k e₀)
  else if V.others = [] then T.closeDigonV m s U V uIn w base k e₀ else T.closeDigonBoth m s U V uIn w base k e₀

/-! ## Both endpoints grafted -/

/-- **Both endpoints grafted** (Lemma 14.9): from the end of the sweep, the closing is `q⁻¹` times the value, it is well
formed, it holds the other nodes, the nodes of the two clearings and the two COPY nodes on the new legs, the other
ribbons keep their names and words, and it is a typed step. -/
theorem closeDigonBoth_spec (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oneU : U.others ≠ []) (oneV : V.others ≠ []) :
    macroDenote T.alphabet m = (T.q : K)⁻¹ * macroDenote T.alphabet (T.closeDigonBoth m s U V uIn w base k e₀) ∧
      (T.closeDigonBoth m s U V uIn w base k e₀).WellFormed ∧
      (∃ J, (T.closeDigonBoth m s U V uIn w base k e₀).2.2.Perm (X ++ J ++
        [copyNode T.L ((clearChain base k V.others 0).map (·.2.1)),
          copyNode T.L ((clearChain base (k+1) U.others 0).map (·.2.1))])) ∧
      (∀ x ∈ m.2.1.map Prod.fst, x ∉ [V.n,U.n,V.ℓ,U.ℓ,uIn,w] →
        x ∈ (T.closeDigonBoth m s U V uIn w base k e₀).2.1.map Prod.fst ∧
          macroWord (T.closeDigonBoth m s U V uIn w base k e₀) x = macroWord m x) ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.closeDigonBoth m s U V uIn w base k e₀) := by
  have E := St.ends_vu
  obtain ⟨uℓ,un,uy,uold,ubased⟩ := E.wordsB
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := E.wordsA
  have names := E.namesIn T
  have ndAll := E.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (graftNames V ++ graftNames U ++ [w,uIn]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have inN : ∀ x ∈ [V.n,V.ℓ,V.y₁,V.y₂,U.n,U.ℓ,U.y₁,U.y₂,w,uIn], x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_left _ (by simpa [graftNames] using hx))
  have othOut : ∀ o ∈ V.others ++ U.others, o ∉ graftNames V ++ graftNames U ++ [w,uIn] := E.others
  have ndOV : V.others.Nodup := (List.nodup_append.mp E.othersNd).1
  have ndOU : U.others.Nodup := (List.nodup_append.mp E.othersNd).2.1
  have ndV : (V.others ++ [V.n,V.ℓ,V.y₁,V.y₂]).Nodup := by
    have h₁ := sub [V.n,V.ℓ,V.y₁,V.y₂] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOV,h₁,fun a ha b hb e => ?_⟩
    subst e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    exact othOut a (List.mem_append_left _ ha) (by
      rcases hb with rfl | rfl | rfl | rfl <;> simp [graftNames])
  have ndU : (U.others ++ [U.n,U.ℓ,U.y₁,U.y₂]).Nodup := by
    have h₁ := sub [U.n,U.ℓ,U.y₁,U.y₂] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOU,h₁,fun a ha b hb e => ?_⟩
    subst e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    exact othOut a (List.mem_append_right _ ha) (by
      rcases hb with rfl | rfl | rfl | rfl <;> simp [graftNames])
  -- the clearing of the stem of `V`
  have hnV : m.2.2.Perm ([copyNode T.L ((GraftSide.asSide V).n :: V.others),
      stripNode (T.strip (!s)) (GraftSide.asSide V).ℓ (GraftSide.asSide V).y₁ (GraftSide.asSide V).y₂
        (GraftSide.asSide V).n] ++ ([cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ T.graftSideNodes s U uIn w ++ X)) := by
    refine E.nodes.trans ?_
    simp only [graftSideNodes,GraftSide.asSide,List.cons_append,List.nil_append]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
  have st₁ := fun (R : RouteTyping) (P : T.PhysicalOne R) => T.clearSide_typed R P m E.wf (!s) (GraftSide.asSide V)
    V.others _ base k e₀ oneV hnV ndV vℓ vn vy vold
    vbased E.fresh E.empty.1 E.empty.2
  have spec₁ := T.clearSide_spec m E.wf (!s) (GraftSide.asSide V) V.others _ base k e₀ oneV hnV ndV vℓ vn
    E.othersA vy vold vbased E.fresh E.empty.1 E.empty.2 mates
  simp only [GraftSide.asSide] at spec₁ st₁
  have val₁ := spec₁.1
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,ndox,legsNe₁,emp₁,len₁⟩ := spec₁
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁ val₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁ legsNe₁ ndox
  have newK : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k E.fresh
  have newK₁ : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst :=
    sweepName_not_mem m base (k+1) fun e he => (E.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have vnOut : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ≠ V.n := by
    have h₁ := sub [V.n,U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₁ : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x := by
    intro x hx
    refine keep₁ x ?_ (vnOut x hx)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact inN _ (by simp)
  have kO₁ : ∀ o ∈ U.others, macroWord m₁ o = macroWord m o := fun o ho =>
    (keep₁ o (names o (List.mem_append_right _ (List.mem_append_right _ ho))) fun e =>
      othOut o (List.mem_append_right _ ho) (by rw [e]; simp [graftNames])).2
  -- the clearing of the stem of `U`
  have hnU : m₁.2.2.Perm ([copyNode T.L ((GraftSide.asSide U).n :: U.others),
      stripNode (T.strip s) (GraftSide.asSide U).ℓ (GraftSide.asSide U).y₁ (GraftSide.asSide U).y₂
        (GraftSide.asSide U).n] ++
      ([cornerNode (T.L.corner (!s)) V.ℓ w uIn,cornerNode (T.L.corner s) U.ℓ uIn w] ++ X ++
        (J₁ ++ [copyNode T.L (V.ℓ :: ox)]))) := by
    refine n₁.trans ?_
    simp only [graftSideNodes,GraftSide.asSide,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]; omega
  have w₁ := fun x hx => (k₁ x hx).2
  have wOU' : ∀ o ∈ U.others, macroWord m₁ o = [(T.L.strand s,false)] := fun o ho => by
    rw [kO₁ o ho]; exact E.othersB o ho
  have uℓ₁ : macroWord m₁ (GraftSide.asSide U).ℓ = [(T.L.strand s,false)] := by
    show macroWord m₁ U.ℓ = _; rw [w₁ U.ℓ (by simp)]; exact uℓ
  have un₁ : macroWord m₁ (GraftSide.asSide U).n = [(T.L.strand s,false)] := by
    show macroWord m₁ U.n = _; rw [w₁ U.n (by simp)]; exact un
  have uy₁ : macroWord m₁ (GraftSide.asSide U).y₂ = macroWord m₁ (GraftSide.asSide U).y₁ := by
    show macroWord m₁ U.y₂ = macroWord m₁ U.y₁; rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy
  have uold₁ : ∀ a ∈ macroWord m₁ (GraftSide.asSide U).y₁, a.1 ∈ T.oldLetters := by
    show ∀ a ∈ macroWord m₁ U.y₁, _; rw [w₁ U.y₁ (by simp)]; exact uold
  have ubased₁ : PathChain T.letterPath 1 (macroWord m₁ (GraftSide.asSide U).y₁) := by
    show PathChain _ _ (macroWord m₁ U.y₁); rw [w₁ U.y₁ (by simp)]; exact ubased
  have ndU' : (U.others ++ [(GraftSide.asSide U).n,(GraftSide.asSide U).ℓ,(GraftSide.asSide U).y₁,
      (GraftSide.asSide U).y₂]).Nodup := ndU
  have st₂ := fun (R : RouteTyping) (P : T.PhysicalOne R) => T.clearSide_typed R P m₁ wf₁ s (GraftSide.asSide U)
    U.others _ base (k+1) e₀ oneU hnU ndU' uℓ₁ un₁ uy₁
    uold₁ ubased₁ fresh₁ emp₁ len₁
  have spec₂ := T.clearSide_spec m₁ wf₁ s (GraftSide.asSide U) U.others _ base (k+1) e₀ oneU hnU ndU' uℓ₁ un₁ wOU'
    uy₁ uold₁ ubased₁ fresh₁ emp₁ len₁ mates
  simp only [GraftSide.asSide] at spec₂ st₂
  have val₂ := spec₂.1
  obtain ⟨-,wf₂,⟨J₂,n₂⟩,keep₂,-,legs₂,legsJ₂,ndoy,legsNe₂,-,-⟩ := spec₂
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) U.others 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) U.others 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at wf₂ n₂ keep₂ legs₂ st₂ val₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) U.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂ legs₂ legsJ₂ legsNe₂ ndoy
  -- the deletion of the face
  have unOut : ∀ x ∈ [V.ℓ,uIn,w], x ≠ U.n := by
    have h₁ := sub [U.n,V.ℓ,uIn,w] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₂ : ∀ x ∈ [V.ℓ,uIn,w], macroWord m₂ x = macroWord m x := fun x hx => by
    have hx' : x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    rw [(keep₂ x (k₁ x hx').1 (unOut x hx)).2,(k₁ x hx').2]
  have kℓU : macroWord m₂ U.ℓ = macroWord m U.ℓ := by
    have h₁ := sub [U.n,U.ℓ] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    rw [(keep₂ U.ℓ (k₁ U.ℓ (by simp)).1 fun e => (List.nodup_cons.mp h₁).1 (by simp [e])).2,(k₁ U.ℓ (by simp)).2]
  have oxIn : ∀ x ∈ ox, x ∈ m₁.2.1.map Prod.fst := fun x hx => by
    have hv : copyNode T.L (V.ℓ :: ox) ∈ m₁.2.2 :=
      n₁.symm.subset (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
    have hx' : x ∈ (copyNode T.L (V.ℓ :: ox)).2.map Prod.fst := by
      rw [ports_copyNode]; exact List.mem_cons_of_mem _ hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx'
    exact wf₁.ports _ hv p hp
  have unIn : U.n ∈ m.2.1.map Prod.fst := inN U.n (by simp)
  have wox : ∀ o ∈ ox, macroWord m₂ o = [(T.L.strand (!s),false)] := fun o ho => by
    rw [(keep₂ o (oxIn o ho) fun e => by
      obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ e ▸ unIn)).2]
    exact legs₁ o ho
  have woy : ∀ o ∈ oy, macroWord m₂ o = [(T.L.strand (!!s),false)] := fun o ho => by
    rw [Bool.not_not]; exact legs₂ o ho
  have four : ∀ x ∈ [V.ℓ,U.ℓ,uIn,w], x ∈ m.2.1.map Prod.fst := fun x hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact inN _ (by simp)
  have away : ∀ o ∈ ox ++ oy, o ∉ [V.ℓ,U.ℓ,uIn,w] := fun o ho h => by
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ four o h)
    · obtain ⟨j,hj⟩ := legsJ₂ o ho
      exact newK₁ j (hj ▸ four o h)
  have nd4 : [V.ℓ,U.ℓ,uIn,w].Nodup := sub _ fun x => by
    simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  have pF : m₂.2.2.Perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy ++ (X ++ J₁ ++ J₂)) := by
    refine n₂.trans ?_
    simp only [deleteFaceNodes,Bool.not_not,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]; omega
  have subp : (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy).Subperm m₂.2.2 :=
    (List.sublist_append_left _ _).subperm.trans pF.symm.subperm
  have del := T.macroDenote_deleteFace m₂ wf₂ (!s) V.ℓ U.ℓ uIn w ox oy legsNe₁ legsNe₂ subp nd4 away
    (by rw [k₂ V.ℓ (by simp)]; exact vℓ) (by rw [kℓU,Bool.not_not]; exact uℓ)
    (by rw [k₂ uIn (by simp)]; exact E.hostB) (by rw [k₂ w (by simp)]; exact E.hostA) wox woy
  have e : T.closeDigonBoth m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  rw [e]
  refine ⟨val₁.trans (val₂.trans del.1),del.2,⟨J₁ ++ J₂,?_⟩,fun x hx hI => ?_,fun R P => ?_⟩
  · have er := eraseAll_perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy) pF
    rw [eraseAll_append_left] at er
    show (eraseAll m₂.2.2 (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy) ++ [copyNode T.L ox,copyNode T.L oy]).Perm _
    refine (er.append_right _).trans ?_
    simp only [List.append_assoc]
    rw [hox,hoy]
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hI
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hI
    have a₁ := keep₁ x hx h₁
    have a₂ := keep₂ x a₁.1 h₂
    have xI : x ∉ [V.ℓ,U.ℓ,uIn,w] := by simp [h₃,h₄,h₅,h₆]
    refine ⟨(mem_names_replaceRegion m₂ _ _ _ _ x).mpr (Or.inl ⟨a₂.1,xI⟩),?_⟩
    rw [show T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy = m₂.replaceRegion (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy)
      [copyNode T.L ox,copyNode T.L oy] [V.ℓ,U.ℓ,uIn,w] [] from rfl,
      macroWord_replaceRegion m₂ _ _ _ [] x xI (by simp),a₂.2,a₁.2]
  · have disj : ∀ a ∈ ox, ∀ b ∈ oy, a ≠ b := fun a ha b hb e => by
      obtain ⟨j,hj⟩ := legsJ₁ a ha
      obtain ⟨j',hj'⟩ := legsJ₂ b hb
      have := (sweepName_injective base (hj.symm.trans (e.trans hj'))).1
      omega
    have ndAll' : ([V.ℓ,U.ℓ,uIn,w] ++ (ox ++ oy)).Nodup :=
      List.nodup_append.mpr ⟨nd4,List.nodup_append.mpr ⟨ndox,ndoy,disj⟩,fun a ha b hb e => away b hb (e ▸ ha)⟩
    have t₁ : TypedStep T R m m₁ := by rw [hm₁]; exact st₁ R P
    have t₂ : TypedStep T R m₁ m₂ := st₂ R P
    exact (t₁.trans T t₂).trans T (T.typedStep_deleteFace R P m₂ wf₂ (!s) V.ℓ U.ℓ uIn w ox oy subp
      (by simpa using ndAll'))


/-! ## One endpoint without graft -/

/-- The facts of the endpoint `B` of a `DigonEnds` needed to close it on its host loop `a` after the merge of `A`. -/
theorem DigonEnds.loop_facts {m : Macro} {tA tB : Bool} {A B : GraftSide} {a b : ℕ} {X : List MacroVertex}
    {base e₀ k : ℕ} (E : T.DigonEnds m tA tB A B a b X base e₀ k) :
    (B.others ++ [B.n,B.ℓ,B.y₁,B.y₂]).Nodup ∧ B.ℓ ≠ a ∧ B.n ≠ a ∧
      (∀ x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a], x ∉ [A.n,A.ℓ,b,A.y₂]) ∧ (∀ o ∈ B.others, o ∉ [A.n,A.ℓ,b,A.y₂]) := by
  have ndAll := E.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (graftNames A ++ graftNames B ++ [a,b]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have ndOB : B.others.Nodup := (List.nodup_append.mp E.othersNd).2.1
  have h₁ := sub [B.n,B.ℓ,B.y₁,B.y₂] fun x => by
    simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  have h₂ := sub [B.ℓ,a] fun x => by
    simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  have h₃ := sub [B.n,a] fun x => by
    simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  have h₄ := sub ([B.n,B.ℓ,B.y₁,B.y₂,a] ++ [A.n,A.ℓ,b,A.y₂]) fun x => by
    simp only [graftNames,List.cons_append,List.nil_append,List.count_cons,List.count_append,List.count_nil]; omega
  refine ⟨List.nodup_append.mpr ⟨ndOB,h₁,fun o ho y hy e => ?_⟩,by simpa using h₂,by simpa using h₃,
    fun x hx hy => List.disjoint_of_nodup_append h₄ hx hy,fun o ho h => E.others o (List.mem_append_right _ ho) ?_⟩
  · subst e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    exact E.others o (List.mem_append_right _ ho) (by rcases hy with rfl | rfl | rfl | rfl <;> simp [graftNames])
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [graftNames]

/-- **The merge of the endpoint `A` without graft, then the closing of `B` on its host loop** (Lemma 14.9): the value is
kept, the drawing stays well formed, it holds the renamed other nodes, the nodes of the clearing of `B` and the COPY
node on its new legs, the other ribbons keep their names and words, and it is a typed step. -/
theorem digonEnds_mergeClose (m : Macro) (tA tB : Bool) (A B : GraftSide) (a b : ℕ) (X : List MacroVertex)
    (base e₀ k : ℕ) (E : T.DigonEnds m tA tB A B a b X base e₀ k) (bareA : A.others = []) (oneB : B.others ≠ [])
    (hq : (T.q : K) ≠ 0) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m₁ := m.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)]) (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)])
      (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])
    macroDenote T.alphabet m = macroDenote T.alphabet (T.closeLoopSide m₁ tB B a base k e₀) ∧
      (T.closeLoopSide m₁ tB B a base k e₀).WellFormed ∧
      (∃ J, (T.closeLoopSide m₁ tB B a base k e₀).2.2.Perm
        (X.map (renameNode (mergeRename (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]))) ++ J ++
          [copyNode T.L ((clearChain base k B.others 0).map (·.2.1))])) ∧
      (∀ x ∈ m.2.1.map Prod.fst, x ∉ [A.n,A.ℓ,b,A.y₂,B.n,B.ℓ,a] →
        x ∈ (T.closeLoopSide m₁ tB B a base k e₀).2.1.map Prod.fst ∧
          macroWord (T.closeLoopSide m₁ tB B a base k e₀) x = macroWord m x) ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.closeLoopSide m₁ tB B a base k e₀) := by
  intro m₁
  obtain ⟨v₁,wf₁,hn₁,keep₁,names₁,prog₁,typ₁⟩ := T.digonEnds_mergeA m tA tB A B a b X base e₀ k E bareA
  obtain ⟨ndB,ℓa,na,apart,othApart⟩ := E.loop_facts T
  have names := E.namesIn T
  have kB : ∀ x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x := fun x hx =>
    keep₁ x (names x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [graftNames])) (apart x hx)
  obtain ⟨bℓ,bn,by',bold,bbased⟩ := E.wordsB
  have wB : T.GraftSideWords (macroWord m₁) tB B :=
    ⟨by rw [(kB B.ℓ (by simp)).2]; exact bℓ,by rw [(kB B.n (by simp)).2]; exact bn,
      by rw [(kB B.y₂ (by simp)).2,(kB B.y₁ (by simp)).2]; exact by',by rw [(kB B.y₁ (by simp)).2]; exact bold,
      by rw [(kB B.y₁ (by simp)).2]; exact bbased⟩
  have wO : ∀ o ∈ B.others, macroWord m₁ o = [(T.L.strand tB,false)] := fun o ho => by
    rw [(keep₁ o (names o (List.mem_append_right _ (List.mem_append_right _ ho))) (othApart o ho)).2]
    exact E.othersB o ho
  have fresh₁ : ∀ e ∈ m₁.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j := fun e he =>
    E.fresh e (names₁ e he)
  have emp₁ : m₁.1.word e₀ = [] := by rw [prog₁]; exact E.empty.1
  have len₁ : e₀ < m₁.1.length := by rw [prog₁]; exact E.empty.2
  obtain ⟨v₂,wf₂,⟨J,n₂⟩,keep₂,-,-,typ₂⟩ := T.loopSide_close m₁ wf₁ hq tB B a _ base k e₀ hn₁ oneB ndB ℓa na
    (kB a (by simp)).1 wB wO (by rw [(kB a (by simp)).2]; exact E.hostA) fresh₁ emp₁ len₁ mates
  refine ⟨v₁.trans v₂,wf₂,⟨J,n₂⟩,fun x hx hI => ?_,fun R P => (typ₁ R).trans T (typ₂ R P)⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hI
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hI
  have a₁ := keep₁ x hx (by simp [h₁,h₂,h₃,h₄])
  have a₂ := keep₂ x a₁.1 (by simp [h₅,h₆,h₇])
  exact ⟨a₂.1,a₂.2.trans a₁.2⟩

/-! ## Neither endpoint grafted -/

/-- **Neither endpoint grafted** (Lemmas 14.9 and 14.11): after the merge of the endpoint `A`, the chain of `B`
contracts at its one-leg COPY node and its lone corner on its host loop is deleted: the value is `q` times the value
after the closing, the drawing stays well formed, and the closing is a typed step. -/
theorem digonEnds_none (m : Macro) (tA tB : Bool) (A B : GraftSide) (a b : ℕ) (X : List MacroVertex)
    (base e₀ k : ℕ) (E : T.DigonEnds m tA tB A B a b X base e₀ k) (bareA : A.others = []) (bareB : B.others = [])
    (hq : (T.q : K) ≠ 0) :
    let m₁ := m.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)]) (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)])
      (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])
    let m₃ := T.deleteLoneCorner (T.dropChain m₁ tB B.n [(B.y₁,B.y₂,B.ℓ,false)]) tB B.ℓ a
    macroDenote T.alphabet m = (T.q : K) * macroDenote T.alphabet m₃ ∧ m₃.WellFormed ∧
      m₃.2.2.Perm ((X.map (renameNode (mergeRename (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])))).map
        (renameNode (mergeRename (chainPairs [(B.y₁,B.y₂,B.ℓ,false)])))) ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m m₃ := by
  intro m₁ m₃
  obtain ⟨v₁,wf₁,hn₁,keep₁,names₁,prog₁,typ₁⟩ := T.digonEnds_mergeA m tA tB A B a b X base e₀ k E bareA
  obtain ⟨-,ℓa,na,apart,-⟩ := E.loop_facts T
  have names := E.namesIn T
  have kB : ∀ x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x := fun x hx =>
    keep₁ x (names x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [graftNames])) (apart x hx)
  obtain ⟨bℓ,bn,by',bold,bbased⟩ := E.wordsB
  set links : List StripLink := [(B.y₁,B.y₂,B.ℓ,false)] with hlinks
  set Y := [cornerNode (T.L.corner tB) B.ℓ a a] ++ X.map (renameNode (mergeRename (stemPairs a b
    [(A.y₁,A.y₂,A.ℓ,false)]))) with hY
  have hnD : m₁.2.2.Perm ((copyNode T.L [B.n] :: linkNodes (T.strip tB) B.n links) ++ Y) := by
    refine hn₁.trans ?_
    simp only [bareB,hlinks,linkNodes,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    exact List.Perm.refl _
  have ndB4 : [B.n,B.ℓ,B.y₁,B.y₂].Nodup := nodup_of_count_le E.nd fun x => by
    simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  have ndD : (linkLegs B.n links ++ links.flatMap fun l => [l.1,l.2.1]).Nodup := by
    simpa [hlinks,linkLegs] using ndB4
  have cwD : ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand tB) B.n links := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · simp only [hlinks,linkLegs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · rw [(kB _ (by simp)).2]; exact bn
      · rw [(kB _ (by simp)).2]; exact bℓ
    · rw [hlinks,List.mem_singleton] at hl
      subst hl
      exact ⟨by rw [(kB B.y₂ (by simp)).2,(kB B.y₁ (by simp)).2]; exact by',
        by rw [(kB B.y₁ (by simp)).2]; exact bold,by rw [(kB B.y₁ (by simp)).2]; exact bbased⟩
  obtain ⟨nD,keepD,-,-⟩ := T.dropChain_spec m₁ tB B.n links Y hnD
  have wfD := T.dropChain_wellFormed m₁ wf₁ tB B.n links Y hnD ndD
  have vD := T.macroDenote_dropChain m₁ wf₁ tB B.n links Y hnD ndD cwD
  have typD := fun (R : RouteTyping) (P : T.PhysicalOne R) =>
    T.typedStep_dropChain R P m₁ wf₁ tB B.n links Y hnD ndD cwD
  have a2 : a ≠ B.y₂ := by
    have h := nodup_of_count_le E.nd (l' := [B.y₂,a]) fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true] at h
    exact Ne.symm h.1
  set mD := T.dropChain m₁ tB B.n links with hmD
  have endEq : linkEnd B.n links = B.ℓ := by simp [hlinks,linkEnd]
  have pairsEq : chainPairs links = [(B.y₁,B.y₂)] := by simp [hlinks,chainPairs]
  have ρc : renameNode (mergeRename (chainPairs links)) (cornerNode (T.L.corner tB) B.ℓ a a) =
      cornerNode (T.L.corner tB) B.ℓ a a := by
    refine renameNode_eq_self _ _ fun p hp => ?_
    rw [pairsEq]
    simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    have nd4 := ndB4
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd4
    rcases hp with rfl | rfl | rfl <;> refine mergeRename_off_snd _ _ ?_ <;> simp
    · exact nd4.2.1.2
    · exact a2
    · exact a2
  have pD : mD.2.2.Perm ([copyNode T.L [B.ℓ],cornerNode (T.L.corner tB) B.ℓ a a] ++
      (X.map (renameNode (mergeRename (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])))).map
        (renameNode (mergeRename (chainPairs links)))) := by
    refine nD.trans ?_
    rw [hY,List.map_append,List.map_singleton,ρc,endEq]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have subL : [copyNode T.L [B.ℓ],cornerNode (T.L.corner tB) B.ℓ a a].Subperm mD.2.2 :=
    (List.sublist_append_left _ _).subperm.trans pD.symm.subperm
  have kD : ∀ x ∈ [B.ℓ,a], macroWord mD x = macroWord m x := fun x hx => by
    have hx' : x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl | rfl <;> simp
    have nI : x ∉ (linkLegs B.n links).dropLast := by
      simp only [hlinks,linkLegs,List.dropLast_cons_cons,List.dropLast_singleton,List.mem_singleton]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      have nd4 := ndB4
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd4
      rcases hx with rfl | rfl
      · exact Ne.symm nd4.1.1
      · exact Ne.symm na
    have nS : x ∉ (chainPairs links).map Prod.snd := by
      rw [pairsEq]
      simp only [List.map_cons,List.map_nil,List.mem_singleton]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      have nd4 := ndB4
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd4
      rcases hx with rfl | rfl
      · exact nd4.2.1.2
      · exact a2
    rw [(keepD x (kB x hx').1 nI nS).2,(kB x hx').2]
  obtain ⟨v₃,wf₃,typ₃⟩ := T.macroDenote_deleteLoneCorner mD wfD hq tB B.ℓ a subL ℓa
    (by rw [kD B.ℓ (by simp)]; exact bℓ) (by rw [kD a (by simp)]; exact E.hostA)
  refine ⟨v₁.trans (vD.trans v₃),wf₃,?_,fun R P => (typ₁ R).trans T ((typD R P).trans T (typ₃ R))⟩
  have er := eraseAll_perm [copyNode T.L [B.ℓ],cornerNode (T.L.corner tB) B.ℓ a a] pD
  rw [eraseAll_append_left] at er
  show (eraseAll mD.2.2 [copyNode T.L [B.ℓ],cornerNode (T.L.corner tB) B.ℓ a a] ++ []).Perm _
  rw [List.append_nil]
  exact er

/-! ## The closing of the digon -/

/-- **The closing of the digon** (Lemmas 14.9 and 14.11): from the end of the sweep, the closing is `q` to the power
`digonClosingExp` times the value, the drawing stays well formed, and the closing is a typed step. -/
theorem closeDigon_value (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hq : (T.q : K) ≠ 0) :
    macroDenote T.alphabet m = (T.q : K) ^ digonClosingExp U V *
        macroDenote T.alphabet (T.closeDigon m s U V uIn w base k e₀) ∧
      (T.closeDigon m s U V uIn w base k e₀).WellFormed ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.closeDigon m s U V uIn w base k e₀) := by
  unfold closeDigon digonClosingExp
  by_cases hU : U.others = []
  · by_cases hV : V.others = []
    · simp only [hU,hV,↓reduceIte,zpow_one]
      obtain ⟨v,wf',-,typ⟩ := T.digonEnds_none m (!s) s V U w uIn X base e₀ k St.ends_vu hV hU hq
      exact ⟨v,wf',typ⟩
    · simp only [hU,hV,↓reduceIte,zpow_zero,one_mul]
      obtain ⟨v,wf',-,-,typ⟩ := T.digonEnds_mergeClose m s (!s) U V uIn w X base e₀ k St.ends_uv hU hV hq mates
      exact ⟨v,wf',typ⟩
  · by_cases hV : V.others = []
    · simp only [hU,hV,↓reduceIte,zpow_zero,one_mul]
      obtain ⟨v,wf',-,-,typ⟩ := T.digonEnds_mergeClose m (!s) s V U w uIn X base e₀ k St.ends_vu hV hU hq mates
      exact ⟨v,wf',typ⟩
    · simp only [hU,hV,↓reduceIte,zpow_neg,zpow_one]
      obtain ⟨v,wf',-,-,typ⟩ := T.closeDigonBoth_spec m s U V uIn w base e₀ k X St mates hU hV
      exact ⟨v,wf',typ⟩

end ReplayTable

end SymPlGH.Record.Direct
