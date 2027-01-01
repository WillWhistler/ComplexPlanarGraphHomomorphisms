module

public import SymPlGH.Even.Direct.Leaf.LeafNextGraftRoots

/-!
# The words of the clearing that closes the face at the hub

See Section 14. The closing of the black leaf petal clears the
strip of the hub through its COPY node onto its other legs: the new legs of that clearing carry the strand letter of the
hub and its wires, the bundle included, read the crossed word of the cleared strip (`close2_cyWords`, with grafts, from
`close2_clearWords` with the clearing of the stem of the leaf; `closeBare_cyWords`, without). The deletion of the face
and the merge of the host identity of `ay` keep them, so in the written drawing the clearing reads one word of old
letters based at the source one (`tag2_closeWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The words of the two clearings of the closing with grafts** (Section 14): from a state of the sweep
with an empty interval, the new legs of the clearing of the stem of the leaf carry the strand of the leaf and its wires
the crossing word of the strip of the leaf, and the new legs of the clearing of the strip of the hub carry the strand
letter of the hub and its wires, the bundle included, the crossed word of that strip, in the closed drawing. -/
theorem close2_clearWords (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : V.others.Nodup) (oneV : V.others ≠ [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)]) :
    ((∀ x ∈ (clearChain base k V.others 0).map (·.2.1),
      x ∈ (T.close2 m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.close2 m s U V uIn w base k e₀) x = [(T.L.strand (!s),false)]) ∧
    (∀ y ∈ sweepName base k 0 :: (clearChain base k V.others 0).map (·.2.2),
      y ∈ (T.close2 m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.close2 m s U V uIn w base k e₀) y =
          crossWord (macroWord m) (chainCross [(V.y₁,V.y₂,V.ℓ,false)]))) ∧
    (∀ x ∈ (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1),
      x ∈ (T.close2 m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.close2 m s U V uIn w base k e₀) x = [(T.L.strand s,false)]) ∧
    (∀ y ∈ sweepName base (k+1) 0 :: (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.2),
      y ∈ (T.close2 m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.close2 m s U V uIn w base k e₀) y =
          crossWord (macroWord m) (chainCross [(U.y₁,U.y₂,U.ℓ,false)])) := by
  have C := St.core
  have names : ∀ x ∈ coreNames U (graftNames V) uIn ++ [w], x ∈ m.2.1.map Prod.fst := fun x hx =>
    C.namesIn T x (by simpa using hx)
  obtain ⟨-,wf₁,-,fresh₁,legs₁,legsJ₁,-,k₁,-,-,keep₂,legs₂,legsJ₂,-,-,-,-,-⟩ :=
    T.close2_steps m s U V uIn w base e₀ k X St mates ndOU ndOV oneV wOU
  -- the wires of the clearing of `V`
  have newV : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k C.fresh
  have vnIn : V.n ∈ m.2.1.map Prod.fst := names V.n (by simp [coreNames,graftNames])
  obtain ⟨tsneV,-,BB'V,tsNeV,ndtsV,tsJV,outJV⟩ := clearChain_props base k V.others oneV
  have B'NewV : chainOut (sweepName base k 0) (clearChain base k V.others 0) ∉ m.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJV; rw [e]; exact newV j
  have wiresV := T.clearOpt_wires m C.wf (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (List.cons_ne_nil _ _) _
    (sweepName base k 0) _ e₀ tsneV rfl (newV 0) B'NewV BB'V.symm vnIn
    (by simpa [chainCross,linkOuter] using names V.y₁ (by simp [coreNames,graftNames]))
    (fun x hx => ⟨by obtain ⟨j,e⟩ := tsJV x hx; rw [e]; exact newV j,(tsNeV x hx).1,(tsNeV x hx).2⟩) ndtsV
  have namesV := (T.clearOpt_names m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
    (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀
    (fun h => newV 0 (by rw [h]; exact vnIn)) (fun h => B'NewV (by rw [h]; exact vnIn))).2 (List.cons_ne_nil _ _)
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ fresh₁ legs₁ k₁ keep₂ legs₂ wiresV namesV
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at legs₁ legsJ₁
  have w₁ := fun x hx => (k₁ x hx).2
  -- the wires of the clearing of `U`
  have newU : ∀ j, sweepName base (k+1) j ∉ m₁.2.1.map Prod.fst := sweepName_not_mem m₁ base (k+1) fresh₁
  have unIn₁ : U.n ∈ m₁.2.1.map Prod.fst := (k₁ U.n (by simp)).1
  obtain ⟨tsneU,-,BB'U,tsNeU,ndtsU,tsJU,outJU⟩ := clearChain_props base (k+1) (U.r :: U.others) (List.cons_ne_nil _ _)
  have B'NewU : chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0) ∉
      m₁.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJU; rw [e]; exact newU j
  have wiresU := T.clearOpt_wires m₁ wf₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (List.cons_ne_nil _ _) _
    (sweepName base (k+1) 0) _ e₀ tsneU rfl (newU 0) B'NewU BB'U.symm unIn₁
    (by simpa [chainCross,linkOuter] using (k₁ U.y₁ (by simp)).1)
    (fun x hx => ⟨by obtain ⟨j,e⟩ := tsJU x hx; rw [e]; exact newU j,(tsNeU x hx).1,(tsNeU x hx).2⟩) ndtsU
  have namesU := (T.clearOpt_names m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
    (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀
    (fun h => newU 0 (by rw [h]; exact unIn₁)) (fun h => B'NewU (by rw [h]; exact unIn₁))).2 (List.cons_ne_nil _ _)
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at keep₂ legs₂ wiresU namesU
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at legs₂ legsJ₂
  -- the deletion of the face keeps the names of the clearing
  have e : T.close2 m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  rw [e]
  have del : ∀ x ∈ m₂.2.1.map Prod.fst, x ∉ [V.ℓ,U.ℓ,uIn,w] →
      x ∈ (T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy).2.1.map Prod.fst ∧
        macroWord (T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy) x = macroWord m₂ x := fun x hx xI =>
    ⟨(mem_names_replaceRegion m₂ _ _ _ _ x).mpr (Or.inl ⟨hx,xI⟩),by
      rw [show T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy = m₂.replaceRegion (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy)
        [copyNode T.L ox,copyNode T.L oy] [V.ℓ,U.ℓ,uIn,w] [] from rfl,
        macroWord_replaceRegion m₂ _ _ _ [] x xI (by simp)]⟩
  have faceIn : ∀ x ∈ [V.ℓ,U.ℓ,uIn,w], x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [coreNames,graftNames])
  have outV : ∀ j, sweepName base k j ∉ [V.ℓ,U.ℓ,uIn,w] := fun j h => newV j (faceIn _ h)
  have unIn : U.n ∈ m.2.1.map Prod.fst := names U.n (by simp [coreNames])
  have neU : ∀ j, sweepName base k j ≠ U.n := fun j h => newV j (h ▸ unIn)
  have newV' : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base (k+1) fun e he =>
    (C.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have outU : ∀ j, sweepName base (k+1) j ∉ [V.ℓ,U.ℓ,uIn,w] := fun j h => newV' j (faceIn _ h)
  refine ⟨⟨fun x hx => ?_,fun y hy => ?_⟩,fun x hx => ?_,fun y hy => ?_⟩
  · have hxo : x ∈ ox := hox ▸ hx
    obtain ⟨j,rfl⟩ := legsJ₁ x hxo
    have k₂ := keep₂ _ (namesV _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))))
      (neU j)
    have dd := del _ k₂.1 (outV j)
    exact ⟨dd.1,dd.2.trans (k₂.2.trans (legs₁ _ hxo))⟩
  · obtain ⟨j,rfl⟩ := clearChain_wiresNamed base k _ y hy
    have k₂ := keep₂ _ (namesV _ (chainWires_mem _ _ tsneV _ hy)) (neU j)
    have dd := del _ k₂.1 (outV j)
    exact ⟨dd.1,dd.2.trans (k₂.2.trans (wiresV _ hy))⟩
  · have hxo : x ∈ oy := hoy ▸ hx
    obtain ⟨j,rfl⟩ := legsJ₂ x hxo
    have dd := del _ (namesU _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))))
      (outU j)
    exact ⟨dd.1,dd.2.trans (legs₂ _ hxo)⟩
  · obtain ⟨j,rfl⟩ := clearChain_wiresNamed base (k+1) _ y hy
    have dd := del _ (namesU _ (chainWires_mem _ _ tsneU _ hy)) (outU j)
    refine ⟨dd.1,dd.2.trans ((wiresU _ hy).trans (crossWord_congr _ _ _ fun e he => ?_))⟩
    have he' : e = U.y₁ := by simpa [chainCross,linkOuter] using he
    rw [he']; exact w₁ U.y₁ (by simp)

/-- **The words of the clearing at the hub in the closing with grafts** (Lemma 14.9): from a state of the sweep with an
empty interval, the new legs of the clearing of the strip of the hub carry the strand letter of the hub and its wires,
the bundle included, read the crossed word of that strip in the closed drawing. -/
theorem close2_cyWords (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : V.others.Nodup) (oneV : V.others ≠ [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)]) :
    (∀ x ∈ (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1),
      x ∈ (T.close2 m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.close2 m s U V uIn w base k e₀) x = [(T.L.strand s,false)]) ∧
    (∀ y ∈ sweepName base (k+1) 0 :: (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.2),
      y ∈ (T.close2 m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.close2 m s U V uIn w base k e₀) y =
          crossWord (macroWord m) (chainCross [(U.y₁,U.y₂,U.ℓ,false)])) :=
  (T.close2_clearWords m s U V uIn w base e₀ k X St mates ndOU ndOV oneV wOU).2

/-- **The words of the clearing at the hub in the closing without grafts** (Lemma 14.9): from a state of the sweep with
an empty interval and no grafted decoder, the new legs of the clearing of the strip of the hub carry the strand letter
of the hub and its wires, the bundle included, read the crossed word of that strip in the closed drawing. -/
theorem closeBare_cyWords (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (bare : V.others = [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)]) :
    (∀ x ∈ (clearChain base k (U.r :: U.others) 0).map (·.2.1),
      x ∈ (T.closeBare m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.closeBare m s U V uIn w base k e₀) x = [(T.L.strand s,false)]) ∧
    (∀ y ∈ sweepName base k 0 :: (clearChain base k (U.r :: U.others) 0).map (·.2.2),
      y ∈ (T.closeBare m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.closeBare m s U V uIn w base k e₀) y =
          crossWord (macroWord m) (chainCross [(U.y₁,U.y₂,U.ℓ,false)])) := by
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
  -- the wires of the clearing of the hub
  have newU : ∀ j, sweepName base k j ∉ m₁.2.1.map Prod.fst := sweepName_not_mem m₁ base k fresh₁
  have unIn₁ : U.n ∈ m₁.2.1.map Prod.fst := (k₁ U.n (by simp)).1
  obtain ⟨tsneU,-,BB'U,tsNeU,ndtsU,tsJU,outJU⟩ := clearChain_props base k (U.r :: U.others) (List.cons_ne_nil _ _)
  have B'NewU : chainOut (sweepName base k 0) (clearChain base k (U.r :: U.others) 0) ∉ m₁.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJU; rw [e]; exact newU j
  have wiresU := T.clearOpt_wires m₁ wf₀ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (List.cons_ne_nil _ _) _
    (sweepName base k 0) _ e₀ tsneU rfl (newU 0) B'NewU BB'U.symm unIn₁
    (by simpa [chainCross,linkOuter] using (k₁ U.y₁ (by simp)).1)
    (fun x hx => ⟨by obtain ⟨j,e⟩ := tsJU x hx; rw [e]; exact newU j,(tsNeU x hx).1,(tsNeU x hx).2⟩) ndtsU
  have namesU := (T.clearOpt_names m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base k (U.r :: U.others) 0)
    (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (U.r :: U.others) 0)) e₀
    (fun h => newU 0 (by rw [h]; exact unIn₁)) (fun h => B'NewU (by rw [h]; exact unIn₁))).2 (List.cons_ne_nil _ _)
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base k (U.r :: U.others) 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (U.r :: U.others) 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₂] at v₂ wf₂ n₂ keep₂ legs₂ wiresU namesU
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base k (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂ legs₂ legsJ₂ legsNe₂ ndoy
  -- the deletion of the loop keeps the names of the clearing
  have e : T.closeBare m s U V uIn w base k e₀ = T.deleteLoop m₂ s U.ℓ w oy := by
    rw [hm₂,hoy]; rfl
  rw [e,← hoy]
  have del : ∀ x ∈ m₂.2.1.map Prod.fst, x ∉ [U.ℓ,w] →
      x ∈ (T.deleteLoop m₂ s U.ℓ w oy).2.1.map Prod.fst ∧
        macroWord (T.deleteLoop m₂ s U.ℓ w oy) x = macroWord m₂ x := fun x hx xI =>
    ⟨(mem_names_replaceRegion m₂ _ _ _ _ x).mpr (Or.inl ⟨hx,xI⟩),by
      rw [show T.deleteLoop m₂ s U.ℓ w oy = m₂.replaceRegion [copyNode T.L (U.ℓ :: oy),
        cornerNode (T.L.corner s) U.ℓ w w] [copyNode T.L oy] [U.ℓ,w] [] from rfl,
        macroWord_replaceRegion m₂ _ _ _ [] x xI (by simp)]⟩
  have newK : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k C.fresh
  have outU : ∀ j, sweepName base k j ∉ [U.ℓ,w] := fun j h => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h
    · exact newK j (h ▸ names U.ℓ (inCore U.ℓ (by simp)))
    · exact newK j (h ▸ names w (inCore w (by simp)))
  refine ⟨fun x hx => ?_,fun y hy => ?_⟩
  · obtain ⟨j,rfl⟩ := legsJ₂ x hx
    have hx' : sweepName base k j ∈ (clearChain base k (U.r :: U.others) 0).map (·.2.1) := hoy ▸ hx
    have dd := del _ (namesU _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx'))))
      (outU j)
    exact ⟨dd.1,dd.2.trans (legs₂ _ hx)⟩
  · obtain ⟨j,rfl⟩ := clearChain_wiresNamed base k _ y hy
    have dd := del _ (namesU _ (chainWires_mem _ _ tsneU _ hy)) (outU j)
    refine ⟨dd.1,dd.2.trans ((wiresU _ hy).trans (crossWord_congr _ _ _ fun e he => ?_))⟩
    have he' : e = U.y₁ := by simpa [chainCross,linkOuter] using he
    rw [he']; exact w₁ U.y₁ (by simp)

/-- **The words of the clearing that closes the face at the hub, in the written drawing** (Section 14):
its new legs carry the strand letter of the hub and its wires, the bundle included, read one word of old letters based
at the source one. -/
theorem tag2_closeWords (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    (∀ x ∈ (clearChain b (tag2StepY M hostIn fringe d b)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1),
      x ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) x = [(T.L.strand (M.shore (M.face d)),false)]) ∧
    (∀ y ∈ sweepName b (tag2StepY M hostIn fringe d b) 0 :: (clearChain b (tag2StepY M hostIn fringe d b)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.2),
      y ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) y =
          macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
            (sweepName b (tag2StepY M hostIn fringe d b) 0)) ∧
    (∀ a ∈ macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
      (sweepName b (tag2StepY M hostIn fringe d b) 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
      (sweepName b (tag2StepY M hostIn fringe d b) 0)) := by
  have hry := W.tag2_hry bl hub
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have Sw := T.sweep2_end (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  obtain ⟨X',Sf,-⟩ := Sw
  have C := Sf.core
  obtain ⟨-,-,-,-,uold,ubased,-,-⟩ := C.wordsU
  obtain ⟨-,er,-,eo,-,-,-,-⟩ := sweepEnd2_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨-,-,ndCY⟩ := T.tag2_nds M m hostIn legs physical old root stem fringe W d bl hub b hb
  have Yw := T.tag2_yWords M m hostIn legs physical old root stem fringe W d bl hub b hb mates
  obtain ⟨-,-,-,-,-,-,-,wO₈⟩ := Yw
  have frame := T.sweep2_frame (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  have C₈ := St.core
  have img := sweepTrackName2_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (fun k' hk' h => by
      have h' : sweepName b 0 4 = sweepName b k' 1 := h
      have := (sweepName_injective b h').1; omega)
  have Kge : 8 + 2 * (tag1Interval M hostIn fringe d b).length ≤ (tag2StepY M hostIn fringe d b) := by
    unfold tag2StepY; split_ifs <;> omega
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  -- the crossed word of the strip of the hub at the end of the sweep
  have oX : ∀ a ∈ crossWord (macroWord mS) (chainCross [(E.1.y₁,E.1.y₂,E.1.ℓ,false)]), a.1 ∈ T.oldLetters :=
    old_crossWord _ _ _ fun e he => by
      have he' : e = E.1.y₁ := by simpa [chainCross,linkOuter] using he
      rw [he']; exact uold
  have pX : PathChain T.letterPath 1 (crossWord (macroWord mS) (chainCross [(E.1.y₁,E.1.y₂,E.1.ℓ,false)])) :=
    pathChain_crossWord _ _ _ fun e he => by
      have he' : e = E.1.y₁ := by simpa [chainCross,linkOuter] using he
      rw [he']; exact ubased
  -- the other legs of the hub at the end of the sweep
  have ndOU : (E.1.r :: E.1.others).Nodup := by rw [er,eo]; exact ndCY
  have wOU : ∀ o ∈ E.1.others, macroWord mS o = [(T.L.strand se,false)] := by
    rw [eo]
    intro o ho
    rw [(frame o (C₈.othersIn T o (List.mem_append_left _ ho)) (C₈.others o (List.mem_append_left _ ho))).2]
    exact wO₈ o ho
  -- the names of the clearing are none of the merged ribbons
  have notHy : ∀ j, sweepName b (tag2StepY M hostIn fringe d b) j ≠ τ (sweepName b 0 4) := by
    intro j h
    rcases img with e | ⟨k',-,hk',e⟩
    · have h' : sweepName b (tag2StepY M hostIn fringe d b) j = sweepName b 0 4 := h.trans e
      have := (sweepName_injective b h').1; omega
    · have h' : sweepName b (tag2StepY M hostIn fringe d b) j = sweepName b k' 1 := h.trans e
      have := (sweepName_injective b h').1; omega
  have hEr : E.1.r :: E.1.others = U.r :: U.others := by rw [er,eo]
  unfold tag2WriteHub
  split_ifs with bare
  · -- without grafts: the clearing at the step `8 + 2n`
    have stepY : (tag2StepY M hostIn fringe d b) = 8 + 2 * n := by
      unfold tag2StepY; exact ite_eq_left_iff.mpr fun h => absurd bare h
    have Dm := T.tag2BareMerge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry T.q_nonzero
      bare
    have D := T.tag2BareClose_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry T.q_nonzero
      bare X St
    dsimp only at Dm D
    obtain ⟨cC,wy,w₂,a₂⟩ := Dm
    obtain ⟨-,-,-,eV,-,wfC,-,-,-⟩ := D
    have bareV : E.2.1.others = [] := by rw [eV]; rfl
    have cw := T.closeBare_cyWords mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates
      ndOU bareV wOU
    obtain ⟨lC,wC⟩ := cw
    rw [hEr] at lC wC
    obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec _ wfC _ _ _ (List.perm_cons_erase cC) wy w₂ a₂
    have keepN : ∀ j, sweepName b (tag2StepY M hostIn fringe d b) j ∈
        (T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length).2.1.map Prod.fst →
        sweepName b (tag2StepY M hostIn fringe d b) j ∈
          (T.tag2WriteBare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
          macroWord (T.tag2WriteBare M hostIn legs root stem fringe d b m)
            (sweepName b (tag2StepY M hostIn fringe d b) j) =
            macroWord (T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length)
              (sweepName b (tag2StepY M hostIn fringe d b) j) := fun j hj => keep₂ _ hj (notHy j)
    rw [stepY] at keepN ⊢
    have w0 := wC _ List.mem_cons_self
    have k0 := keepN 0 w0.1
    refine ⟨fun x hx => ?_,fun y hy => ?_,?_,?_⟩
    · obtain ⟨j,-,rfl⟩ := (clearChain_fresh b (8 + 2 * n) _ 0).2 x (List.mem_append_left _ hx)
      have k := keepN j (lC _ hx).1
      exact ⟨k.1,k.2.trans (lC _ hx).2⟩
    · obtain ⟨j,rfl⟩ := clearChain_wiresNamed b (8 + 2 * n) _ y hy
      have k := keepN j (wC _ hy).1
      exact ⟨k.1,k.2.trans ((wC _ hy).2.trans (w0.2.symm.trans k0.2.symm))⟩
    · rw [k0.2,w0.2]; exact oX
    · rw [k0.2,w0.2]; exact pX
  · -- with grafts: the clearing at the step `8 + 2n + 1`
    push Not at bare
    have stepY : (tag2StepY M hostIn fringe d b) = 8 + 2 * n + 1 := by
      unfold tag2StepY
      exact ite_eq_right_iff.mpr fun h => absurd h (fun h' => by obtain ⟨f,hf,ne⟩ := bare; exact ne (h' f hf))
    have K₀ := T.tag2Close_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry bare X St
    have val := T.tag2Close_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry bare
    have Dm := T.tag2Merge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry bare
    dsimp only at K₀ val Dm
    obtain ⟨-,-,-,-,-,-,ndOV,oneV,-⟩ := K₀
    obtain ⟨-,wfC,-⟩ := val
    obtain ⟨cC,wy,w₂,a₂⟩ := Dm
    have cw := T.close2_cyWords mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates
      ndOU ndOV oneV wOU
    obtain ⟨lC,wC⟩ := cw
    rw [hEr] at lC wC
    obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec _ wfC _ _ _ (List.perm_cons_erase cC) wy w₂ a₂
    have keepN : ∀ j, sweepName b (tag2StepY M hostIn fringe d b) j ∈
        (T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length).2.1.map Prod.fst →
        sweepName b (tag2StepY M hostIn fringe d b) j ∈
          (T.tag2Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
          macroWord (T.tag2Write M hostIn legs root stem fringe d b m) (sweepName b (tag2StepY M hostIn fringe d b) j) =
            macroWord (T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length)
              (sweepName b (tag2StepY M hostIn fringe d b) j) := fun j hj => keep₂ _ hj (notHy j)
    rw [stepY] at keepN ⊢
    have w0 := wC _ List.mem_cons_self
    have k0 := keepN 0 w0.1
    refine ⟨fun x hx => ?_,fun y hy => ?_,?_,?_⟩
    · obtain ⟨j,-,rfl⟩ := (clearChain_fresh b (8 + 2 * n + 1) _ 0).2 x (List.mem_append_left _ hx)
      have k := keepN j (lC _ hx).1
      exact ⟨k.1,k.2.trans (lC _ hx).2⟩
    · obtain ⟨j,rfl⟩ := clearChain_wiresNamed b (8 + 2 * n + 1) _ y hy
      have k := keepN j (wC _ hy).1
      exact ⟨k.1,k.2.trans ((wC _ hy).2.trans (w0.2.symm.trans k0.2.symm))⟩
    · rw [k0.2,w0.2]; exact oX
    · rw [k0.2,w0.2]; exact pX

end ReplayTable

end SymPlGH.Record.Direct
