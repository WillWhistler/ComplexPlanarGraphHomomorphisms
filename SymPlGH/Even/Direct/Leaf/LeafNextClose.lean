module

public import SymPlGH.Even.Direct.Leaf.LeafNextSweep

/-!
# The physical nodes after the closing of the black leaf petal

See Lemma 14.9. From a state of the sweep of the black leaf petal with an empty
interval, the closing with grafts (`close2`) clears the strip of the leaf onto the legs of its grafted decoders and the
strip of the hub onto the other legs of the hub, and deletes the face bounded by the two corners: on the physical nodes
the bare corner of the hub and the other nodes stay, the two moved chains and the two COPY nodes on the new legs are
written (`physOf_close2`). The closing without grafts (`closeBare`) merges the endpoint of degree two into the host
identity, which renames the other nodes by the merge of its two pairs, clears the strip of the hub and deletes the
corner of `e` with its COPY leg (`physOf_closeBare`). No other node of a state of the sweep with an empty interval reads
the host ribbon `uIn` read by the corner of the hub: its two ends are the two corners of the face
(`SweepState2.others_ne_uIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The closing of the black leaf petal with grafts, on the physical nodes** (Lemma 14.9). -/
theorem physOf_close2 (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ)
    (P : List MacroVertex)
    (h : (T.physOf m.2.2).Perm (T.sideNodes s U uIn w ++ T.graftSideNodes (!s) V w uIn ++ P)) :
    (T.physOf (T.close2 m s U V uIn w base k e₀).2.2).Perm
      ([cornerNode (T.L.corner s) U.r U.bin U.bout] ++ P ++
        (stripChain (T.strip (!s)) (sweepName base k 0) (revChain (clearChain base k V.others 0)) ++
          stripChain (T.strip s) (sweepName base (k+1) 0) (revChain (clearChain base (k+1) (U.r :: U.others) 0))) ++
        [copyNode T.L ((clearChain base k V.others 0).map (·.2.1)),
          copyNode T.L ((clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1))]) := by
  set tsV := clearChain base k V.others 0 with htsV
  set tsU := clearChain base (k+1) (U.r :: U.others) 0 with htsU
  set cV := stripChain (T.strip (!s)) (sweepName base k 0) (revChain tsV) with hcV
  set cU := stripChain (T.strip s) (sweepName base (k+1) 0) (revChain tsU) with hcU
  set m₁ := T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] tsV (sweepName base k 0)
    (chainOut (sweepName base k 0) tsV) e₀ with hm₁
  have h₁ : (T.physOf m₁.2.2).Perm ((T.sideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P) ++
      (cV ++ [copyNode T.L (V.ℓ :: tsV.map (·.2.1))])) := by
    refine (T.physOf_step (R := copyNode T.L (V.n :: V.others) ::
      linkNodes (T.strip (!s)) V.n [(V.y₁,V.y₂,V.ℓ,false)])
      (P := T.sideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P) (fun v hv => ?_) (h.trans ?_)
      (fun X hn => T.physOf_clearOpt m (!s) V.n V.others _ tsV _ _ e₀ X hn
        (clearChain_fst base k _ 0) rfl)).trans (List.Perm.of_eq ?_)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
    · rw [List.perm_iff_count]; intro v
      simp only [graftSideNodes,linkNodes,Bool.false_eq_true,↓reduceIte,List.count_append,List.count_cons,
        List.count_nil,List.cons_append,List.nil_append]
      omega
    · simp only [clearOthers,List.cons_ne_nil,↓reduceIte,linkEnd,hcV]
  set m₂ := T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] tsU (sweepName base (k+1) 0)
    (chainOut (sweepName base (k+1) 0) tsU) e₀ with hm₂
  have h₂ : (T.physOf m₂.2.2).Perm (([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ uIn w,
      cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P ++
      (cV ++ [copyNode T.L (V.ℓ :: tsV.map (·.2.1))])) ++ (cU ++ [copyNode T.L (U.ℓ :: tsU.map (·.2.1))])) := by
    refine (T.physOf_step (R := copyNode T.L (U.n :: (U.r :: U.others)) ::
      linkNodes (T.strip s) U.n [(U.y₁,U.y₂,U.ℓ,false)])
      (P := [cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ uIn w,
        cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P ++
        (cV ++ [copyNode T.L (V.ℓ :: tsV.map (·.2.1))])) (fun v hv => ?_) (h₁.trans ?_)
      (fun X hn => T.physOf_clearOpt m₁ s U.n (U.r :: U.others) _ tsU _ _ e₀ X hn
        (clearChain_fst base (k+1) _ 0) rfl)).trans (List.Perm.of_eq ?_)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
    · rw [List.perm_iff_count]; intro v
      simp only [sideNodes,linkNodes,Bool.false_eq_true,↓reduceIte,List.count_append,List.count_cons,
        List.count_nil,List.cons_append,List.nil_append]
    · simp only [clearOthers,List.cons_ne_nil,↓reduceIte,linkEnd,hcU]
  have h₃ := T.physOf_step (m := m₂)
    (m' := T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w (tsV.map (·.2.1)) (tsU.map (·.2.1)))
    (R := T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w (tsV.map (·.2.1)) (tsU.map (·.2.1)))
    (P := [cornerNode (T.L.corner s) U.r U.bin U.bout] ++ P ++ (cV ++ cU))
    (fun v hv => by
      simp only [deleteFaceNodes,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact T.physNode_copy _
      · exact T.physNode_corner _ _ _ _
      · exact T.physNode_corner _ _ _ _
      · exact T.physNode_copy _)
    (h₂.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [deleteFaceNodes,Bool.not_not,List.count_append,List.count_cons,List.count_nil,List.cons_append,
        List.nil_append]
      omega))
    (fun X hn => by
      unfold deleteFace
      refine (T.physOf_replaceRegion m₂ _ _ _ _ X hn).trans (List.Perm.of_eq ?_)
      rw [T.physOf_of_phys [copyNode T.L (tsV.map (·.2.1)),copyNode T.L (tsU.map (·.2.1))] (fun v hv => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl <;> exact T.physNode_copy _)])
  exact h₃

/-- **No other node of a state of the sweep with an empty interval reads the host ribbon of the corner of the hub**: the
two ends of that ribbon are the corner of the hub, which reads it, and the corner of the leaf, which writes it. -/
theorem SweepState2.others_ne_uIn {m : Macro} {s : Bool} {U : SlideSide} {V : GraftSide} {uIn w base e₀ k : ℕ}
    {X : List MacroVertex} (St : T.SweepState2 m s U V uIn w w [] base e₀ k X) :
    ∀ v ∈ X, ∀ p ∈ v.2, p.1 ≠ uIn := by
  have C := St.core
  have uInN : uIn ∈ m.2.1.map Prod.fst := C.namesIn T uIn (by simp [coreNames])
  have tw := C.wf.twice uIn uInN
  have hn := C.nodes
  rw [List.flatMap_nil,List.append_nil] at hn
  have e := (hn.flatMap_right (fun v => v.2.map Prod.fst)).count_eq uIn
  rw [tw] at e
  simp only [List.flatMap_append,List.count_append] at e
  have two : 2 ≤ ((T.sideNodes s U uIn w).flatMap fun v => v.2.map Prod.fst).count uIn +
      ((T.graftSideNodes (!s) V w uIn).flatMap fun v => v.2.map Prod.fst).count uIn := by
    simp only [sideNodes,graftSideNodes,cornerNode,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
      List.count_append,List.count_cons,List.count_nil,List.append_nil,beq_self_eq_true,↓reduceIte]
    omega
  have zero : (X.flatMap fun v => v.2.map Prod.fst).count uIn = 0 := by omega
  intro v hv p hp e'
  have pos : 0 < (X.flatMap fun v => v.2.map Prod.fst).count uIn :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨p,hp,e'⟩⟩)
  omega

/-- **The closing of the black leaf petal without grafts, on the physical nodes** (Lemma 14.9): the bare corner of the
hub stays, the other physical nodes are renamed by the merge of the endpoint of degree two into the host identity, and
the chain moved by the clearing of the hub and the COPY node on its new legs are written. -/
theorem physOf_closeBare (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X) (bare : V.others = []) :
    (T.physOf (T.closeBare m s U V uIn w base k e₀).2.2).Perm
      ([cornerNode (T.L.corner s) U.r U.bin U.bout] ++
        (T.physOf X).map (renameNode (mergeRename (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]))) ++
        stripChain (T.strip s) (sweepName base k 0) (revChain (clearChain base k (U.r :: U.others) 0)) ++
        [copyNode T.L ((clearChain base k (U.r :: U.others) 0).map (·.2.1))]) := by
  have C := St.core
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
  set ρ := mergeRename (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]) with hρ
  have stemEq : T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)] = T.graftSideNodes (!s) V w uIn := by
    simp [stemRegion,graftSideNodes,bare,linkNodes,linkEnd]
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
  have nd12 : ([U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,w] ++ [V.n,V.ℓ,uIn,V.y₂]).Nodup := sub _ fun x => by
    simp only [coreNames,graftNames,List.cons_append,List.nil_append,List.count_cons,List.count_append,
      List.count_nil]
    omega
  have apart : ∀ a ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,w], ∀ c ∈ [V.n,V.ℓ,uIn,V.y₂], a ≠ c :=
    fun a ha c hc e => List.disjoint_of_nodup_append nd12 ha (e ▸ hc)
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
  -- the physical nodes at the start
  have h₀ : (T.physOf m.2.2).Perm (T.graftSideNodes (!s) V w uIn ++ (T.sideNodes s U uIn w ++ T.physOf X)) := by
    have e := T.physOf_perm C.nodes
    rw [List.flatMap_nil,List.append_nil,T.physOf_append,T.physOf_append,
      T.physOf_of_phys _ (T.physNode_sideNodes _ _ _ _),T.physOf_of_phys _ (T.physNode_graftSideNodes _ _ _ _)] at e
    refine e.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append]; omega
  -- the merge of the endpoint of degree two
  set m₁ := m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)])
    (linkLegs V.n [(V.y₁,V.y₂,V.ℓ,false)]) (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)]) with hm₁
  have h₁ : (T.physOf m₁.2.2).Perm ((T.sideNodes s U uIn w ++ T.physOf X).map (renameNode ρ)) := by
    refine T.physOf_mergeStep (R := T.stemRegion (!s) V.n w uIn [(V.y₁,V.y₂,V.ℓ,false)]) _ _ (fun v hv => ?_) ?_
    · rw [stemEq] at hv; exact T.physNode_graftSideNodes _ _ _ _ v hv
    · rw [stemEq]; exact h₀
  rw [List.map_append,sideRen] at h₁
  -- the clearing of the stem of the hub
  set tsU := clearChain base k (U.r :: U.others) 0 with htsU
  set m₂ := T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] tsU (sweepName base k 0)
    (chainOut (sweepName base k 0) tsU) e₀ with hm₂
  have h₂ : (T.physOf m₂.2.2).Perm (([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ w w] ++
      (T.physOf X).map (renameNode ρ)) ++
      (stripChain (T.strip s) (sweepName base k 0) (revChain tsU) ++ [copyNode T.L (U.ℓ :: tsU.map (·.2.1))])) := by
    refine (T.physOf_step (R := copyNode T.L (U.n :: (U.r :: U.others)) ::
      linkNodes (T.strip s) U.n [(U.y₁,U.y₂,U.ℓ,false)])
      (P := [cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ w w] ++
        (T.physOf X).map (renameNode ρ)) (fun v hv => ?_) (h₁.trans ?_)
      (fun X' hn => T.physOf_clearOpt m₁ s U.n (U.r :: U.others) _ tsU _ _ e₀ X' hn
        (clearChain_fst base k _ 0) rfl)).trans (List.Perm.of_eq ?_)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
    · rw [List.perm_iff_count]; intro v
      simp only [linkNodes,Bool.false_eq_true,↓reduceIte,List.count_append,List.count_cons,List.count_nil,
        List.cons_append,List.nil_append]
    · simp only [clearOthers,List.cons_ne_nil,↓reduceIte,linkEnd]
  -- the deletion of the loop
  have h₃ := T.physOf_step (m := m₂) (m' := T.deleteLoop m₂ s U.ℓ w (tsU.map (·.2.1)))
    (R := [copyNode T.L (U.ℓ :: tsU.map (·.2.1)),cornerNode (T.L.corner s) U.ℓ w w])
    (P := [cornerNode (T.L.corner s) U.r U.bin U.bout] ++ (T.physOf X).map (renameNode ρ) ++
      stripChain (T.strip s) (sweepName base k 0) (revChain tsU))
    (fun v hv => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact T.physNode_copy _
      · exact T.physNode_corner _ _ _ _)
    (h₂.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega))
    (fun X' hn => by
      unfold deleteLoop
      refine (T.physOf_replaceRegion m₂ _ _ _ _ X' hn).trans (List.Perm.of_eq ?_)
      rw [T.physOf_cons_phys _ _ (T.physNode_copy _),T.physOf_nil])
  exact h₃

end ReplayTable

end SymPlGH.Record.Direct
