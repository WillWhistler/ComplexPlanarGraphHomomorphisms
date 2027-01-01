module

public import SymPlGH.Even.Direct.Bigon.BigonNextPrep
public import SymPlGH.Even.Direct.Bigon.BigonSweepNodes
public import SymPlGH.Even.Direct.Bigon.BigonTag1Write

/-!
# The physical nodes after the closing of the black bigon move

See Lemma 14.9. From a state of the sweep with an empty interval the closing of the
face clears the strip of each endpoint onto the other legs of its COPY node, around to its bare corner, and deletes the
face bounded by the two corners; on the physical nodes the two bare corners and the other nodes stay, the two moved
chains and the two COPY nodes on the new legs are written (`physOf_closeFace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The closing of the face, on the physical nodes** (Lemma 14.9). -/
theorem physOf_closeFace (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base k e₀ : ℕ) (P : List MacroVertex)
    (h : (T.physOf m.2.2).Perm (T.sideNodes s U uIn w ++ T.sideNodesV (!s) V w uIn ++ P)) :
    (T.physOf (T.closeFace m s U V uIn w base k e₀).2.2).Perm
      ([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner (!s)) V.r V.bin V.bout] ++ P ++
        (stripChain (T.strip (!s)) (sweepName base k 0) (revChain (clearChain base k (V.others ++ [V.r]) 0)) ++
          stripChain (T.strip s) (sweepName base (k+1) 0) (revChain (clearChain base (k+1) (U.r :: U.others) 0))) ++
        [copyNode T.L ((clearChain base k (V.others ++ [V.r]) 0).map (·.2.1)),
          copyNode T.L ((clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1))]) := by
  set tsV := clearChain base k (V.others ++ [V.r]) 0 with htsV
  set tsU := clearChain base (k+1) (U.r :: U.others) 0 with htsU
  set cV := stripChain (T.strip (!s)) (sweepName base k 0) (revChain tsV) with hcV
  set cU := stripChain (T.strip s) (sweepName base (k+1) 0) (revChain tsU) with hcU
  set m₁ := T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] tsV (sweepName base k 0)
    (chainOut (sweepName base k 0) tsV) e₀ with hm₁
  have h₁ : (T.physOf m₁.2.2).Perm ((T.sideNodes s U uIn w ++
      [cornerNode (T.L.corner (!s)) V.r V.bin V.bout,cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P) ++
      (cV ++ [copyNode T.L (V.ℓ :: tsV.map (·.2.1))])) := by
    refine (T.physOf_step (R := copyNode T.L (V.n :: (V.others ++ [V.r])) ::
      linkNodes (T.strip (!s)) V.n [(V.y₁,V.y₂,V.ℓ,false)])
      (P := T.sideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.r V.bin V.bout,
        cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P) (fun v hv => ?_) (h.trans ?_)
      (fun X hn => T.physOf_clearOpt m (!s) V.n (V.others ++ [V.r]) _ tsV _ _ e₀ X hn
        (clearChain_fst base k _ 0) rfl)).trans (List.Perm.of_eq ?_)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
    · rw [List.perm_iff_count]; intro v
      simp only [sideNodesV,linkNodes,Bool.false_eq_true,↓reduceIte,List.count_append,List.count_cons,
        List.count_nil,List.cons_append,List.nil_append]
      omega
    · simp only [clearOthers,List.cons_ne_nil,↓reduceIte,linkEnd,hcV]
  set m₂ := T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] tsU (sweepName base (k+1) 0)
    (chainOut (sweepName base (k+1) 0) tsU) e₀ with hm₂
  have h₂ : (T.physOf m₂.2.2).Perm (([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ uIn w,
      cornerNode (T.L.corner (!s)) V.r V.bin V.bout,cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P ++
      (cV ++ [copyNode T.L (V.ℓ :: tsV.map (·.2.1))])) ++ (cU ++ [copyNode T.L (U.ℓ :: tsU.map (·.2.1))])) := by
    refine (T.physOf_step (R := copyNode T.L (U.n :: (U.r :: U.others)) ::
      linkNodes (T.strip s) U.n [(U.y₁,U.y₂,U.ℓ,false)])
      (P := [cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ uIn w,
        cornerNode (T.L.corner (!s)) V.r V.bin V.bout,cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ P ++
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
    (P := [cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner (!s)) V.r V.bin V.bout] ++ P ++ (cV ++ cU))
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

end ReplayTable

end SymPlGH.Record.Direct
