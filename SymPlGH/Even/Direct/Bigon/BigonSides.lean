module

public import SymPlGH.Even.Direct.Bigon.BigonSetup

/-!
# The preparation of the endpoints of a black bigon

See Section 14. At each endpoint of the black bigon the COPY node lists
its legs in the rotation at the vertex, read from the corner `ra` of the face; the bare corner `rb` is its neighbour
across the edge along which the leaves are swept: the last leg at the endpoint `x` (before the corner of the face) and
the second leg at the endpoint `y` (after it). The clearings cross the other legs from the last to the first
(`clearChainRev`), so that the drawing stays plane.

* `ReplayTable.sideA`, `ReplayTable.sideA_core`: a strip on the empty word is inserted at `ra` and the stem of `ra` is
  cleared through the COPY node.
* `ReplayTable.sideAX_spec`, `ReplayTable.sideAY_spec`: the stem of `rb` after it: one new strip, the first of the chain
  at `x`, the last at `y`.
* `ReplayTable.sideB_core`, `ReplayTable.sideBX`, `ReplayTable.sideBY`, `ReplayTable.sideBX_spec`,
  `ReplayTable.sideBY_spec`: the COPY node is read from the bare corner, its stem is cleared, and the COPY node is read
  from the new leg of the corner of the face; every reading is a rotation of the legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The name lists of side step `A` are a rearrangement of each other. -/
theorem perm_sideA {α : Type} [DecidableEq α] (Y P Q S : List α) (c : α) :
    ((Y ++ P) ++ (Q ++ S ++ [c])).Perm ((c :: S) ++ (Y ++ (P ++ Q))) := by
  rw [List.perm_iff_count]; intro a
  simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append]
  omega

/-- The name lists of side step `B` are a rearrangement of each other. -/
theorem perm_sideB {α : Type} [DecidableEq α] (Z Q S : List α) (c : α) :
    (Z ++ (Q ++ S ++ [c])).Perm ((c :: S) ++ (Z ++ Q)) := by
  rw [List.perm_iff_count]; intro a
  simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append]
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The first half of the preparation of an endpoint (for Lemma 14.13): a strip on the empty word is inserted at
the root `ra` of the corner of the face, whose COPY node has the other legs `others`, and the stem of `ra` is cleared
through the COPY node along the chain named in the order of the crossing. -/
def sideA (m : Macro) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink) (base K e₀ : ℕ) : Macro :=
  T.clearOpt (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others) t
    (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La) (clearChainRev base (K+1) others)
    (sweepName base (K+1) 0) (chainOut (sweepName base (K+1) 0) (clearChainRev base (K+1) others)) e₀

/-- **The strip on the empty word of the first half of the preparation of an endpoint** (Section 14): the
inputs of the strip at the root `ra` of the corner of the face, the stem of `ra` among the ribbons, and the drawing with
the strip: its value, the COPY node on the new leg with the stem of `ra` behind the new strip, and the inputs of the
clearing of that stem. -/
theorem sideA_steps (m : Macro) (wf : m.WellFormed) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La) ++ Y))
    (nd : (others ++ linkLegs ra La ++ chainYs La).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    let m₁ := T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others
    let La₁ := (sweepName base K 1,sweepName base K 2,ra,false) :: La
    macroWord m ra = [(T.L.strand t,false)] ∧
    (∀ e ∈ [sweepName base K 0,sweepName base K 1,sweepName base K 2], e ∉ m.2.1.map Prod.fst) ∧
    [sweepName base K 0,sweepName base K 1,sweepName base K 2].Nodup ∧
    (∀ x ∈ linkLegs ra La ++ chainYs La, x ∈ m.2.1.map Prod.fst) ∧
    macroDenote T.alphabet m = macroDenote T.alphabet m₁ ∧ m₁.WellFormed ∧
    m₁.2.2.Perm ((copyNode T.L (sweepName base K 0 :: others) :: linkNodes (T.strip t) (sweepName base K 0) La₁) ++
      (Y ++ [bundleNode e₀ e₀ (sweepName base K 2) [],unbundleNode e₀ e₀ (sweepName base K 1) (fun e => e) []])) ∧
    (others ++ (linkLegs (sweepName base K 0) La₁ ++ chainYs La₁)).Nodup ∧
    ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand t) (sweepName base K 0) La₁ ∧
    (∀ e ∈ m₁.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j) ∧
    (∀ e ∈ m.2.1.map Prod.fst, e ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ e = macroWord m e) ∧
    (∀ o ∈ others, macroWord m₁ o = macroWord m o) ∧
    m₁.1.word e₀ = [] ∧ e₀ < m₁.1.length := by
  intro m₁ La₁
  -- the ribbons of the region
  have inM : ∀ x ∈ portList (copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La),
      x ∈ m.2.1.map Prod.fst := fun x hx => by
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) p hp'
  have copyIn : ∀ x ∈ ra :: others, x ∈ m.2.1.map Prod.fst := fun x hx =>
    inM x (by rw [portList_cons]; exact List.mem_append_left _ (by simpa [ports_copyNode] using hx))
  have AIn : ∀ x ∈ linkLegs ra La ++ chainYs La, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · by_cases hL : La = []
      · subst hL; simp only [linkLegs,List.mem_singleton] at hx; rw [hx]; exact copyIn ra List.mem_cons_self
      · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (linkLegs_mem_portList (T.strip t) ra La hL x hx)
        exact inM x (List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ hv,hp⟩)
    · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (chainYs_mem_portList (T.strip t) ra La x hx)
      exact inM x (List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ hv,hp⟩)
  have oldIn : ∀ x ∈ others ++ linkLegs ra La ++ chainYs La, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    rw [List.append_assoc] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact copyIn x (List.mem_cons_of_mem _ hx)
    · exact AIn x hx
  -- the insertion
  have newK : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have nd3 : [sweepName base K 0,sweepName base K 1,sweepName base K 2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,and_true]
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective base h).2 <;> omega
  have wra : macroWord m ra = [(T.L.strand t,false)] := cwA.1 ra (head_mem_linkLegs ra La)
  have new3 : ∀ e ∈ [sweepName base K 0,sweepName base K 1,sweepName base K 2], e ∉ m.2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact newK _
  obtain ⟨v₁,wf₁,n₁,keep₁,names₁,wra',wy,wy',prog₁⟩ := T.insertStrip_spec m wf t ra (sweepName base K 0)
    (sweepName base K 1) (sweepName base K 2) e₀ others (linkNodes (T.strip t) ra La ++ Y) hn wra new3 nd3 empty helen
  -- the inputs of the clearing of the stem of `ra`
  have hLA : linkNodes (T.strip t) (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La) =
      stripNode (T.strip t) ra (sweepName base K 1) (sweepName base K 2) (sweepName base K 0) ::
        linkNodes (T.strip t) ra La := by simp [linkNodes]
  have hn₁ : (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others).2.2.Perm
      ((copyNode T.L (sweepName base K 0 :: others) :: linkNodes (T.strip t) (sweepName base K 0)
        ((sweepName base K 1,sweepName base K 2,ra,false) :: La)) ++ (Y ++
          [bundleNode e₀ e₀ (sweepName base K 2) [],unbundleNode e₀ e₀ (sweepName base K 1) (fun e => e) []])) := by
    refine n₁.trans ?_
    rw [hLA,List.perm_iff_count]; intro v
    simp only [List.cons_append,List.nil_append,List.append_assoc,List.count_append,List.count_cons,List.count_nil]
    omega
  have oldNd : ([sweepName base K 0,sweepName base K 1,sweepName base K 2] ++
      (others ++ linkLegs ra La ++ chainYs La)).Nodup :=
    List.nodup_append.mpr ⟨nd3,nd,fun a ha b hb e => by
      subst e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact newK _ (oldIn _ hb)⟩
  have nd₁ : (others ++ (linkLegs (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
      chainYs ((sweepName base K 1,sweepName base K 2,ra,false) :: La))).Nodup := by
    refine nodup_of_count_le oldNd fun x => ?_
    simp only [linkLegs,chainYs,List.flatMap_cons,List.cons_append,List.nil_append,List.append_assoc,List.count_append,
      List.count_cons,List.count_nil]
    omega
  have k₁ : ∀ e ∈ m.2.1.map Prod.fst, macroWord (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1)
      (sweepName base K 2) e₀ others) e = macroWord m e := fun e he => (keep₁ e he).2
  have cw₁ : ChainWords (macroWord (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2)
      e₀ others)) T.oldLetters T.letterPath (T.L.strand t) (sweepName base K 0)
      ((sweepName base K 1,sweepName base K 2,ra,false) :: La) := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · rcases List.mem_cons.mp (by simpa [linkLegs] using he) with rfl | he
      · exact wra'
      · rw [k₁ e (AIn e (List.mem_append_left _ he))]; exact cwA.1 e he
    · rcases List.mem_cons.mp hl with rfl | hl
      · refine ⟨by rw [wy,wy'],fun a ha => by rw [wy] at ha; simp at ha,by rw [wy]; simp [PathChain]⟩
      · have y₁ := AIn l.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
        have y₂ := AIn l.2.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
        rw [k₁ _ y₁,k₁ _ y₂]; exact cwA.2 l hl
  have fresh₁ : ∀ e ∈ (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
      others).2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j := fun e he => by
    rcases names₁ e he with h | h
    · exact (fresh e h).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> exact Or.inr ⟨K,_,Nat.lt_succ_self K,rfl⟩
  refine ⟨wra,new3,nd3,AIn,v₁,wf₁,hn₁,nd₁,cw₁,fresh₁,keep₁,fun o ho => k₁ o (copyIn o (List.mem_cons_of_mem _ ho)),
    by rw [prog₁]; exact empty,by rw [prog₁]; exact helen⟩

/-- **The first half of the preparation of an endpoint, on the drawing**: the corner of the face sits on the COPY
node, and every other leg carries one new strip of the chain `clearChain base (K+1) others.reverse 0`, crossed from
the last leg, whose wires read one old word based at the source one. -/
theorem sideA_core (m : Macro) (wf : m.WellFormed) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ) (one : others ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La) ++ Y))
    (nd : (others ++ linkLegs ra La ++ chainYs La).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (wO : ∀ o ∈ others, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m₂ := T.sideA m t ra others La base K e₀
    let cs := clearChain base (K+1) others.reverse 0
    macroDenote T.alphabet m = macroDenote T.alphabet m₂ ∧ m₂.WellFormed ∧
    (∃ J, m₂.2.2.Perm ((copyNode T.L (linkEnd ra La :: (cs.map (·.2.1)).reverse) ::
      stripChain (T.strip t) (sweepName base (K+1) 0) cs) ++ (Y ++ J))) ∧
    (∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs ra La).dropLast →
      e ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ e = macroWord m e) ∧
    (∀ e ∈ m₂.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 2 ∧ e = sweepName base k' j) ∧
    (∀ x ∈ cs.map (·.2.1), macroWord m₂ x = [(T.L.strand t,false)]) ∧
    (∀ y ∈ sweepName base (K+1) 0 :: cs.map (·.2.2), macroWord m₂ y = macroWord m₂ (sweepName base (K+1) 0)) ∧
    (∀ a ∈ macroWord m₂ (sweepName base (K+1) 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₂ (sweepName base (K+1) 0)) ∧
    macroWord m₂ (linkEnd ra La) = [(T.L.strand t,false)] ∧
    m₂.1.word e₀ = [] ∧ e₀ < m₂.1.length := by
  intro m₂ cs
  obtain ⟨-,new3,-,AIn,v₁,wf₁,hn₁,nd₁,cw₁,fresh₁,keep₁,keepO,emp₁,len₁⟩ :=
    T.sideA_steps m wf t ra others La Y base K e₀ hn nd cwA fresh empty helen
  have wO₁ : ∀ o ∈ others, macroWord (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1)
      (sweepName base K 2) e₀ others) o = [(T.L.strand t,false)] := fun o ho => (keepO o ho).trans (wO o ho)
  obtain ⟨v₂,wf₂,n₂,keep₂,fresh₂,legs₂,wires₂,-,-,emp₂,len₂⟩ := T.clearChainGen_spec _ wf₁ t (sweepName base K 0)
    others ((sweepName base K 1,sweepName base K 2,ra,false) :: La) _ base (K+1) e₀ (List.cons_ne_nil _ _)
    (clearChainRev base (K+1) others) (stepChain_rev base (K+1) others one) hn₁ nd₁ cw₁ wO₁ fresh₁ emp₁ len₁ mates
  have m₂eq : m₂ = T.clearOpt (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
      others) t (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La)
      (clearChainRev base (K+1) others) (sweepName base (K+1) 0)
      (chainOut (sweepName base (K+1) 0) (clearChainRev base (K+1) others)) e₀ := rfl
  rw [← m₂eq] at v₂ wf₂ n₂ keep₂ fresh₂ legs₂ wires₂ emp₂ len₂
  rw [clearChainRev_new] at legs₂
  rw [clearChainRev_out] at wires₂
  -- the kept ribbons
  have notRem : ∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs ra La).dropLast →
      e ∉ clearRemoved (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La) := by
    intro e he hd h
    simp only [clearRemoved,List.cons_ne_nil,↓reduceIte,linkLegs,List.tail_cons,List.mem_cons] at h
    rcases h with rfl | h
    · exact new3 _ List.mem_cons_self he
    · exact hd h
  have keep : ∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs ra La).dropLast →
      e ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ e = macroWord m e := fun e he hd => by
    obtain ⟨h₁,h₂⟩ := keep₂ e (keep₁ e he).1 (notRem e he hd)
    exact ⟨h₁,h₂.trans (keep₁ e he).2⟩
  have ndA : (linkLegs ra La).Nodup := nodup_of_count_le nd fun x => by
    simp only [List.count_append]; omega
  have endA : linkEnd ra La ∉ (linkLegs ra La).dropLast := by
    have := ndA
    rw [linkLegs_dropLast_end] at this
    exact fun h => (List.nodup_append.mp this).2.2 _ h _ (List.mem_singleton_self _) rfl
  have endIn : linkEnd ra La ∈ m.2.1.map Prod.fst := AIn _ (List.mem_append_left _ (linkEnd_mem ra La))
  -- the wires
  have outerW : ∀ e ∈ (chainCross ((sweepName base K 1,sweepName base K 2,ra,false) :: La)).map Prod.fst,
      (∀ a ∈ macroWord (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
        others) e, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord (T.insertStrip m t ra
          (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others) e) := by
    intro e he
    simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
    obtain ⟨l,hl,rfl⟩ := he
    obtain ⟨wl,ol,pl⟩ := cw₁.2 l hl
    rcases linkOuter_mem l with h | h <;> rw [h]
    · exact ⟨ol,pl⟩
    · rw [wl]; exact ⟨ol,pl⟩
  have wB := wires₂ (sweepName base (K+1) 0) List.mem_cons_self
  have n₂' := n₂
  simp only [clearExtra,List.cons_ne_nil,↓reduceIte,revChain_clearChainRev,clearChainRev_new,linkEnd] at n₂'
  refine ⟨v₁.trans v₂,wf₂,⟨_,n₂'.trans (perm_sideA _ _ _ _ _)⟩,keep,fun e he => (fresh₂ e he).imp_right
    fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩,fun x hx => legs₂ x (List.mem_reverse.mpr hx),
    fun y hy => (wires₂ y hy).trans wB.symm,?_,?_,?_,emp₂,len₂⟩
  · rw [wB]; exact old_crossWord _ _ _ fun e he => (outerW e he).1
  · rw [wB]; exact pathChain_crossWord _ _ _ fun e he => (outerW e he).2
  · rw [(keep _ endIn endA).2]; exact cwA.1 _ (linkEnd_mem ra La)

/-- The ribbons of the stem of the bare corner `rb` are ribbons of the drawing and lie apart from the stem of the
corner of the face. -/
theorem sideA_stemB (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (others : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (os : List ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (rbO : rb ∈ others)
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup) :
    (∀ x ∈ linkLegs rb Lb ++ chainYs Lb, x ∈ m.2.1.map Prod.fst) ∧
    (∀ x ∈ linkLegs rb Lb ++ chainYs Lb, x ∉ (linkLegs ra La).dropLast) := by
  have inB : ∀ x ∈ portList (linkNodes (T.strip t) rb Lb), x ∈ m.2.1.map Prod.fst := fun x hx => by
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (hn.symm.subset (List.mem_append_right _ (List.mem_append_left _ hv))) p hp'
  have rbIn : rb ∈ m.2.1.map Prod.fst := by
    have hv : copyNode T.L (ra :: others) ∈ m.2.2 := hn.symm.subset (List.mem_append_left _ List.mem_cons_self)
    have hx : rb ∈ (copyNode T.L (ra :: others)).2.map Prod.fst := by
      rw [ports_copyNode]; exact List.mem_cons_of_mem _ rbO
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hx
    rw [← e]; exact wf.ports _ hv p hp
  refine ⟨fun x hx => ?_,fun x hx hd => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · by_cases hL : Lb = []
      · subst hL; simp only [linkLegs,List.mem_singleton] at hx; rw [hx]; exact rbIn
      · exact inB x (linkLegs_mem_portList (T.strip t) rb Lb hL x hx)
    · exact inB x (chainYs_mem_portList (T.strip t) rb Lb x hx)
  · have hA : x ∈ linkLegs ra La := List.dropLast_subset _ hd
    rcases List.mem_append.mp hx with hx | hx
    · exact (List.nodup_append.mp ndL₁).2.2 x (List.mem_append_left _ (List.mem_append_right _ hA)) x hx rfl
    · exact (List.nodup_append.mp ndL₂).2.2 x (List.mem_append_left _ (List.mem_append_right _ hA)) x hx rfl

/-- **The first half of the preparation of the endpoint `x`** (Section 14): the COPY node lists its legs from
the corner of the face `ra`, the bare corner `rb` last. After it the corner of the face sits on the COPY node, and
`rb` carries its old stem behind one new strip, the first of the chain, `(S₀ → S₂; S₁)` of the step `K + 1`, whose
wires read the concatenated word of the cleared chain. -/
theorem sideAX_spec (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: (os ++ [rb])) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m₂ := T.sideA m t ra (os ++ [rb]) La base K e₀
    let LB := (sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb
    let rest := ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse
    macroDenote T.alphabet m = macroDenote T.alphabet m₂ ∧ m₂.WellFormed ∧
    (∃ J, m₂.2.2.Perm ((copyNode T.L (linkEnd ra La :: (rest ++ [sweepName base (K+1) 1])) ::
      linkNodes (T.strip t) (sweepName base (K+1) 1) LB) ++ (Y ++ J))) ∧
    (∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs ra La).dropLast →
      e ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ e = macroWord m e) ∧
    (∀ e ∈ m₂.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 2 ∧ e = sweepName base k' j) ∧
    ChainWords (macroWord m₂) T.oldLetters T.letterPath (T.L.strand t) (sweepName base (K+1) 1) LB ∧
    (∀ x ∈ linkEnd ra La :: rest, macroWord m₂ x = [(T.L.strand t,false)]) ∧
    ((linkEnd ra La :: rest) ++ (linkLegs (sweepName base (K+1) 1) LB ++ chainYs LB)).Nodup ∧
    (∀ x ∈ rest, ∃ j, x = sweepName base (K+1) j) ∧
    m₂.1.word e₀ = [] ∧ e₀ < m₂.1.length := by
  intro m₂ LB rest
  obtain ⟨BIn,dB⟩ := T.sideA_stemB m wf t ra rb (os ++ [rb]) La Lb Y os hn (by simp) ndL₁ ndL₂
  have nd : ((os ++ [rb]) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  have wO' : ∀ o ∈ os ++ [rb], macroWord m o = [(T.L.strand t,false)] := fun o ho => by
    rcases List.mem_append.mp ho with ho | ho
    · exact wO o ho
    · rw [List.mem_singleton.mp ho]; exact cwB.1 rb (by cases Lb <;> simp [linkLegs])
  obtain ⟨v,wf₂,⟨J,n₂⟩,keep,fresh₂,legs,wires,oldW,pathW,wEnd,emp₂,len₂⟩ := T.sideA_core m wf t ra (os ++ [rb]) La
    (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (by simp) hn nd cwA wO' fresh empty helen mates
  have hcs : clearChain base (K+1) (os ++ [rb]).reverse 0 =
      (rb,sweepName base (K+1) 1,sweepName base (K+1) 2) :: clearChain base (K+1) os.reverse 2 := by
    simp [clearChain]
  rw [hcs] at n₂ legs wires
  simp only [List.map_cons,List.reverse_cons,stripChain] at n₂
  have hLB : linkNodes (T.strip t) (sweepName base (K+1) 1) LB =
      stripNode (T.strip t) rb (sweepName base (K+1) 0) (sweepName base (K+1) 2) (sweepName base (K+1) 1) ::
        linkNodes (T.strip t) rb Lb := by simp [LB,linkNodes]
  have newK₁ : ∀ j, sweepName base (K+1) j ∉ m.2.1.map Prod.fst :=
    sweepName_not_mem m base (K+1) fun e he => (fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  obtain ⟨csNd,csJ⟩ := clearChain_fresh base (K+1) (rb :: os.reverse) 0
  simp only [clearChain] at csNd csJ
  have cwLB : ChainWords (macroWord m₂) T.oldLetters T.letterPath (T.L.strand t) (sweepName base (K+1) 1) LB := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · rcases List.mem_cons.mp (by simpa [LB,linkLegs] using he) with rfl | he
      · exact legs _ (by simp)
      · rw [(keep e (BIn e (List.mem_append_left _ he)) (dB e (List.mem_append_left _ he))).2]; exact cwB.1 e he
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨wires _ (by simp),oldW,pathW⟩
      · have y₁ : l.1 ∈ linkLegs rb Lb ++ chainYs Lb := List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
        have y₂ : l.2.1 ∈ linkLegs rb Lb ++ chainYs Lb :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
        rw [(keep _ (BIn _ y₁) (dB _ y₁)).2,(keep _ (BIn _ y₂) (dB _ y₂)).2]; exact cwB.2 l hl
  -- the distinct names
  have newNd : (sweepName base (K+1) 0 :: ((sweepName base (K+1) 1 ::
      (clearChain base (K+1) os.reverse 2).map (·.2.1)) ++ (sweepName base (K+1) 2 ::
      (clearChain base (K+1) os.reverse 2).map (·.2.2)))).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,by simpa using csNd⟩
    obtain ⟨j,hj,e⟩ := csJ _ (by simpa using h)
    have := (sweepName_injective base e).2; omega
  have endIn : linkEnd ra La ∈ m.2.1.map Prod.fst := by
    have hv : copyNode T.L (ra :: (os ++ [rb])) ∈ m.2.2 := hn.symm.subset (List.mem_append_left _ List.mem_cons_self)
    by_cases hL : La = []
    · subst hL
      have hx : ra ∈ (copyNode T.L (ra :: (os ++ [rb]))).2.map Prod.fst := by
        rw [ports_copyNode]; exact List.mem_cons_self
      obtain ⟨p,hp,e⟩ := List.mem_map.mp hx
      simp only [linkEnd]; rw [← e]; exact wf.ports _ hv p hp
    · obtain ⟨v',hv',hp⟩ := List.mem_flatMap.mp (linkLegs_mem_portList (T.strip t) ra La hL _ (linkEnd_mem ra La))
      obtain ⟨p,hp',e⟩ := List.mem_map.mp hp
      rw [← e]; exact wf.ports v' (hn.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ hv'))) p hp'
  have oldNd' : (linkEnd ra La :: (linkLegs rb Lb ++ chainYs Lb)).Nodup := nodup_of_count_le ndL₂ fun x => by
    rw [linkLegs_dropLast_end ra La]
    simp only [List.count_cons,List.count_append,List.count_nil]
    omega
  have bigNd := List.nodup_append.mpr ⟨newNd,oldNd',fun a ha b hb e => by
    subst e
    have aOld : a ∈ m.2.1.map Prod.fst := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact endIn
      · exact BIn a hb
    rcases List.mem_cons.mp ha with rfl | ha
    · exact newK₁ 0 aOld
    · rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact newK₁ 1 aOld
        · obtain ⟨j,-,e⟩ := csJ a (by simp [ha])
          exact newK₁ j (e ▸ aOld)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact newK₁ 2 aOld
        · obtain ⟨j,-,e⟩ := csJ a (by simp [ha])
          exact newK₁ j (e ▸ aOld)⟩
  have ndOut : ((linkEnd ra La :: rest) ++ (linkLegs (sweepName base (K+1) 1) LB ++ chainYs LB)).Nodup :=
    nodup_of_count_le bigNd fun x => by
      simp only [LB,rest,linkLegs,chainYs,List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append,
        List.append_assoc,List.count_cons,List.count_append,List.count_nil,List.count_reverse]
      omega
  refine ⟨v,wf₂,⟨stripChain (T.strip t) (sweepName base (K+1) 2) (clearChain base (K+1) os.reverse 2) ++ J,?_⟩,keep,
    fresh₂,cwLB,fun x hx => ?_,ndOut,fun x hx => ?_,emp₂,len₂⟩
  · rw [hLB]; refine n₂.trans ?_
    rw [List.perm_iff_count]; intro w
    simp only [rest,List.cons_append,List.append_assoc,List.count_append,List.count_cons,List.count_nil]
    omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact wEnd
    · exact legs x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx))
  · obtain ⟨j,-,e⟩ := csJ x (by simp [List.mem_reverse.mp hx])
    exact ⟨j,e⟩

/-- **The first half of the preparation of the endpoint `y`** (Section 14): the COPY node lists its legs from
the corner of the face `ra`, the bare corner `rb` second. After it the corner of the face sits on the COPY node, and
`rb` carries its old stem behind one new strip, the last of the chain, `(S₂ₖ → S₂ₖ₊₂; S₂ₖ₊₁)` of the step `K + 1`
with `k` the number of the other legs `os`, whose wires read the concatenated word of the cleared chain. -/
theorem sideAY_spec (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: rb :: os) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m₂ := T.sideA m t ra (rb :: os) La base K e₀
    let f := sweepName base (K+1) (2 * os.length + 1)
    let LB := (sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb
    let rest := ((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse
    macroDenote T.alphabet m = macroDenote T.alphabet m₂ ∧ m₂.WellFormed ∧
    (∃ J, m₂.2.2.Perm ((copyNode T.L (linkEnd ra La :: f :: rest) :: linkNodes (T.strip t) f LB) ++ (Y ++ J))) ∧
    (∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs ra La).dropLast →
      e ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ e = macroWord m e) ∧
    (∀ e ∈ m₂.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 2 ∧ e = sweepName base k' j) ∧
    ChainWords (macroWord m₂) T.oldLetters T.letterPath (T.L.strand t) f LB ∧
    (∀ x ∈ linkEnd ra La :: rest, macroWord m₂ x = [(T.L.strand t,false)]) ∧
    ((linkEnd ra La :: rest) ++ (linkLegs f LB ++ chainYs LB)).Nodup ∧
    (∀ x ∈ rest, ∃ j, x = sweepName base (K+1) j) ∧
    m₂.1.word e₀ = [] ∧ e₀ < m₂.1.length := by
  intro m₂ f LB rest
  obtain ⟨BIn,dB⟩ := T.sideA_stemB m wf t ra rb (rb :: os) La Lb Y os hn List.mem_cons_self ndL₁ ndL₂
  have nd : ((rb :: os) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have wO' : ∀ o ∈ rb :: os, macroWord m o = [(T.L.strand t,false)] := fun o ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact cwB.1 o (by cases Lb <;> simp [linkLegs])
    · exact wO o ho
  obtain ⟨v,wf₂,⟨J,n₂⟩,keep,fresh₂,legs,wires,oldW,pathW,wEnd,emp₂,len₂⟩ := T.sideA_core m wf t ra (rb :: os) La
    (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (List.cons_ne_nil _ _) hn nd cwA wO' fresh empty helen mates
  set cs₀ := clearChain base (K+1) os.reverse 0 with hcs₀
  have hcs : clearChain base (K+1) (rb :: os).reverse 0 = cs₀ ++ [(rb,f,sweepName base (K+1) (2 * os.length + 2))] := by
    rw [List.reverse_cons,clearChain_append_single]; simp [f,hcs₀]
  have hout : chainOut (sweepName base (K+1) 0) cs₀ = sweepName base (K+1) (2 * os.length) := by
    rw [hcs₀,chainOut_clearChain]; simp
  rw [hcs] at n₂ legs wires
  simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,stripChain_append_single,hout] at n₂
  have hLB : linkNodes (T.strip t) f LB =
      stripNode (T.strip t) rb (sweepName base (K+1) (2 * os.length)) (sweepName base (K+1) (2 * os.length + 2)) f ::
        linkNodes (T.strip t) rb Lb := by simp [LB,linkNodes]
  have newK₁ : ∀ j, sweepName base (K+1) j ∉ m.2.1.map Prod.fst :=
    sweepName_not_mem m base (K+1) fun e he => (fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  obtain ⟨csNd,csJ⟩ := clearChain_fresh base (K+1) (rb :: os).reverse 0
  rw [hcs] at csNd csJ
  have inW : sweepName base (K+1) (2 * os.length) ∈ sweepName base (K+1) 0 ::
      (cs₀ ++ [(rb,f,sweepName base (K+1) (2 * os.length + 2))]).map (·.2.2) := by
    obtain ⟨Z,hZ⟩ := chainOut_perm (sweepName base (K+1) 0) cs₀
    rw [hout] at hZ
    have := hZ.symm.subset List.mem_cons_self
    rcases List.mem_cons.mp this with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by simp only [List.map_append]; exact List.mem_append_left _ h)
  have cwLB : ChainWords (macroWord m₂) T.oldLetters T.letterPath (T.L.strand t) f LB := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · rcases List.mem_cons.mp (by simpa [LB,linkLegs] using he) with rfl | he
      · exact legs _ (by simp)
      · rw [(keep e (BIn e (List.mem_append_left _ he)) (dB e (List.mem_append_left _ he))).2]; exact cwB.1 e he
    · rcases List.mem_cons.mp hl with rfl | hl
      · have w₁ := wires _ inW
        have w₂ := wires (sweepName base (K+1) (2 * os.length + 2)) (by simp)
        refine ⟨w₂.trans w₁.symm,?_,?_⟩
        · show ∀ a ∈ macroWord m₂ (sweepName base (K+1) (2 * os.length)), a.1 ∈ T.oldLetters
          rw [w₁]; exact oldW
        · show PathChain T.letterPath 1 (macroWord m₂ (sweepName base (K+1) (2 * os.length)))
          rw [w₁]; exact pathW
      · have y₁ : l.1 ∈ linkLegs rb Lb ++ chainYs Lb := List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
        have y₂ : l.2.1 ∈ linkLegs rb Lb ++ chainYs Lb :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
        rw [(keep _ (BIn _ y₁) (dB _ y₁)).2,(keep _ (BIn _ y₂) (dB _ y₂)).2]; exact cwB.2 l hl
  -- the distinct names
  have newNd₀ : (sweepName base (K+1) 0 :: ((cs₀ ++ [(rb,f,sweepName base (K+1) (2 * os.length + 2))]).map (·.2.1) ++
      (cs₀ ++ [(rb,f,sweepName base (K+1) (2 * os.length + 2))]).map (·.2.2))).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,csNd⟩
    obtain ⟨j,hj,e⟩ := csJ _ h
    have := (sweepName_injective base e).2; omega
  obtain ⟨Z,hZ⟩ := chainOut_perm (sweepName base (K+1) 0) cs₀
  rw [hout] at hZ
  have p : (sweepName base (K+1) 0 :: ((cs₀ ++ [(rb,f,sweepName base (K+1) (2 * os.length + 2))]).map (·.2.1) ++
      (cs₀ ++ [(rb,f,sweepName base (K+1) (2 * os.length + 2))]).map (·.2.2))).Perm
      ((sweepName base (K+1) (2 * os.length) :: Z) ++
        (sweepName base (K+1) (2 * os.length + 2) :: f :: cs₀.map (·.2.1))) := by
    refine List.Perm.trans ?_ (hZ.append_right _)
    rw [List.perm_iff_count]; intro w
    simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,List.append_assoc,List.count_cons,
      List.count_append,List.count_nil]
    omega
  have newNd := p.nodup_iff.mp newNd₀
  have newIn : ∀ a ∈ (sweepName base (K+1) (2 * os.length) :: Z) ++
      (sweepName base (K+1) (2 * os.length + 2) :: f :: cs₀.map (·.2.1)), a ∉ m.2.1.map Prod.fst := by
    intro a ha aOld
    rcases List.mem_cons.mp (p.symm.subset ha) with rfl | ha
    · exact newK₁ 0 aOld
    · obtain ⟨j,-,e⟩ := csJ a ha
      exact newK₁ j (e ▸ aOld)
  have endIn : linkEnd ra La ∈ m.2.1.map Prod.fst := by
    have hv : copyNode T.L (ra :: rb :: os) ∈ m.2.2 := hn.symm.subset (List.mem_append_left _ List.mem_cons_self)
    by_cases hL : La = []
    · subst hL
      have hx : ra ∈ (copyNode T.L (ra :: rb :: os)).2.map Prod.fst := by rw [ports_copyNode]; exact List.mem_cons_self
      obtain ⟨p,hp,e⟩ := List.mem_map.mp hx
      simp only [linkEnd]; rw [← e]; exact wf.ports _ hv p hp
    · obtain ⟨v',hv',hp⟩ := List.mem_flatMap.mp (linkLegs_mem_portList (T.strip t) ra La hL _ (linkEnd_mem ra La))
      obtain ⟨p,hp',e⟩ := List.mem_map.mp hp
      rw [← e]; exact wf.ports v' (hn.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ hv'))) p hp'
  have oldNd' : (linkEnd ra La :: (linkLegs rb Lb ++ chainYs Lb)).Nodup := nodup_of_count_le ndL₂ fun x => by
    rw [linkLegs_dropLast_end ra La]
    simp only [List.count_cons,List.count_append,List.count_nil]
    omega
  have bigNd := List.nodup_append.mpr ⟨newNd,oldNd',fun a ha b hb e => by
    subst e
    refine newIn a ha ?_
    rcases List.mem_cons.mp hb with rfl | hb
    · exact endIn
    · exact BIn a hb⟩
  have ndOut : ((linkEnd ra La :: rest) ++ (linkLegs f LB ++ chainYs LB)).Nodup :=
    nodup_of_count_le bigNd fun x => by
      simp only [LB,rest,← hcs₀,linkLegs,chainYs,List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append,
        List.append_assoc,List.count_cons,List.count_append,List.count_nil,List.count_reverse]
      omega
  refine ⟨v,wf₂,⟨stripChain (T.strip t) (sweepName base (K+1) 0) cs₀ ++ J,?_⟩,keep,fresh₂,cwLB,fun x hx => ?_,ndOut,
    fun x hx => ?_,emp₂,len₂⟩
  · rw [hLB]; refine n₂.trans ?_
    rw [List.perm_iff_count]; intro w
    simp only [rest,← hcs₀,List.cons_append,List.append_assoc,List.count_append,List.count_cons,List.count_nil]
    omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact wEnd
    · exact legs x (by simp only [List.map_append,List.mem_append]; exact Or.inl (List.mem_reverse.mp hx))
  · obtain ⟨j,-,e⟩ := csJ x (by
      simp only [List.map_append,List.mem_append]; exact Or.inl (Or.inl (List.mem_reverse.mp hx)))
    exact ⟨j,e⟩

/-- **The clearing of the stem of the bare corner** (Section 14): the stem `L` of the leg `f` of a COPY node with the
other legs `others` is cleared along the chain named in the order of the crossing: the new COPY node, the moved strips
of the chain `clearChain base K others.reverse 0` and the words of their wires. -/
theorem sideB_core (m : Macro) (wf : m.WellFormed) (t : Bool) (f : ℕ) (others : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ []) (one : others ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (f :: others) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : (others ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ others, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m₂ := T.clearOpt m t f L (clearChainRev base K others) (sweepName base K 0)
      (chainOut (sweepName base K 0) (clearChainRev base K others)) e₀
    let cs := clearChain base K others.reverse 0
    macroDenote T.alphabet m = macroDenote T.alphabet m₂ ∧ m₂.WellFormed ∧
    (∃ J, m₂.2.2.Perm ((copyNode T.L (linkEnd f L :: (cs.map (·.2.1)).reverse) ::
      stripChain (T.strip t) (sweepName base K 0) cs) ++ (Z ++ J))) ∧
    (∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs f L).dropLast →
      e ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ e = macroWord m e) ∧
    (∀ e ∈ m₂.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j) ∧
    (∀ x ∈ cs.map (·.2.1), macroWord m₂ x = [(T.L.strand t,false)]) ∧
    (∀ y ∈ sweepName base K 0 :: cs.map (·.2.2), macroWord m₂ y = macroWord m₂ (sweepName base K 0)) ∧
    (∀ a ∈ macroWord m₂ (sweepName base K 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₂ (sweepName base K 0)) ∧
    macroWord m₂ (linkEnd f L) = [(T.L.strand t,false)] ∧
    m₂.1.word e₀ = [] ∧ e₀ < m₂.1.length := by
  intro m₂ cs
  obtain ⟨v₂,wf₂,n₂,keep₂,fresh₂,legs₂,wires₂,-,-,emp₂,len₂⟩ := T.clearChainGen_spec m wf t f others L Z base K e₀
    lne (clearChainRev base K others) (stepChain_rev base K others one) hn nd cw wO fresh empty helen mates
  rw [clearChainRev_new] at legs₂
  rw [clearChainRev_out] at wires₂
  have rem : clearRemoved f L = (linkLegs f L).dropLast := by
    have dl : (linkLegs f L).dropLast = f :: (linkLegs f L).tail.dropLast := by
      rcases L with _ | ⟨⟨y₁,y₂,nx,fr⟩,L'⟩
      · exact absurd rfl lne
      · simp only [linkLegs,List.tail_cons]
        rw [linkLegs_eq_cons_tail nx L',List.dropLast_cons_cons]
    simp only [clearRemoved,lne,↓reduceIte,dl]
  have ndL : (linkLegs f L).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have endL : linkEnd f L ∉ (linkLegs f L).dropLast := by
    have := ndL
    rw [linkLegs_dropLast_end] at this
    exact fun h => (List.nodup_append.mp this).2.2 _ h _ (List.mem_singleton_self _) rfl
  have inM : ∀ x ∈ portList (copyNode T.L (f :: others) :: linkNodes (T.strip t) f L), x ∈ m.2.1.map Prod.fst :=
    fun x hx => by
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      exact wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) p hp'
  have endIn : linkEnd f L ∈ m.2.1.map Prod.fst := inM _ (by
    rw [portList_cons]
    exact List.mem_append_right _ (linkLegs_mem_portList _ f L lne _ (linkEnd_mem f L)))
  have outerW : ∀ e ∈ (chainCross L).map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e) := by
    intro e he
    simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
    obtain ⟨l,hl,rfl⟩ := he
    obtain ⟨wl,ol,pl⟩ := cw.2 l hl
    rcases linkOuter_mem l with h | h <;> rw [h]
    · exact ⟨ol,pl⟩
    · rw [wl]; exact ⟨ol,pl⟩
  have wB := wires₂ (sweepName base K 0) List.mem_cons_self
  have n₂' := n₂
  simp only [clearExtra,lne,↓reduceIte,revChain_clearChainRev,clearChainRev_new] at n₂'
  refine ⟨v₂,wf₂,⟨_,n₂'.trans (perm_sideB _ _ _ _)⟩,fun e he hd => keep₂ e he (by rw [rem]; exact hd),fresh₂,
    fun x hx => legs₂ x (List.mem_reverse.mpr hx),fun y hy => (wires₂ y hy).trans wB.symm,?_,?_,?_,emp₂,len₂⟩
  · rw [wB]; exact old_crossWord _ _ _ fun e he => (outerW e he).1
  · rw [wB]; exact pathChain_crossWord _ _ _ fun e he => (outerW e he).2
  · rw [(keep₂ _ endIn (by rw [rem]; exact endL)).2]; exact cw.1 _ (linkEnd_mem f L)

/-- The second half of the preparation of the endpoint `y`: the COPY node `ℓ :: f :: rest` (the corner of the face `ℓ`,
then the bare corner `f`) is read from `f`, the stem of `f` is cleared, and the COPY node is read from the new leg of
`ℓ`. -/
def sideBY (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) : Macro :=
  T.permCopy (T.clearOpt (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))) t f L (clearChainRev base K (rest ++ [ℓ]))
      (sweepName base K 0) (chainOut (sweepName base K 0) (clearChainRev base K (rest ++ [ℓ]))) e₀)
    (linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (·.2.1))
    (sweepName base K 1 :: linkEnd f L :: ((clearChain base K rest.reverse 2).map (·.2.1)).reverse)

/-- **The second half of the preparation of the endpoint `y`** (Section 14): the bare corner is bare, and the
corner of the face carries one strip `(S₀ → S₂; S₁)` of the step `K`, the first of the chain, whose wires read the
concatenated word of the cleared chain; the COPY node lists the new leg of the corner of the face, the bare corner,
then the other legs. -/
theorem sideBY_spec (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: f :: rest) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ ℓ :: rest, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m' := T.sideBY m t ℓ f rest L base K e₀
    let others := ((clearChain base K rest.reverse 2).map (·.2.1)).reverse
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧ m'.WellFormed ∧
    (∃ J, m'.2.2.Perm ([copyNode T.L (sweepName base K 1 :: linkEnd f L :: others),
      stripNode (T.strip t) ℓ (sweepName base K 0) (sweepName base K 2) (sweepName base K 1)] ++ (Z ++ J))) ∧
    (∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs f L).dropLast →
      e ∈ m'.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e) ∧
    (∀ e ∈ m'.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j) ∧
    (∀ x ∈ sweepName base K 1 :: linkEnd f L :: ℓ :: others, macroWord m' x = [(T.L.strand t,false)]) ∧
    macroWord m' (sweepName base K 2) = macroWord m' (sweepName base K 0) ∧
    (∀ a ∈ macroWord m' (sweepName base K 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m' (sweepName base K 0)) ∧
    (∀ x ∈ others, ∃ j, 2 < j ∧ x = sweepName base K j) ∧ others.Nodup ∧
    m'.1.word e₀ = [] ∧ e₀ < m'.1.length := by
  intro m' others
  -- read the COPY node from `f`
  have pr : (ℓ :: f :: rest).Perm (f :: (rest ++ [ℓ])) := (List.perm_append_singleton ℓ (f :: rest)).symm
  obtain ⟨v₁,wf₁,n₁⟩ := T.permCopy_spec m wf (ℓ :: f :: rest) (f :: (rest ++ [ℓ])) pr
    (linkNodes (T.strip t) f L ++ Z) hn
  have m₁eq : m.replaceRegion [copyNode T.L (ℓ :: f :: rest)] [copyNode T.L (f :: (rest ++ [ℓ]))] [] [] =
    T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ])) := rfl
  rw [m₁eq] at v₁ wf₁ n₁
  have hn₁ : (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))).2.2.Perm
      ((copyNode T.L (f :: (rest ++ [ℓ])) :: linkNodes (T.strip t) f L) ++ Z) := by
    refine n₁.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have w₁ := T.permCopy_word m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))
  have cw₁ : ChainWords (macroWord (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ])))) T.oldLetters T.letterPath
      (T.L.strand t) f L := ⟨fun e he => by rw [w₁]; exact cw.1 e he,fun l hl => by rw [w₁,w₁]; exact cw.2 l hl⟩
  have nd₁ : ((rest ++ [ℓ]) ++ (linkLegs f L ++ chainYs L)).Nodup :=
    ((List.perm_append_singleton ℓ rest).append_right _).nodup_iff.mpr nd
  obtain ⟨v₂,wf₂,⟨J,n₂⟩,keep₂,fresh₂,legs₂,wires₂,oldW,pathW,wEnd,emp₂,len₂⟩ := T.sideB_core _ wf₁ t f (rest ++ [ℓ]) L
    Z base K e₀ lne (by simp) hn₁ nd₁ cw₁
    (fun o ho => by rw [w₁]; exact wO o ((List.perm_append_singleton ℓ rest).subset ho))
    (fun e he => fresh e (T.permCopy_names' m _ _ e he)) (by rw [T.permCopy_prog]; exact empty)
    (by rw [T.permCopy_prog]; exact helen) mates
  have hcs : clearChain base K (rest ++ [ℓ]).reverse 0 =
      (ℓ,sweepName base K 1,sweepName base K 2) :: clearChain base K rest.reverse 2 := by simp [clearChain]
  rw [hcs] at n₂ legs₂ wires₂
  simp only [List.map_cons,List.reverse_cons,stripChain] at n₂
  -- read the COPY node from the new leg of `ℓ`
  have hl : linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (·.2.1) =
      linkEnd f L :: (others ++ [sweepName base K 1]) := by
    rw [clearChainRev_new,hcs]; simp [others]
  have pr₂ : (linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (·.2.1)).Perm
      (sweepName base K 1 :: linkEnd f L :: others) := by
    rw [hl,List.perm_iff_count]; intro a; simp only [List.count_cons,List.count_append,List.count_nil]; omega
  obtain ⟨v₃,wf₃,n₃⟩ := T.permCopy_spec _ wf₂ (linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (·.2.1))
    (sweepName base K 1 :: linkEnd f L :: others) pr₂
    ((stripNode (T.strip t) ℓ (sweepName base K 0) (sweepName base K 2) (sweepName base K 1) ::
      stripChain (T.strip t) (sweepName base K 2) (clearChain base K rest.reverse 2)) ++ (Z ++ J))
    (by rw [hl]; exact n₂)
  have wP : ∀ x, macroWord m' x = macroWord (T.clearOpt (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))) t f L
      (clearChainRev base K (rest ++ [ℓ])) (sweepName base K 0)
      (chainOut (sweepName base K 0) (clearChainRev base K (rest ++ [ℓ]))) e₀) x := fun x => T.permCopy_word _ _ _ x
  have ndL : (linkLegs f L).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have ℓL : ℓ ∉ (linkLegs f L).dropLast := fun h =>
    (List.nodup_append.mp nd).2.2 ℓ List.mem_cons_self ℓ (List.mem_append_left _ (List.dropLast_subset _ h)) rfl
  have inM : ∀ x ∈ portList (copyNode T.L (ℓ :: f :: rest) :: linkNodes (T.strip t) f L), x ∈ m.2.1.map Prod.fst :=
    fun x hx => by
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      exact wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) p hp'
  have ℓIn : ℓ ∈ m.2.1.map Prod.fst := inM ℓ (by simp [portList,ports_copyNode])
  have keep : ∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs f L).dropLast →
      e ∈ m'.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e := fun e he hd => by
    have h₁ := T.permCopy_names m (ℓ :: f :: rest) (f :: (rest ++ [ℓ])) e he
    have h₂ := keep₂ e h₁.1 hd
    have h₃ := T.permCopy_names _ (linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (·.2.1))
      (sweepName base K 1 :: linkEnd f L :: others) e h₂.1
    exact ⟨h₃.1,h₃.2.trans (h₂.2.trans h₁.2)⟩
  obtain ⟨cNd,cJ⟩ := clearChain_fresh base K rest.reverse 2
  refine ⟨v₁.trans (v₂.trans v₃),wf₃,⟨stripChain (T.strip t) (sweepName base K 2)
    (clearChain base K rest.reverse 2) ++ J,n₃.trans ?_⟩,keep,fun e he => fresh₂ e (T.permCopy_names' _ _ _ e he),
    fun x hx => ?_,?_,by rw [wP]; exact oldW,by rw [wP]; exact pathW,
    fun x hx => cJ x (List.mem_append_left _ (List.mem_reverse.mp hx)),
    List.nodup_reverse.mpr (List.nodup_append.mp cNd).1,emp₂,len₂⟩
  · rw [List.perm_iff_count]; intro v
    simp only [List.cons_append,List.singleton_append,List.append_assoc,List.count_append,List.count_cons,
      List.count_nil]
    omega
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · rw [wP]; exact legs₂ _ (by simp)
    · rw [wP]; exact wEnd
    · rw [(keep _ ℓIn ℓL).2]; exact wO _ List.mem_cons_self
    · rw [wP]; exact legs₂ x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx))
  · rw [wP,wP,wires₂ _ (by simp)]

/-- The second half of the preparation of the endpoint `x`: the COPY node `ℓ :: rest ++ [f]` (the corner of the face
`ℓ`, the bare corner `f` last) is read from `f`, the stem of `f` is cleared, and the COPY node is read from the new leg
of `ℓ`. -/
def sideBX (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) : Macro :=
  T.permCopy (T.clearOpt (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)) t f L (clearChainRev base K (ℓ :: rest))
      (sweepName base K 0) (chainOut (sweepName base K 0) (clearChainRev base K (ℓ :: rest))) e₀)
    (linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (·.2.1))
    (sweepName base K (2 * rest.length + 1) ::
      (((clearChain base K rest.reverse 0).map (·.2.1)).reverse ++ [linkEnd f L]))

/-- **The second half of the preparation of the endpoint `x`** (Section 14): the bare corner is bare, and the
corner of the face carries one strip `(S₂ₖ → S₂ₖ₊₂; S₂ₖ₊₁)` of the step `K`, the last of the chain, `k` the number of
the other legs `rest`, whose wires read the concatenated word of the cleared chain; the COPY node lists the new leg of
the corner of the face, the other legs, then the bare corner. -/
theorem sideBX_spec (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: (rest ++ [f])) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ ℓ :: rest, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m' := T.sideBX m t ℓ f rest L base K e₀
    let n := sweepName base K (2 * rest.length + 1)
    let y₁ := sweepName base K (2 * rest.length)
    let y₂ := sweepName base K (2 * rest.length + 2)
    let others := ((clearChain base K rest.reverse 0).map (·.2.1)).reverse
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧ m'.WellFormed ∧
    (∃ J, m'.2.2.Perm ([copyNode T.L (n :: (others ++ [linkEnd f L])),stripNode (T.strip t) ℓ y₁ y₂ n] ++ (Z ++ J))) ∧
    (∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs f L).dropLast →
      e ∈ m'.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e) ∧
    (∀ e ∈ m'.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j) ∧
    (∀ x ∈ n :: linkEnd f L :: ℓ :: others, macroWord m' x = [(T.L.strand t,false)]) ∧
    macroWord m' y₂ = macroWord m' y₁ ∧
    (∀ a ∈ macroWord m' y₁, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m' y₁) ∧
    (∀ x ∈ others, ∃ j, x = sweepName base K j) ∧ (y₁ :: n :: y₂ :: others).Nodup ∧
    m'.1.word e₀ = [] ∧ e₀ < m'.1.length := by
  intro m' n y₁ y₂ others
  -- read the COPY node from `f`
  have pr : (ℓ :: (rest ++ [f])).Perm (f :: ℓ :: rest) := List.perm_append_singleton f (ℓ :: rest)
  obtain ⟨v₁,wf₁,n₁⟩ := T.permCopy_spec m wf (ℓ :: (rest ++ [f])) (f :: ℓ :: rest) pr
    (linkNodes (T.strip t) f L ++ Z) hn
  have m₁eq : m.replaceRegion [copyNode T.L (ℓ :: (rest ++ [f]))] [copyNode T.L (f :: ℓ :: rest)] [] [] =
    T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest) := rfl
  rw [m₁eq] at v₁ wf₁ n₁
  have hn₁ : (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)).2.2.Perm
      ((copyNode T.L (f :: ℓ :: rest) :: linkNodes (T.strip t) f L) ++ Z) := by
    refine n₁.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have w₁ := T.permCopy_word m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)
  have cw₁ : ChainWords (macroWord (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest))) T.oldLetters T.letterPath
      (T.L.strand t) f L := ⟨fun e he => by rw [w₁]; exact cw.1 e he,fun l hl => by rw [w₁,w₁]; exact cw.2 l hl⟩
  obtain ⟨v₂,wf₂,⟨J,n₂⟩,keep₂,fresh₂,legs₂,wires₂,oldW,pathW,wEnd,emp₂,len₂⟩ := T.sideB_core _ wf₁ t f (ℓ :: rest) L
    Z base K e₀ lne (List.cons_ne_nil _ _) hn₁ nd cw₁ (fun o ho => by rw [w₁]; exact wO o ho)
    (fun e he => fresh e (T.permCopy_names' m _ _ e he)) (by rw [T.permCopy_prog]; exact empty)
    (by rw [T.permCopy_prog]; exact helen) mates
  set cs₀ := clearChain base K rest.reverse 0 with hcs₀
  have hcs : clearChain base K (ℓ :: rest).reverse 0 = cs₀ ++ [(ℓ,n,y₂)] := by
    rw [List.reverse_cons,clearChain_append_single]; simp [n,y₂,hcs₀]
  have hout : chainOut (sweepName base K 0) cs₀ = y₁ := by
    rw [hcs₀,chainOut_clearChain]; simp [y₁]
  rw [hcs] at n₂ legs₂ wires₂
  simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,stripChain_append_single,hout] at n₂
  -- read the COPY node from the new leg of `ℓ`
  have hl : linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (·.2.1) = linkEnd f L :: n :: others := by
    rw [clearChainRev_new,hcs]; simp [others,hcs₀]
  have pr₂ : (linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (·.2.1)).Perm (n :: (others ++ [linkEnd f L])) := by
    rw [hl,List.perm_iff_count]; intro a; simp only [List.count_cons,List.count_append,List.count_nil]; omega
  obtain ⟨v₃,wf₃,n₃⟩ := T.permCopy_spec _ wf₂ (linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (·.2.1))
    (n :: (others ++ [linkEnd f L])) pr₂
    ((stripChain (T.strip t) (sweepName base K 0) cs₀ ++ [stripNode (T.strip t) ℓ y₁ y₂ n]) ++ (Z ++ J))
    (by rw [hl]; exact n₂)
  have wP : ∀ x, macroWord m' x = macroWord (T.clearOpt (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)) t f L
      (clearChainRev base K (ℓ :: rest)) (sweepName base K 0)
      (chainOut (sweepName base K 0) (clearChainRev base K (ℓ :: rest))) e₀) x := fun x => T.permCopy_word _ _ _ x
  have ℓL : ℓ ∉ (linkLegs f L).dropLast := fun h =>
    (List.nodup_append.mp nd).2.2 ℓ List.mem_cons_self ℓ (List.mem_append_left _ (List.dropLast_subset _ h)) rfl
  have inM : ∀ x ∈ portList (copyNode T.L (ℓ :: (rest ++ [f])) :: linkNodes (T.strip t) f L),
      x ∈ m.2.1.map Prod.fst := fun x hx => by
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) p hp'
  have ℓIn : ℓ ∈ m.2.1.map Prod.fst := inM ℓ (by simp [portList,ports_copyNode])
  have keep : ∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs f L).dropLast →
      e ∈ m'.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e := fun e he hd => by
    have h₁ := T.permCopy_names m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest) e he
    have h₂ := keep₂ e h₁.1 hd
    have h₃ := T.permCopy_names _ (linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (·.2.1))
      (n :: (others ++ [linkEnd f L])) e h₂.1
    exact ⟨h₃.1,h₃.2.trans (h₂.2.trans h₁.2)⟩
  -- the names
  obtain ⟨csNd,csJ⟩ := clearChain_fresh base K (ℓ :: rest).reverse 0
  rw [hcs] at csNd csJ
  obtain ⟨Zs,hZ⟩ := chainOut_perm (sweepName base K 0) cs₀
  rw [hout] at hZ
  have newNd₀ : (sweepName base K 0 :: ((cs₀ ++ [(ℓ,n,y₂)]).map (·.2.1) ++ (cs₀ ++ [(ℓ,n,y₂)]).map (·.2.2))).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,csNd⟩
    obtain ⟨j,hj,e⟩ := csJ _ h
    have := (sweepName_injective base e).2; omega
  have p : (sweepName base K 0 :: ((cs₀ ++ [(ℓ,n,y₂)]).map (·.2.1) ++ (cs₀ ++ [(ℓ,n,y₂)]).map (·.2.2))).Perm
      ((y₁ :: Zs) ++ (y₂ :: n :: cs₀.map (·.2.1))) := by
    refine List.Perm.trans ?_ (hZ.append_right _)
    rw [List.perm_iff_count]; intro w
    simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,List.append_assoc,List.count_cons,
      List.count_append,List.count_nil]
    omega
  have newNd := p.nodup_iff.mp newNd₀
  have y₁In : y₁ ∈ sweepName base K 0 :: (cs₀ ++ [(ℓ,n,y₂)]).map (·.2.2) := by
    have := hZ.symm.subset List.mem_cons_self
    rcases List.mem_cons.mp this with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by simp only [List.map_append]; exact List.mem_append_left _ h)
  refine ⟨v₁.trans (v₂.trans v₃),wf₃,⟨stripChain (T.strip t) (sweepName base K 0) cs₀ ++ J,n₃.trans ?_⟩,keep,
    fun e he => fresh₂ e (T.permCopy_names' _ _ _ e he),fun x hx => ?_,?_,?_,?_,fun x hx => ?_,?_,emp₂,len₂⟩
  · rw [List.perm_iff_count]; intro v
    simp only [List.cons_append,List.singleton_append,List.append_assoc,List.count_append,List.count_cons,
      List.count_nil]
    omega
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · rw [wP]; exact legs₂ _ (by simp)
    · rw [wP]; exact wEnd
    · rw [(keep _ ℓIn ℓL).2]; exact wO _ List.mem_cons_self
    · rw [wP]; exact legs₂ x (by simp only [List.map_append,List.mem_append]; exact Or.inl (List.mem_reverse.mp hx))
  · rw [wP,wP,wires₂ _ (by simp),wires₂ _ y₁In]
  · rw [wP,wires₂ _ y₁In]; exact oldW
  · rw [wP,wires₂ _ y₁In]; exact pathW
  · obtain ⟨j,-,e⟩ := csJ x (by
      simp only [List.map_append,List.mem_append]; exact Or.inl (Or.inl (List.mem_reverse.mp hx)))
    exact ⟨j,e⟩
  · refine nodup_of_count_le newNd fun x => ?_
    simp only [others,← hcs₀,List.cons_append,List.count_cons,List.count_append,List.count_reverse]
    omega

end ReplayTable

end SymPlGH.Record.Direct
