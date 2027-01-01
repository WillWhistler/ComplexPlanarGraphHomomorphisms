module

public import SymPlGH.Even.Direct.ChainWalk

/-!
# Clearing a stem when it carries strips

Lemma 14.8 (the internal strip through the second tree is cleared by
Lemma 14.7, then the bare COPY vertices are fused) and Lemma 14.23 (bare roots). A
writer clears the stem of a corner through its COPY node when the stem carries strips, and leaves the
drawing unchanged when the stem is already bare (`ReplayTable.clearOpt`). In both cases the corner leg
is afterwards a leg of the COPY node, the other legs are the new legs of the moved strips (or the old
legs), and the ribbons outside the cleared chain keep their words.

* `Macro.keep_replaceRegion`: a ribbon outside the removed and the new ribbons keeps its word.
* `ReplayTable.clearOpt`, `ReplayTable.clearOpt_spec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Replacing a region keeps an old ribbon name and its word. -/
theorem Macro.keep_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) (e : ℕ)
    (he : e ∈ m.2.1.map Prod.fst) (eI : e ∉ I) (eF : e ∉ fresh.map Prod.fst) :
    e ∈ (m.replaceRegion R R' I fresh).2.1.map Prod.fst ∧
      macroWord (m.replaceRegion R R' I fresh) e = macroWord m e :=
  ⟨(mem_names_replaceRegion m R R' I fresh e).mpr (Or.inl ⟨he,eI⟩),macroWord_replaceRegion m R R' I fresh e eI eF⟩

/-- Every ribbon name after replacing a region is old or fresh. -/
theorem Macro.names_replaceRegion_sub (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (e : ℕ) (he : e ∈ (m.replaceRegion R R' I fresh).2.1.map Prod.fst) :
    e ∈ m.2.1.map Prod.fst ∨ e ∈ fresh.map Prod.fst := by
  rcases (mem_names_replaceRegion m R R' I fresh e).mp he with h | h
  · exact Or.inl h.1
  · exact Or.inr h

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A drawing with the legs of one COPY node listed in another order. -/
def permCopy (m : Macro) (l l' : List ℕ) : Macro := m.replaceRegion [copyNode T.L l] [copyNode T.L l'] [] []

/-- Permuting a copy keeps every ribbon name and its word. -/
theorem permCopy_names (m : Macro) (l l' : List ℕ) (e : ℕ) (he : e ∈ m.2.1.map Prod.fst) :
    e ∈ (T.permCopy m l l').2.1.map Prod.fst ∧ macroWord (T.permCopy m l l') e = macroWord m e :=
  Macro.keep_replaceRegion m _ _ [] [] e he (by simp) (by simp)

/-- Every ribbon name after permuting a copy is old. -/
theorem permCopy_names' (m : Macro) (l l' : List ℕ) (e : ℕ) (he : e ∈ (T.permCopy m l l').2.1.map Prod.fst) :
    e ∈ m.2.1.map Prod.fst := by
  rcases Macro.names_replaceRegion_sub m _ _ [] [] e he with h | h
  · exact h
  · simp at h

/-- Permuting a copy keeps the ribbon words. -/
theorem permCopy_word (m : Macro) (l l' : List ℕ) (e : ℕ) : macroWord (T.permCopy m l l') e = macroWord m e :=
  macroWord_replaceRegion m _ _ [] [] e (by simp) (by simp)

/-- Permuting a copy keeps the program. -/
theorem permCopy_prog (m : Macro) (l l' : List ℕ) : (T.permCopy m l l').1 = m.1 := rfl

/-- Permuting a copy keeps the ribbon names. -/
theorem permCopy_names_eq (m : Macro) (l l' : List ℕ) : (T.permCopy m l l').2.1 = m.2.1 := by
  simp [permCopy, Macro.replaceRegion]

/-- **The legs of a COPY node may be listed in another order** (the COPY coupon reads only whether all
its legs carry one colour, Lemma 14.23): value, well-formedness and nodes. -/
theorem permCopy_spec (m : Macro) (wf : m.WellFormed) (l l' : List ℕ) (p : l.Perm l') (X : List MacroVertex)
    (hn : m.2.2.Perm ([copyNode T.L l] ++ X)) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.replaceRegion [copyNode T.L l] [copyNode T.L l'] [] []) ∧
      (m.replaceRegion [copyNode T.L l] [copyNode T.L l'] [] []).WellFormed ∧
      (m.replaceRegion [copyNode T.L l] [copyNode T.L l'] [] []).2.2.Perm (X ++ [copyNode T.L l']) := by
  have sub : [copyNode T.L l].Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have ports : (portList [copyNode T.L l']).Perm (portList [copyNode T.L l]) := by
    simp only [portList,copyNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map,Function.comp_def,
      List.map_id']
    exact p.symm
  have v := macroDenote_replaceRegion T.alphabet m [copyNode T.L l] [copyNode T.L l'] [] [] 1 sub wf.names
    (fun _ h => absurd h List.not_mem_nil) List.nodup_nil (fun _ h => absurd h List.not_mem_nil) List.nodup_nil
    (fun v hv q hq => ⟨wf.ports v ((eraseAll_append_perm m.2.2 _ sub).subset (List.mem_append_left _ hv)) q hq,
      List.not_mem_nil⟩)
    (fun v hv recipe hr =>
      wf.recipes v ((eraseAll_append_perm m.2.2 _ sub).subset (List.mem_append_left _ hv)) recipe hr)
    (fun c _ => by
      simp only [regionValue,sumCol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,one_mul,
        vertexTensor_copyNode T.physical]
      exact if_congr (AllEqual.perm_iff (p.flatMap_right c)) rfl rfl)
  rw [one_mul] at v
  refine ⟨v,?_,Macro.replaceRegion_nodes m _ _ _ _ X hn⟩
  refine Macro.wellFormed_replaceRegion_ports m wf _ _ [] [] sub (portList [copyNode T.L l]) (by simp)
    (by simpa using ports)
    List.nodup_nil List.nodup_nil (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) ?_
  intro v hv recipe hr
  simp only [List.mem_singleton] at hv
  subst hv
  simp [copyNode] at hr

/-- The chain of a clearing read from the last other leg of the COPY node: the old and new legs in reverse order, the
`Y` ribbons in their order, so that the moved strip leaves through the same ribbon. -/
def revChain (ts : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (ts.map (·.1)).reverse.zip ((ts.map (·.2.1)).reverse.zip (ts.map (·.2.2)))

/-- **The clearing of a stem if it carries strips** (Section 14): the moved strip crosses the other
legs of the COPY node
in the reverse of their order at the node (`revChain`), so that the drawing stays plane; the new legs are read in the
order of the old ones. -/
def clearOpt (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) :
    Macro :=
  if links = [] then m else
    T.permCopy (T.clearStep (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)) s root links
      (revChain ts) B B' e₀) (linkEnd root links :: (ts.map (·.2.1)).reverse) (linkEnd root links :: ts.map (·.2.1))

/-- The nodes written by the clearing of a stem: the two grouping junctions and the moved strips. -/
def clearExtra (m : Macro) (s : Bool) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) :
    List MacroVertex :=
  if links = [] then [] else
    [bundleNode e₀ (m.crossAt (chainCross links)) B' (chainCross links),
      unbundleNode e₀ (m.crossAt (chainCross links)) B (chainPartner links) (chainCross links)] ++
      stripChain (T.strip s) B (revChain ts)

/-- The legs of the COPY node after the clearing, besides the corner leg. -/
def clearOthers (links : List StripLink) (others : List ℕ) (ts : List (ℕ × ℕ × ℕ)) : List ℕ :=
  if links = [] then others else ts.map (·.2.1)

/-- The ribbons removed by the clearing. -/
def clearRemoved (root : ℕ) (links : List StripLink) : List ℕ :=
  if links = [] then [] else root :: (linkLegs root links).tail.dropLast

/-- The ribbons created by the clearing. -/
def clearFresh (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) : List ℕ :=
  if links = [] then [] else B :: B' :: (ts.map (·.2.1) ++ chainMiddles ts)

/-- The clearing step of a stem carrying strips, with the moved strip crossing the other legs in the order of `ts`:
value, well-formedness, nodes, and the ribbons it keeps. -/
theorem clearStep_full (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (hl : links ≠ []) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (wOthers : ∀ o ∈ others, macroWord m o = [(T.L.strand s,false)])
    (B B' e₀ : ℕ) (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ts : List (ℕ × ℕ × ℕ)) (tsne : ts ≠ []) (tsOthers : ts.map (·.1) = others) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.clearStep m s root links ts B B' e₀) ∧
      (T.clearStep m s root links ts B B' e₀).WellFormed ∧
      (T.clearStep m s root links ts B B' e₀).2.2.Perm
        (X ++ (([bundleNode e₀ (m.crossAt (chainCross links)) B' (chainCross links),
          unbundleNode e₀ (m.crossAt (chainCross links)) B (chainPartner links) (chainCross links)] ++
          stripChain (T.strip s) B ts) ++ [copyNode T.L (linkEnd root links :: ts.map (·.2.1))])) ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∉ root :: (linkLegs root links).tail.dropLast →
        e ∈ (T.clearStep m s root links ts B B' e₀).2.1.map Prod.fst ∧
          macroWord (T.clearStep m s root links ts B B' e₀) e = macroWord m e) ∧
      (∀ e ∈ (T.clearStep m s root links ts B B' e₀).2.1.map Prod.fst,
        e ∈ m.2.1.map Prod.fst ∨ e ∈ B :: B' :: (ts.map (·.2.1) ++ chainMiddles ts)) ∧
      (T.clearStep m s root links ts B B' e₀).1.length = m.1.length +
        (crossNodes m.address m.1.length (chainCross links)).length ∧
      (∀ a < m.1.length, (T.clearStep m s root links ts B B' e₀).1.word a = m.1.word a) := by
  have spec := T.clearStep_spec m wf s root others links hl X hn nd cw wOthers B B' e₀ BNew B'New BB' empty helen
    (fun l hl' => mates _ (cw.2 l hl').2.1) ts tsne tsOthers tsOut tsFresh ndts
  refine ⟨spec.1,spec.2.1,?_,?_,?_,?_,?_⟩
  · refine spec.2.2.trans ?_
    simp only [List.append_assoc,List.cons_append,List.singleton_append]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  · intro e he hR
    have hr : e ∉ root :: (linkLegs root links).tail.dropLast := hR
    have m₀keep : e ∈ (m.withCross (chainCross links)).2.1.map Prod.fst := he
    have k₁ := (m.withCross (chainCross links)).keep_replaceRegion (linkNodes (T.strip s) root links)
      [bundleNode e₀ (m.crossAt (chainCross links)) B' (chainCross links),
        stripNode (T.strip s) root B B' (linkEnd root links),
        unbundleNode e₀ (m.crossAt (chainCross links)) B (chainPartner links) (chainCross links)]
      (linkLegs root links).tail.dropLast [(B,m.crossAt (chainCross links)),(B',m.crossAt (chainCross links))] e
      m₀keep (fun h => hr (List.mem_cons_of_mem _ h)) (by
        simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
        rintro (rfl | rfl)
        · exact BNew he
        · exact B'New he)
    have k₂ := (T.bundleChainStep m s root links B B' e₀).keep_replaceRegion
      [copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) (linkEnd root links)]
      (copyNode T.L (linkEnd root links :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts) [root]
      (moveStripFresh (T.bundleChainStep m s root links B B' e₀) root B ts) e k₁.1
      (fun h => hr (by rw [List.mem_singleton] at h; rw [h]; exact List.mem_cons_self))
      (by rw [moveStripFresh_names]; exact fun h => (tsFresh e h).1 he)
    refine ⟨k₂.1,?_⟩
    show macroWord (T.clearStep m s root links ts B B' e₀) e = macroWord m e
    unfold clearStep
    rw [k₂.2]
    unfold bundleChainStep
    rw [k₁.2]
    exact m.macroWord_withCross wf _ e he
  · intro e he
    unfold clearStep at he
    rcases Macro.names_replaceRegion_sub _ _ _ _ _ e he with h | h
    · unfold bundleChainStep at h
      rcases Macro.names_replaceRegion_sub _ _ _ _ _ e h with h | h
      · exact Or.inl h
      · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl <;> simp
    · rw [moveStripFresh_names] at h
      exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  · simp [clearStep,bundleChainStep,Macro.replaceRegion,Macro.withCross,Macro.extendWords]
  · intro a ha
    simp only [clearStep,bundleChainStep,Macro.replaceRegion]
    exact m.word_withCross_lt _ a ha


/-- The first components of a reversed chain are reversed. -/
theorem revChain_fst (ts : List (ℕ × ℕ × ℕ)) : (revChain ts).map (·.1) = (ts.map (·.1)).reverse := by
  unfold revChain
  rw [List.map_fst_zip]
  simp

/-- The new names of a reversed chain are reversed. -/
theorem revChain_new (ts : List (ℕ × ℕ × ℕ)) : (revChain ts).map (·.2.1) = (ts.map (·.2.1)).reverse := by
  unfold revChain
  rw [show (fun x : ℕ × ℕ × ℕ => x.2.1) = Prod.fst ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip (by simp),
    List.map_fst_zip (by simp)]

/-- The outputs of a reversed chain are unchanged. -/
theorem revChain_out (ts : List (ℕ × ℕ × ℕ)) : (revChain ts).map (·.2.2) = ts.map (·.2.2) := by
  unfold revChain
  rw [show (fun x : ℕ × ℕ × ℕ => x.2.2) = Prod.snd ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip (by simp),
    List.map_snd_zip (by simp)]

/-- The output of a chain depends only on its outputs. -/
theorem chainOut_of_outs : ∀ (y : ℕ) (ts ts' : List (ℕ × ℕ × ℕ)), ts.map (·.2.2) = ts'.map (·.2.2) →
    chainOut y ts = chainOut y ts'
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | _, (o, f, w) :: ts, (o', f', w') :: ts', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact chainOut_of_outs w ts ts' h

/-- The middles of a chain depend only on its outputs. -/
theorem chainMiddles_of_outs : ∀ (ts ts' : List (ℕ × ℕ × ℕ)), ts.map (·.2.2) = ts'.map (·.2.2) →
    chainMiddles ts = chainMiddles ts'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], [_], _ => rfl
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h
  | (o, f, w) :: t :: ts, (o', f', w') :: t' :: ts', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h₁, h₂⟩ := h
      simp only [chainMiddles]
      rw [chainMiddles_of_outs (t :: ts) (t' :: ts') (by simp [h₁, h₂])]

/-- **The COPY node read from its last other leg** (Section 14): the reordered drawing has the value of the drawing,
keeps its words and names and the stem of `root`, with the COPY node on the reversed other legs, and the reversed
chain of new names satisfies the hypotheses of the clearing step (`clearStep_full`) on it. -/
theorem clearOpt_reorder (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (links : List StripLink)
    (X : List MacroVertex) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (wOthers : ∀ o ∈ ts.map (·.1), macroWord m o = [(T.L.strand s,false)])
    (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) :
    let m₁ := T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)
    macroDenote T.alphabet m = macroDenote T.alphabet m₁ ∧ m₁.WellFormed ∧
    m₁.2.2.Perm ((copyNode T.L (root :: (revChain ts).map (·.1)) :: linkNodes (T.strip s) root links) ++ X) ∧
    (∀ e, macroWord m₁ e = macroWord m e) ∧ m₁.2.1 = m.2.1 ∧
    ((revChain ts).map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup ∧
    ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand s) root links ∧
    (∀ o ∈ (revChain ts).map (·.1), macroWord m₁ o = [(T.L.strand s,false)]) ∧
    revChain ts ≠ [] ∧ chainOut B (revChain ts) = B' ∧ chainMiddles (revChain ts) = chainMiddles ts ∧
    (∀ x ∈ (revChain ts).map (·.2.1) ++ chainMiddles (revChain ts), x ∉ m₁.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B') ∧
    ((revChain ts).map (·.2.1) ++ chainMiddles (revChain ts)).Nodup := by
  intro m₁
  obtain ⟨v₁,wf₁,n₁⟩ := T.permCopy_spec m wf (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)
    (List.Perm.cons _ (List.reverse_perm _).symm) (linkNodes (T.strip s) root links ++ X) (hn.trans (by simp))
  have w₁ : ∀ e, macroWord m₁ e = macroWord m e := T.permCopy_word m _ _
  have names₁ : m₁.2.1 = m.2.1 := T.permCopy_names_eq m _ _
  have outs := revChain_out ts
  have mid₁ : chainMiddles (revChain ts) = chainMiddles ts := chainMiddles_of_outs _ _ outs
  refine ⟨v₁,wf₁,?_,w₁,names₁,?_,⟨fun e he => by rw [w₁]; exact cw.1 e he,fun l hl' => by rw [w₁,w₁]; exact cw.2 l hl'⟩,
    fun o ho => ?_,fun h => tsne ?_,by rw [chainOut_of_outs B _ _ outs]; exact tsOut,mid₁,fun x hx => ?_,?_⟩
  · rw [revChain_fst]
    refine n₁.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  · rw [revChain_fst]; exact ((List.reverse_perm _).append_right _).nodup_iff.mpr nd
  · rw [w₁]; rw [revChain_fst] at ho; exact wOthers o (List.mem_reverse.mp ho)
  · have := congrArg List.length (revChain_fst ts); rw [h] at this; simpa using this.symm
  · rw [revChain_new, mid₁] at hx
    rw [names₁]
    refine tsFresh x ?_
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_left _ (List.mem_reverse.mp h)
    · exact List.mem_append_right _ h
  · rw [revChain_new, mid₁]
    exact ((List.reverse_perm _).append_right _).nodup_iff.mpr ndts

/-- **The clearing of a stem, if it carries strips** (Section 14): value, well-formedness,
nodes, and the ribbons it keeps. -/
theorem clearOpt_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (wOthers : ∀ o ∈ others, macroWord m o = [(T.L.strand s,false)])
    (B B' e₀ : ℕ) (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ts : List (ℕ × ℕ × ℕ)) (tsne : ts ≠ []) (tsOthers : ts.map (·.1) = others) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.clearOpt m s root links ts B B' e₀) ∧
      (T.clearOpt m s root links ts B B' e₀).WellFormed ∧
      (T.clearOpt m s root links ts B B' e₀).2.2.Perm
        (X ++ (T.clearExtra m s links ts B B' e₀ ++
          [copyNode T.L (linkEnd root links :: clearOthers links others ts)])) ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∉ clearRemoved root links →
        e ∈ (T.clearOpt m s root links ts B B' e₀).2.1.map Prod.fst ∧
          macroWord (T.clearOpt m s root links ts B B' e₀) e = macroWord m e) ∧
      (∀ e ∈ (T.clearOpt m s root links ts B B' e₀).2.1.map Prod.fst,
        e ∈ m.2.1.map Prod.fst ∨ e ∈ clearFresh links ts B B') ∧
      (T.clearOpt m s root links ts B B' e₀).1.length = m.1.length +
        (if links = [] then 0 else (crossNodes m.address m.1.length (chainCross links)).length) ∧
      (∀ a < m.1.length, (T.clearOpt m s root links ts B B' e₀).1.word a = m.1.word a) := by
  by_cases hl : links = []
  · subst hl
    simp only [clearOpt,clearExtra,clearOthers,clearRemoved,clearFresh,↓reduceIte,List.nil_append,
      List.not_mem_nil,not_false_eq_true,true_implies,linkEnd,add_zero]
    refine ⟨trivial,wf,?_,fun e he => ⟨he,trivial⟩,fun e he => Or.inl he,trivial,fun a _ => trivial⟩
    refine hn.trans ?_
    simp only [linkNodes,List.append_nil]
    exact List.perm_append_comm
  subst tsOthers
  -- read the COPY node from its last other leg
  obtain ⟨v₁,wf₁,hn₁,w₁,names₁,nd₁,cw₁,wO₁,rne,out₁,-,freshR,ndR⟩ :=
    T.clearOpt_reorder m wf s root links X ts B B' hn nd cw wOthers tsne tsOut tsFresh ndts
  set m₁ := T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse) with hm₁
  have outs := revChain_out ts
  obtain ⟨v₂,wf₂,n₂,keep₂,fresh₂,len₂,words₂⟩ := T.clearStep_full m₁ wf₁ s root ((revChain ts).map (·.1)) links hl X
    hn₁ nd₁ cw₁ wO₁ B B' e₀ (by rw [names₁]; exact BNew) (by rw [names₁]; exact B'New) BB'
    (by rw [T.permCopy_prog]; exact empty) (by rw [T.permCopy_prog]; exact helen) mates (revChain ts) rne rfl out₁
    freshR ndR
  -- read the new COPY node in the order of the old legs
  set m₂ := T.clearStep m₁ s root links (revChain ts) B B' e₀ with hm₂
  obtain ⟨v₃,wf₃,n₃⟩ := T.permCopy_spec m₂ wf₂ (linkEnd root links :: (ts.map (·.2.1)).reverse)
    (linkEnd root links :: ts.map (·.2.1)) (List.Perm.cons _ (List.reverse_perm _))
    (X ++ ([bundleNode e₀ (m₁.crossAt (chainCross links)) B' (chainCross links),
      unbundleNode e₀ (m₁.crossAt (chainCross links)) B (chainPartner links) (chainCross links)] ++
      stripChain (T.strip s) B (revChain ts))) (n₂.trans (by
        rw [revChain_new, List.perm_iff_count]; intro v
        simp only [List.append_assoc,List.count_append,List.count_cons,List.count_nil]
        omega))
  have addr₁ : m₁.address = m.address := by
    unfold Macro.address; rw [names₁]
  have cross₁ : m₁.crossAt (chainCross links) = m.crossAt (chainCross links) := by
    unfold Macro.crossAt; rw [addr₁]; rfl
  have hO : T.clearOpt m s root links ts B B' e₀ = T.permCopy m₂ (linkEnd root links :: (ts.map (·.2.1)).reverse)
      (linkEnd root links :: ts.map (·.2.1)) := by
    simp only [clearOpt, hl, ↓reduceIte]
    rfl
  rw [hO]
  simp only [clearExtra,clearOthers,clearRemoved,clearFresh,hl,↓reduceIte]
  refine ⟨v₁.trans (v₂.trans v₃),wf₃,?_,fun e he hr => ?_,fun e he => ?_,?_,fun a ha => ?_⟩
  · refine n₃.trans ?_
    rw [cross₁]
    simp only [List.append_assoc]
    exact List.Perm.refl _
  · have k := keep₂ e (by rw [names₁]; exact he) hr
    refine ⟨by rw [T.permCopy_names_eq]; exact k.1,?_⟩
    rw [T.permCopy_word, k.2, w₁]
  · rw [T.permCopy_names_eq] at he
    rcases fresh₂ e he with h | h
    · exact Or.inl (by rwa [names₁] at h)
    · right
      rw [revChain_new, chainMiddles_of_outs _ _ outs] at h
      simp only [List.mem_cons, List.mem_append, List.mem_reverse] at h ⊢
      exact h
  · rw [T.permCopy_prog, len₂, T.permCopy_prog, addr₁]
  · rw [T.permCopy_prog, words₂ a (by rwa [T.permCopy_prog]), T.permCopy_prog]

end ReplayTable

end SymPlGH.Record.Direct
