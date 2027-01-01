module

public import SymPlGH.Even.Direct.Bigon.BigonSweepSpec
public import SymPlGH.Even.Direct.ClearOpt

/-!
# Closing the black face after the sweep

See Lemma 14.9. After the sweep the two corners of the black face are adjacent on both host
ribbons and each stem carries its one strip. Both stems are cleared through their COPY nodes (Section 14,
`clearOpt`), so the two corners hang directly from the COPY nodes, and the face is deleted
(`macroDenote_deleteFace`, ratio `q⁻¹`).

* `clearChain`: the new legs and wires of a clearing, named above a base.
* `ReplayTable.clearOpt_newLegs`: the new legs of a clearing carry the strand of the cleared leg.
* `ReplayTable.clearSide_spec`: the clearing of the stem of one endpoint of the sweep, with its fresh names.
* `ReplayTable.closeFace`, `ReplayTable.closeFace_value`: the two clearings and the deletion of the face, from a state
  of the sweep with an empty interval; ratio `q⁻¹`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The chain of a clearing through the legs `os`: the `k`-th leg gets the new leg `base + 3·pair(K, i + 2k + 1)`
and the wire after it `base + 3·pair(K, i + 2k + 2)`. -/
def clearChain (base K : ℕ) : List ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | o :: os, i => (o,sweepName base K (i+1),sweepName base K (i+2)) :: clearChain base K os (i+2)

/-- The first components of the clearing chain are the given names. -/
theorem clearChain_fst (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ), (clearChain base K os i).map (·.1) = os
  | [], _ => rfl
  | o :: os, i => by simp only [clearChain,List.map_cons]; rw [clearChain_fst base K os (i+2)]

/-- The clearing chain of a nonempty list is nonempty. -/
theorem clearChain_ne (base K : ℕ) (os : List ℕ) (i : ℕ) (h : os ≠ []) : clearChain base K os i ≠ [] := by
  cases os with
  | nil => exact absurd rfl h
  | cons o os => simp [clearChain]

/-- The new names of the clearing chain are a permutation of the consecutive sweep names it uses. -/
theorem clearChain_names (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ),
    ((clearChain base K os i).map (·.2.1) ++ (clearChain base K os i).map (·.2.2)).Perm
      ((List.range' (i+1) (2 * os.length)).map (sweepName base K))
  | [], _ => by simp [clearChain]
  | o :: os, i => by
      have ih := clearChain_names base K os (i+2)
      have r : List.range' (i+1) (2 * (o :: os).length) = (i+1) :: (i+2) :: List.range' (i+3) (2 * os.length) := by
        rw [List.length_cons,show 2 * (os.length + 1) = (2 * os.length + 1) + 1 by omega,List.range'_succ,
          List.range'_succ]
      rw [r]
      simp only [clearChain,List.map_cons,List.cons_append]
      refine List.Perm.cons _ ?_
      exact List.perm_middle.trans (List.Perm.cons _ ih)

/-- The names written by a clearing chain are distinct, and all are `base + 3·pair(K, j)` with `j > i`. -/
theorem clearChain_fresh (base K : ℕ) (os : List ℕ) (i : ℕ) :
    ((clearChain base K os i).map (·.2.1) ++ (clearChain base K os i).map (·.2.2)).Nodup ∧
    ∀ x ∈ (clearChain base K os i).map (·.2.1) ++ (clearChain base K os i).map (·.2.2),
      ∃ j, i < j ∧ x = sweepName base K j := by
  have p := clearChain_names base K os i
  refine ⟨p.nodup_iff.mpr (List.Nodup.map (fun a b h => (sweepName_injective base h).2) List.nodup_range'),
    fun x hx => ?_⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (p.subset hx)
  exact ⟨j,by simp only [List.mem_range'_1] at hj; omega,rfl⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The new legs of a clearing step carry the word of the removed leg `root`. -/
theorem clearStep_newLegs (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (_ne : links ≠ [])
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (rootNd : (linkLegs root links).Nodup)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (rootIn : root ∈ m.2.1.map Prod.fst)
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup)
    (hw : macroWord (m.withCross (chainCross links)) root = macroWord m root) :
    ∀ t ∈ ts, macroWord (T.clearStep m s root links ts B B' e₀) t.2.1 = macroWord m root := by
  intro t ht
  set m' := T.bundleChainStep m s root links B B' e₀ with hm'
  have nd : ((moveStripFresh m' root B ts).map Prod.fst).Nodup := by rw [moveStripFresh_names]; exact ndts
  have tNew : t.2.1 ∉ m'.2.1.map Prod.fst := by
    intro h
    have tf := tsFresh t.2.1 (List.mem_append_left _ (List.mem_map_of_mem ht))
    rcases Macro.names_replaceRegion_sub _ _ _ _ _ _ h with h | h
    · exact tf.1 h
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h
      · exact tf.2.1 h
      · exact tf.2.2 h
  show macroWord (m'.replaceRegion _ _ [root] (moveStripFresh m' root B ts)) t.2.1 = _
  rw [macroWord_moveStripFresh m' _ _ [root] root B ts nd t.2.1 _ (by
    simp only [moveStripFresh,List.mem_append,List.mem_map]; left; exact ⟨t,ht,rfl⟩) tNew]
  have rootTail : root ∉ (linkLegs root links).tail.dropLast := by
    intro h
    have := rootNd
    rw [linkLegs_eq_cons_tail root links] at this
    exact (List.nodup_cons.mp this).1 (List.dropLast_subset _ h)
  show macroWord m' root = macroWord m root
  rw [hm',bundleChainStep,macroWord_replaceRegion _ _ _ _ _ root rootTail (by
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro (h | h)
    · exact BNew (h ▸ rootIn)
    · exact B'New (h ▸ rootIn))]
  exact hw

/-- **The new legs of a clearing carry the strand of the cleared leg** (Section 14): each new COPY leg takes the word
address of the removed leg `root`. -/
theorem clearOpt_newLegs (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (links : List StripLink)
    (ne : links ≠ [])
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (rootNd : (linkLegs root links).Nodup)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (rootIn : root ∈ m.2.1.map Prod.fst)
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) :
    ∀ t ∈ ts, macroWord (T.clearOpt m s root links ts B B' e₀) t.2.1 = macroWord m root := by
  intro t ht
  have hc : T.clearOpt m s root links ts B B' e₀ = T.permCopy (T.clearStep (T.permCopy m (root :: ts.map (·.1))
      (root :: (ts.map (·.1)).reverse)) s root links (revChain ts) B B' e₀)
      (linkEnd root links :: (ts.map (·.2.1)).reverse) (linkEnd root links :: ts.map (·.2.1)) := by
    simp only [clearOpt,ne,↓reduceIte]
  rw [hc, T.permCopy_word]
  set m₁ := T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse) with hm₁
  have names₁ : m₁.2.1 = m.2.1 := T.permCopy_names_eq m _ _
  have hw₁ : macroWord (m₁.withCross (chainCross links)) root = macroWord m₁ root := by
    have e₁ : macroWord (m₁.withCross (chainCross links)) root = macroWord (m.withCross (chainCross links)) root := by
      have prog₁ : m₁.1 = m.1 := T.permCopy_prog m _ _
      have addr₁ : m₁.address = m.address := by unfold Macro.address; rw [names₁]
      simp only [macroWord_eq_address, Macro.withCross, Macro.extendWords, Macro.address_withCross, addr₁, prog₁]
      unfold Macro.address
      simp only [names₁]
    rw [e₁, m.macroWord_withCross wf _ root rootIn, T.permCopy_word]
  have outs := revChain_out ts
  obtain ⟨t', ht', e⟩ : ∃ t' ∈ revChain ts, t'.2.1 = t.2.1 := by
    have : t.2.1 ∈ (revChain ts).map (·.2.1) := by
      rw [revChain_new]; exact List.mem_reverse.mpr (List.mem_map_of_mem ht)
    obtain ⟨t', h₁, h₂⟩ := List.mem_map.mp this
    exact ⟨t', h₁, h₂⟩
  rw [← e, T.clearStep_newLegs m₁ s root links ne (revChain ts) B B' e₀ rootNd (by rw [names₁]; exact BNew)
    (by rw [names₁]; exact B'New) (by rw [names₁]; exact rootIn) (fun x hx => by
      rw [names₁]; rw [revChain_new, chainMiddles_of_outs _ _ outs] at hx
      refine tsFresh x ?_
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (List.mem_reverse.mp h)
      · exact List.mem_append_right _ h)
    (by rw [revChain_new, chainMiddles_of_outs _ _ outs]
        exact ((List.reverse_perm _).append_right _).nodup_iff.mpr ndts) hw₁ t' ht', T.permCopy_word]

end ReplayTable

/-- The middles of a nonempty chain followed by its output are the third components of the chain. -/
theorem chainMiddles_last' : ∀ (ts : List (ℕ × ℕ × ℕ)) (y : ℕ), ts ≠ [] →
    chainMiddles ts ++ [chainOut y ts] = ts.map (·.2.2)
  | [], _, h => absurd rfl h
  | [(_,_,_)], _, _ => rfl
  | (_,_,w) :: t :: rest, _, _ => by
      have := chainMiddles_last' (t :: rest) w (List.cons_ne_nil _ _)
      simp only [chainMiddles,chainOut,List.map_cons,List.cons_append] at this ⊢
      rw [this]

/-- The names written by the clearing of one side. -/
theorem clearChain_props (base K : ℕ) (os : List ℕ) (ne : os ≠ []) :
    let ts := clearChain base K os 0
    ts ≠ [] ∧ ts.map (·.1) = os ∧ chainOut (sweepName base K 0) ts ≠ sweepName base K 0 ∧
    (∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ≠ sweepName base K 0 ∧ x ≠ chainOut (sweepName base K 0) ts) ∧
    (ts.map (·.2.1) ++ chainMiddles ts).Nodup ∧
    (∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, ∃ j, x = sweepName base K j) ∧
    (∃ j, chainOut (sweepName base K 0) ts = sweepName base K j) := by
  intro ts
  have tsne := clearChain_ne base K os 0 ne
  obtain ⟨nd,names⟩ := clearChain_fresh base K os 0
  have last := chainMiddles_last' ts (sweepName base K 0) tsne
  have pAll : (ts.map (·.2.1) ++ chainMiddles ts ++ [chainOut (sweepName base K 0) ts]).Perm
      (ts.map (·.2.1) ++ ts.map (·.2.2)) := by rw [List.append_assoc,last]
  have ndAll := pAll.nodup_iff.mpr nd
  have in_all : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts ++ [chainOut (sweepName base K 0) ts],
      ∃ j, 0 < j ∧ x = sweepName base K j := fun x hx => names x (pAll.subset hx)
  have outJ := in_all _ (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨tsne,clearChain_fst base K os 0,?_,fun x hx => ⟨?_,?_⟩,(List.nodup_append.mp ndAll).1,
    fun x hx => (in_all x (List.mem_append_left _ hx)).imp fun j h => h.2,outJ.imp fun j h => h.2⟩
  · obtain ⟨j,hj,e⟩ := outJ
    rw [e]; intro h; have := (sweepName_injective base h).2; omega
  · obtain ⟨j,hj,e⟩ := in_all x (List.mem_append_left _ hx)
    rw [e]; intro h; have := (sweepName_injective base h).2; omega
  · intro h
    exact (List.nodup_append.mp ndAll).2.2 x hx _ (List.mem_singleton_self _) h

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The one strip of a side as a chain of one link** (Section 14): the other legs, the leg `n` and the corner leg `ℓ`
of the strip and its two wires are distinct, and the link carries the chain words of the strand letter. -/
theorem clearSide_link (m : Macro) (t : Bool) (W : SlideSide) (os : List ℕ)
    (nd : (os ++ [W.n,W.ℓ,W.y₁,W.y₂]).Nodup)
    (wℓ : macroWord m W.ℓ = [(T.L.strand t,false)]) (wn : macroWord m W.n = [(T.L.strand t,false)])
    (wy : macroWord m W.y₂ = macroWord m W.y₁) (oldY : ∀ a ∈ macroWord m W.y₁, a.1 ∈ T.oldLetters)
    (basedY : PathChain T.letterPath 1 (macroWord m W.y₁)) :
    (os ++ (linkLegs W.n [(W.y₁,W.y₂,W.ℓ,false)] ++ chainYs [(W.y₁,W.y₂,W.ℓ,false)])).Nodup ∧
    ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) W.n [(W.y₁,W.y₂,W.ℓ,false)] := by
  refine ⟨by simpa [linkLegs,chainYs] using nd,fun e he => ?_,fun l hl => ?_⟩
  · simp only [linkLegs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact wn
    · exact wℓ
  · rw [List.mem_singleton.mp hl]; exact ⟨wy,oldY,basedY⟩

/-- **The clearing of the one strip of one side** (Section 14): the COPY node of the side on the leg `n` of the strip
and the other legs `os`, with its strip, becomes the COPY node on the leg of the face corner and new legs, with the
moved strips and two junctions among the other nodes; the value is kept. -/
theorem clearSide_spec (m : Macro) (wf : m.WellFormed) (t : Bool) (W : SlideSide) (os : List ℕ) (Y : List MacroVertex)
    (base K e₀ : ℕ) (one : os ≠ [])
    (hn : m.2.2.Perm ([copyNode T.L (W.n :: os),stripNode (T.strip t) W.ℓ W.y₁ W.y₂ W.n] ++ Y))
    (nd : (os ++ [W.n,W.ℓ,W.y₁,W.y₂]).Nodup)
    (wℓ : macroWord m W.ℓ = [(T.L.strand t,false)]) (wn : macroWord m W.n = [(T.L.strand t,false)])
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (wy : macroWord m W.y₂ = macroWord m W.y₁) (oldY : ∀ a ∈ macroWord m W.y₁, a.1 ∈ T.oldLetters)
    (basedY : PathChain T.letterPath 1 (macroWord m W.y₁))
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let ts := clearChain base K os 0
    let m' := T.clearOpt m t W.n [(W.y₁,W.y₂,W.ℓ,false)] ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧ m'.WellFormed ∧
    (∃ J, m'.2.2.Perm (Y ++ (J ++ [copyNode T.L (W.ℓ :: ts.map (·.2.1))]))) ∧
    (∀ e ∈ m.2.1.map Prod.fst, e ≠ W.n → e ∈ m'.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e) ∧
    (∀ e ∈ m'.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j) ∧
    (∀ x ∈ ts.map (·.2.1), macroWord m' x = [(T.L.strand t,false)]) ∧
    (∀ x ∈ ts.map (·.2.1), ∃ j, x = sweepName base K j) ∧ (ts.map (·.2.1)).Nodup ∧ ts.map (·.2.1) ≠ [] ∧
    m'.1.word e₀ = [] ∧ e₀ < m'.1.length := by
  intro ts m'
  obtain ⟨tsne,tsO,BB',tsNe,ndts,tsJ,outJ⟩ := clearChain_props base K os one
  have new : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have BNew := new 0
  have B'New : chainOut (sweepName base K 0) ts ∉ m.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJ; rw [e]; exact new j
  have tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ sweepName base K 0 ∧
      x ≠ chainOut (sweepName base K 0) ts := fun x hx =>
    ⟨by obtain ⟨j,e⟩ := tsJ x hx; rw [e]; exact new j,(tsNe x hx).1,(tsNe x hx).2⟩
  obtain ⟨nd',cw⟩ := T.clearSide_link m t W os nd wℓ wn wy oldY basedY
  have spec := T.clearOpt_spec m wf t W.n os [(W.y₁,W.y₂,W.ℓ,false)] Y hn nd' cw wO
    (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀ BNew B'New BB'.symm empty helen mates ts tsne tsO rfl
    tsFresh ndts
  have nIn : W.n ∈ m.2.1.map Prod.fst := wf.ports (copyNode T.L (W.n :: os))
    (hn.symm.subset (List.mem_append_left _ List.mem_cons_self)) (W.n,false) (by simp [copyNode])
  have rootNd : (linkLegs W.n [(W.y₁,W.y₂,W.ℓ,false)]).Nodup :=
    nodup_of_count_le nd (l' := [W.n,W.ℓ]) fun x => by
      simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have newLegs := T.clearOpt_newLegs m wf t W.n [(W.y₁,W.y₂,W.ℓ,false)] (List.cons_ne_nil _ _) ts
    (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀ rootNd BNew B'New nIn tsFresh ndts
  refine ⟨spec.1,spec.2.1,⟨T.clearExtra m t [(W.y₁,W.y₂,W.ℓ,false)] ts (sweepName base K 0)
    (chainOut (sweepName base K 0) ts) e₀,?_⟩,fun e he hn => spec.2.2.2.1 e he (by
      simp [clearRemoved,linkLegs,hn]),fun e he => ?_,fun x hx => ?_,fun x hx => tsJ x (List.mem_append_left _ hx),
    (List.nodup_append.mp ndts).1,by simpa using tsne,?_,?_⟩
  · have := spec.2.2.1
    simpa [clearOthers,linkEnd] using this
  · rcases spec.2.2.2.2.1 e he with h | h
    · rcases fresh e h with h | ⟨k',j,hk,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k',j,Nat.lt_succ_of_lt hk,h⟩
    · simp only [clearFresh,List.cons_ne_nil,↓reduceIte,List.mem_cons,List.mem_append] at h
      rcases h with h | h | h
      · exact Or.inr ⟨K,0,Nat.lt_succ_self K,h⟩
      · obtain ⟨j,e⟩ := outJ; exact Or.inr ⟨K,j,Nat.lt_succ_self K,h.trans e⟩
      · obtain ⟨j,e⟩ := tsJ e (List.mem_append.mpr h); exact Or.inr ⟨K,j,Nat.lt_succ_self K,e⟩
  · obtain ⟨t',ht',rfl⟩ := List.mem_map.mp hx
    rw [newLegs t' ht']; exact wn
  · rw [spec.2.2.2.2.2.2 e₀ helen]; exact empty
  · have := spec.2.2.2.2.2.1
    simp only [List.cons_ne_nil,↓reduceIte] at this
    show e₀ < (T.clearOpt m t W.n [(W.y₁,W.y₂,W.ℓ,false)] ts (sweepName base K 0)
      (chainOut (sweepName base K 0) ts) e₀).1.length
    omega

/-- **The black face closed after the sweep** (Lemma 14.9): the stems of the corners of `V` and of `U` are
cleared, then the face, bounded by the two corners alone, is deleted. -/
def closeFace (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base k e₀ : ℕ) : Macro :=
  T.deleteFace (T.clearOpt (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀)
    s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀)
    (!s) V.ℓ U.ℓ uIn w ((clearChain base k (V.others ++ [V.r]) 0).map (·.2.1))
    ((clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1))

/-- **The steps of the closing** (Lemma 14.9): from a state of the sweep with an empty interval, the hypotheses of the
clearing of the strip of `V` (`clearSide_spec`), those of the clearing of the strip of `U` in the drawing after it, and
those of the deletion of the face in the drawing after both (`macroDenote_deleteFace`). -/
theorem closeFace_steps (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : (V.r :: V.others).Nodup)
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)])
    (wOV : ∀ o ∈ V.others, macroWord m o = [(T.L.strand (!s),false)]) :
    let m₁ := T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀
    let m₂ := T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀
    let ox := (clearChain base k (V.others ++ [V.r]) 0).map (·.2.1)
    let oy := (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1)
    m.2.2.Perm ([copyNode T.L (V.n :: (V.others ++ [V.r])),stripNode (T.strip (!s)) V.ℓ V.y₁ V.y₂ V.n] ++
      (T.sideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.r V.bin V.bout,
        cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X)) ∧
    ((V.others ++ [V.r]) ++ [V.n,V.ℓ,V.y₁,V.y₂]).Nodup ∧
    (∀ o ∈ V.others ++ [V.r], macroWord m o = [(T.L.strand (!s),false)]) ∧
    m₁.WellFormed ∧
    (∃ Y, m₁.2.2.Perm ([copyNode T.L (U.n :: U.r :: U.others),stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n] ++ Y)) ∧
    (U.r :: U.others ++ [U.n,U.ℓ,U.y₁,U.y₂]).Nodup ∧
    macroWord m₁ U.ℓ = [(T.L.strand s,false)] ∧ macroWord m₁ U.n = [(T.L.strand s,false)] ∧
    (∀ o ∈ U.r :: U.others, macroWord m₁ o = [(T.L.strand s,false)]) ∧
    macroWord m₁ U.y₂ = macroWord m₁ U.y₁ ∧ (∀ a ∈ macroWord m₁ U.y₁, a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₁ U.y₁) ∧
    (∀ e ∈ m₁.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k + 1 ∧ e = sweepName base k' j) ∧
    m₁.1.word e₀ = [] ∧ e₀ < m₁.1.length ∧
    m₂.WellFormed ∧ ox ≠ [] ∧ oy ≠ [] ∧ (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy).Subperm m₂.2.2 ∧
    [V.ℓ,U.ℓ,uIn,w].Nodup ∧ (∀ o ∈ ox ++ oy, o ∉ [V.ℓ,U.ℓ,uIn,w]) ∧
    macroWord m₂ V.ℓ = [(T.L.strand (!s),false)] ∧ macroWord m₂ U.ℓ = [(T.L.strand (!(!s)),false)] ∧
    macroWord m₂ uIn = [(T.L.host,false)] ∧ macroWord m₂ w = [(T.L.host,false)] ∧
    (∀ o ∈ ox, macroWord m₂ o = [(T.L.strand (!s),false)]) ∧ (∀ o ∈ oy, macroWord m₂ o = [(T.L.strand (!(!s)),false)])
    := by
  intro m₁' m₂' ox' oy'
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
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,-,legsNe₁,emp₁,len₁⟩ :=
    T.clearSide_spec m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ oneV hnV ndV vℓ vn wOV' vy vold vbased St.fresh
      St.empty.1 St.empty.2 mates
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k (V.others ++ [V.r]) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁ legsNe₁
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
  obtain ⟨-,wf₂,⟨J₂,n₂⟩,keep₂,-,legs₂,legsJ₂,-,legsNe₂,-,-⟩ :=
    T.clearSide_spec m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
      (by rw [w₁ U.ℓ (by simp)]; exact uℓ) (by rw [w₁ U.n (by simp)]; exact un) wOU'
      (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
      (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ emp₁ len₁ mates
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at wf₂ n₂ keep₂ legs₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂ legs₂ legsJ₂ legsNe₂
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
  subst hoy hm₂ hox hm₁
  refine ⟨hnV,ndV,wOV',wf₁,⟨_,hnU⟩,ndU,by rw [w₁ U.ℓ (by simp)]; exact uℓ,by rw [w₁ U.n (by simp)]; exact un,wOU',
    by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy,by rw [w₁ U.y₁ (by simp)]; exact uold,
    by rw [w₁ U.y₁ (by simp)]; exact ubased,fresh₁,emp₁,len₁,wf₂,legsNe₁,legsNe₂,subp,nd4,away,
    by rw [k₂ V.ℓ (by simp)]; exact vℓ,by rw [kℓU,Bool.not_not]; exact uℓ,
    by rw [k₂ uIn (by simp)]; exact St.hosts uIn (by simp),by rw [k₂ w (by simp)]; exact St.hosts w (by simp),wox,woy⟩

/-- **The value of the closing** (Lemma 14.9): from a state of the sweep with an empty interval, the closed
drawing is `q⁻¹` times the value and is well formed. -/
theorem closeFace_value (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : (V.r :: V.others).Nodup)
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)])
    (wOV : ∀ o ∈ V.others, macroWord m o = [(T.L.strand (!s),false)]) :
    macroDenote T.alphabet m = (T.q : K)⁻¹ * macroDenote T.alphabet (T.closeFace m s U V uIn w base k e₀) ∧
      (T.closeFace m s U V uIn w base k e₀).WellFormed := by
  obtain ⟨hnV,ndV,wOV',wf₁,⟨_,hnU⟩,ndU,uℓ,un,wOU',uy,uold,ubased,fresh₁,emp₁,len₁,wf₂,oxne,oyne,subp,nd4,away,
    wℓA,wℓQ,wh₁,wh₂,wox,woy⟩ := T.closeFace_steps m s U V uIn w base e₀ k X St mates ndOU ndOV wOU wOV
  obtain ⟨vℓ,vn,-,vy,vold,vbased,-,-⟩ := St.wordsV
  have val₁ := (T.clearSide_spec m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ (by simp) hnV ndV vℓ vn wOV' vy vold
    vbased St.fresh St.empty.1 St.empty.2 mates).1
  have val₂ := (T.clearSide_spec _ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU uℓ un
    wOU' uy uold ubased fresh₁ emp₁ len₁ mates).1
  have del := T.macroDenote_deleteFace _ wf₂ (!s) V.ℓ U.ℓ uIn w _ _ oxne oyne subp nd4 away wℓA wℓQ wh₁ wh₂ wox woy
  exact ⟨val₁.trans (val₂.trans del.1),del.2⟩

end ReplayTable

end SymPlGH.Record.Direct
