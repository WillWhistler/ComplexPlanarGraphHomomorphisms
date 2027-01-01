module

public import SymPlGH.Even.Direct.White.WhitePetalBundle
public import SymPlGH.Even.Direct.Leaf.LeafPetalDesign
public import SymPlGH.Even.Direct.Bigon.BigonPrepare
public import SymPlGH.Even.Direct.Cut.CutFaces
public import SymPlGH.Even.Direct.ShapeCounts

/-!
# Bundling the stem of a black dart of a written drawing

Theorem 14.10 and Lemma 14.23
(consecutive strips on a physical edge are merged by a junction on each side). The chain of
strips on the stem of a black dart `i` of a written drawing (Section 14) becomes one strip on the
concatenated word of its
crossings, between a bundling and an unbundling junction (`bundleChainStep`, `petalBundle_spec`).

* Read from the root (`bundleRootStem`): the new strip reads its leg from the root, its `Y` ribbons are `B` (the inner
  side) and `B'` (the outer side); the bundling junction reads the outer ribbons of the chain.
* Read from the corner (`bundleCornerStem`): the chain of the stem read from the corner leg is the reversed chain
  (`revLinks`, with the same strips, `linkNodes_revLinks`); its bundling writes one strip reading its leg from the
  corner, whose `Y in` ribbon `B` is on the outer side and whose `Y out` ribbon `B'` is on the inner side.

In both cases the drawing after the step writes the live map with the stem of `i` replaced by the one new strip and the
two junctions added to the old nodes (`bundleRoot_written`, `bundleCorner_written`).

* `revLinks_chainWords`, `revLinks_legs_perm`, `revLinks_ys_perm`: the reversed chain carries the same words.
* `bundledStem`, `bundledPhysical`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-! ## The reversed chain -/

/-- The legs of concatenated links are those of the first part followed by those of the second. -/
theorem linkLegs_append' : ∀ (prev : ℕ) (l₁ l₂ : List StripLink),
    linkLegs prev (l₁ ++ l₂) = linkLegs prev l₁ ++ (linkLegs (linkEnd prev l₁) l₂).tail
  | prev, [], l₂ => by
      simp only [List.nil_append,linkEnd]
      conv_lhs => rw [linkLegs_eq_cons_tail prev l₂]
      rfl
  | prev, (y₁,y₂,next,fr) :: rest, l₂ => by
      simp only [List.cons_append,linkLegs,linkEnd]
      rw [linkLegs_append' next rest l₂]

/-- **The legs of the reversed chain are the legs of the chain, in the reverse order.** -/
theorem revLinks_legs : ∀ (prev : ℕ) (links : List StripLink),
    linkLegs (linkEnd prev links) (revLinks prev links) = (linkLegs prev links).reverse
  | _, [] => rfl
  | prev, (y₁,y₂,next,fr) :: rest => by
      have ih := revLinks_legs next rest
      have e := (linkNodes_revLinks 0 next rest).2
      simp only [revLinks,linkEnd,linkLegs,List.reverse_cons]
      rw [linkLegs_append',ih,e]
      rfl

/-- The `y`-names of concatenated links are the concatenated `y`-names. -/
theorem chainYs_append' (l₁ l₂ : List StripLink) : chainYs (l₁ ++ l₂) = chainYs l₁ ++ chainYs l₂ := by
  simp [chainYs]

/-- **The `Y` ribbons of the reversed chain are those of the chain.** -/
theorem revLinks_ys : ∀ (prev : ℕ) (links : List StripLink), (chainYs (revLinks prev links)).Perm (chainYs links)
  | _, [] => List.Perm.refl _
  | prev, (y₁,y₂,next,fr) :: rest => by
      have ih := revLinks_ys next rest
      simp only [revLinks,chainYs_append']
      have e : chainYs [(y₁,y₂,prev,!fr)] = [y₁,y₂] := by simp [chainYs]
      rw [e]
      have e' : chainYs ((y₁,y₂,next,fr) :: rest) = [y₁,y₂] ++ chainYs rest := by simp [chainYs]
      rw [e']
      exact (ih.append_right _).trans List.perm_append_comm

/-- The links of the reversed chain are the links of the chain with their other leg and the opposite flag. -/
theorem mem_revLinks : ∀ (prev : ℕ) (links : List StripLink) (l : StripLink), l ∈ revLinks prev links →
    ∃ l₀ ∈ links, l.1 = l₀.1 ∧ l.2.1 = l₀.2.1 ∧ l.2.2.2 = !l₀.2.2.2
  | _, [], l, h => absurd h List.not_mem_nil
  | prev, (y₁,y₂,next,fr) :: rest, l, h => by
      simp only [revLinks,List.mem_append,List.mem_singleton] at h
      rcases h with h | rfl
      · obtain ⟨l₀,hl₀,e₁,e₂,e₃⟩ := mem_revLinks next rest l h
        exact ⟨l₀,List.mem_cons_of_mem _ hl₀,e₁,e₂,e₃⟩
      · exact ⟨(y₁,y₂,next,fr),List.mem_cons_self,rfl,rfl,rfl⟩

/-- **The reversed chain carries the words of the chain.** -/
theorem revLinks_chainWords {word : ℕ → Word} {oldLetters : List ℕ} {letterPath : ℕ → ℕ × ℕ} {x prev : ℕ}
    {links : List StripLink} (h : ChainWords word oldLetters letterPath x prev links) :
    ChainWords word oldLetters letterPath x (linkEnd prev links) (revLinks prev links) := by
  refine ⟨fun e he => h.1 e ?_,fun l hl => ?_⟩
  · rw [revLinks_legs] at he; exact List.mem_reverse.mp he
  · obtain ⟨l₀,hl₀,e₁,e₂,-⟩ := mem_revLinks prev links l hl
    rw [e₁,e₂]
    exact h.2 l₀ hl₀

/-- The outer ribbon of a link of the reversed chain is the inner ribbon of its link in the chain. -/
theorem revLinks_outer : ∀ (prev : ℕ) (links : List StripLink),
    (revLinks prev links).map linkOuter = (links.map linkInner).reverse ∧
      (revLinks prev links).map linkInner = (links.map linkOuter).reverse
  | _, [] => ⟨rfl,rfl⟩
  | prev, (y₁,y₂,next,fr) :: rest => by
      obtain ⟨h₁,h₂⟩ := revLinks_outer next rest
      simp only [revLinks,List.map_append,List.map_cons,List.map_nil,List.reverse_cons,h₁,h₂]
      cases fr <;> simp [linkOuter,linkInner]

/-! ## The data after the bundling -/

/-- The stem of the black dart `i` replaced by one strip. -/
def bundledStem (stem : ℕ → List StripLink) (i : ℕ) (link : StripLink) (k : ℕ) : List StripLink :=
  if k = i then [link] else stem k

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The physical material of a written drawing for the stems `stem`: its strips and fringe leaves. -/
def stemPhysical (M : LiveMap) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) :
    List MacroVertex :=
  M.blackDarts.flatMap fun k => linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T)

/-- The physical material of a written drawing, with the stem of one black dart read off its own chain of strips. -/
theorem stemPhysical_split (M : LiveMap) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    {i : ℕ} (hi : i ∈ M.blackDarts) :
    (T.stemPhysical M root stem fringe).Perm (linkNodes (T.strip (M.shore i)) (root i) (stem i) ++
      ((fringe i).flatMap (FringeLeaf.nodes T) ++ (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap fun k =>
        linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T))) := by
  have sp := perm_split M.blackDarts [i] M.blackDarts_nodup (List.nodup_singleton _) (by simpa using hi)
  have e : (M.blackDarts.filter fun k => decide (k ∉ [i])) = M.blackDarts.filter fun k => decide (k ≠ i) := by
    congr 1; funext k; simp
  rw [e] at sp
  unfold stemPhysical
  refine (sp.flatMap_right _).trans ?_
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_append]
  simp only [List.append_assoc]
  exact List.Perm.refl _

/-- The material with the stem of `i` replaced: the other darts keep theirs. -/
theorem stemPhysical_bundled (M : LiveMap) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    {i : ℕ} (hi : i ∈ M.blackDarts) (link : StripLink) :
    (T.stemPhysical M root (bundledStem stem i link) fringe).Perm (linkNodes (T.strip (M.shore i)) (root i) [link] ++
      ((fringe i).flatMap (FringeLeaf.nodes T) ++ (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap fun k =>
        linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T))) := by
  refine (T.stemPhysical_split M root (bundledStem stem i link) fringe hi).trans ?_
  have e₁ : bundledStem stem i link i = [link] := by simp [bundledStem]
  rw [e₁]
  refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
  refine List.Perm.of_eq (List.flatMap_congr fun k hk => ?_)
  have hk' : k ≠ i := of_decide_eq_true (List.mem_filter.mp hk).2
  simp [bundledStem,hk']

end ReplayTable

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The two grouping junctions of the bundling of the chain `links` (Lemma 14.23): the bundling
junction sending `B'` and
reading the outer ribbons, the unbundling junction reading `B` and sending the inner ribbons. -/
def bundleJunctions (m : Macro) (links : List StripLink) (B B' e₀ : ℕ) : List MacroVertex :=
  [bundleNode e₀ (m.crossAt (chainCross links)) B' (chainCross links),
    unbundleNode e₀ (m.crossAt (chainCross links)) B (chainPartner links) (chainCross links)]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The passages of the strands have their mates on every word of old letters (Theorem 14.1). -/
theorem matesOn_old (W : Word) (h : ∀ a ∈ W, a.1 ∈ T.oldLetters) : T.MatesOn W :=
  fun s x hx => T.mate s x (h x hx)

/-- **Bundling a chain of strips of a written drawing** (Theorem 14.10 and Lemma 14.23): the chain
`links` of strips of the shore
`s` from the leg `r` becomes one strip `[r, B, end, B']`, read from `r`, between the two junctions, when the chain is
the material of a part `R` of the nodes. The value is kept, the drawing stays well formed, its nodes are `R`, the strip
and the junctions, the word program is extended, the inner legs of the chain leave, `B` and `B'` enter with the
concatenated word of the crossings, and every other ribbon keeps its word. -/
theorem bundleChain_layout (m : Macro) (wf : m.WellFormed) (s : Bool) (r : ℕ) (links : List StripLink)
    (ne : links ≠ []) (X : List MacroVertex) (hn : m.2.2.Perm (linkNodes (T.strip s) r links ++ X))
    (nd : (linkLegs r links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r links)
    (B B' e₀ : ℕ) (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.bundleChainStep m s r links B B' e₀) ∧
      (T.bundleChainStep m s r links B B' e₀).WellFormed ∧
      (T.bundleChainStep m s r links B B' e₀).2.2.Perm
        (X ++ (stripNode (T.strip s) r B B' (linkEnd r links) :: bundleJunctions m links B B' e₀)) ∧
      (∃ more : WordProgram, (T.bundleChainStep m s r links B B' e₀).1 = m.1 ++ more) ∧
      (∀ e, e ∈ (T.bundleChainStep m s r links B B' e₀).2.1.map Prod.fst ↔
        (e ∈ m.2.1.map Prod.fst ∧ e ∉ (linkLegs r links).tail.dropLast) ∨ e = B ∨ e = B') ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs r links).tail.dropLast →
        macroWord (T.bundleChainStep m s r links B B' e₀) e = macroWord m e) ∧
      macroWord (T.bundleChainStep m s r links B B' e₀) B = crossWord (macroWord m) (chainCross links) ∧
      macroWord (T.bundleChainStep m s r links B B' e₀) B' = crossWord (macroWord m) (chainCross links) := by
  obtain ⟨v,wf',n',ext,names,kept,wB,wB'⟩ := T.petalBundle_spec m wf s r links ne B B' e₀ X hn nd cw BNew B'New BB'
    empty helen (fun l hl => T.matesOn_old _ (cw.2 l hl).2.1)
  refine ⟨v,wf',n'.trans ?_,ext,names,kept,wB,wB'⟩
  rw [List.perm_iff_count]; intro z
  simp only [bundleJunctions,List.count_append,List.count_cons,List.count_nil]
  omega

end ReplayTable

end SymPlGH.Record.Direct
