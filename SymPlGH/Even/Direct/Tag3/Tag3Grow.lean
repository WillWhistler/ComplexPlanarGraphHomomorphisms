module

public import SymPlGH.Even.Direct.Tag3.Tag3Budget
public import SymPlGH.Even.Direct.FuseSize

/-!
# The growth of the drawing through the clearing of a white bigon

Theorem 14.10 and Lemma 14.23 (the count). Every step of the
clearing replaces a few nodes by a few others, drops some ribbons and adds a few fresh ones, and appends the words of
its bundles to the program (`Grows`): a pass rewrites the corner and the leaves it passes and adds one strip and two
grouping junctions, a clearing through a COPY node adds a strip on every other leg, a bundling or an insertion adds a
strip and two junctions. So every step adds a number of nodes, ribbons and words linear in the stems and the fringe
leaves of the black darts and in the black darts, and ten constructors of recipes (`clearPassD_grows`,
`clearRootD_grows`, ...); over the eight steps of the clearing the growth is at most a fixed multiple of these
(`tag3ClearD_grows`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **A drawing grows from `m` to `m'`** by at most `a` nodes, `r` ribbons, `w` words and `c` constructors of
recipes. -/
structure Grows (m m' : Macro) (a r w c : ℕ) : Prop where
  nodes : m'.2.2.length ≤ m.2.2.length + a
  ribbons : m'.2.1.length ≤ m.2.1.length + r
  words : m'.1.length ≤ m.1.length + w
  recipes : recipeSum m'.2.2 ≤ recipeSum m.2.2 + c

namespace Grows

/-- Every drawing grows from itself by nothing. -/
theorem refl (m : Macro) : Grows m m 0 0 0 0 := ⟨by omega, by omega, by omega, by omega⟩

/-- Growth composes with added bounds. -/
theorem trans {m₁ m₂ m₃ : Macro} {a r w c a' r' w' c' : ℕ} (h₁ : Grows m₁ m₂ a r w c)
    (h₂ : Grows m₂ m₃ a' r' w' c') : Grows m₁ m₃ (a + a') (r + r') (w + w') (c + c') :=
  ⟨by have := h₁.nodes; have := h₂.nodes; omega, by have := h₁.ribbons; have := h₂.ribbons; omega,
    by have := h₁.words; have := h₂.words; omega, by have := h₁.recipes; have := h₂.recipes; omega⟩

/-- Growth bounds hold for larger bounds. -/
theorem mono {m m' : Macro} {a r w c a' r' w' c' : ℕ} (h : Grows m m' a r w c) (ha : a ≤ a') (hr : r ≤ r')
    (hw : w ≤ w') (hc : c ≤ c') : Grows m m' a' r' w' c' :=
  ⟨by have := h.nodes; omega, by have := h.ribbons; omega, by have := h.words; omega, by have := h.recipes; omega⟩

/-- Replacing a region grows by the new nodes, fresh ribbons and their recipes. -/
theorem replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) :
    Grows m (m.replaceRegion R R' I fresh) R'.length fresh.length 0 (recipeSum R') :=
  ⟨length_nodes_replaceRegion_le m R R' I fresh, ribbons_replaceRegion_le m R R' I fresh,
    by rw [program_replaceRegion]; omega, nodeSum_replaceRegion_le _ m R R' I fresh⟩

/-- Renaming grows by nothing. -/
theorem rename (σ : ℕ → ℕ) (m : Macro) : Grows m (m.rename σ) 0 0 0 0 :=
  ⟨by simp [nodes_rename], by rw [ribbons_rename]; omega, by rw [program_rename]; omega, by
    unfold recipeSum
    rw [nodeSum_rename _ σ (fun v => rfl)]
    omega⟩

/-- Extending the words grows by the new words. -/
theorem extendWords (m : Macro) (more : WordProgram) : Grows m (m.extendWords more) 0 0 more.length 0 :=
  ⟨by simp [Macro.extendWords], by simp [Macro.extendWords], by rw [program_extendWords], by
    simp [Macro.extendWords]⟩

/-- Adding a crossing word grows by two words per crossing plus one. -/
theorem withCross (m : Macro) (ξ : List (ℕ × Bool)) : Grows m (m.withCross ξ) 0 0 (2 * ξ.length + 1) 0 :=
  (extendWords m _).mono le_rfl le_rfl (crossNodes_length_le _ _ _) le_rfl

end Grows

/-! ## The sizes of the pieces -/

/-- A member of a list contributes at most the sum. -/
theorem le_sum_of_mem' {l : List ℕ} {i : ℕ} (hi : i ∈ l) (F : ℕ → ℕ) : F i ≤ (l.map F).sum := by
  have p := List.perm_cons_erase hi
  rw [(p.map F).sum_eq]
  simp

/-- The stem of a black dart is at most the stem total. -/
theorem stem_le_stemTotal (M : LiveMap) (stem : ℕ → List StripLink) {i : ℕ} (hi : i ∈ M.blackDarts) :
    (stem i).length ≤ stemTotal M stem :=
  le_sum_of_mem' hi (fun k => (stem k).length)

/-- The leaf weight of a black dart is at most the leaf total. -/
theorem leaves_le_leafTotal (M : LiveMap) (fringe : ℕ → List FringeLeaf) (g : ℕ → ℕ) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ((fringe i).map fun f => g f.links.length).sum ≤ leafTotal M fringe g :=
  le_sum_of_mem' hi (fun k => ((fringe k).map fun f => g f.links.length).sum)

/-- A leaf has two old ribbons per link plus one. -/
theorem length_leafOld (f : FringeLeaf) : (leafOld f).length = 2 * f.links.length + 1 := by
  unfold leafOld
  rw [List.length_cons, ReplayTable.FoldedExtraction.length_flatMap_const _ 2 _ (fun _ _ => rfl)]

/-- The old ribbons of a path, counted by its leaves. -/
theorem length_flatMap_leafOld (fs : List FringeLeaf) :
    (fs.flatMap leafOld).length = (fs.map fun f => 2 * f.links.length + 1).sum := by
  rw [List.length_flatMap]
  simp only [length_leafOld]

/-- The crossings of a path, counted by its leaves. -/
theorem length_pathCrossings (fs : List FringeLeaf) :
    (pathCrossings fs).length = (fs.map fun f => 2 * f.links.length + 1).sum := by
  rw [← length_flatMap_leafOld, ← (pathCrossings_perm fs).length_eq, List.length_map]

/-- A link chain has one leg per link plus one. -/
theorem length_linkLegs : ∀ (prev : ℕ) (links : List StripLink), (linkLegs prev links).length = links.length + 1
  | _, [] => rfl
  | prev, (y₁, y₂, next, fr) :: rest => by
      simp only [linkLegs, List.length_cons, length_linkLegs next rest]

/-- The internal ribbons of a path are bounded by its leaf weight. -/
theorem length_pathInternal_le : ∀ fs : List FringeLeaf,
    (pathInternal fs).length ≤ (fs.map fun f => f.links.length + 2).sum
  | [] => by simp [pathInternal]
  | [f] => by simp [pathInternal, length_linkLegs]
  | f :: g :: rest => by
      have ih := length_pathInternal_le (g :: rest)
      simp only [pathInternal, List.length_cons, List.length_append, length_linkLegs, List.map_cons,
        List.sum_cons] at ih ⊢
      omega

/-- The doubled weight is at most twice the leaf weight. -/
theorem sum_double_le (fs : List FringeLeaf) :
    (fs.map fun f => 2 * f.links.length + 1).sum ≤ 2 * (fs.map fun f => f.links.length + 2).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp only [List.map_cons, List.sum_cons]; omega

/-- A coupon node has recipe count zero. -/
theorem recipeCount_inl {v : MacroVertex} {l : ℕ} (h : v.1 = .inl l) : v.recipeCount = 0 := by
  unfold MacroVertex.recipeCount
  rw [h]

/-- The link nodes carry the strip label. -/
alias linkNodes_fst_inl := SymPlGH.Record.Direct.linkNodes_label

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The nodes of a path have one node per link plus two per leaf. -/
theorem length_flatMap_nodes (fs : List FringeLeaf) :
    (fs.flatMap (FringeLeaf.nodes T)).length = (fs.map fun f => f.links.length + 2).sum := by
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun f _ => ?_
  simp [FringeLeaf.nodes, length_linkNodes]

/-- The nodes of a path have recipe sum zero. -/
theorem recipeSum_flatMap_nodes (fs : List FringeLeaf) : recipeSum (fs.flatMap (FringeLeaf.nodes T)) = 0 := by
  unfold recipeSum
  refine nodeSum_eq_zero _ _ fun v hv => ?_
  obtain ⟨f, -, hv⟩ := List.mem_flatMap.mp hv
  simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | hv | rfl
  · rfl
  · exact recipeCount_inl (linkNodes_fst_inl _ _ _ v hv)
  · rfl

end ReplayTable

/-- A strip chain has one node per triple. -/
theorem length_stripChain (label : ℕ) : ∀ (y : ℕ) (ts : List (ℕ × ℕ × ℕ)), (stripChain label y ts).length = ts.length
  | _, [] => rfl
  | y, (o, f, w) :: rest => by
      simp only [stripChain, List.length_cons, length_stripChain label w rest]

/-- A clearing chain has one entry per name. -/
theorem length_clearChain (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ), (clearChain base K os i).length = os.length
  | [], _ => rfl
  | o :: os, i => by simp only [clearChain, List.length_cons, length_clearChain base K os (i + 2)]

/-- The reversed links have one link per link. -/
theorem length_revLinks : ∀ (prev : ℕ) (links : List StripLink), (revLinks prev links).length = links.length
  | _, [] => rfl
  | prev, (y₁, y₂, next, fr) :: rest => by
      simp only [revLinks, List.length_append, length_revLinks next rest, List.length_cons, List.length_nil]

/-- A reversed chain has one entry per triple. -/
theorem length_revChain (ts : List (ℕ × ℕ × ℕ)) : (revChain ts).length = ts.length := by
  simp [revChain, List.length_zip]

/-- The middles of a chain are at most its triples. -/
theorem length_chainMiddles_le : ∀ ts : List (ℕ × ℕ × ℕ), (chainMiddles ts).length ≤ ts.length
  | [] => le_rfl
  | [_] => by simp [chainMiddles]
  | (_, _, w) :: t :: rest => by
      have := length_chainMiddles_le (t :: rest)
      simp only [chainMiddles, List.length_cons] at this ⊢
      omega

/-- A bundle node has recipe count five. -/
theorem recipeCount_junction (e₀ w B : ℕ) (ξ : List (ℕ × Bool)) : (bundleNode e₀ w B ξ).recipeCount = 5 := rfl

/-- An unbundle node has recipe count five. -/
theorem recipeCount_unjunction (e₀ w B' : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool)) :
    (unbundleNode e₀ w B' σ ξ).recipeCount = 5 := rfl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A bundled pass has `links + 2` nodes for each leaf, plus four. -/
theorem length_bundlePassNodes (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ w : ℕ) :
    (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w).length = (fs.map fun f => f.links.length + 2).sum + 4 := by
  unfold bundlePassNodes
  have hs := sum_shiftPath (fun n => n + 2) a h₀ (fs.map (renameLeaf σ))
  have hr := sum_renameLeaf (fun n => n + 2) σ fs
  simp only [List.length_append, List.length_cons, List.length_nil, T.length_flatMap_nodes, hs, hr]
  omega

/-- The nodes of a bundled pass have recipe sum ten. -/
theorem recipeSum_bundlePassNodes (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ w : ℕ) :
    recipeSum (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w) = 10 := by
  have h := T.recipeSum_flatMap_nodes (shiftPath a h₀ (fs.map (renameLeaf σ)))
  unfold recipeSum at h ⊢
  unfold bundlePassNodes
  simp only [nodeSum_append, nodeSum_cons, nodeSum_nil, h, recipeCount_junction, recipeCount_unjunction]
  rfl

/-- **A corner pass grows the drawing** by the leaves it passes. -/
theorem passStep_grows (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) :
    Grows m (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) ((fs.map fun f => f.links.length + 2).sum + 4)
      (3 * (fs.map fun f => f.links.length + 2).sum + 4) (4 * (fs.map fun f => f.links.length + 2).sum + 1) 10 := by
  have g₁ := Grows.withCross m (pathCrossings fs)
  have g₂ := Grows.replaceRegion (m.withCross (pathCrossings fs))
    (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
    (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
    (bundlePassFresh (m.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
      (m.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs))
  have hc := length_pathCrossings fs
  have hd := sum_double_le fs
  have hi := length_pathInternal_le fs
  have hl := length_flatMap_leafOld fs
  have hfresh : (bundlePassFresh (m.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
      (m.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)).length =
      (fs.flatMap leafOld).length + 4 + (pathInternal fs).length := by
    simp [bundlePassFresh]
    omega
  rw [T.length_bundlePassNodes, T.recipeSum_bundlePassNodes, hfresh] at g₂
  refine (g₁.trans g₂).mono (by omega) (by omega) (by omega) (by omega)

/-- The optional pass grows by bounds linear in the leaf weight. -/
theorem passOpt_grows (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) :
    Grows m (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀) ((fs.map fun f => f.links.length + 2).sum + 4)
      (3 * (fs.map fun f => f.links.length + 2).sum + 4) (4 * (fs.map fun f => f.links.length + 2).sum + 1) 10 := by
  unfold passOpt
  split_ifs
  · exact (Grows.refl m).mono (by omega) (by omega) (by omega) (by omega)
  · exact T.passStep_grows m s σ fs ℓ a b h₀ g B B' e₀

/-- Permuting a copy grows by one node. -/
theorem permCopy_grows (m : Macro) (l l' : List ℕ) : Grows m (T.permCopy m l l') 1 0 0 0 := by
  show Grows m (m.replaceRegion [copyNode T.L l] [copyNode T.L l'] [] []) 1 0 0 0
  exact (Grows.replaceRegion m [copyNode T.L l] [copyNode T.L l'] [] []).mono (by simp) (by simp) le_rfl
    (by simp [recipeSum, nodeSum, copyNode, MacroVertex.recipeCount])

/-- Bundling a chain grows by bounds linear in the links. -/
theorem bundleChainStep_grows (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ) :
    Grows m (T.bundleChainStep m s root links B B' e₀) 3 2 (2 * links.length + 1) 10 := by
  have g₁ := Grows.withCross m (chainCross links)
  have g₂ := Grows.replaceRegion (m.withCross (chainCross links)) (linkNodes (T.strip s) root links)
    [bundleNode e₀ (m.crossAt (chainCross links)) B' (chainCross links),
      stripNode (T.strip s) root B B' (linkEnd root links),
      unbundleNode e₀ (m.crossAt (chainCross links)) B (chainPartner links) (chainCross links)]
    (linkLegs root links).tail.dropLast [(B, m.crossAt (chainCross links)), (B', m.crossAt (chainCross links))]
  have hc : (chainCross links).length = links.length := by simp [chainCross]
  have hr : recipeSum [bundleNode e₀ (m.crossAt (chainCross links)) B' (chainCross links),
      stripNode (T.strip s) root B B' (linkEnd root links),
      unbundleNode e₀ (m.crossAt (chainCross links)) B (chainPartner links) (chainCross links)] = 10 := rfl
  refine (g₁.trans g₂).mono (by simp) (by simp) ?_ ?_
  · rw [hc]
  · rw [hr]

/-- A clearing step grows by bounds linear in the chain and links. -/
theorem clearStep_grows (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) :
    Grows m (T.clearStep m s root links ts B B' e₀) (ts.length + 4) (2 * ts.length + 2) (2 * links.length + 1) 10 := by
  have g₁ := T.bundleChainStep_grows m s root links B B' e₀
  have g₂ := Grows.replaceRegion (T.bundleChainStep m s root links B B' e₀)
    [copyNode T.L (root :: ts.map (·.1)), stripNode (T.strip s) root B (chainOut B ts) (linkEnd root links)]
    (copyNode T.L (linkEnd root links :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts) [root]
    (moveStripFresh (T.bundleChainStep m s root links B B' e₀) root B ts)
  have hn : (copyNode T.L (linkEnd root links :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts).length =
      ts.length + 1 := by simp [length_stripChain]
  have hf : (moveStripFresh (T.bundleChainStep m s root links B B' e₀) root B ts).length ≤ 2 * ts.length := by
    have := length_chainMiddles_le ts
    simp [moveStripFresh]
    omega
  have hr : recipeSum (copyNode T.L (linkEnd root links :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts) = 0 := by
    unfold recipeSum
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    rcases List.mem_cons.mp hv with rfl | hv
    · rfl
    · have key : ∀ (y : ℕ) (ts' : List (ℕ × ℕ × ℕ)), ∀ v ∈ stripChain (T.strip s) y ts', v.recipeCount = 0 := by
        intro y ts'
        induction ts' generalizing y with
        | nil => intro v hv; simp [stripChain] at hv
        | cons t rest ih =>
            intro v hv
            obtain ⟨o, f, w⟩ := t
            simp only [stripChain, List.mem_cons] at hv
            rcases hv with rfl | hv
            · rfl
            · exact ih w v hv
      exact key B ts v hv
  rw [hn, hr] at g₂
  exact (g₁.trans g₂).mono (by omega) (by omega) (by omega) (by omega)

/-- The optional clearing grows by bounds linear in the chain and links. -/
theorem clearOpt_grows (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) :
    Grows m (T.clearOpt m s root links ts B B' e₀) (ts.length + 6) (2 * ts.length + 2) (2 * links.length + 1) 10 := by
  unfold clearOpt
  split_ifs
  · exact (Grows.refl m).mono (by omega) (by omega) (by omega) (by omega)
  · have g₁ := T.permCopy_grows m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)
    have g₂ := T.clearStep_grows (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)) s root
      links (revChain ts) B B' e₀
    have g₃ := T.permCopy_grows (T.clearStep (T.permCopy m (root :: ts.map (·.1))
      (root :: (ts.map (·.1)).reverse)) s root links (revChain ts) B B' e₀)
      (linkEnd root links :: (ts.map (·.2.1)).reverse) (linkEnd root links :: ts.map (·.2.1))
    rw [length_revChain] at g₂
    exact ((g₁.trans g₂).trans g₃).mono (by omega) (by omega) (by omega) (by omega)

/-- Inserting a strip grows by four nodes, three ribbons and ten recipe objects. -/
theorem insertStrip_grows (m : Macro) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ) :
    Grows m (T.insertStrip m s ra ra' y y' e₀ others) 4 3 0 10 := by
  have := Grows.replaceRegion m [copyNode T.L (ra :: others)] [copyNode T.L (ra' :: others),
    bundleNode e₀ e₀ y' [], stripNode (T.strip s) ra y y' ra', unbundleNode e₀ e₀ y (fun e => e) []] []
    [(ra', m.address ra), (y, e₀), (y', e₀)]
  exact this

/-- The vacuum exit grows by three nodes and two ribbons. -/
theorem exitVac_grows (m : Macro) (s : Bool) (ℓ prev y₁ y₂ ω r x r'' : ℕ) :
    Grows m (T.exitVac m s ℓ prev y₁ y₂ ω r x r'') 3 2 0 0 :=
  Grows.replaceRegion m (T.exitOld s ℓ prev y₁ y₂ ω r) (T.exitNew s ℓ prev y₁ y₂ ω r x r'') []
    [(x, m.address ℓ), (r'', m.address r)]

/-! ## The steps of the clearing -/

/-- The clearing pass grows by bounds linear in the leaf total. -/
theorem clearPassD_grows (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (b kk e₀ : ℕ) :
    Grows D.m (T.clearPassD M D i b kk e₀).m (leafTotal M D.fringe (· + 2) + 4)
      (3 * leafTotal M D.fringe (· + 2) + 4) (4 * leafTotal M D.fringe (· + 2) + 1) 10 := by
  have le := leaves_le_leafTotal M D.fringe (· + 2) hi
  unfold clearPassD
  split_ifs with h
  · exact (Grows.refl _).mono (by omega) (by omega) (by omega) (by omega)
  · dsimp only
    refine ((T.passOpt_grows D.m _ _ (D.fringe i) _ _ _ _ _ _ _ _).trans (Grows.rename _ _)).mono ?_ ?_ ?_ ?_ <;>
      omega

/-- Rotating grows by one node. -/
theorem rotateD_grows (D : ClearData) (v : ℕ) (l' : List ℕ) : Grows D.m (T.rotateD D v l').m 1 0 0 0 :=
  T.permCopy_grows D.m (D.legs v) l'

/-- Clearing a root grows by bounds linear in the stem. -/
theorem clearRootD_grows (M : LiveMap) (D : ClearData) (i : ℕ) (ds : List ℕ) (b kk e₀ : ℕ) :
    Grows D.m (T.clearRootD M D i ds b kk e₀).m (ds.length + 6) (2 * ds.length + 2) (2 * (D.stem i).length + 1) 10 := by
  unfold clearRootD
  split_ifs with h
  · exact (Grows.refl _).mono (by omega) (by omega) (by omega) (by omega)
  · have := T.clearOpt_grows D.m (M.shore i) (D.root i) (D.stem i) (clearChain b kk (ds.map D.root) 0)
      (sweepName b kk 0) (chainOut (sweepName b kk 0) (clearChain b kk (ds.map D.root) 0)) e₀
    rw [length_clearChain, List.length_map] at this
    exact this

/-- Inserting a root grows by four nodes, three ribbons and ten recipe objects. -/
theorem insertRootD_grows (M : LiveMap) (D : ClearData) (i : ℕ) (others : List ℕ) (b kk e₀ : ℕ) :
    Grows D.m (T.insertRootD M D i others b kk e₀).m 4 3 0 10 :=
  T.insertStrip_grows D.m _ _ _ _ _ _ _

/-- Bundling a root grows by bounds linear in the stem. -/
theorem bundleRootD_grows (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) :
    Grows D.m (T.bundleRootD M D i b kk e₀).m 3 2 (2 * (D.stem i).length + 1) 10 :=
  T.bundleChainStep_grows D.m _ _ _ _ _ _

/-- Bundling a corner grows by bounds linear in the stem. -/
theorem bundleCornerD_grows (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) :
    Grows D.m (T.bundleCornerD M D i b kk e₀).m 3 2 (2 * (D.stem i).length + 1) 10 := by
  have := T.bundleChainStep_grows D.m (M.shore i) (legName (M.name i)) (revLinks (D.root i) (D.stem i))
    (sweepName b kk 3) (sweepName b kk 4) e₀
  rw [length_revLinks] at this
  exact this

/-- The exit grows by three nodes and two ribbons. -/
theorem exitD_grows (M : LiveMap) (D : ClearData) (i : ℕ) (pre : List StripLink) (y₁ y₂ ω r x r'' : ℕ) :
    Grows D.m (T.exitD M D i pre y₁ y₂ ω r x r'').m 3 2 0 0 :=
  T.exitVac_grows D.m _ _ _ _ _ _ _ _ _

end ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The growth of the drawing through the passes, the clearings and the bundling of the stem of `pD`. -/
theorem tag3ClearP_grows (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (dsx dsy : List ℕ) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (pSB : M.face (M.bigonQ d) ∈ M.blackDarts) (qSB : M.face (M.bigonP d) ∈ M.blackDarts)
    (hx : dsx.length ≤ M.blackDarts.length) (hy : dsy.length ≤ M.blackDarts.length) :
    Grows D₀.m (T.tag3ClearP M D₀ d b e₀ dsx dsy).m
      (10 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 4))
      (10 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 4))
      (10 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 4)) 60 := by
  unfold tag3ClearP
  dsimp only
  have g₁ := T.clearPassD_grows M D₀ pDB b 0 e₀
  have s₁ := T.clearPassD_stemTotal M D₀ pDB b 0 e₀
  have l₁ := T.clearPassD_leafTotal M col sh D₀ pDB b 0 e₀ (· + 2)
  generalize T.clearPassD M D₀ (M.bigonP d) b 0 e₀ = D₁ at g₁ s₁ l₁ ⊢
  have g₂ := T.clearPassD_grows M D₁ qDB b 1 e₀
  have s₂ := T.clearPassD_stemTotal M D₁ qDB b 1 e₀
  rw [l₁] at g₂
  generalize T.clearPassD M D₁ (M.bigonQ d) b 1 e₀ = D₂ at g₂ s₂ ⊢
  have g₂r := T.rotateD_grows D₂ (M.vertex (M.face (M.bigonQ d))) ((M.face (M.bigonQ d) :: dsx).map D₂.root)
  have r₂ : (T.rotateD D₂ (M.vertex (M.face (M.bigonQ d))) ((M.face (M.bigonQ d) :: dsx).map D₂.root)).stem =
    D₂.stem := rfl
  generalize T.rotateD D₂ (M.vertex (M.face (M.bigonQ d))) ((M.face (M.bigonQ d) :: dsx).map D₂.root) = R₂
    at g₂r r₂ ⊢
  have g₃ := T.clearRootD_grows M R₂ (M.face (M.bigonQ d)) dsx b 2 e₀
  have s₃ := T.clearRootD_stemTotal M R₂ (M.face (M.bigonQ d)) dsx b 2 e₀
  have st₃ := stem_le_stemTotal M R₂.stem pSB
  rw [r₂] at s₃ st₃ g₃
  generalize T.clearRootD M R₂ (M.face (M.bigonQ d)) dsx b 2 e₀ = D₃ at g₃ s₃ ⊢
  have g₃r := T.rotateD_grows D₃ (M.vertex (M.face (M.bigonP d))) ((M.face (M.bigonP d) :: dsy).map D₃.root)
  have r₃ : (T.rotateD D₃ (M.vertex (M.face (M.bigonP d))) ((M.face (M.bigonP d) :: dsy).map D₃.root)).stem =
    D₃.stem := rfl
  generalize T.rotateD D₃ (M.vertex (M.face (M.bigonP d))) ((M.face (M.bigonP d) :: dsy).map D₃.root) = R₃
    at g₃r r₃ ⊢
  have g₄ := T.clearRootD_grows M R₃ (M.face (M.bigonP d)) dsy b 3 e₀
  have s₄ := T.clearRootD_stemTotal M R₃ (M.face (M.bigonP d)) dsy b 3 e₀
  have st₄ := stem_le_stemTotal M R₃.stem qSB
  rw [r₃] at s₄ st₄ g₄
  generalize T.clearRootD M R₃ (M.face (M.bigonP d)) dsy b 3 e₀ = D₄ at g₄ s₄ ⊢
  have G₄ := ((((g₁.trans g₂).trans g₂r).trans g₃).trans g₃r).trans g₄
  have st₅ := stem_le_stemTotal M D₄.stem pDB
  split_ifs
  · have g₄r := T.rotateD_grows D₄ (M.vertex (M.bigonP d)) (rotateAt (D₄.root (M.bigonP d))
      (D₄.legs (M.vertex (M.bigonP d))))
    have r₄ : (T.rotateD D₄ (M.vertex (M.bigonP d)) (rotateAt (D₄.root (M.bigonP d))
        (D₄.legs (M.vertex (M.bigonP d))))).stem = D₄.stem := rfl
    generalize T.rotateD D₄ (M.vertex (M.bigonP d)) (rotateAt (D₄.root (M.bigonP d))
      (D₄.legs (M.vertex (M.bigonP d)))) = R₄ at g₄r r₄ ⊢
    have g₅ := T.insertRootD_grows M R₄ (M.bigonP d) (rotateAt (D₄.root (M.bigonP d))
      (D₄.legs (M.vertex (M.bigonP d)))).tail b 4 e₀
    have s₅ := T.insertRootD_stemTotal M R₄ pDB (rotateAt (D₄.root (M.bigonP d))
      (D₄.legs (M.vertex (M.bigonP d)))).tail b 4 e₀
    rw [r₄] at s₅
    generalize T.insertRootD M R₄ (M.bigonP d) (rotateAt (D₄.root (M.bigonP d))
      (D₄.legs (M.vertex (M.bigonP d)))).tail b 4 e₀ = I₅ at g₅ s₅ ⊢
    have g₆ := T.bundleRootD_grows M I₅ (M.bigonP d) b 5 e₀
    have st₆ := stem_le_stemTotal M I₅.stem pDB
    exact (((G₄.trans g₄r).trans g₅).trans g₆).mono (by omega) (by omega) (by omega) (by omega)
  · have g₆ := T.bundleRootD_grows M D₄ (M.bigonP d) b 5 e₀
    exact (G₄.trans g₆).mono (by omega) (by omega) (by omega) (by omega)

/-- **The growth of the drawing through the clearing of a white bigon** (Theorem 14.10 and
Lemma 14.23): at most a fixed multiple
of the fringe leaves and the stems of the black darts and of the black darts, and seventy constructors of recipes. -/
theorem tag3ClearD_grows (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (dsx dsy : List ℕ) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (pSB : M.face (M.bigonQ d) ∈ M.blackDarts) (qSB : M.face (M.bigonP d) ∈ M.blackDarts)
    (hx : dsx.length ≤ M.blackDarts.length) (hy : dsy.length ≤ M.blackDarts.length) :
    Grows D₀.m (T.tag3ClearD M D₀ d b e₀ dsx dsy).m
      (20 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 4))
      (20 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 4))
      (20 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 4)) 70 := by
  have G := T.tag3ClearP_grows M col sh D₀ d b e₀ dsx dsy pDB qDB pSB qSB hx hy
  have S := T.tag3ClearP_stemTotal M D₀ d b e₀ dsx dsy pDB qDB
  have st := stem_le_stemTotal M (T.tag3ClearP M D₀ d b e₀ dsx dsy).stem qDB
  unfold tag3ClearD
  dsimp only
  generalize T.tag3ClearP M D₀ d b e₀ dsx dsy = D₅ at G S st ⊢
  split_ifs
  · have g₁ := T.rotateD_grows D₅ (M.vertex (M.bigonQ d)) (rotateAt (D₅.root (M.bigonQ d))
      (D₅.legs (M.vertex (M.bigonQ d))))
    have g₂ := T.insertRootD_grows M (T.rotateD D₅ (M.vertex (M.bigonQ d)) (rotateAt (D₅.root (M.bigonQ d))
      (D₅.legs (M.vertex (M.bigonQ d))))) (M.bigonQ d) (rotateAt (D₅.root (M.bigonQ d))
      (D₅.legs (M.vertex (M.bigonQ d)))).tail b 6 e₀
    exact ((G.trans g₁).trans g₂).mono (by omega) (by omega) (by omega) (by omega)
  · have g₁ := T.bundleCornerD_grows M D₅ (M.bigonQ d) b 7 e₀
    exact (G.trans g₁).mono (by omega) (by omega) (by omega) (by omega)

end ReplayTable

/-! ## The gather -/

/-- Ungluing grows by two nodes, one ribbon, three words and the size of the last factor. -/
theorem unglueD_grows (D : ClearData) (v : MacroVertex) (rest : List MacroVertex) (vb J : Expr)
    (κ ω x y r f : ℕ) : Grows D.m (unglueD D v rest vb J κ ω x y r f).m 2 1 3
      (unglueLast κ x (D.m.1.length + 1) vb J y D.m.1.length).nodeCount := by
  have g₁ := Grows.extendWords D.m (unglueWords D.m y)
  have g₂ := Grows.replaceRegion (D.m.extendWords (unglueWords D.m y)) [v]
    [(.inr (unglueLast κ x (D.m.1.length + 1) vb J y D.m.1.length), v.2 ++ [(r, true)]), (.inl ω, [(r, false)])] []
    [(r, D.m.1.length + 2)]
  exact (g₁.trans g₂).mono (by simp) (by simp) (by simp [unglueWords])
    (by simp [recipeSum, nodeSum, MacroVertex.recipeCount])

/-- The square bound is monotone. -/
theorem sq_bound_mono (V a A : ℕ) (h : a ≤ A) :
    50 * (V + 1) ^ 2 * a ^ 2 ≤ 50 * (V + 1) ^ 2 * A ^ 2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- Fusion grows by one node, its new words and the size of the fused owner. -/
theorem fuseD_grows (D : ClearData) (O rest : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    Grows D.m (X.fuseD D O rest IO Bd).m 1 0 (X.fuseMoreOf D.m O IO Bd).length
      (X.fusedOwner D.m O IO Bd).recipeCount := by
  have g₁ := Grows.extendWords D.m (X.fuseMoreOf D.m O IO Bd)
  have g₂ := Grows.replaceRegion (D.m.extendWords (X.fuseMoreOf D.m O IO Bd)) O [X.fusedOwner D.m O IO Bd] IO []
  exact (g₁.trans g₂).mono (by simp) (by simp) (by simp) (by simp [recipeSum, nodeSum])

/-- The owner gather grows by bounded numbers of nodes, ribbons and words. -/
theorem ownerGatherD_grows (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) :
    ∃ c, Grows D.m (X.ownerGatherD M D d b kk O rest IO Bd).1.m 6 3 ((X.fuseMoreOf D.m O IO Bd).length + 3) c := by
  unfold ownerGatherD
  split
  · exact ⟨_, (X.fuseD_grows D O rest IO Bd).mono (by omega) (by omega) (by omega) le_rfl⟩
  · exact ⟨_, (((X.fuseD_grows D O rest IO Bd).trans (unglueD_grows _ _ _ _ _ _ _ _ _ _ _)).trans
      (T.exitD_grows M _ _ _ _ _ _ _ _ _)).mono (by omega) (by omega) (by omega) le_rfl⟩

/-- The words of the fusion of a part of a disk. -/
theorem length_fuseMoreOf_part (m : Macro) {O O' : List MacroVertex} {IO IO' : List ℕ} {Bd : List (ℕ × Bool)}
    (hO : O'.Sublist O) (hIO : IO'.length ≤ IO.length) (hBd : Bd.length ≤ 2) :
    (X.fuseMoreOf m O' IO' Bd).length ≤
      50 * (X.vacLetters.length + 1) ^ 2 * (nodeSum (fun v => v.2.length) O + O.length + IO.length + 3) ^ 2 := by
  refine (X.length_fuseMoreOf m O' IO' Bd).trans (sq_bound_mono _ _ _ ?_)
  have := nodeSum_sublist_le (fun v => v.2.length) hO
  have := hO.length_le
  omega

/-- **The growth of the drawing through the gather of the interior of a chord**: a dozen nodes, six ribbons and
the words of at most two fusions and two ungluings. -/
theorem chordGatherPre_grows (M : LiveMap) (C : ClearData) (d b u w : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) :
    ∃ c, Grows C.m (X.chordGatherPre M C d b u w O rest IO).1.m 12 6
      (2 * (50 * (X.vacLetters.length + 1) ^ 2 * (nodeSum (fun v => v.2.length) O + O.length + IO.length + 3) ^ 2) +
        6) c := by
  unfold chordGatherPre
  split_ifs
  · obtain ⟨c, g⟩ := X.ownerGatherD_grows M C d b 8 O rest IO [(u, false), (w, true)]
    have := X.length_fuseMoreOf_part C.m (O := O) (IO := IO) (List.Sublist.refl O) le_rfl
      (Bd := [(u, false), (w, true)]) (by simp)
    exact ⟨c, g.mono (by omega) (by omega) (by omega) le_rfl⟩
  · unfold chordGatherTwo
    dsimp only
    obtain ⟨c₁, g₁⟩ := X.ownerGatherD_grows M C d b 8 (unlinkedPart O u) (linkedPart O u ++ rest)
      (unlinkedNames IO O u) [(w, true)]
    obtain ⟨c₂, g₂⟩ := X.ownerGatherD_grows M
      (X.ownerGatherD M C d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u) [(w, true)]).1 d b
      (X.ownerGatherD M C d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u) [(w, true)]).2
      (linkedPart O u) (X.ownerRest C b 8 (unlinkedPart O u) (linkedPart O u ++ rest) rest (unlinkedNames IO O u)
        [(w, true)]) (linkedNames IO O u) [(u, false)]
    have h₁ := X.length_fuseMoreOf_part C.m (O := O) (O' := unlinkedPart O u) (IO := IO)
      (IO' := unlinkedNames IO O u) List.filter_sublist (List.length_filter_le _ IO) (Bd := [(w, true)]) (by simp)
    have h₂ := X.length_fuseMoreOf_part
      (X.ownerGatherD M C d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u) [(w, true)]).1.m
      (O := O) (O' := linkedPart O u) (IO := IO) (IO' := linkedNames IO O u) List.filter_sublist
      (List.length_filter_le _ IO) (Bd := [(u, false)]) (by simp)
    exact ⟨c₁ + c₂, (g₁.trans g₂).mono (by omega) (by omega) (by omega) le_rfl⟩

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The growth of the drawing through the gather and the bundling of the stem of `Q`**. -/
theorem tag3Gathered_grows (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) :
    ∃ c, Grows (T.tag3ClearedD M D₀ d b e₀).m (T.tag3Gathered X M D₀ d b e₀ rest).m 15 8
      (2 * (50 * (X.vacLetters.length + 1) ^ 2 * (nodeSum (fun v => v.2.length) (T.tag3Interior M D₀ d b e₀) +
        (T.tag3Interior M D₀ d b e₀).length +
        (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)).length + 3) ^ 2) + 7 +
        2 * ((T.tag3GatherPre X M D₀ d b e₀ rest).1.stem (M.bigonQ d)).length) c := by
  obtain ⟨c, g⟩ := X.chordGatherPre_grows M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4)
    (T.tag3ClearedW M D₀ d b e₀) (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀))
  have g₂ := T.bundleCornerD_grows M (T.tag3GatherPre X M D₀ d b e₀ rest).1 (M.bigonQ d) b
    (T.tag3GatherPre X M D₀ d b e₀ rest).2.1 e₀
  exact ⟨c + 10, (g.trans g₂).mono (by omega) (by omega) (by unfold tag3GatherPre at *; omega) le_rfl⟩

end ReplayTable

end SymPlGH.Record.Direct
