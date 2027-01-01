module

public import SymPlGH.Even.Direct.Bigon.BigonNonPhys
public import SymPlGH.Even.Direct.Degree.DegreeTwoNodesA

/-!
# The physical nodes through the writer steps

See Section 14. The physical nodes of a drawing (`ReplayTable.physOf`: the COPY
nodes, the corners, the strips and the decoders) through a writer step: a step that replaces a region of physical nodes
keeps the physical nodes outside the region and adds the physical nodes it writes; the junctions it writes are not
physical. A merge renames the physical nodes outside its region.

* `ReplayTable.physOf`, `ReplayTable.physOf_replaceRegion`, `ReplayTable.physOf_mergeRegion`.
* The steps of the writers: `physOf_insertHostCopy`, `physOf_permCopy`, `physOf_insertStrip`, `physOf_clearOpt`,
  `physOf_passOpt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The physical nodes of a list of nodes, in their order. -/
def physOf (L : List MacroVertex) : List MacroVertex := L.filter fun v => T.physNode v

/-- The physical nodes of a concatenation are the concatenated physical nodes. -/
theorem physOf_append (A B : List MacroVertex) : T.physOf (A ++ B) = T.physOf A ++ T.physOf B :=
  List.filter_append _ _

/-- The empty list has no physical nodes. -/
theorem physOf_nil : T.physOf [] = [] := rfl

/-- Prepending a physical node prepends it to the physical nodes. -/
theorem physOf_cons_phys (v : MacroVertex) (A : List MacroVertex) (h : T.physNode v = true) :
    T.physOf (v :: A) = v :: T.physOf A := List.filter_cons_of_pos h

/-- Prepending a non-physical node does not change the physical nodes. -/
theorem physOf_cons_junction (v : MacroVertex) (A : List MacroVertex) (h : T.physNode v = false) :
    T.physOf (v :: A) = T.physOf A := List.filter_cons_of_neg (by simp [h])

/-- A list of physical nodes is its own physical part. -/
theorem physOf_of_phys (A : List MacroVertex) (h : ∀ v ∈ A, T.physNode v = true) : T.physOf A = A :=
  List.filter_eq_self.mpr h

/-- A list of non-physical nodes has no physical nodes. -/
theorem physOf_of_nonPhys (A : List MacroVertex) (h : ∀ v ∈ A, T.physNode v = false) : T.physOf A = [] :=
  List.filter_eq_nil_iff.mpr fun v hv => by simp [h v hv]

/-- Taking physical nodes preserves permutations. -/
theorem physOf_perm {A B : List MacroVertex} (h : A.Perm B) : (T.physOf A).Perm (T.physOf B) := h.filter _

/-- Taking physical nodes commutes with renaming. -/
theorem physOf_map_rename (σ : ℕ → ℕ) (L : List MacroVertex) :
    T.physOf (L.map (renameNode σ)) = (T.physOf L).map (renameNode σ) := by
  unfold physOf
  rw [List.filter_map]
  congr 1

/-- The physical nodes form a sublist. -/
theorem physOf_sublist (L : List MacroVertex) : (T.physOf L).Sublist L := List.filter_sublist

/-- **A step on a physical region, on the physical nodes**: when the physical nodes are the region followed by `P`, and
the step on any drawing whose nodes are the region followed by `X` writes the physical nodes of `X` followed by `N`, the
physical nodes after the step are `P` followed by `N`. -/
theorem physOf_step {m m' : Macro} {R N P : List MacroVertex} (hR : ∀ v ∈ R, T.physNode v = true)
    (h : (T.physOf m.2.2).Perm (R ++ P))
    (step : ∀ X, m.2.2.Perm (R ++ X) → (T.physOf m'.2.2).Perm (T.physOf X ++ N)) :
    (T.physOf m'.2.2).Perm (P ++ N) := by
  have sub : R.Subperm m.2.2 :=
    ((List.sublist_append_left R P).subperm.trans h.symm.subperm).trans (T.physOf_sublist m.2.2).subperm
  have hn : m.2.2.Perm (R ++ eraseAll m.2.2 R) :=
    (eraseAll_append_perm m.2.2 R sub).symm.trans List.perm_append_comm
  have hX : (T.physOf (eraseAll m.2.2 R)).Perm P := by
    have e := T.physOf_perm hn
    rw [T.physOf_append,T.physOf_of_phys R hR] at e
    exact (List.perm_append_left_iff R).mp (e.symm.trans h)
  exact (step _ hn).trans (hX.append_right N)

/-- The physical nodes of a list split off the non-physical ones. -/
theorem physOf_nonPhys_perm (L : List MacroVertex) : L.Perm (T.physOf L ++ T.nonPhys L) := by
  unfold physOf nonPhys
  exact (List.filter_append_perm _ L).symm

/-- **A step that refills a region keeps the physical nodes outside it** and adds the physical nodes it writes. -/
theorem physOf_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (X : List MacroVertex) (hn : m.2.2.Perm (R ++ X)) :
    (T.physOf (m.replaceRegion R R' I fresh).2.2).Perm (T.physOf X ++ T.physOf R') := by
  have h := T.physOf_perm (Macro.replaceRegion_nodes m R R' I fresh X hn)
  rwa [T.physOf_append] at h

/-- **A merge renames the physical nodes outside its region.** -/
theorem physOf_mergeRegion (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ))
    (X : List MacroVertex) (hn : m.2.2.Perm (R ++ X)) :
    (T.physOf (m.mergeRegion R I pairs).2.2).Perm ((T.physOf X).map (renameNode (mergeRename pairs))) := by
  have h := T.physOf_perm (mergeRegion_nodes_perm m R I pairs X hn)
  rwa [T.physOf_map_rename] at h

/-- **A merge of a physical region, on the physical nodes**: when the physical nodes are the region followed by `P`,
the physical nodes after the merge are `P` renamed by the merge. -/
theorem physOf_mergeStep {m : Macro} {R P : List MacroVertex} (I : List ℕ) (pairs : List (ℕ × ℕ))
    (hR : ∀ v ∈ R, T.physNode v = true) (h : (T.physOf m.2.2).Perm (R ++ P)) :
    (T.physOf (m.mergeRegion R I pairs).2.2).Perm (P.map (renameNode (mergeRename pairs))) := by
  have sub : R.Subperm m.2.2 :=
    ((List.sublist_append_left R P).subperm.trans h.symm.subperm).trans (T.physOf_sublist m.2.2).subperm
  have hn : m.2.2.Perm (R ++ eraseAll m.2.2 R) :=
    (eraseAll_append_perm m.2.2 R sub).symm.trans List.perm_append_comm
  have hX : (T.physOf (eraseAll m.2.2 R)).Perm P := by
    have e := T.physOf_perm hn
    rw [T.physOf_append,T.physOf_of_phys R hR] at e
    exact (List.perm_append_left_iff R).mp (e.symm.trans h)
  exact (T.physOf_mergeRegion m R I pairs _ hn).trans (hX.map _)

/-- The insertion of a two-leg COPY node before a corner writes the corner and the COPY node. -/
theorem physOf_insertHostCopy (m : Macro) (s : Bool) (r bin bout u : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (cornerNode (T.L.corner s) r bin bout :: X)) :
    (T.physOf (T.insertHostCopy m (T.L.corner s) r bin bout u).2.2).Perm
      (T.physOf X ++ [cornerNode (T.L.corner s) r u bout,copyNode T.L [bin,u]]) := by
  unfold insertHostCopy
  refine (T.physOf_replaceRegion m _ _ _ _ X (hn.trans (by simp))).trans ?_
  rw [T.physOf_of_phys [cornerNode (T.L.corner s) r u bout,copyNode T.L [bin,u]] (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_copy _)]

/-- Reading a COPY node in another order rewrites its node. -/
theorem physOf_permCopy (m : Macro) (l l' : List ℕ) (X : List MacroVertex) (hn : m.2.2.Perm (copyNode T.L l :: X)) :
    (T.physOf (T.permCopy m l l').2.2).Perm (T.physOf X ++ [copyNode T.L l']) := by
  unfold permCopy
  refine (T.physOf_replaceRegion m _ _ _ _ X (hn.trans (by simp))).trans ?_
  rw [T.physOf_cons_phys _ _ (T.physNode_copy _),T.physOf_nil]

/-- The insertion of a strip on the empty word writes the COPY node on the new leg and the strip; its two junctions are
not physical. -/
theorem physOf_insertStrip (m : Macro) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (copyNode T.L (ra :: others) :: X)) :
    (T.physOf (T.insertStrip m s ra ra' y y' e₀ others).2.2).Perm
      (T.physOf X ++ [copyNode T.L (ra' :: others),stripNode (T.strip s) ra y y' ra']) := by
  unfold insertStrip
  refine (T.physOf_replaceRegion m _ _ _ _ X (hn.trans (by simp))).trans ?_
  rw [T.physOf_cons_phys _ _ (T.physNode_copy _),T.physOf_cons_junction _ _ (T.physNode_bundle _ _ _ _),
    T.physOf_cons_phys _ _ (T.physNode_strip _ _ _ _ _),T.physOf_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),
    T.physOf_nil]

/-- **A clearing writes the moved chain of strips and the COPY node on the new legs**; its two junctions are not
physical. -/
theorem physOf_clearOpt (m : Macro) (s : Bool) (root : ℕ) (others : List ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip s) root links) ++ X))
    (tsO : ts.map (·.1) = others) (tsOut : chainOut B ts = B') :
    (T.physOf (T.clearOpt m s root links ts B B' e₀).2.2).Perm
      (T.physOf X ++ ((if links = [] then [] else stripChain (T.strip s) B (revChain ts)) ++
        [copyNode T.L (linkEnd root links :: clearOthers links others ts)])) := by
  refine (T.physOf_perm (T.clearOpt_layout m s root others links ts B B' e₀ X hn tsO tsOut)).trans ?_
  rw [T.physOf_append,T.physOf_append,T.physOf_cons_phys _ _ (T.physNode_copy _),T.physOf_nil]
  unfold clearExtra
  split_ifs with hl
  · exact List.Perm.refl _
  · rw [T.physOf_append,T.physOf_cons_junction _ _ (T.physNode_bundle _ _ _ _),
      T.physOf_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),T.physOf_nil,List.nil_append,
      T.physOf_of_phys _ (T.physNode_stripChain _ _ _)]

/-- **A corner pass writes the shifted leaves, the strip on the stem and the passed corner**; its two junctions are not
physical. -/
theorem physOf_passOpt (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (rx : ℕ) (Lx : List StripLink)
    (a b h g B B' e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) a h :: fs.flatMap (FringeLeaf.nodes T)) ++ X))
    (hb : fs = [] → b = h) (dec : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore) :
    (T.physOf (T.passOpt m s σ fs (linkEnd rx Lx) a b h g B B' e₀).2.2).Perm
      (T.physOf X ++ ((shiftPath a h (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T) ++
        (T.passStrip s fs (linkEnd rx Lx) g B B' ++
          [cornerNode (T.L.corner s) (linkEnd rx (passLinks fs Lx g B B')) (passIn fs a h) b]))) := by
  have leaves : ∀ v ∈ (shiftPath a h (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T), T.physNode v = true := by
    refine T.physNode_path _ ?_
    intro g' hg'
    obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ h fs a g' hg'
    have := dec g₀ hg₀
    rw [eg]; simpa [renameLeaf] using this
  refine (T.physOf_perm (T.passOpt_layout m s σ fs rx Lx a b h g B B' e₀ X hn hb)).trans ?_
  rw [T.physOf_append,T.physOf_append,T.physOf_append,T.physOf_cons_phys _ _ (T.physNode_corner _ _ _ _),
    T.physOf_nil]
  have hs : T.physOf (T.passStrip s fs (linkEnd rx Lx) g B B') = T.passStrip s fs (linkEnd rx Lx) g B B' := by
    unfold passStrip
    split_ifs
    · rfl
    · exact T.physOf_cons_phys _ _ (T.physNode_strip _ _ _ _ _)
  rw [hs]
  unfold passExtra
  split_ifs with hf
  · subst hf
    simp only [shiftPath,List.map_nil,List.flatMap_nil,T.physOf_nil,List.nil_append]
    exact List.Perm.refl _
  · rw [T.physOf_append,T.physOf_cons_junction _ _ (T.physNode_bundle _ _ _ _),
      T.physOf_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),T.physOf_nil,List.nil_append,
      T.physOf_of_phys _ leaves]

end ReplayTable

end SymPlGH.Record.Direct
