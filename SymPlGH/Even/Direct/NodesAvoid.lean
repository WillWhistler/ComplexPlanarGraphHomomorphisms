module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreSummed
public import SymPlGH.Even.Direct.Compile.CompileCutCaps
public import SymPlGH.Even.Direct.CatalogueTables
public import SymPlGH.Even.Direct.RetireKeeps
public import SymPlGH.Even.Direct.Degree.DegreeTwoShapeC
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAData
public import SymPlGH.Even.Direct.White.WhiteBigonChordShape
public import SymPlGH.Even.Direct.Bigon.BigonOldNodes
public import SymPlGH.Even.Direct.OldSteps
public import SymPlGH.Even.Direct.Bigon.BigonNonPhys
public import SymPlGH.Even.Direct.Seed.SeedShapeNodes
public import SymPlGH.Even.Direct.White.WhitePetalFuseSpec

/-!
# The owners of the replay read neither COPY nor a chart

Lemmas 14.20, 14.22, 14.36 and 14.37. An owner of a replay state reads a coupon labelled `l₀`
(`NodesAvoid`) only if a writer puts it there. The physical material of a state is made of coupon nodes, so in a
state that writes the live map the owners are among its old nodes (`Shape.nodesAvoid`). Every writer keeps the owners
of its old nodes and adds junctions, which read no coupon (`ReplayTable.AddsJunctions.nodesAvoid`,
`NodesAvoid.of_perm_junctions`, `ReplayTable.nodesAvoid_oldA`, `nodesAvoid_chordOldAfter`), the owner of a fused disk,
whose coupons are those of the disk, transports, adjoint products and vacua
(`ReplayTable.FoldedExtraction.nodesAvoid_fusedOwner`), or the owner of a retired tree: the enlarged recipe of an
island owner, whose coupons are its vacuum, island labels and decoders (`RootTree.nodesAvoid_owner`,
`ReplayTable.nodesAvoid_retireAll`); the seed writes owners on old coupons (`SeedPlan.nodesAvoid`). So the owners avoid
every label that is no old label, decoder, transport or island label (`ReplayTable.OwnerFree`): COPY and the charts of
both shores. The compiled record of a state whose owners avoid `l₀` has no table at `l₀`
(`noTableAt_compressReplay_of_nodesAvoid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **No owner among the nodes reads a coupon labelled `l₀`.** -/
def NodesAvoid (l₀ : ℕ) (vs : List MacroVertex) : Prop :=
  ∀ v ∈ vs, ∀ recipe, v.1 = .inr recipe → l₀ ∉ recipe.labels

namespace NodesAvoid

variable {l₀ : ℕ}

/-- The empty node list avoids `l₀`. -/
theorem nil : NodesAvoid l₀ [] := fun _ h => absurd h List.not_mem_nil

/-- Lists avoiding `l₀` are closed under concatenation. -/
theorem append {a b : List MacroVertex} (ha : NodesAvoid l₀ a) (hb : NodesAvoid l₀ b) : NodesAvoid l₀ (a ++ b) :=
  fun v hv => (List.mem_append.mp hv).elim (ha v) (hb v)

/-- Avoiding `l₀` passes to sublists. -/
theorem of_subset {a b : List MacroVertex} (h : ∀ v ∈ a, v ∈ b) (hb : NodesAvoid l₀ b) : NodesAvoid l₀ a :=
  fun v hv => hb v (h v hv)

/-- The left part of a concatenation avoiding `l₀` avoids it. -/
theorem left {a b : List MacroVertex} (h : NodesAvoid l₀ (a ++ b)) : NodesAvoid l₀ a :=
  of_subset (fun _ hv => List.mem_append_left _ hv) h

/-- The right part of a concatenation avoiding `l₀` avoids it. -/
theorem right {a b : List MacroVertex} (h : NodesAvoid l₀ (a ++ b)) : NodesAvoid l₀ b :=
  of_subset (fun _ hv => List.mem_append_right _ hv) h

/-- Avoiding `l₀` is invariant under permutations. -/
theorem perm {a b : List MacroVertex} (p : a.Perm b) (hb : NodesAvoid l₀ b) : NodesAvoid l₀ a :=
  of_subset (fun _ hv => p.subset hv) hb

/-- Erasing nodes keeps avoiding `l₀`. -/
theorem eraseAll {a r : List MacroVertex} (ha : NodesAvoid l₀ a) : NodesAvoid l₀ (eraseAll a r) :=
  of_subset (fun v hv => eraseAll_subset a r v hv) ha

/-- **Renaming the ports keeps the owners.** -/
theorem rename (σ : ℕ → ℕ) {a : List MacroVertex} (ha : NodesAvoid l₀ a) : NodesAvoid l₀ (a.map (renameNode σ)) := by
  intro v hv recipe hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact ha u hu recipe hr

/-- **Coupon nodes are no owners.** -/
theorem of_inl {a : List MacroVertex} (h : ∀ v ∈ a, ∃ l, v.1 = .inl l) : NodesAvoid l₀ a := by
  intro v hv recipe hr
  obtain ⟨l,hl⟩ := h v hv
  rw [hl] at hr
  cases hr

/-- **A junction reads no coupon** (Section 14). -/
theorem junctionRecipe_labels (e₀ w : ℕ) : (junctionRecipe e₀ w).labels = [] := rfl

/-- A bundle node avoids `l₀`. -/
theorem bundle (e₀ w B : ℕ) (ξ : List (ℕ × Bool)) : NodesAvoid l₀ [SymPlGH.Record.Direct.bundleNode e₀ w B ξ] := by
  intro v hv recipe hr
  rw [List.mem_singleton] at hv
  subst hv
  simp only [SymPlGH.Record.Direct.bundleNode,Sum.inr.injEq] at hr
  subst hr
  simp [junctionRecipe_labels]

/-- **Junctions read no coupon** (Section 14). -/
theorem of_junctions {e₀ : ℕ} {J : List MacroVertex} (hJ : ∀ v ∈ J, ∃ w, v.1 = .inr (junctionRecipe e₀ w)) :
    NodesAvoid l₀ J := by
  intro v hv recipe hr
  obtain ⟨w,hw⟩ := hJ v hv
  rw [hw,Sum.inr.injEq] at hr
  subst hr
  simp [junctionRecipe_labels]

/-- **Owners whose coupons are old labels avoid a label off the old ones.** -/
theorem of_old {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {vs : List MacroVertex}
    (h : ∀ v ∈ vs, ∀ recipe, v.1 = .inr recipe → ∀ l ∈ recipe.labels, l ∈ T.oldLabels) (hl₀ : l₀ ∉ T.oldLabels) :
    NodesAvoid l₀ vs :=
  fun v hv recipe hr hmem => hl₀ (h v hv recipe hr l₀ hmem)

end NodesAvoid

section OwnerFree

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A label that no writer of an owner reads** (for Lemma 14.13): no old label, no decoder, not
the transport and no island label. The owners of the replay read old coupons, decoders, the transport and island
labels only, so they avoid such a label. -/
structure ReplayTable.OwnerFree (l₀ : ℕ) : Prop where
  old : l₀ ∉ T.oldLabels
  decoders : ∀ s, l₀ ∉ T.decoders s
  transport : l₀ ≠ T.transportLabel
  island : ∀ sh, T.islandLabel sh ≠ l₀

/-- **COPY is read by no writer of an owner.** -/
theorem ReplayTable.ownerFree_copy : T.OwnerFree T.L.copy where
  old := T.physicalLabels.1
  decoders s h := (T.decodersApart s _ h).2.1 rfl
  transport e := T.transportApart.2.1 e.symm
  island sh := (T.islandLabel_apart sh).2.1

end OwnerFree

section NonPhys

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {l₀ : ℕ}

/-- **The owners are among the nodes off the physical labels.** -/
theorem NodesAvoid.of_nonPhys {vs : List MacroVertex} (h : NodesAvoid l₀ (T.nonPhys vs)) : NodesAvoid l₀ vs := by
  intro v hv recipe hr
  refine h v (List.mem_filter.mpr ⟨hv,?_⟩) recipe hr
  simp [ReplayTable.physNode,hr]

/-- The non-physical nodes of a list avoiding `l₀` avoid it. -/
theorem NodesAvoid.nonPhys {vs : List MacroVertex} (h : NodesAvoid l₀ vs) : NodesAvoid l₀ (T.nonPhys vs) :=
  NodesAvoid.of_subset (fun _ hv => (List.mem_filter.mp hv).1) h

/-- **A writer that renames the old nodes and adds junctions keeps the owners** (Section 14). -/
theorem ReplayTable.AddsJunctions.nodesAvoid {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro} (h : T.AddsJunctions e₀ σ m m')
    (hm : NodesAvoid l₀ (T.nonPhys m.2.2)) : NodesAvoid l₀ (T.nonPhys m'.2.2) := by
  obtain ⟨J,e,hJ⟩ := h
  rw [e]
  exact NodesAvoid.append (NodesAvoid.rename σ hm) (NodesAvoid.of_junctions hJ)

/-- **A writer that renames the old nodes and adds old junctions keeps the owners** (Section 14). -/
theorem ReplayTable.AddsOldJunctions.nodesAvoid {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro}
    (h : T.AddsOldJunctions e₀ σ m m') (hm : NodesAvoid l₀ (T.nonPhys m.2.2)) : NodesAvoid l₀ (T.nonPhys m'.2.2) := by
  obtain ⟨J,e,hJ⟩ := h
  rw [e]
  exact NodesAvoid.append (NodesAvoid.rename σ hm) (NodesAvoid.of_junctions fun v hv => by
    obtain ⟨w,ew,-⟩ := hJ v hv
    exact ⟨w,ew⟩)

/-- **A step writing old junctions keeps the owners** (Section 14): its non-physical nodes are those before,
renamed, and junctions (`ReplayTable.OldSteps`). -/
theorem ReplayTable.OldSteps.nodesAvoid {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro}
    (h : T.OldSteps ws e₀ σ m m') (hm : NodesAvoid l₀ m.2.2) : NodesAvoid l₀ m'.2.2 := by
  obtain ⟨hA,-⟩ := h
  exact NodesAvoid.of_nonPhys (T := T) (hA.nodesAvoid (NodesAvoid.nonPhys hm))

end NonPhys

/-! ## The compiled record -/

section Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]

end Record

/-! ## The nodes of a state that writes the live map -/

section Shape

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- Link nodes are coupon nodes. -/
theorem linkNodes_inl (label prev : ℕ) (links : List StripLink) :
    ∀ v ∈ linkNodes label prev links, ∃ l, v.1 = .inl l :=
  fun v hv => ⟨label,linkNodes_label label prev links v hv⟩

/-- The nodes of a fringe leaf are coupon nodes. -/
theorem FringeLeaf.nodes_inl (f : FringeLeaf) : ∀ v ∈ FringeLeaf.nodes T f, ∃ l, v.1 = .inl l := by
  intro v hv
  simp only [FringeLeaf.nodes,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | hv | rfl
  · exact ⟨_,rfl⟩
  · exact linkNodes_inl _ _ _ v hv
  · exact ⟨_,rfl⟩

/-- The nodes of a grafted decoder are coupon nodes. -/
theorem GraftedDecoder.nodes_inl (g : GraftedDecoder) : ∀ v ∈ GraftedDecoder.nodes T g, ∃ l, v.1 = .inl l := by
  intro v hv
  simp only [GraftedDecoder.nodes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv | rfl
  · exact linkNodes_inl _ _ _ v hv
  · exact ⟨_,rfl⟩

/-- **The physical material of a state is made of coupon nodes** (for Lemma 14.13): stems, fringe
leaves, grafted decoders and
host passages. -/
theorem PhysicalData.physical_inl {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {detached : List (List ℕ)} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} {items : ℕ → List HostItem} {grafts : List GraftedDecoder} {ribbonFace : ℕ → ℕ}
    (D : PhysicalData T M m hostIn legs detached physical old root stem fringe items grafts ribbonFace) :
    ∀ v ∈ physical, ∃ l, v.1 = .inl l := by
  intro v hv
  rcases List.mem_append.mp (D.phys.subset hv) with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i,-,hi⟩ := List.mem_flatMap.mp h
      rcases List.mem_append.mp hi with h | h
      · exact linkNodes_inl _ _ _ v h
      · obtain ⟨f,-,hf⟩ := List.mem_flatMap.mp h
        exact FringeLeaf.nodes_inl f v hf
    · obtain ⟨g,-,hg⟩ := List.mem_flatMap.mp h
      exact GraftedDecoder.nodes_inl g v hg
  · obtain ⟨a,-,rfl⟩ := List.mem_map.mp h
    exact ⟨_,rfl⟩

/-- **The nodes of a state that writes the live map are coupons or old nodes**: its corners, COPY nodes and physical
material are coupons. -/
theorem Shape.mem_nodes {entrance : MacroState} {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs detached physical old) :
    ∀ v ∈ m.1.2.2, (∃ l, v.1 = .inl l) ∨ v ∈ old := by
  intro v hv
  obtain ⟨root,stem,fringe,items,grafts,rf,D⟩ := shape.physicalClause
  have hv' := shape.nodes.subset hv
  simp only [List.mem_append,LiveMap.corners,LiveMap.copies,List.mem_map] at hv'
  rcases hv' with ((((⟨i,-,rfl⟩ | ⟨u,-,rfl⟩) | ⟨ls,-,rfl⟩) | hp) | ho)
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inl (D.physical_inl v hp)
  · exact Or.inr ho

/-- **The owners of a state that writes the live map are among its old nodes.** -/
theorem Shape.nodesAvoid {l₀ : ℕ} {entrance : MacroState} {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs detached physical old) (hold : NodesAvoid l₀ old) :
    NodesAvoid l₀ m.1.2.2 := by
  intro v hv recipe hr
  rcases shape.mem_nodes v hv with ⟨l,hl⟩ | ho
  · rw [hl] at hr; exact absurd hr (by simp)
  · exact hold v ho recipe hr

end Shape

/-! ## The writers -/

section Writers

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The owner of a retired tree avoids a label read by no owner writer** (Lemmas 14.22 and 14.37): its coupons
are its vacuum, an old label, the island labels of the table and the decoders of the grafts. -/
theorem RootTree.nodesAvoid_owner {l₀ : ℕ} (free : T.OwnerFree l₀) (t : RootTree) (m : Macro) (N chartL ω ℓ : ℕ)
    {word : ℕ → Word} (good : t.Good T word) (hω : ω ∈ T.oldLabels) :
    NodesAvoid l₀ [t.owner T T.islandLabel m N chartL ω ℓ] := by
  intro v hv recipe hr
  rw [List.mem_singleton] at hv
  subst hv
  rw [RootTree.owner_fst,Sum.inr.injEq] at hr
  subst hr
  intro hl
  simp only [Expr.labels,List.mem_append] at hl
  rcases hl with hl | hl
  · have hlω : l₀ = ω := by
      cases hs : t.shore <;> simp [islandVacua,hs,Expr.labels] at hl <;> exact hl
    exact free.old (by rw [hlω]; exact hω)
  · rcases islandJE_labels _ _ _ _ _ _ _ _ _ _ hl with h | h | h | ⟨Y,h⟩ | ⟨Z,h⟩ | ⟨g,hg,h⟩
    all_goals first
      | exact free.island _ h.symm
      | exact free.decoders t.shore (by rw [h]; exact good.decoders g hg)

/-- **The retirement of a tree keeps the owners away from a label read by no owner writer** (Lemma 14.22). -/
theorem ReplayTable.nodesAvoid_retireState {l₀ : ℕ} (free : T.OwnerFree l₀) (s : MacroState) (t : RootTree)
    (N chartL ω ℓ : ℕ) {word : ℕ → Word} (good : t.Good T word) (hω : ω ∈ T.oldLabels) (hs : NodesAvoid l₀ s.1.2.2) :
    NodesAvoid l₀ (T.retireState T.islandLabel s t N chartL ω ℓ).1.2.2 := by
  show NodesAvoid l₀ (eraseAll s.1.2.2 (t.nodes T) ++ [t.owner T T.islandLabel s.1 N chartL ω ℓ])
  exact NodesAvoid.append (NodesAvoid.eraseAll hs) (t.nodesAvoid_owner T free s.1 N chartL ω ℓ good hω)

/-- **Deleting a bare COPY node keeps the owners.** -/
theorem ReplayTable.nodesAvoid_deleteBare {l₀ : ℕ} (s : MacroState) (hs : NodesAvoid l₀ s.1.2.2) :
    NodesAvoid l₀ (T.deleteBareState s).1.2.2 := by
  show NodesAvoid l₀ (s.1.2.2.erase (copyNode T.L []))
  exact NodesAvoid.of_subset (fun _ hv => List.mem_of_mem_erase hv) hs

/-- **The retirement keeps the owners away from a label read by no owner writer** (Lemma 14.22): every step deletes a
bare COPY node or writes the owner of a root tree at the island labels, with a vacuum of its shore. -/
theorem ReplayTable.nodesAvoid_retireAll [DecidableEq K] {l₀ : ℕ} (free : T.OwnerFree l₀) {X : T.FoldedExtraction}
    (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a)) (I : ∀ b, T.IslandCompletion X b)
    (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {s : MacroState} (h : StateWithDetached T entrance M s) (hs : NodesAvoid l₀ s.1.2.2) :
    NodesAvoid l₀ (T.retireAll X I s).1.2.2 := by
  obtain ⟨hostIn,legs,detached,physical,old,shape⟩ := h
  refine ReplayTable.retireRun_induction ι hι I cand cubes apart col
    (fun a b => NodesAvoid l₀ a.1.2.2 → NodesAvoid l₀ b.1.2.2) (fun _ h => h)
    (fun _ _ _ h₁ h₂ h => h₂ (h₁ h)) (fun s _ _ _ _ _ h => T.nodesAvoid_deleteBare s h)
    (fun s _ _ _ t ω ℓ _ _ _ good _ hω h => T.nodesAvoid_retireState free s t _ _ ω ℓ good (T.vacuaOld _ ω hω) h)
    s.1.2.2.length detached s physical old shape.detached_length_le shape hs

/-- **The owner of a fused disk avoids a label read by no owner writer** (for Lemma 14.13): its coupons are those of
the nodes of the disk, transports, adjoint products and vacua (`fuseWrite_spec`); the coupon nodes of the disk are old
coupons. -/
theorem ReplayTable.FoldedExtraction.nodesAvoid_fusedOwner {l₀ : ℕ} (free : T.OwnerFree l₀) (X : T.FoldedExtraction)
    (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (triples : TriplesIn (fun c => FuseNodeTriple O (X.fuseWrite m O IO Bd).1 (macroWord m) c ∨
      X.FuseAtom (X.fuseWrite m O IO Bd).1 c) (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2))
    (hO : NodesAvoid l₀ O) (hinl : ∀ v ∈ O, ∀ l, v.1 = .inl l → l ∈ T.oldLabels) :
    NodesAvoid l₀ [X.fusedOwner m O IO Bd] := by
  intro v hv recipe hr hl
  rw [List.mem_singleton] at hv
  subst hv
  simp only [ReplayTable.FoldedExtraction.fusedOwner,Sum.inr.injEq] at hr
  subst hr
  rw [← recipeTriples_fst] at hl
  obtain ⟨c,hc,hc1⟩ := List.mem_map.mp hl
  rcases triples c hc with (⟨u,hu,l,hul,hcl,-⟩ | ⟨u,hu,r,hur,hcr⟩) | hatom
  · exact free.old (by rw [← hc1,hcl]; exact hinl u hu l hul)
  · exact hO u hu r hur (by rw [← recipeTriples_fst]; exact List.mem_map.mpr ⟨c,hcr,hc1⟩)
  · rcases hatom with ⟨s,ω,-,W,-,-,hc',-⟩ | ⟨s,ωL,-,ωR,-,hc',-⟩ | ⟨s,ω,hω,hc',-⟩
    · exact free.transport (hc1.symm.trans hc')
    · exact free.old (by rw [← hc1,hc']; exact (X.productAdjointOld _ _).1)
    · exact free.old (by rw [← hc1,hc']; exact T.vacuaOld s ω hω)

end Writers

section Seed

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- The owners among the tail junctions read only old labels. -/
theorem tailJns_old (s : Bool) : ∀ (g d : ℕ) (ds : List ℕ), ∀ v ∈ tailJns T E nm s g d ds, ∀ recipe,
    v.1 = .inr recipe → ∀ l ∈ recipe.labels, l ∈ T.oldLabels
  | _, _, [], v, hv => absurd hv List.not_mem_nil
  | g, d, e :: rest, v, hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · intro recipe hr l hl
        simp only [junctionNode,Sum.inr.injEq] at hr
        subst hr
        exact E.jnLabels s g l hl
      · exact tailJns_old s _ e rest v hv

/-- **The owners of the seed read old coupons only** (Lemmas 14.21 and 14.23): the vertex states, the junctions of the
tails and the edge coupons of the entrance. -/
theorem SeedPlan.oldNodes_old (S : SeedPlan) : ∀ v ∈ S.oldNodes T E nm, ∀ recipe, v.1 = .inr recipe →
    ∀ l ∈ recipe.labels, l ∈ T.oldLabels := by
  intro v hv recipe hr l hl
  simp only [SeedPlan.oldNodes,List.mem_append,List.mem_flatMap,List.mem_cons] at hv
  rcases hv with ⟨u,-,rfl | hv⟩ | hv
  · simp only [vstateNode,Sum.inr.injEq] at hr
    subst hr
    exact E.vnodeLabels _ _ l hl
  · exact tailJns_old T E nm _ _ _ _ v hv recipe hr l hl
  · simp only [SeedPlan.edgeNodes,List.mem_map] at hv
    obtain ⟨e,-,rfl⟩ := hv
    simp only [edgeNode,Sum.inr.injEq] at hr
    subst hr
    exact E.edgeLabels l hl

/-- **The owners of the seed avoid a label read by no owner writer.** -/
theorem SeedPlan.nodesAvoid {l₀ : ℕ} (free : T.OwnerFree l₀) (S : SeedPlan) : NodesAvoid l₀ (S.oldNodes T E nm) :=
  NodesAvoid.of_old (S.oldNodes_old T E nm) free.old

end Seed

end SymPlGH.Record.Direct
