module

public import SymPlGH.Even.Direct.DeadNFRun
public import SymPlGH.Even.Direct.PortsShapes
public import SymPlGH.Even.Direct.RecipeAnchorsMoves

/-!
# The dead ends and the ports of the owners along the moves of the route

Lemmas 14.11, 14.20, 14.22, 14.23 and 14.34.

Two invariants of the owners of a state pass along the moves of the route:

* every owner feeds its dead ends over every spelling (`DeadFedShapes`), so no owner joins two dead input ends by a
  strand off the rails (`DeadFedShapes.deadShapes`);
* every owner has a port or is a junction (`PortsJunctionShapes`); a junction typed at its ports with no port reads
  the empty word (`PortsJunctionShapes.portsShapes`: with every junction on a word that is not empty, every owner has a
  port).

Both pass along a move that appends words to the program and keeps the old owners when the new owners have them
(`DeadFedShapes.of_owners`, `DeadFedShapes.replaceRegion`, `PortsJunctionShapes.replaceRegion`), along renamings and old
steps, whose new owners are grouping junctions (`DeadFedShapes.of_oldSteps`, `PortsJunctionShapes.of_oldSteps`), along
the retirement of a root tree, whose owner sits on the contour ports of the tree (`DeadFedShapes.retireState`,
`PortsJunctionShapes.retireState`), along the ungluing writers, whose owners keep their ports and gain the new one
(`DeadFedShapes.unglueWriteLast`, …), and along the fusion writer, whose owner sits on the boundary of the disk
(`DeadFedShapes.fuseWrite`, `PortsJunctionShapes.fuseWrite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The owners of a state feed their dead ends** (Lemma 14.34), over every spelling. -/
def DeadFedShapes (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (tl : ℕ)
    (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → Expr.DeadFedRecipe p.1.1 listOne tsrc rail tl r

/-- **Every owner of a state has a port or is a grouping junction** (Lemmas 14.20 and 14.23). -/
def PortsJunctionShapes (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → v.2 ≠ [] ∨ ∃ e₀ w, r = junctionRecipe e₀ w

section Moves

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-- **Owners feeding their dead ends join no two dead input ends.** -/
theorem DeadFedShapes.deadShapes {p : MacroState} (h : DeadFedShapes listOne tsrc rail tl p) :
    DeadShapes listOne tsrc rail tl p :=
  fun v hv r hr => (h v hv r hr).dead_recipe

/-- **An owner without a port, typed at its ports, is a junction on the empty word**: it has no coupon, no cap, and its
one cup reads the empty word. -/
theorem PortsJunctionShapes.portless {p : MacroState} (h : PortsJunctionShapes p) (hty : p.1.OwnersTyped)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) (hp : v.2 = []) :
    recipeTriples r = [] ∧ Expr.capAddrs r = [] ∧ ∃ e₀ w, r = junctionRecipe e₀ w ∧ p.1.1.word w = [] := by
  rcases h v hv r hr with h' | ⟨e₀, w, rfl⟩
  · exact absurd hp h'
  · have htgt := (hty v hv _ hr).2.2
    rw [hp, List.flatMap_nil] at htgt
    simp only [junctionRecipe, Expr.tgt, List.append_eq_nil_iff] at htgt
    exact ⟨by simp [junctionRecipe, recipeTriples], by simp [junctionRecipe, Expr.capAddrs], e₀, w, rfl, htgt.1⟩

/-! ## The generic moves -/

/-- The dead-fed shapes are preserved by a step that keeps the owners. -/
theorem DeadFedShapes.of_owners {s s' : MacroState} (hs : DeadFedShapes listOne tsrc rail tl s)
    (hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length) {more : WordProgram}
    (hprog : s'.1.1 = s.1.1 ++ more)
    (hnodes : ∀ v ∈ s'.1.2.2, ∀ r, v.1 = .inr r → (∃ u ∈ s.1.2.2, u.1 = .inr r) ∨
      Expr.DeadFedRecipe s'.1.1 listOne tsrc rail tl r) :
    DeadFedShapes listOne tsrc rail tl s' := by
  intro v hv r hr
  rcases hnodes v hv r hr with ⟨u, hu, hur⟩ | hnew
  · rw [hprog]
    exact (hs u hu r hur).append (hwf u hu r hur) more
  · exact hnew

/-- The dead-fed shapes are preserved by replacing a region with dead-fed new owners. -/
theorem DeadFedShapes.replaceRegion {s s' : MacroState} (hs : DeadFedShapes listOne tsrc rail tl s)
    (hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length) {more : WordProgram}
    {R R' : List MacroVertex} {I : List ℕ} {fresh : List (ℕ × ℕ)}
    (hd : s'.1 = (s.1.extendWords more).replaceRegion R R' I fresh)
    (hnew : ∀ v ∈ R', ∀ r, v.1 = .inr r → Expr.DeadFedRecipe s'.1.1 listOne tsrc rail tl r) :
    DeadFedShapes listOne tsrc rail tl s' := by
  refine hs.of_owners hwf (more := more) (by rw [hd]; rfl) fun v hv r hr => ?_
  rw [hd] at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact Or.inl ⟨v, (eraseAll_sublist' _ _).subset hv, hr⟩
  · exact Or.inr (hnew v hv r hr)

/-- The junction port shapes are preserved by replacing a region with admissible new nodes. -/
theorem PortsJunctionShapes.replaceRegion {s s' : MacroState} (hs : PortsJunctionShapes s) {more : WordProgram}
    {R R' : List MacroVertex} {I : List ℕ} {fresh : List (ℕ × ℕ)}
    (hd : s'.1 = (s.1.extendWords more).replaceRegion R R' I fresh)
    (hnew : ∀ v ∈ R', ∀ r, v.1 = .inr r → v.2 ≠ [] ∨ ∃ e₀ w, r = junctionRecipe e₀ w) :
    PortsJunctionShapes s' := by
  intro v hv r hr
  rw [hd] at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hs v ((eraseAll_sublist' _ _).subset hv) r hr
  · exact hnew v hv r hr

/-- The dead-fed shapes are preserved by renaming the nodes. -/
theorem DeadFedShapes.rename {s s' : MacroState} (hs : DeadFedShapes listOne tsrc rail tl s) (σ : ℕ → ℕ)
    (hprog : s'.1.1 = s.1.1) (hnodes : ∀ v ∈ s'.1.2.2, ∃ u ∈ s.1.2.2, v = renameNode σ u) :
    DeadFedShapes listOne tsrc rail tl s' := by
  intro v hv r hr
  obtain ⟨u, hu, rfl⟩ := hnodes v hv
  rw [hprog]
  exact hs u hu r hr

/-- The junction port shapes are preserved by renaming the nodes. -/
theorem PortsJunctionShapes.rename {s s' : MacroState} (hs : PortsJunctionShapes s) (σ : ℕ → ℕ)
    (hnodes : ∀ v ∈ s'.1.2.2, ∃ u ∈ s.1.2.2, v = renameNode σ u) : PortsJunctionShapes s' := by
  intro v hv r hr
  obtain ⟨u, hu, rfl⟩ := hnodes v hv
  rcases hs u hu r hr with h | h
  · exact Or.inl (by simpa [renameNode] using h)
  · exact Or.inr h

/-- The dead-fed shapes depend only on the first component of the state. -/
theorem DeadFedShapes.congr_fst {p p' : MacroState} (e : p'.1 = p.1) (h : DeadFedShapes listOne tsrc rail tl p) :
    DeadFedShapes listOne tsrc rail tl p' := by
  intro v hv r hr
  rw [e] at hv ⊢
  exact h v hv r hr

/-- The junction port shapes depend only on the first component of the state. -/
theorem PortsJunctionShapes.congr_fst {p p' : MacroState} (e : p'.1 = p.1) (h : PortsJunctionShapes p) :
    PortsJunctionShapes p' := by
  intro v hv r hr
  rw [e] at hv
  exact h v hv r hr

/-- **Old steps keep the owners feeding their dead ends** (Lemma 14.23): the owners after the steps
are old owners, renamed,
and grouping junctions. -/
theorem DeadFedShapes.of_oldSteps {s s' : MacroState} (hs : DeadFedShapes listOne tsrc rail tl s)
    (hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length) {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ}
    (h : T.OldSteps ws e₀ σ s.1 s'.1) : DeadFedShapes listOne tsrc rail tl s' := by
  obtain ⟨⟨J, eJ, hJ⟩, more, hmore, -⟩ := h
  refine hs.of_owners hwf hmore fun v hv r hr => ?_
  have hvN : v ∈ T.nonPhys s'.1.2.2 := List.mem_filter.mpr ⟨hv, by simp [ReplayTable.physNode, hr]⟩
  rw [eJ] at hvN
  rcases List.mem_append.mp hvN with hvN | hvN
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvN
    exact Or.inl ⟨u, (List.mem_filter.mp hu).1, hr⟩
  · obtain ⟨w, hw, -, -⟩ := hJ v hvN
    rw [hw] at hr
    obtain rfl := Sum.inr.inj hr
    exact Or.inr (Expr.deadFedRecipe_junction e₀ w)

/-- **Old steps keep every owner with a port or a junction** (Lemma 14.23): the old owners are
renamed with their ports. -/
theorem PortsJunctionShapes.of_oldSteps {s s' : MacroState} (hs : PortsJunctionShapes s) {ws : WordProgram}
    {e₀ : ℕ} {σ : ℕ → ℕ} (h : T.OldSteps ws e₀ σ s.1 s'.1) : PortsJunctionShapes s' := by
  obtain ⟨⟨J, eJ, hJ⟩, -⟩ := h
  intro v hv r hr
  have hvN : v ∈ T.nonPhys s'.1.2.2 := List.mem_filter.mpr ⟨hv, by simp [ReplayTable.physNode, hr]⟩
  rw [eJ] at hvN
  rcases List.mem_append.mp hvN with hvN | hvN
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvN
    rcases hs u (List.mem_filter.mp hu).1 r hr with h' | h'
    · exact Or.inl (by simpa [renameNode] using h')
    · exact Or.inr h'
  · obtain ⟨w, hw, -, -⟩ := hJ v hvN
    rw [hw] at hr
    obtain rfl := Sum.inr.inj hr
    exact Or.inr ⟨e₀, w, rfl⟩

/-! ## The retirement of a root tree -/

/-- The contour ports of a chain of strips are not empty. -/
theorem graftPorts_ne_nil : ∀ (links : List StripLink) (input : ℕ), graftPorts links input ≠ []
  | [], _ => by simp [graftPorts]
  | (y₁, y₂, _, fr) :: rest, input => by cases fr <;> simp [graftPorts]

/-- **The contour ports of a good root tree are not empty.** -/
theorem RootTree.ports_ne_nil {t : RootTree} {word : ℕ → Word} (good : t.Good T word) : t.ports ≠ [] := by
  obtain ⟨g, gs, hg⟩ := List.exists_cons_of_ne_nil good.nonempty
  simp [RootTree.ports, hg, graftPorts_ne_nil]

/-- **The retirement of a root tree keeps the owners feeding their dead ends** (Lemma 14.22). -/
theorem DeadFedShapes.retireState {s : MacroState} (hs : DeadFedShapes listOne tsrc rail tl s)
    (wf : s.1.WellFormed) (t : RootTree) (N chartL ω ℓ : ℕ) (good : t.Good T (macroWord s.1))
    (sub : (t.nodes T).Subperm s.1.2.2) (hℓ : ℓ ∈ t.legs) (hω : listOne ω = false)
    (tables : IslandTables T.islandLabel (T.L.strand t.shore) N chartL tsrc)
    (hsl : ∀ Y, listOne (T.islandLabel (.sl (T.L.strand t.shore) Y)) = true)
    (hdl : ∀ Z, listOne (T.islandLabel (.dl (T.L.strand t.shore) Z)) = true)
    (hdec : ∀ g ∈ t.grafts, listOne g.decoder = false)
    (hrails : rail (T.L.strand t.shore, true) = true ∧ rail (T.L.strand t.shore, false) = true)
    (hdual : ∀ a, rail (dualLetter a) = rail a) :
    DeadFedShapes listOne tsrc rail tl (T.retireState T.islandLabel s t N chartL ω ℓ) := by
  obtain ⟨-, strandF, -, chainsF, enlargedF⟩ := RootTree.ownerFits T t s.1 wf good sub hℓ N
  refine hs.replaceRegion wf.recipes (more := islandProgramE s.1.address s.1.1.length N ℓ t) rfl
    fun v hv r hr => ?_
  rw [List.mem_singleton] at hv
  subst hv
  rw [RootTree.owner_fst, Sum.inr.injEq] at hr
  subst hr
  have F : Expr.IslandAnchorFacts (treeAddrs s.1.address s.1.1.length ℓ t)
      (enlargedAddrs s.1.address s.1.1.length N ℓ t) T.islandLabel (T.L.strand t.shore)
      (ws := s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t) (listOne := listOne) (tsrc := tsrc)
      (rail := rail) (macroWord s.1) N chartL t.grafts :=
    ⟨strandF, enlargedF, chainsF, tables, hsl, hdl, hdec, hrails, hdual⟩
  exact Expr.deadFedRecipe_island t.shore hω (islandAddrs s.1.address s.1.1.length ℓ t) F

/-- **The retirement of a root tree keeps every owner with a port or a junction**: the owner of the island sits on
the contour ports of the tree. -/
theorem PortsJunctionShapes.retireState {s : MacroState} (hs : PortsJunctionShapes s) (t : RootTree)
    (N chartL ω ℓ : ℕ) (good : t.Good T (macroWord s.1)) :
    PortsJunctionShapes (T.retireState T.islandLabel s t N chartL ω ℓ) := by
  refine hs.replaceRegion (more := islandProgramE s.1.address s.1.1.length N ℓ t) rfl fun v hv r _ => ?_
  rw [List.mem_singleton] at hv
  subst hv
  exact Or.inl (RootTree.ports_ne_nil good)

/-! ## The ungluing writers -/

/-- **The ungluing of the last factor keeps the owners feeding their dead ends** (Section 14): the current cup
is an occurrence on the empty word, the vacuum an occurrence on the empty word. -/
theorem DeadFedShapes.unglueWriteLast {st st' : MacroState} (hs : DeadFedShapes listOne tsrc rail tl st)
    (wf : st.1.WellFormed) {v : MacroVertex} (hv : v ∈ st.1.2.2) {vb J : SymPlGH.Record.Direct.Expr} {l x' y : ℕ}
    (hvr : v.1 = .inr (.comp (.tensor vb (.coupon l x' y)) J)) {κ ω x r : ℕ}
    (hd : st'.1 = unglueWriteLast st.1 v vb J κ ω x y r) (hκ : listOne κ = false) (hl : listOne l = false)
    (hy : y < st.1.1.length) (hx : st'.1.1.word x = []) (hx' : st.1.1.word x' = []) :
    DeadFedShapes listOne tsrc rail tl st' := by
  have hprog : st'.1.1 = st.1.1 ++ unglueWords st.1 y := by rw [hd]; rfl
  obtain ⟨-, old, wz, ww, -⟩ := unglueWords_spec st.1 hy
  refine hs.replaceRegion wf.recipes (more := unglueWords st.1 y) hd fun v' hv' r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hv' with rfl | rfl
  · obtain rfl : unglueLast κ x (st.1.1.length + 1) vb J y st.1.1.length = r' := Sum.inr.inj hr'
    have hin := wf.recipes v hv _ hvr
    rw [hprog] at hx ⊢
    have hx'' : (st.1.1 ++ unglueWords st.1 y).word x' = [] := by
      rw [WordProgram.word_append _ _ hin.1.2.1]
      exact hx'
    refine Expr.deadFedRecipe_unglueLast ((hs v hv _ hvr).append hin _) hl hκ hx'' hx ?_ ?_
    · rw [ww, wz, List.length_append, length_dualWord]
      omega
    · rw [wz, length_dualWord, old y hy]
  · exact absurd hr' (by simp)

/-- **The ungluing of the first factor keeps the owners feeding their dead ends** (Section 14). -/
theorem DeadFedShapes.unglueWriteFirst {st st' : MacroState} (hs : DeadFedShapes listOne tsrc rail tl st)
    (wf : st.1.WellFormed) {v : MacroVertex} (hv : v ∈ st.1.2.2) {va J : SymPlGH.Record.Direct.Expr} {l x' y : ℕ}
    (hvr : v.1 = .inr (.comp (.tensor (.coupon l x' y) va) J)) {κ ω x r : ℕ}
    (hd : st'.1 = unglueWriteFirst st.1 v va J κ ω x y r) (hκ : listOne κ = false) (hl : listOne l = false)
    (hy : y < st.1.1.length) (hx : st'.1.1.word x = []) (hx' : st.1.1.word x' = [])
    (hdual : ∀ a, rail (dualLetter a) = rail a) :
    DeadFedShapes listOne tsrc rail tl st' := by
  have hprog : st'.1.1 = st.1.1 ++ unglueWords st.1 y := by rw [hd]; rfl
  obtain ⟨-, old, wz, ww, -⟩ := unglueWords_spec st.1 hy
  refine hs.replaceRegion wf.recipes (more := unglueWords st.1 y) hd fun v' hv' r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hv' with rfl | rfl
  · obtain rfl : unglueFirst κ x (st.1.1.length + 1) va J st.1.1.length = r' := Sum.inr.inj hr'
    have hin := wf.recipes v hv _ hvr
    rw [hprog] at hx ⊢
    have hx'' : (st.1.1 ++ unglueWords st.1 y).word x' = [] := by
      rw [WordProgram.word_append _ _ hin.1.1.1]
      exact hx'
    refine Expr.deadFedRecipe_unglueFirst ((hs v hv _ hvr).append hin _) hl hκ hx'' hx ?_ ?_ hdual
    · rw [ww, wz, List.length_append, length_dualWord]
      omega
    · rw [wz, old y hy]
  · exact absurd hr' (by simp)

/-- **The ungluing of the last factor keeps every owner with a port or a junction**: the unglued owner keeps its ports
and gains the new one. -/
theorem PortsJunctionShapes.unglueWriteLast {st st' : MacroState} (hs : PortsJunctionShapes st) {v : MacroVertex}
    {vb J : SymPlGH.Record.Direct.Expr} {κ ω x y r : ℕ} (hd : st'.1 = unglueWriteLast st.1 v vb J κ ω x y r) :
    PortsJunctionShapes st' := by
  refine hs.replaceRegion (more := unglueWords st.1 y) hd fun v' hv' r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hv' with rfl | rfl
  · exact Or.inl (by simp)
  · exact absurd hr' (by simp)

/-- The junction port shapes are preserved by the first write of the unglue. -/
theorem PortsJunctionShapes.unglueWriteFirst {st st' : MacroState} (hs : PortsJunctionShapes st) {v : MacroVertex}
    {va J : SymPlGH.Record.Direct.Expr} {κ ω x y r : ℕ} (hd : st'.1 = unglueWriteFirst st.1 v va J κ ω x y r) :
    PortsJunctionShapes st' := by
  refine hs.replaceRegion (more := unglueWords st.1 y) hd fun v' hv' r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hv' with rfl | rfl
  · exact Or.inl (by simp)
  · exact absurd hr' (by simp)

/-! ## The fusion writer -/

/-- **The fusion writer keeps the owners feeding their dead ends** (Section 14), when the owners have the shapes of the
route. -/
theorem DeadFedShapes.fuseWrite {decoder : ℕ → Bool} (hl : listOne T.transportLabel = true)
    (htr : ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false)
    {st st' : MacroState} (hs : DeadFedShapes listOne tsrc rail T.transportLabel st)
    (hsh : RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel st)
    (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) (hd : st'.1 = X.fuseWrite st.1 O IO Bd)
    (wf : st.1.WellFormed) {Z : List MacroVertex} (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (hcoup : ∀ v ∈ O, ∀ l, v.1 = .inl l → listOne l = false) :
    DeadFedShapes listOne tsrc rail T.transportLabel st' := by
  have inO : ∀ v ∈ O, v ∈ st.1.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  refine hs.replaceRegion wf.recipes (more := X.fuseMoreOf st.1 O IO Bd) (R := O)
    (R' := [X.fusedOwner st.1 O IO Bd]) (I := IO) (fresh := []) hd fun v hv r hr => ?_
  rw [List.mem_singleton] at hv
  subst hv
  obtain rfl : X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2 = r := Sum.inr.inj hr
  have hprog : st'.1.1 = st.1.1 ++ X.fuseMoreOf st.1 O IO Bd := by rw [hd]; rfl
  rw [hprog]
  exact X.fusedOwner_deadFed hl htr hpa hvac O IO Bd wf hn kinds ports in_names oldBased hcoup
    fun v hv r hr => ⟨(hsh v (inO v hv) r hr).2.1, (hsh v (inO v hv) r hr).2.2.1, hs v (inO v hv) r hr⟩

/-- **The fusion writer keeps every owner with a port or a junction** when the boundary of the disk is not empty: the
fused owner sits on the boundary of the disk. -/
theorem PortsJunctionShapes.fuseWrite {st st' : MacroState} (hs : PortsJunctionShapes st) (O : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (hd : st'.1 = X.fuseWrite st.1 O IO Bd)
    (hrow : (X.fusedNode st.1 O IO Bd).1 = Bd) (hBd : Bd ≠ []) : PortsJunctionShapes st' := by
  refine hs.replaceRegion (more := X.fuseMoreOf st.1 O IO Bd) (R := O) (R' := [X.fusedOwner st.1 O IO Bd]) (I := IO)
    (fresh := []) hd fun v hv r _ => ?_
  rw [List.mem_singleton] at hv
  subst hv
  exact Or.inl (by show (X.fusedNode st.1 O IO Bd).1 ≠ []; rw [hrow]; exact hBd)

end Moves

end SymPlGH.Record.Direct
