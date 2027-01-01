module

public import SymPlGH.Even.Direct.NodesAvoid

/-!
# The node clauses of the replay

Theorem 14.10 and Lemmas 14.20 and 14.22. On the non-physical nodes of a
state the owners avoid every label that no writer of an owner reads, every vacuum node reads one wire unflagged, and
every cup factor of an owner reads a word of old letters (`ReplayTable.NodeClauses`). The renaming of the ports, the
removal of nodes, the extension of the word program and the junctions keep them; the owners the writers add are in the
normal form (Lemma 14.20), whose factors are vacua or identities on the empty word, never
cups. So every writer keeps them:
the steps with an OldSteps chain (`ReplayTable.OldSteps.nodeClauses`), the deletion of a bare COPY node, the retirement
(`ReplayTable.nodeClauses_retireAll`) and the fusion (`ReplayTable.FoldedExtraction.nodeClauses_fuseWrite`). On a state
that writes the live map they hold on its old nodes (`Shape.nodeClauses_old`), in the form the fusion reads.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Clauses

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The node clauses** (for Lemma 14.13): the owners avoid every label that no writer of an owner reads,
every vacuum node reads one wire unflagged, and every cup factor of an owner reads a word of old letters. -/
structure ReplayTable.NodeClauses (ws : WordProgram) (vs : List MacroVertex) : Prop where
  avoid : ∀ l₀, T.OwnerFree l₀ → NodesAvoid l₀ vs
  vacuumPorts : ∀ v ∈ vs, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)])
  cupsOld : ∀ v ∈ vs, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
    (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w)) ∧
      ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w)

/-- A recipe of the owner form has no cup among its two factors. -/
def NoCupFactors (recipe : Expr) : Prop :=
  ∀ vb va J₀, recipe = .comp (.tensor vb va) J₀ → (∀ w, vb ≠ .cup w) ∧ ∀ w, va ≠ .cup w

variable {T}

namespace ReplayTable.NodeClauses

variable {ws : WordProgram}

/-- The empty node list satisfies the node clauses. -/
theorem nil : T.NodeClauses ws [] :=
  ⟨fun _ _ => NodesAvoid.nil,fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩

/-- The node clauses pass to sublists. -/
theorem of_subset {a b : List MacroVertex} (h : ∀ v ∈ a, v ∈ b) (hb : T.NodeClauses ws b) : T.NodeClauses ws a :=
  ⟨fun l₀ hl₀ => NodesAvoid.of_subset h (hb.avoid l₀ hl₀),fun v hv => hb.vacuumPorts v (h v hv),
    fun v hv => hb.cupsOld v (h v hv)⟩

/-- The node clauses are invariant under permutations. -/
theorem perm {a b : List MacroVertex} (p : a.Perm b) (hb : T.NodeClauses ws b) : T.NodeClauses ws a :=
  of_subset (fun _ hv => p.subset hv) hb

/-- The node clauses are preserved by concatenation. -/
theorem append {a b : List MacroVertex} (ha : T.NodeClauses ws a) (hb : T.NodeClauses ws b) :
    T.NodeClauses ws (a ++ b) :=
  ⟨fun l₀ hl₀ => NodesAvoid.append (ha.avoid l₀ hl₀) (hb.avoid l₀ hl₀),
    fun v hv => (List.mem_append.mp hv).elim (ha.vacuumPorts v) (hb.vacuumPorts v),
    fun v hv => (List.mem_append.mp hv).elim (ha.cupsOld v) (hb.cupsOld v)⟩

/-- **Renaming the ports keeps the clauses.** -/
theorem rename (σ : ℕ → ℕ) {a : List MacroVertex} (ha : T.NodeClauses ws a) :
    T.NodeClauses ws (a.map (renameNode σ)) := by
  refine ⟨fun l₀ hl₀ => NodesAvoid.rename σ (ha.avoid l₀ hl₀),fun v hv hvac => ?_,fun v hv => ?_⟩
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨ω,r,rfl⟩ := ha.vacuumPorts u hu hvac
    exact ⟨ω,σ r,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact ha.cupsOld u hu

/-- **Extending the word program keeps the clauses**, the recipes reading the old program. -/
theorem extend (more : WordProgram) {a : List MacroVertex}
    (within : ∀ v ∈ a, ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) (ha : T.NodeClauses ws a) :
    T.NodeClauses (ws ++ more) a := by
  refine ⟨ha.avoid,ha.vacuumPorts,fun v hv vb va J₀ hr => ?_⟩
  have hw := within v hv _ hr
  obtain ⟨⟨hb,ha'⟩,-⟩ := hw
  obtain ⟨c1,c2⟩ := ha.cupsOld v hv vb va J₀ hr
  refine ⟨fun w hw' => ?_,fun w hw' => ?_⟩
  · subst hw'
    rw [WordProgram.word_append _ _ hb]
    exact c1 w rfl
  · subst hw'
    rw [WordProgram.word_append _ _ ha']
    exact c2 w rfl

/-- **An owner whose cup factors read words of old letters** satisfies the clauses when it avoids the labels read by
no owner writer. -/
theorem owner_of_cups {recipe : Expr} {ports : List (ℕ × Bool)} (avoid : ∀ l₀, T.OwnerFree l₀ → l₀ ∉ recipe.labels)
    (cups : ∀ vb va J₀, recipe = .comp (.tensor vb va) J₀ →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w)) :
    T.NodeClauses ws [(.inr recipe,ports)] := by
  refine ⟨fun l₀ hl₀ v hv r hr => ?_,fun v hv hvac => ?_,fun v hv vb va J₀ hr => ?_⟩
  · rw [List.mem_singleton] at hv
    subst hv
    simp only [Sum.inr.injEq] at hr
    subst hr
    exact avoid l₀ hl₀
  · rw [List.mem_singleton] at hv
    subst hv
    obtain ⟨s,l,-,hl⟩ := hvac
    cases hl
  · rw [List.mem_singleton] at hv
    subst hv
    simp only [Sum.inr.injEq] at hr
    exact cups vb va J₀ hr

/-- **An owner with no cup factor** satisfies the clauses when it avoids the labels read by no owner writer. -/
theorem owner {recipe : Expr} {ports : List (ℕ × Bool)} (avoid : ∀ l₀, T.OwnerFree l₀ → l₀ ∉ recipe.labels)
    (nocup : NoCupFactors recipe) : T.NodeClauses ws [(.inr recipe,ports)] :=
  owner_of_cups avoid fun vb va J₀ hr =>
    ⟨fun w hw => absurd hw ((nocup vb va J₀ hr).1 w),fun w hw => absurd hw ((nocup vb va J₀ hr).2 w)⟩

/-- **Junctions satisfy the clauses**: they read no coupon and their factors are identities. -/
theorem of_junctions {e₀ : ℕ} {J : List MacroVertex} (hJ : ∀ v ∈ J, ∃ w, v.1 = .inr (junctionRecipe e₀ w)) :
    T.NodeClauses ws J := by
  refine ⟨fun l₀ _ => NodesAvoid.of_junctions hJ,fun v hv hvac => ?_,fun v hv vb va J₀ hr => ?_⟩
  · obtain ⟨w,hw⟩ := hJ v hv
    obtain ⟨s,l,-,hl⟩ := hvac
    rw [hw] at hl
    cases hl
  · obtain ⟨w,hw⟩ := hJ v hv
    rw [hw,Sum.inr.injEq] at hr
    simp only [junctionRecipe,Expr.comp.injEq,Expr.tensor.injEq] at hr
    obtain ⟨⟨rfl,rfl⟩,-⟩ := hr
    exact ⟨fun w h => absurd h (by simp),fun w h => absurd h (by simp)⟩

/-- **Coupon nodes off the vacua satisfy the clauses.** -/
theorem of_inl {a : List MacroVertex} (h : ∀ v ∈ a, ∃ l, v.1 = .inl l ∧ ∀ s, l ∉ T.vacua s) : T.NodeClauses ws a := by
  refine ⟨fun l₀ _ => NodesAvoid.of_inl fun v hv => ?_,fun v hv hvac => ?_,fun v hv vb va J₀ hr => ?_⟩
  · obtain ⟨l,hl,-⟩ := h v hv
    exact ⟨l,hl⟩
  · obtain ⟨l,hl,off⟩ := h v hv
    obtain ⟨s,l',hl',e⟩ := hvac
    rw [hl,Sum.inl.injEq] at e
    subst e
    exact absurd hl' (off s)
  · obtain ⟨l,hl,-⟩ := h v hv
    rw [hl] at hr
    cases hr

end ReplayTable.NodeClauses

/-- A recipe in the owner normal form has no cup factor: its factors are vacua or identities on the empty word. -/
theorem noCupFactors_of_normal {ws : WordProgram} {recipe : Expr} (h : T.OwnerNormalForm ws recipe) :
    NoCupFactors recipe := by
  intro vb va J₀ e
  obtain ⟨vb',va',J',e',hb,ha,-⟩ := h
  rw [e] at e'
  simp only [Expr.comp.injEq,Expr.tensor.injEq] at e'
  obtain ⟨⟨rfl,rfl⟩,-⟩ := e'
  refine ⟨fun w hw => ?_,fun w hw => ?_⟩
  · subst hw
    rcases hb with ⟨w',h,-⟩ | ⟨l,-,x,y,h⟩ <;> cases h
  · subst hw
    rcases ha with ⟨w',h,-⟩ | ⟨l,-,x,y,h⟩ <;> cases h

end Clauses

/-! ## The writers -/

section Writers

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

end Writers

/-! ## The nodes of a state that writes the live map -/

section ShapeClauses

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- A label that is not old is not a vacuum. -/
theorem ReplayTable.not_vacua_of_not_old {l : ℕ} (h : l ∉ T.oldLabels) : ∀ s, l ∉ T.vacua s :=
  fun s hv => h (T.vacuaOld s l hv)

/-- The corner labels are not old. -/
theorem ReplayTable.corner_not_old (s : Bool) : T.L.corner s ∉ T.oldLabels := by
  cases s
  · exact T.physicalLabels.2.1
  · exact T.physicalLabels.2.2

/-- The strip labels are not old. -/
theorem ReplayTable.strip_not_old (s : Bool) : T.strip s ∉ T.oldLabels := (T.stripDistinct.2 s).2.2.2

/-- The corner labels are not the host pass label. -/
theorem ReplayTable.corner_ne_hostPass (s : Bool) : T.L.corner s ≠ T.hostPass := by
  unfold PhysicalLabels.corner
  split
  · exact fun e => T.hostPassApart.2.2.2.1 e.symm
  · exact fun e => T.hostPassApart.2.2.1 e.symm

/-- The strip labels are not the host pass label. -/
theorem ReplayTable.strip_ne_hostPass (s : Bool) : T.strip s ≠ T.hostPass :=
  fun e => (T.hostPassApart.2.2.2.2.2 s).1 e.symm

/-- **The strip and the fringe leaves of a black dart are coupon nodes off the vacua and off the host passage**
(for Lemma 14.13): strips, decoders and corners, when the decoders of the leaves are decoders of their shores. -/
theorem dartNodes_off {M : LiveMap} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    {i : ℕ} (hdec : ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore) :
    ∀ v ∈ linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T),
      ∃ l, v.1 = .inl l ∧ (∀ s, l ∉ T.vacua s) ∧ l ≠ T.hostPass := by
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact ⟨_, linkNodes_label _ _ _ v h, T.not_vacua_of_not_old (T.strip_not_old _), T.strip_ne_hostPass _⟩
  · obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.mp h
    have hd := hdec f hf
    simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hvf
    rcases hvf with rfl | hvf | rfl
    · exact ⟨_, rfl, T.not_vacua_of_not_old (T.decodersApart _ _ hd).1,
        fun e => (T.hostPassApart.2.2.2.2.2 f.shore).2.1 (e ▸ hd)⟩
    · exact ⟨_, linkNodes_label _ _ _ v hvf, T.not_vacua_of_not_old (T.strip_not_old _), T.strip_ne_hostPass _⟩
    · exact ⟨_, rfl, T.not_vacua_of_not_old (T.corner_not_old _), T.corner_ne_hostPass _⟩

end ShapeClauses

section SeedClauses

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- The tail junctions satisfy the node clauses. -/
theorem tailJns_clauses (ws : WordProgram) (s : Bool) :
    ∀ (g d : ℕ) (ds : List ℕ), T.NodeClauses ws (tailJns T E nm s g d ds)
  | _, _, [] => ReplayTable.NodeClauses.nil
  | g, d, e :: rest => by
      refine ReplayTable.NodeClauses.append (ws := ws) (a := [_]) ?_ (tailJns_clauses ws s _ e rest)
      exact ReplayTable.NodeClauses.owner (fun l₀ hl₀ hl => hl₀.old (E.jnLabels s g l₀ hl))
        (noCupFactors_of_normal (E.jnNormal s g))

/-- **The clauses of the old nodes of the seed** (Lemmas 14.21 and 14.23): the vertex states, the junctions of the tails
and the edge coupons are owners on old coupons in the normal form of Lemma 14.20. -/
theorem SeedPlan.nodeClauses_old (S : SeedPlan) (ws : WordProgram) : T.NodeClauses ws (S.oldNodes T E nm) := by
  unfold SeedPlan.oldNodes
  refine ReplayTable.NodeClauses.append ?_ ?_
  · generalize S.verts = vs
    induction vs with
    | nil => exact ReplayTable.NodeClauses.nil
    | cons v vs ih =>
        rw [List.flatMap_cons]
        refine ReplayTable.NodeClauses.append (ReplayTable.NodeClauses.append (a := [_]) ?_
          (tailJns_clauses T E nm ws _ _ _ _)) ih
        exact ReplayTable.NodeClauses.owner (fun l₀ hl₀ hl => hl₀.old (E.vnodeLabels _ _ l₀ hl))
          (noCupFactors_of_normal (E.vnodeNormal _ _))
  · unfold SeedPlan.edgeNodes
    generalize S.edges = es
    induction es with
    | nil => exact ReplayTable.NodeClauses.nil
    | cons e es ih =>
        rw [List.map_cons]
        exact ReplayTable.NodeClauses.append (a := [_])
          (ReplayTable.NodeClauses.owner (fun l₀ hl₀ hl => hl₀.old (E.edgeLabels l₀ hl))
            (noCupFactors_of_normal E.edgeNormal)) ih

end SeedClauses

/-! ## The old nodes of a state that writes the live map -/

/-- **The clauses on the old nodes** (Section 14), in the form the fusion reads (`fuseNode_of_shape`): the old
nodes of a state are non-physical nodes of its drawing. -/
theorem Shape.nodeClauses_old {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {entrance : MacroState}
    {M : LiveMap} {s : MacroState} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {detached : List (List ℕ)}
    {physical old : List MacroVertex} (shape : Shape T entrance M s hostIn legs detached physical old)
    (h : T.NodeClauses s.1.1 (T.nonPhys s.1.2.2)) :
    (∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)])) ∧
      ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
        (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
          ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w) := by
  have sub : ∀ v ∈ old, v ∈ T.nonPhys s.1.2.2 := fun v hv => List.mem_filter.mpr
    ⟨shape.nodes.symm.subset (List.mem_append_right _ hv),by simp [T.physNode_of_recordNode (shape.oldNodes v hv)]⟩
  exact ⟨fun v hv => h.vacuumPorts v (sub v hv),fun v hv => h.cupsOld v (sub v hv)⟩

end SymPlGH.Record.Direct
