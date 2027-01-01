module

public import SymPlGH.Even.Direct.RetireAll
public import SymPlGH.Even.Direct.Replay.ReplayGood
public import SymPlGH.Even.Direct.Typed.TypedSteps
public import SymPlGH.Even.Direct.IslandEnlargedCount
public import SymPlGH.Even.Direct.RouteCore.RouteCoreShape
public import SymPlGH.Core.ListSumAffine

/-!
# The retirement step of a move

Lemmas 14.22, 14.23 and 14.34. A retirement
step deletes a bare COPY node or replaces the nodes of a root tree by its owner (`ReplayTable.retireStep_cases`).
Either way it keeps the wiring record, removes ribbons, removes coupon nodes and adds only owners, and extends the
word program (`RetireKeeps`); and it writes the nesting record of its drawing. So the retirement of a state has at
most the decoder and physical nodes and the name bound of the state, its ribbon names are ribbon names of the state
and its word program extends that of the state (`ReplayTable.retireRun_keeps`), and its nesting record is that of the
state or that of its drawing (`ReplayTable.retireRun_nesting`).

* The size (Lemma 14.23): the owner of a tree, its words, its ports and its island probe are at most
  `101` objects per node
  of the tree (`ReplayTable.retireState_growth`), so the objects plus `100` times the physical nodes do not grow along
  the retirement (`ReplayTable.retireRun_potential`) and the retirement is a move of bounded growth
  (`ReplayTable.retireAll_moveGrowth`).
* The typing (Section 14): every coupon of the enlarged recipe sits at its island shape, the
  strips at the parts of the chain words, the leaves at the inputs of the grafts, the decoders between the empty word
  and the input words followed by the strand (`islandJE_triples`); so the owner is written at the listed types, its
  island coupons at the shapes of their kinds when the typing contains the shapes of the kinds, lists the closure
  types of the vacua and lists an island label not of list `1` at the shapes of its kind as a further label, its
  decoders at the types of their decoder nodes (`RootTree.owner_nodeTypedIn`), and the retirement keeps the typing of
  the route (`ReplayTable.retireAll_routeTyped`).
* The numbers: the new words, the owners and their probes and the nesting entries are bounded by the labels of the
  table, the program and the ports (`ReplayTable.retireAll_numbers`).
* The retirement step of a move (`ReplayTable.retireAll_good`): from a state good after the core of a move, the
  retirement writes the live map, keeps the value, and gives a state good at the next clock.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The largest of a list of numbers each at most `b` is at most `b`. -/
theorem foldr_max_le_of_forall {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The list with the elements of `R` erased, one occurrence each, is a sublist of the list. -/
private theorem eraseAll_sublist_gen {α : Type} [DecidableEq α] : ∀ (R l : List α), (eraseAll l R).Sublist l
  | [], _ => List.Sublist.refl _
  | r :: R, l => (eraseAll_sublist_gen R (l.erase r)).trans List.erase_sublist

/-- A count over the coupon nodes is at most that of a list whose coupon nodes contain them as a sublist. -/
theorem length_filter_le_of_coupons {V V' : List MacroVertex} (p : MacroVertex → Bool)
    (hp : ∀ v, p v = true → v.1.isLeft = true)
    (h : (V'.filter fun v => v.1.isLeft).Sublist (V.filter fun v => v.1.isLeft)) :
    (V'.filter p).length ≤ (V.filter p).length := by
  have e : ∀ W : List MacroVertex, W.filter p = (W.filter fun v => v.1.isLeft).filter p := by
    intro W
    rw [List.filter_filter]
    refine List.filter_congr fun v _ => ?_
    cases hv : p v
    · rfl
    · simp [hp v hv]
  rw [e V',e V]
  exact (h.filter p).length_le

/-- **What a retirement keeps** (Lemmas 14.22 and 14.23): the wiring record, the ribbons up to deletion, the coupon
nodes up to deletion (its new nodes are owners), and the word program up to extension. -/
structure RetireKeeps (s s' : MacroState) : Prop where
  wiring : s'.wiring = s.wiring
  ribbons : ∀ r ∈ s'.1.2.1, r ∈ s.1.2.1
  coupons : (s'.1.2.2.filter fun v => v.1.isLeft).Sublist (s.1.2.2.filter fun v => v.1.isLeft)
  words : ∃ more : WordProgram, s'.1.1 = s.1.1 ++ more

namespace RetireKeeps

/-- Every state keeps itself. -/
theorem refl (s : MacroState) : RetireKeeps s s :=
  ⟨rfl,fun _ h => h,List.Sublist.refl _,⟨[],(List.append_nil _).symm⟩⟩

/-- Keeping is transitive. -/
theorem trans {s₁ s₂ s₃ : MacroState} (h₁ : RetireKeeps s₁ s₂) (h₂ : RetireKeeps s₂ s₃) : RetireKeeps s₁ s₃ := by
  obtain ⟨w₁,r₁,c₁,⟨m₁,e₁⟩⟩ := h₁
  obtain ⟨w₂,r₂,c₂,⟨m₂,e₂⟩⟩ := h₂
  exact ⟨w₂.trans w₁,fun r hr => r₁ r (r₂ r hr),c₂.trans c₁,⟨m₁ ++ m₂,by rw [e₂,e₁,List.append_assoc]⟩⟩

/-- The ribbon names of the new state are ribbon names of the state. -/
theorem ribbonNames {s s' : MacroState} (h : RetireKeeps s s') : ∀ e ∈ s'.1.ribbonNames, e ∈ s.1.ribbonNames := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact List.mem_map_of_mem (h.ribbons r hr)

/-- The name bound does not grow. -/
theorem nameBound_le {s s' : MacroState} (h : RetireKeeps s s') : s'.nameBound ≤ s.nameBound := by
  unfold MacroState.nameBound
  refine foldr_max_le_of_forall fun x hx => mem_le_foldr_max ?_
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact List.mem_append_left _ (List.mem_map_of_mem (h.ribbons r hr))
  · rw [h.wiring] at hx
    exact List.mem_append_right _ hx

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- The decoder nodes do not grow. -/
theorem decoderNodeCount_le {s s' : MacroState} (h : RetireKeeps s s') :
    T.decoderNodeCount s'.1 ≤ T.decoderNodeCount s.1 := by
  unfold ReplayTable.decoderNodeCount
  refine length_filter_le_of_coupons _ (fun v hv => ?_) h.coupons
  obtain ⟨k,ps⟩ := v
  cases k with
  | inl l => rfl
  | inr e => simp at hv

/-- The physical nodes do not grow. -/
theorem physNodeCount_le {s s' : MacroState} (h : RetireKeeps s s') :
    T.physNodeCount s'.1 ≤ T.physNodeCount s.1 := by
  unfold ReplayTable.physNodeCount
  refine length_filter_le_of_coupons _ (fun v hv => ?_) h.coupons
  obtain ⟨k,ps⟩ := v
  cases k with
  | inl l => rfl
  | inr e => simp at hv

end RetireKeeps

variable {K : Type} [Field K] [StarRing K]

/-- **Deleting a bare COPY node keeps the record** (Lemma 14.22). -/
theorem ReplayTable.deleteBare_keeps (T : ReplayTable K) (s : MacroState) : RetireKeeps s (T.deleteBareState s) :=
  ⟨rfl,fun _ hr => hr,List.erase_sublist.filter _,⟨[],(List.append_nil _).symm⟩⟩

/-- **Retiring a tree keeps the record** (Lemmas 14.22 and 14.23): the owner is the only new node. -/
theorem ReplayTable.retireState_keeps (T : ReplayTable K) (lab : IslandShape → ℕ) (s : MacroState) (t : RootTree)
    (N chartL ω ℓ : ℕ) : RetireKeeps s (T.retireState lab s t N chartL ω ℓ) := by
  refine ⟨rfl,fun r hr => ?_,?_,⟨islandProgramE s.1.address s.1.1.length N ℓ t,rfl⟩⟩
  · have h : r ∈ (s.1.2.1.filter fun r => decide (r.1 ∉ t.inner)) ++ [] := hr
    simp only [List.append_nil,List.mem_filter] at h
    exact h.1
  · show ((eraseAll s.1.2.2 (t.nodes T) ++ [t.owner T lab s.1 N chartL ω ℓ]).filter fun v => v.1.isLeft).Sublist _
    rw [List.filter_append]
    have hown : ([t.owner T lab s.1 N chartL ω ℓ].filter fun v => v.1.isLeft) = [] := by simp [RootTree.owner]
    rw [hown,List.append_nil]
    exact (eraseAll_sublist_gen _ _).filter _

/-- **Deleting a bare COPY node is a typed step** (Lemma 14.34): every node left is carried with its words. -/
theorem ReplayTable.deleteBare_typedStep (T : ReplayTable K) (R : RouteTyping) (s : MacroState) :
    TypedStep T R s.1 (T.deleteBareState s).1 :=
  ⟨⟨[],(List.append_nil _).symm⟩,fun v hv => Or.inl ⟨v,List.mem_of_mem_erase hv,rfl,rfl⟩⟩

/-- **Retiring a tree is a typed step** when its owner is written at the listed types (Lemmas 14.22 and 14.34):
the nodes off the tree are carried with their words, and the inner ribbons of the tree, the only ribbons removed, have
both ports on the tree. -/
theorem ReplayTable.retireState_typedStep (T : ReplayTable K) (lab : IslandShape → ℕ) (R : RouteTyping)
    (s : MacroState) (wf : s.1.WellFormed) (t : RootTree) (good : t.Good T (macroWord s.1))
    (sub : (t.nodes T).Subperm s.1.2.2) (N chartL ω ℓ : ℕ)
    (owner : NodeTypedIn T R (T.retireState lab s t N chartL ω ℓ).1 (t.owner T lab s.1 N chartL ω ℓ)) :
    TypedStep T R s.1 (T.retireState lab s t N chartL ω ℓ).1 :=
  TypedStep.trans T (typedStep_extendWords T R s.1 wf (islandProgramE s.1.address s.1.1.length N ℓ t))
    (typedStep_replaceRegion T R _ (Macro.wellFormed_extendWords s.1 wf _) (t.nodes T)
      [t.owner T lab s.1 N chartL ω ℓ] t.inner [] sub (fun _ he => good.count_inner T he)
      (fun _ he => absurd he (by simp))
      (fun v hv => by rw [List.mem_singleton.mp hv]; exact owner))

/-! ## The measure of a retirement step -/

/-- The sums over a list with a sub-multiset erased. -/
theorem sum_eraseAll_of_subperm {α : Type} [DecidableEq α] {l R : List α} (sub : R.Subperm l) (f : α → ℕ) :
    ((eraseAll l R).map f).sum + (R.map f).sum = (l.map f).sum := by
  have h := ((eraseAll_append_perm l R sub).map f).sum_eq
  simpa only [List.map_append,List.sum_append] using h

/-- The length of a list with a sub-multiset erased. -/
theorem length_eraseAll_of_subperm {α : Type} [DecidableEq α] {l R : List α} (sub : R.Subperm l) :
    (eraseAll l R).length + R.length = l.length := by
  have h := (eraseAll_append_perm l R sub).length_eq
  simpa only [List.length_append] using h

/-- The nodes of a root tree are coupon nodes. -/
theorem RootTree.nodes_inl (T : ReplayTable K) (t : RootTree) : ∀ v ∈ t.nodes T, ∃ l, v.1 = .inl l := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨T.L.copy,rfl⟩
  · obtain ⟨g,-,hg⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp hg with hg | hg
    · exact ⟨_,linkNodes_label _ _ _ v hg⟩
    · rw [List.mem_singleton.mp hg]
      exact ⟨g.decoder,rfl⟩

/-- **The objects after the deletion of a bare COPY node** (Lemma 14.22): one node fewer. -/
theorem ReplayTable.objectCount_deleteBare (T : ReplayTable K) (s : MacroState) (hin : copyNode T.L [] ∈ s.1.2.2) :
    (T.deleteBareState s).objectCount + 1 ≤ s.objectCount := by
  have perm := List.perm_cons_erase hin
  have hl := perm.length_eq
  have hrc := (perm.map MacroVertex.recipeCount).sum_eq
  have hpc := (perm.map fun v : MacroVertex => v.2.length).sum_eq
  simp only [List.map_cons,List.sum_cons,List.length_cons] at hrc hpc hl
  have h0 : (copyNode T.L []).recipeCount = 0 := rfl
  have h1 : (copyNode T.L []).2.length = 0 := rfl
  show (s.1.1.length + s.1.2.1.length + (s.1.2.2.erase (copyNode T.L [])).length +
      ((s.1.2.2.erase (copyNode T.L [])).map MacroVertex.recipeCount).sum +
      ((s.1.2.2.erase (copyNode T.L [])).map fun v => v.2.length).sum + s.wiring.length +
      (s.wiring.map fun ev => ev.2.length).sum + s.strands.length + s.probes.length +
      (s.probes.map Expr.nodeCount).sum) + 1 ≤ s.objectCount
  unfold MacroState.objectCount
  omega

/-- **The objects after the retirement of a tree** (Lemma 14.23): the nodes of the tree and their
ports leave; the new words,
the owner with its recipe and its ports, and the island probe come. -/
theorem ReplayTable.objectCount_retireState (T : ReplayTable K) (lab : IslandShape → ℕ) (s : MacroState)
    (t : RootTree) (N chartL ω ℓ : ℕ) (sub : (t.nodes T).Subperm s.1.2.2) :
    (T.retireState lab s t N chartL ω ℓ).objectCount + (t.nodes T).length + ((t.nodes T).map fun v => v.2.length).sum ≤
      s.objectCount + ((T.retireState lab s t N chartL ω ℓ).1.1.length - s.1.1.length) + 2 +
        (t.owner T lab s.1 N chartL ω ℓ).recipeCount + t.ports.length +
          (t.ownerMap T lab s.1 N chartL ℓ).nodeCount := by
  have hV := length_eraseAll_of_subperm sub
  have hrc := sum_eraseAll_of_subperm sub MacroVertex.recipeCount
  have hpc := sum_eraseAll_of_subperm sub (fun v : MacroVertex => v.2.length)
  have hR0 : ((t.nodes T).map MacroVertex.recipeCount).sum = 0 := by
    refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => ?_
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl⟩ := RootTree.nodes_inl T t v hv
    simp [MacroVertex.recipeCount,hl]
  obtain ⟨more,hmore⟩ := (T.retireState_keeps lab s t N chartL ω ℓ).words
  have hws : (T.retireState lab s t N chartL ω ℓ).1.1.length = s.1.1.length + more.length := by
    rw [hmore,List.length_append]
  have hrib : (s.1.2.1.filter fun r => decide (r.1 ∉ t.inner)).length ≤ s.1.2.1.length := List.length_filter_le _ _
  have hports : (t.owner T lab s.1 N chartL ω ℓ).2.length = t.ports.length := rfl
  have e₁ : (T.retireState lab s t N chartL ω ℓ).1.2.1 = (s.1.2.1.filter fun r => decide (r.1 ∉ t.inner)) ++ [] :=
    rfl
  have e₂ : (T.retireState lab s t N chartL ω ℓ).1.2.2 =
      eraseAll s.1.2.2 (t.nodes T) ++ [t.owner T lab s.1 N chartL ω ℓ] := rfl
  have e₃ : (T.retireState lab s t N chartL ω ℓ).wiring = s.wiring := rfl
  have e₄ : (T.retireState lab s t N chartL ω ℓ).strands = s.strands := rfl
  have e₅ : (T.retireState lab s t N chartL ω ℓ).probes = s.probes ++ [t.ownerMap T lab s.1 N chartL ℓ] := rfl
  unfold MacroState.objectCount
  rw [e₁,e₂,e₃,e₄,e₅]
  simp only [List.length_append,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.length_cons,List.length_nil,hports]
  omega

/-- **The nodes of a root tree are physical** (Section 14): COPY, the strips of its chains and its decoders. -/
theorem RootTree.nodes_physical (T : ReplayTable K) {t : RootTree} {word : ℕ → Word} (good : t.Good T word) :
    ∀ v ∈ t.nodes T, ∃ l, v.1 = .inl l ∧ T.physicalLabel l = true := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨T.L.copy,rfl,by simp [ReplayTable.physicalLabel]⟩
  · obtain ⟨g,hg,hgv⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp hgv with hgv | hgv
    · refine ⟨_,linkNodes_label _ _ _ v hgv,?_⟩
      rcases Bool.eq_false_or_eq_true g.shore with h | h <;> simp [ReplayTable.physicalLabel,h]
    · rw [List.mem_singleton.mp hgv]
      have hd := good.decoders g hg
      refine ⟨g.decoder,rfl,?_⟩
      cases hs : t.shore <;> rw [hs] at hd <;> simp [ReplayTable.physicalLabel,hd]

/-- **The physical nodes after the retirement of a tree** (Lemma 14.22): those of the state less the
nodes of the tree. -/
theorem ReplayTable.physNodeCount_retireState (T : ReplayTable K) (lab : IslandShape → ℕ) (s : MacroState)
    (t : RootTree) (N chartL ω ℓ : ℕ) (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) :
    T.physNodeCount (T.retireState lab s t N chartL ω ℓ).1 + (t.nodes T).length = T.physNodeCount s.1 := by
  set p : MacroVertex → Bool := fun v => match v.1 with
    | .inl l => T.physicalLabel l
    | .inr _ => false with hp
  have hperm := ((eraseAll_append_perm s.1.2.2 (t.nodes T) sub).filter p).length_eq
  rw [List.filter_append,List.length_append] at hperm
  have hall : ((t.nodes T).filter p).length = (t.nodes T).length := by
    rw [List.filter_eq_self.mpr]
    intro v hv
    obtain ⟨l,hl,hph⟩ := RootTree.nodes_physical T good v hv
    simp [hp,hl,hph]
  have hown : ([t.owner T lab s.1 N chartL ω ℓ].filter p) = [] := by simp [hp,RootTree.owner]
  show ((eraseAll s.1.2.2 (t.nodes T) ++ [t.owner T lab s.1 N chartL ω ℓ]).filter p).length + (t.nodes T).length =
    (s.1.2.2.filter p).length
  rw [List.filter_append,hown,List.append_nil]
  omega

/-- **The physical nodes after the deletion of a bare COPY node**: one fewer. -/
theorem ReplayTable.physNodeCount_deleteBare (T : ReplayTable K) (s : MacroState) (hin : copyNode T.L [] ∈ s.1.2.2) :
    T.physNodeCount (T.deleteBareState s).1 + 1 = T.physNodeCount s.1 := by
  set p : MacroVertex → Bool := fun v => match v.1 with
    | .inl l => T.physicalLabel l
    | .inr _ => false with hp
  have hperm := ((List.perm_cons_erase hin).filter p).length_eq
  have hcn : p (copyNode T.L []) = true := by simp [hp,copyNode,ReplayTable.physicalLabel]
  rw [List.filter_cons_of_pos hcn,List.length_cons] at hperm
  show ((s.1.2.2.erase (copyNode T.L [])).filter p).length + 1 = (s.1.2.2.filter p).length
  omega

/-! ## The size of the owner of a root tree -/

/-- A bound on the number of word nodes writing the words of a list of port lists: two per port and one per list. -/
def portsWeight (ξs : List (List (ℕ × Bool))) : ℕ := (ξs.map fun ξ => 2 * ξ.length + 1).sum

/-- The crossing node sequence has at most the ports weight of nodes. -/
theorem crossNodesSeq_length_le (addr : ℕ → ℕ) :
    ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))), (crossNodesSeq addr n ξs).length ≤ portsWeight ξs
  | _, [] => by simp [crossNodesSeq,portsWeight]
  | n, ξ :: ξs => by
      have h₁ := crossNodes_length_le addr n ξ
      have h₂ := crossNodesSeq_length_le addr (n + (crossNodes addr n ξ).length) ξs
      simp only [portsWeight] at h₂ ⊢
      simp only [crossNodesSeq,List.length_append,List.map_cons,List.sum_cons]
      omega

/-- The ports weight of a concatenation is the sum of the weights. -/
theorem portsWeight_append (a b : List (List (ℕ × Bool))) :
    portsWeight (a ++ b) = portsWeight a + portsWeight b := by
  simp [portsWeight]

/-- The ports weight of a flat map is the sum of the weights. -/
theorem portsWeight_flatMap {α : Type} (f : α → List (List (ℕ × Bool))) :
    ∀ l : List α, portsWeight (l.flatMap f) = (l.map fun a => portsWeight (f a)).sum
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons,portsWeight_append,portsWeight_flatMap f l,List.map_cons,List.sum_cons]

/-- The ports weight of the branch lists is 22 per link, plus 8. -/
theorem portsWeight_branchLists (ℓ input : ℕ) :
    ∀ links : List StripLink, portsWeight (branchLists ℓ links input) = 22 * links.length + 8
  | [] => rfl
  | l :: links => by
      have ih := portsWeight_branchLists ℓ input links
      have hs : portsWeight (stripLists ℓ l) = 22 := by simp [portsWeight,stripLists]
      simp only [branchLists,List.flatMap_cons,List.append_assoc,portsWeight_append] at ih ⊢
      rw [hs,List.length_cons]
      omega

/-- The ports weight of the enlarged branch lists is 11 per link, plus 7. -/
theorem portsWeight_enlargedBranchLists (ℓ input : ℕ) :
    ∀ links : List StripLink, portsWeight (enlargedBranchLists ℓ links input) = 11 * links.length + 7
  | [] => rfl
  | l :: links => by
      have ih := portsWeight_enlargedBranchLists ℓ input links
      have e : enlargedBranchLists ℓ (l :: links) input =
          [[(l.1,!l.2.2.2)] ++ (enlargedLegPorts ℓ ++ [(l.1,l.2.2.2)])] ++ enlargedBranchLists ℓ links input := by
        simp [enlargedBranchLists]
      rw [e,portsWeight_append,ih,List.length_cons]
      have hs : portsWeight [[(l.1,!l.2.2.2)] ++ (enlargedLegPorts ℓ ++ [(l.1,l.2.2.2)])] = 11 := by
        simp [portsWeight,enlargedLegPorts]
      rw [hs]
      omega

/-- The ports weight of the base lists is 12 per port, plus 2 per leg, plus 34. -/
theorem portsWeight_baseLists (ℓ : ℕ) (t : RootTree) :
    portsWeight (baseLists ℓ t) = 12 * t.ports.length + 2 * t.legs.length + 34 := by
  simp only [portsWeight,baseLists,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
    List.length_nil,List.length_append,List.length_map,List.length_reverse,ReplayTable.negCross]
  omega

/-- The ports weight of the island lists, in closed form. -/
theorem portsWeight_islandLists (ℓ : ℕ) (t : RootTree) :
    portsWeight (islandLists ℓ t) = 12 * t.ports.length + 2 * t.legs.length + 34 +
      (22 * (t.grafts.map fun g => g.links.length).sum + 8 * t.grafts.length) := by
  rw [islandLists,portsWeight_append,portsWeight_flatMap,portsWeight_baseLists]
  simp only [portsWeight_branchLists]
  rw [SymPlGH.Core.sum_map_mul_add t.grafts (fun g => g.links.length) 22 8]

/-- The ports weight of the enlarged lists is 20, plus 11 per link of the grafts, plus 7 per graft. -/
theorem portsWeight_enlargedLists (ℓ : ℕ) (t : RootTree) :
    portsWeight (enlargedLists ℓ t) = 20 +
      (11 * (t.grafts.map fun g => g.links.length).sum + 7 * t.grafts.length) := by
  have h20 : portsWeight [enlargedLegPorts ℓ,enlargedLegPorts ℓ ++ enlargedLegPorts ℓ] = 20 := by
    simp [portsWeight,enlargedLegPorts]
  rw [enlargedLists,portsWeight_append,portsWeight_flatMap,h20]
  simp only [portsWeight_enlargedBranchLists]
  rw [SymPlGH.Core.sum_map_mul_add t.grafts (fun g => g.links.length) 11 7]

/-- **The words written by the retirement of a tree**: at most `57` plus twelve per contour port, two per leg and
`33` per strip and `15` per graft. -/
theorem length_islandProgramE_le (addr : ℕ → ℕ) (n N ℓ : ℕ) (t : RootTree) :
    (islandProgramE addr n N ℓ t).length ≤ 12 * t.ports.length + 2 * t.legs.length + 57 +
      (33 * (t.grafts.map fun g => g.links.length).sum + 15 * t.grafts.length) := by
  have h₁ := crossNodesSeq_length_le addr (n + 2) (islandLists ℓ t)
  have h₂ := crossNodesSeq_length_le addr (n + (islandProgram addr n N ℓ t).length) (enlargedLists ℓ t)
  rw [portsWeight_islandLists] at h₁
  rw [portsWeight_enlargedLists] at h₂
  have h₃ : (islandProgram addr n N ℓ t).length = (crossNodesSeq addr (n + 2) (islandLists ℓ t)).length + 3 := by
    simp only [islandProgram,List.length_append,List.length_cons,List.length_nil]
    omega
  rw [islandProgramE,List.length_append]
  omega

/-- The graft ports have two entries per link plus one. -/
theorem length_graftPorts : ∀ (links : List StripLink) (input : ℕ),
    (graftPorts links input).length = 2 * links.length + 1
  | [], _ => rfl
  | (y₁,y₂,nx,fr) :: rest, input => by
      have ih := length_graftPorts rest input
      cases fr <;> simp only [graftPorts,↓reduceIte,Bool.false_eq_true,List.length_cons,List.length_append,
        List.length_nil,ih] <;> omega

/-- **The objects added by the retirement of a tree** (Lemma 14.23): its
words, the owner with its recipe and its ports, and the island probe, at most `101` per node of the tree. -/
theorem ReplayTable.retireState_growth (T : ReplayTable K) (lab : IslandShape → ℕ) (s : MacroState) (t : RootTree)
    {word : ℕ → Word} (good : t.Good T word) (N chartL ω ℓ : ℕ) :
    ((T.retireState lab s t N chartL ω ℓ).1.1.length - s.1.1.length) + 2 +
      (t.owner T lab s.1 N chartL ω ℓ).recipeCount + t.ports.length + (t.ownerMap T lab s.1 N chartL ℓ).nodeCount ≤
        101 * (t.nodes T).length := by
  have hws : (T.retireState lab s t N chartL ω ℓ).1.1.length =
      s.1.1.length + (islandProgramE s.1.address s.1.1.length N ℓ t).length := by
    show (s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t).length = _
    rw [List.length_append]
  have hJ : (t.ownerMap T lab s.1 N chartL ℓ).nodeCount =
      18 * t.grafts.length + 6 * (t.grafts.map fun g => g.links.length).sum + 1 :=
    nodeCount_islandJE _ _ _ _ _ _ _ _ good.nonempty
  have hrc : (t.owner T lab s.1 N chartL ω ℓ).recipeCount = (t.ownerMap T lab s.1 N chartL ℓ).nodeCount + 4 := by
    cases hs : t.shore <;>
      simp only [RootTree.owner,MacroVertex.recipeCount,Expr.nodeCount,islandVacua,hs,↓reduceIte,
        Bool.false_eq_true] <;> omega
  have hP : t.ports.length = 2 * (t.grafts.map fun g => g.links.length).sum + 1 * t.grafts.length := by
    rw [← SymPlGH.Core.sum_map_mul_add]
    simp only [RootTree.ports,List.length_flatMap,length_graftPorts]
  have hlegs : t.legs.length = t.grafts.length := by rw [← good.roots,List.length_map]
  have hnodes : (t.nodes T).length = 1 + (1 * (t.grafts.map fun g => g.links.length).sum + 1 * t.grafts.length) := by
    rw [← SymPlGH.Core.sum_map_mul_add]
    simp only [RootTree.nodes,List.length_cons,List.length_flatMap,GraftedDecoder.nodes,List.length_append,
      length_linkNodes,List.length_nil,Nat.zero_add,one_mul]
    omega
  have hE := length_islandProgramE_le s.1.address s.1.1.length N ℓ t
  rw [hws,hrc,hJ,hnodes]
  rw [hP,hlegs] at hE
  rw [hP]
  omega

/-! ## The typing of the owner of a root tree -/

/-- **The words of the ribbons off a retired tree are kept.** -/
theorem RootTree.retire_word (T : ReplayTable K) (lab : IslandShape → ℕ) {t : RootTree} {m : Macro}
    (wf : m.WellFormed) (N chartL ω ℓ : ℕ) {e : ℕ} (hS : e ∈ m.2.1.map Prod.fst) (hI : e ∉ t.inner) :
    macroWord (t.retire T lab m N chartL ω ℓ) e = macroWord m e := by
  rw [RootTree.retire,macroWord_replaceRegion _ _ _ _ _ _ hI (by simp)]
  exact macroWord_extendWords m wf _ _ hS

/-- **The coupons of the map part of the owner of a root tree** (Lemma 14.37): island labels of its shore and
decoders of its grafts. -/
theorem RootTree.ownerMap_labels (T : ReplayTable K) {X : T.FoldedExtraction} (t : RootTree)
    (I : T.IslandCompletion X t.shore) (m : Macro) {word : ℕ → Word} (good : t.Good T word) {ω : ℕ}
    (hω : ω ∈ T.vacua t.shore) (ℓ : ℕ) :
    ∀ l ∈ (t.ownerMap T T.islandLabel m (X.vacLetter ω) (I.chartRaw ω) ℓ).labels,
      l ∈ T.islandLabels t.shore ∨ l ∈ T.decoders t.shore := by
  intro l hl
  rcases islandJE_labels _ _ _ _ _ _ _ _ _ l hl with rfl | rfl | rfl | ⟨Y,rfl⟩ | ⟨Z,rfl⟩ | ⟨g,hg,rfl⟩
  · exact Or.inl (T.islandLabel_mem_islandLabels t.shore
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,_,I.chartRawMem ω hω,rfl⟩)))))
  · exact Or.inl (T.islandLabel_mem_islandLabels t.shore (Or.inl rfl))
  · exact Or.inl (T.islandLabel_mem_islandLabels t.shore (Or.inr (Or.inl rfl)))
  · exact Or.inl (T.islandLabel_mem_islandLabels t.shore (Or.inr (Or.inr (Or.inl ⟨Y,rfl⟩))))
  · exact Or.inl (T.islandLabel_mem_islandLabels t.shore (Or.inr (Or.inr (Or.inr (Or.inl ⟨Z,rfl⟩)))))
  · exact Or.inr (good.decoders g hg)

/-! ## The coupons of the enlarged recipe at their shapes -/

/-- A coupon `c` of a recipe over the word program `ws` **sits at the island shape `sh`** with the labels `lab`: its
label is the label of the shape and the words at its two addresses are the source and the target of the shape. -/
abbrev AtIslandShape (ws : WordProgram) (lab : IslandShape → ℕ) (c : ℕ × ℕ × ℕ) (sh : IslandShape) : Prop :=
  c.1 = lab sh ∧ ws.word c.2.1 = sh.source ∧ ws.word c.2.2 = sh.target

/-- **The coupons of an enlarged branch at their shapes** (Lemma 14.37): the decoder of the graft, between the empty
word and its input word followed by the strand, the leaf on the input of the graft, and the strips on the parts of the
words of its chain. -/
theorem TreeAddrs.enlargedBranch_triples (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram)
    (lab : IslandShape → ℕ) {A : ℕ} (word : ℕ → Word) (hempty : ws.word ta.empty = [])
    (hleg : ws.word ea.leg = enlargedLegWord A) (dec j input : ℕ) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input → ea.ChainFits ta ws A j k links →
      ∀ c ∈ recipeTriples (ta.enlargedBranch ea ws lab A dec j k links),
        (c.1 = dec ∧ ws.word c.2.1 = [] ∧ ws.word c.2.2 = word input ++ [(A, false)]) ∨
          AtIslandShape ws lab c (.dl A (word input)) ∨ ∃ l ∈ links, AtIslandShape ws lab c (.sl A (stripPart word l))
  | _, [], fits, efits, c, hc => by
      obtain ⟨hdw, hinp⟩ := fits
      simp only [TreeAddrs.enlargedBranch, TreeAddrs.enlargedLeaf, TreeAddrs.decoderStep, recipeTriples,
        List.append_nil, List.nil_append, List.mem_append, List.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Or.inl ⟨rfl, hempty, hdw⟩
      · refine Or.inr (Or.inl ⟨by rw [hinp], ?_, hinp⟩)
        show ws.word (ea.leafIn j) = [(A, true)] ++ (word input ++ [(A, false)])
        rw [← hinp]
        exact efits
  | k, l :: rest, fits, efits, c, hc => by
      obtain ⟨-, -, hY, hYl, fits'⟩ := fits
      obtain ⟨hout, efits'⟩ := efits
      simp only [TreeAddrs.enlargedBranch, recipeTriples, List.append_nil, List.nil_append, List.mem_append,
        List.mem_singleton] at hc
      rcases hc with rfl | hc
      · refine Or.inr (Or.inr ⟨l, List.mem_cons_self, by rw [hY], hleg, ?_⟩)
        show ws.word (ea.stripOut j k) = stripPart word l ++ (enlargedLegWord A ++ WordNode.dualWord (stripPart word l))
        rw [hout, hY, hYl]
      · rcases TreeAddrs.enlargedBranch_triples ta ea ws lab word hempty hleg dec j input (k + 1) rest fits' efits' c
          hc with h | h | ⟨l', hl', h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨l', List.mem_cons_of_mem _ hl', h⟩)

/-- **The coupons of the enlarged COPY of the legs at their shapes** (Lemma 14.37): the splits of the enlarged leg, and
the coupons of the enlarged branches of the grafts. -/
theorem TreeAddrs.enlargedComb_triples (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram)
    (lab : IslandShape → ℕ) {A : ℕ} (word : ℕ → Word) (hempty : ws.word ta.empty = [])
    (hleg : ws.word ea.leg = enlargedLegWord A) (hleg2 : ws.word ea.leg2 = enlargedLegWord A ++ enlargedLegWord A) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ta.GraftsFit ws A word j gs → ea.GraftsFit ta ws A j gs →
      ∀ c ∈ recipeTriples (ta.enlargedComb ea ws lab A j gs),
        AtIslandShape ws lab c (.dp A) ∨ ∃ g ∈ gs,
          (c.1 = g.decoder ∧ ws.word c.2.1 = [] ∧ ws.word c.2.2 = word g.input ++ [(A, false)]) ∨
            AtIslandShape ws lab c (.dl A (word g.input)) ∨
              ∃ l ∈ g.links, AtIslandShape ws lab c (.sl A (stripPart word l))
  | _, [], _, _, c, hc => by simp [TreeAddrs.enlargedComb, recipeTriples] at hc
  | j, [g], fits, efits, c, hc => by
      obtain ⟨fit, -⟩ := fits
      obtain ⟨efit, -⟩ := efits
      simp only [TreeAddrs.enlargedComb] at hc
      exact Or.inr ⟨g, List.mem_cons_self,
        TreeAddrs.enlargedBranch_triples ta ea ws lab word hempty hleg g.decoder j g.input 0 g.links fit efit c hc⟩
  | j, g :: g' :: gs, fits, efits, c, hc => by
      obtain ⟨fit, fits'⟩ := fits
      obtain ⟨efit, efits'⟩ := efits
      simp only [TreeAddrs.enlargedComb, recipeTriples, List.mem_append, List.mem_singleton] at hc
      rcases hc with rfl | hc | hc
      · exact Or.inl ⟨rfl, hleg, hleg2⟩
      · exact Or.inr ⟨g, List.mem_cons_self,
          TreeAddrs.enlargedBranch_triples ta ea ws lab word hempty hleg g.decoder j g.input 0 g.links fit efit c hc⟩
      · rcases TreeAddrs.enlargedComb_triples ta ea ws lab word hempty hleg hleg2 (j + 1) (g' :: gs) fits' efits' c
          hc with h | ⟨g'', hg'', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨g'', List.mem_cons_of_mem _ hg'', h⟩

/-- **Every coupon of the enlarged recipe of an island owner sits at its shape** (Lemma 14.37): the closure of the
chart from the current, the unit and the splits of the enlarged COPY, the leaves on the inputs of the grafts and the
strips on the parts of the words of their chains; the other coupons are the decoders of the grafts, each between the
empty word and its input word followed by the strand. -/
theorem islandJE_triples (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) {A : ℕ}
    (ad : IslandAddrs) (N chartL : ℕ) (gs : List GraftedDecoder) (word : ℕ → Word) {W : Word}
    (fits : ad.Fits ws N A W) (efits : ea.Fits ta ws A gs) (gfits : ta.GraftsFit ws A word 0 gs)
    (hempty : ws.word ta.empty = []) :
    ∀ c ∈ recipeTriples (islandJE ta ea ws lab A ad N chartL gs),
      AtIslandShape ws lab c (.cl A N chartL) ∨ AtIslandShape ws lab c (.cu A) ∨ AtIslandShape ws lab c (.dp A) ∨
        ∃ g ∈ gs, (c.1 = g.decoder ∧ ws.word c.2.1 = [] ∧ ws.word c.2.2 = word g.input ++ [(A, false)]) ∨
          AtIslandShape ws lab c (.dl A (word g.input)) ∨
            ∃ l ∈ g.links, AtIslandShape ws lab c (.sl A (TreeAddrs.stripPart word l)) := by
  intro c hc
  simp only [islandJE, TreeAddrs.enlargedTree, recipeTriples, List.mem_append, List.mem_singleton] at hc
  rcases hc with rfl | rfl | hc
  · exact Or.inl ⟨rfl, fits.input, efits.root⟩
  · exact Or.inr (Or.inl ⟨rfl, efits.root, efits.leg⟩)
  · exact Or.inr (Or.inr (TreeAddrs.enlargedComb_triples ta ea ws lab word hempty efits.leg efits.leg2 0 gs gfits
      efits.grafts c hc))

/-- **The owner of a root tree is written at the listed types** (Lemmas 14.34 and 14.37): its recipe is typed
on the words at its ports; a decoder of a graft sits between the empty word and the input word of the graft followed by
the strand, listed at its label when its label is not of list `1` (`hdecT`: in an island core a decoder carries its own
list variables); its vacuum, an old label, is of list `1` or listed at its type; it has no transport, no COPY and no
strip coupon; and its island coupons sit at the shapes of their kinds (`islandJE_triples`), which the typing contains
(`hcore`), the closure at the listed type of its current (`hcl`), an island coupon not of list `1` being a further
label listed at its shape (`hisl`). -/
theorem RootTree.owner_nodeTypedIn (T : ReplayTable K) {X : T.FoldedExtraction} {R : RouteTyping}
    (hisl : ∀ k ∈ coreKinds T, ∀ p, coreShapeAt T R.types T.islandLabel k p →
      R.listOne (coreLabel T T.islandLabel k) = false →
        p ∈ R.types (coreLabel T T.islandLabel k) ∧ coreLabel T T.islandLabel k ∈ R.extraLabels)
    (hvac : ∀ b, ∀ ω ∈ T.vacua b, R.listOne ω = false → (([] : Word),[(X.vacLetter ω,true)]) ∈ R.types ω)
    (hcore : ∀ k ∈ coreKinds T, ∀ p, coreShapeAt T R.types T.islandLabel k p →
      R.coreShape (coreLabel T T.islandLabel k) p)
    (t : RootTree) (I : T.IslandCompletion X t.shore) (s : MacroState) (wf : s.1.WellFormed)
    (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) {ω : ℕ}
    (hω : ω ∈ T.vacua t.shore)
    (hcl : ([(X.vacLetter ω,true)],[(T.L.strand t.shore,true),(T.L.strand t.shore,false)]) ∈
      R.types (T.islandLabel (.cl (T.L.strand t.shore) 0 (I.chartRaw ω))))
    (hdecT : ∀ g ∈ t.grafts, R.listOne g.decoder = false →
      (([] : Word), macroWord s.1 g.input ++ [(T.L.strand t.shore,false)]) ∈ R.types g.decoder ∧
        (g.decoder ∈ T.oldLabels ∨ g.decoder ∈ R.extraLabels)) :
    NodeTypedIn T R (T.retireState T.islandLabel s t (X.vacLetter ω) (I.chartRaw ω) ω ℓ).1
      (t.owner T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ω ℓ) := by
  refine ⟨⟨fun l hl => by simp [RootTree.owner] at hl,fun recipe hr => ?_⟩,
    t.owner_within T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ω ℓ⟩
  rw [RootTree.owner_fst,Sum.inr.injEq] at hr
  subst hr
  obtain ⟨fits,sf,-,gfits,ef⟩ := t.ownerFits T s.1 wf good sub hℓ (X.vacLetter ω)
  have same : ∀ g ∈ t.grafts, ∀ l ∈ g.links, macroWord s.1 l.2.1 = macroWord s.1 l.1 :=
    fun g hg l hl => ((good.chains g hg).2 l hl).1
  have typedE := typed_islandJE (treeAddrs s.1.address s.1.1.length ℓ t)
    (enlargedAddrs s.1.address s.1.1.length (X.vacLetter ω) ℓ t)
    (s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t) T.islandLabel
    (islandAddrs s.1.address s.1.1.length ℓ t) (I.chartRaw ω) fits.input sf ef gfits same good.nonempty
  -- the words at the ports of the owner in the retired drawing
  have portsW : t.ports.flatMap
      (SymPlGH.Record.Direct.portWord (macroWord (t.retire T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ω ℓ))) =
      graftsWord (macroWord s.1) t.grafts := by
    rw [graftsWord_eq_portWord]
    refine List.flatMap_congr fun p hp => ?_
    obtain ⟨-,inProgram⟩ := good.port_old T hp
    have pS : p.1 ∈ s.1.2.1.map Prod.fst := Macro.portList_mem s.1 wf sub inProgram
    have pI : p.1 ∉ t.inner := fun hI => RootTree.inner_not_port good p.1 hI (List.mem_map_of_mem hp)
    simp only [SymPlGH.Record.Direct.portWord,
      RootTree.retire_word T T.islandLabel wf (X.vacLetter ω) (I.chartRaw ω) ω ℓ pS pI]
  have oldω : ω ∈ T.oldLabels := T.vacuaOld t.shore ω hω
  -- the labels of the owner
  have labelsJ := RootTree.ownerMap_labels T t I s.1 good hω ℓ
  have islandApart' : ∀ l ∈ T.islandLabels t.shore, l ≠ T.transportLabel ∧ l ≠ T.L.copy ∧ ∀ s', l ≠ T.strip s' := by
    intro l hl
    simp only [ReplayTable.islandLabels,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_map] at hl
    have key : ∀ a ch, ∀ l' ∈ [T.islandUnit a,T.islandDup a,T.islandStrip a,T.islandLeaf a,T.islandClose a ch],
        l' ≠ T.transportLabel ∧ l' ≠ T.L.copy ∧ ∀ s', l' ≠ T.strip s' := fun a ch l' hl' => by
      obtain ⟨-,hc,-,-,ht,-,hs⟩ := T.islandApart a ch l' hl'
      exact ⟨ht,hc,fun s' => (hs s').1⟩
    rcases hl with (rfl | rfl | rfl | rfl) | ⟨ch,-,rfl⟩
    · exact key _ 0 _ List.mem_cons_self
    · exact key _ 0 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact key _ 0 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact key _ 0 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact key _ ch _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
  have e₀ : (s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word
      (islandAt s.1.address s.1.1.length ℓ t 0) = [] := fits.empty
  have e₁ : (s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word (s.1.1.length + 1) =
      [(X.vacLetter ω,true)] := fits.input
  have e₀' : (T.retireState T.islandLabel s t (X.vacLetter ω) (I.chartRaw ω) ω ℓ).1.1.word
      (islandAt s.1.address s.1.1.length ℓ t 0) = [] := fits.empty
  have e₁' : (T.retireState T.islandLabel s t (X.vacLetter ω) (I.chartRaw ω) ω ℓ).1.1.word (s.1.1.length + 1) =
      [(X.vacLetter ω,true)] := fits.input
  refine ⟨⟨⟨?_,typedE.1,?_⟩,?_,?_⟩,fun c hc => ?_⟩
  · simp only [islandVacua]
    split <;> simp [Expr.Typed]
  · refine (?_ : _ = [(X.vacLetter ω,true)]).trans typedE.2.1.symm
    simp only [islandVacua]
    split <;> simp [Expr.tgt,e₀',e₁']
  · simp only [islandVacua]
    split <;> simp [Expr.src,e₀']
  · exact typedE.2.2.trans portsW.symm
  · -- the coupons: the vacuum, then those of the map part
    simp only [recipeTriples,List.mem_append] at hc
    rcases hc with hc | hc
    · have hcv : c = (ω,islandAt s.1.address s.1.1.length ℓ t 0,s.1.1.length + 1) := by
        simp only [islandVacua] at hc
        split at hc <;> simpa [recipeTriples] using hc
      subst hcv
      refine ⟨fun h1 => ⟨?_,Or.inl oldω⟩,fun h => absurd (h ▸ oldω) T.transportApart.1,
        fun h => absurd (h ▸ oldω) T.physicalLabels.1,fun s' h => absurd (h ▸ oldω) (T.stripDistinct.2 s').2.2.2,
        fun s' h => absurd oldω (T.apart_of_mem_islandLabels h).1,fun h => absurd (h ▸ oldω) T.transportApart.1,
        fun s' h => (T.chartsApart s' _ h).1 oldω,T.oldLabel_ne_corner oldω⟩
      show ((s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word
          (islandAt s.1.address s.1.1.length ℓ t 0),
        (s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word (s.1.1.length + 1)) ∈ R.types ω
      rw [e₀,e₁]
      exact hvac t.shore ω hω h1
    · have hl : c.1 ∈ (t.ownerMap T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ℓ).labels := by
        rw [← recipeTriples_fst]
        exact List.mem_map_of_mem hc
      rcases labelsJ c.1 hl with h | h
      · obtain ⟨ht,hcp,hs⟩ := islandApart' c.1 h
        -- the island coupon at the shape of its kind
        have stripOld : ∀ g ∈ t.grafts, ∀ l ∈ g.links, ∀ y ∈ TreeAddrs.stripPart (macroWord s.1) l,
            y.1 ∈ T.oldLetters := by
          intro g hg l hl y hy
          have hold := ((good.chains g hg).2 l hl).2.1
          unfold TreeAddrs.stripPart at hy
          split at hy
          · exact hold y hy
          · exact forall_dualWord_fst hold y hy
        have kind : ∃ k ∈ coreKinds T, c.1 = coreLabel T T.islandLabel k ∧ coreShapeAt T R.types T.islandLabel k
            ((s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word c.2.1,
              (s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word c.2.2) := by
          rcases islandJE_triples (treeAddrs s.1.address s.1.1.length ℓ t)
              (enlargedAddrs s.1.address s.1.1.length (X.vacLetter ω) ℓ t)
              (s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t) T.islandLabel
              (islandAddrs s.1.address s.1.1.length ℓ t) (X.vacLetter ω) (I.chartRaw ω) t.grafts (macroWord s.1)
              fits ef gfits e₀ c hc with
            ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨g,hg,⟨hdec,-,-⟩ | ⟨h1,h2,h3⟩ | ⟨l,hl,h1,h2,h3⟩⟩
          · rw [h1,h2,h3]
            exact ⟨.cl t.shore (I.chartRaw ω),mem_coreKinds (Or.inr ⟨_,I.chartRawMem ω hω,rfl⟩),rfl,
              ⟨X.vacLetter ω,rfl⟩,hcl⟩
          · rw [h1,h2,h3]
            exact ⟨.cu t.shore,mem_coreKinds (Or.inl (Or.inl rfl)),rfl,rfl⟩
          · rw [h1,h2,h3]
            exact ⟨.dp t.shore,mem_coreKinds (Or.inl (Or.inr (Or.inl rfl))),rfl,rfl⟩
          · exact (((T.apart_of_mem_islandLabels h).2.2.2.2.2.2 t.shore).2.1 (hdec ▸ good.decoders g hg)).elim
          · rw [h1,h2,h3]
            exact ⟨.dl t.shore,mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inr rfl)))),rfl,_,good.inputsOld g hg,rfl⟩
          · rw [h1,h2,h3]
            exact ⟨.sl t.shore,mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inl rfl)))),rfl,_,stripOld g hg l hl,rfl⟩
        obtain ⟨k,hk,hck,hsh⟩ := kind
        refine ⟨fun h1 => ?_,fun h' => absurd h' ht,
          fun h' => absurd h' hcp,fun s' h' => absurd h' (hs s'),fun _ _ => ?_,fun h' => absurd h' ht,
          fun s' => ((T.apart_of_mem_islandLabels h).2.2.2.2.2.2 s').2.2,
          PhysicalLabels.ne_corner (T.apart_of_mem_islandLabels h).2.2.1 (T.apart_of_mem_islandLabels h).2.2.2.1⟩
        · -- an island coupon not of list `1` is a further label listed at its shape
          show ((s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word c.2.1,
            (s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word c.2.2) ∈ R.types c.1 ∧
              (c.1 ∈ T.oldLabels ∨ c.1 ∈ R.extraLabels)
          rw [hck] at h1 ⊢
          obtain ⟨hty,hx⟩ := hisl k hk _ hsh h1
          exact ⟨hty,Or.inr hx⟩
        · show R.coreShape c.1 ((s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word c.2.1,
            (s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word c.2.2)
          rw [hck]
          exact hcore k hk _ hsh
      · obtain ⟨-,hcp,-,-,hs₀,hs₁⟩ := T.decodersApart t.shore c.1 h
        refine ⟨fun h1 => ?_,
          fun h' => absurd (h' ▸ h) (T.transportApart.2.2.2.2 t.shore).2,fun h' => absurd h' hcp,fun s' h' => ?_,
          fun s' h' => absurd h ((T.apart_of_mem_islandLabels h').2.2.2.2.2.2 t.shore).2.1,
          fun h' => absurd (h' ▸ h) (T.transportApart.2.2.2.2 t.shore).2,
          fun s' hch => ((T.chartsApart s' _ hch).2.2.2.2.1 t.shore).2 h,
          PhysicalLabels.ne_corner (T.decodersApart t.shore c.1 h).2.2.1 (T.decodersApart t.shore c.1 h).2.2.2.1⟩
        · -- the decoder of a graft at the type of its input word followed by the strand
          show ((s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word c.2.1,
            (s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t).word c.2.2) ∈ R.types c.1 ∧
              (c.1 ∈ T.oldLabels ∨ c.1 ∈ R.extraLabels)
          have notIsl : ∀ sh, c.1 ≠ T.islandLabel sh := fun sh e =>
            ((T.islandLabel_apart sh).2.2.2.2.2.2 t.shore).2.1 (e ▸ h)
          rcases islandJE_triples (treeAddrs s.1.address s.1.1.length ℓ t)
              (enlargedAddrs s.1.address s.1.1.length (X.vacLetter ω) ℓ t)
              (s.1.1 ++ islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t) T.islandLabel
              (islandAddrs s.1.address s.1.1.length ℓ t) (X.vacLetter ω) (I.chartRaw ω) t.grafts (macroWord s.1)
              fits ef gfits e₀ c hc with
            ⟨hc₁,-,-⟩ | ⟨hc₁,-,-⟩ | ⟨hc₁,-,-⟩ | ⟨g,hg,⟨hdg,hw₁,hw₂⟩ | ⟨hc₁,-,-⟩ | ⟨_l,_hlm,hc₁,-,-⟩⟩
          · exact absurd hc₁ (notIsl _)
          · exact absurd hc₁ (notIsl _)
          · exact absurd hc₁ (notIsl _)
          · rw [hw₁,hw₂,hdg]
            rw [hdg] at h1
            exact hdecT g hg h1
          · exact absurd hc₁ (notIsl _)
          · exact absurd hc₁ (notIsl _)
        cases s'
        · exact absurd h' hs₀
        · exact absurd h' hs₁

/-- The detached COPY nodes of a state are among its nodes. -/
theorem Shape.detached_length_le {T : ReplayTable K} {entrance : MacroState} {M : LiveMap} {s : MacroState}
    {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M s hostIn legs detached physical old) : detached.length ≤ s.1.2.2.length := by
  have sub : (detached.map (copyNode T.L)).Subperm s.1.2.2 := by
    refine List.Subperm.trans ?_ shape.nodes.symm.subperm
    have : (detached.map (copyNode T.L)).Sublist
        (M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical ++ old) :=
      (List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
    exact this.subperm
  simpa using sub.length_le

/-! ## The numbers written by the retirement -/

/-- A recipe whose labels and addresses are at most `B ≥ 5` has its numbers at most `B`. -/
theorem Expr.numbersBelow_of_le {B : ℕ} (h5 : 5 ≤ B) : ∀ e : Expr, (∀ l ∈ e.labels, l ≤ B) →
    (∀ w ∈ e.addresses, w ≤ B) → e.NumbersBelow B
  | .coupon l s t, hl, hw => by
      intro tk htk
      simp only [Expr.serialize,List.mem_singleton] at htk
      subst htk
      exact ⟨Nat.zero_le _,hl l (by simp [Expr.labels]),hw s (by simp [Expr.addresses]),
        hw t (by simp [Expr.addresses])⟩
  | .identity w, _, hw => by
      intro tk htk
      simp only [Expr.serialize,List.mem_singleton] at htk
      subst htk
      exact ⟨by dsimp only; omega,hw w (by simp [Expr.addresses]),Nat.zero_le _,Nat.zero_le _⟩
  | .cup w, _, hw => by
      intro tk htk
      simp only [Expr.serialize,List.mem_singleton] at htk
      subst htk
      exact ⟨by dsimp only; omega,hw w (by simp [Expr.addresses]),Nat.zero_le _,Nat.zero_le _⟩
  | .cap w, _, hw => by
      intro tk htk
      simp only [Expr.serialize,List.mem_singleton] at htk
      subst htk
      exact ⟨by dsimp only; omega,hw w (by simp [Expr.addresses]),Nat.zero_le _,Nat.zero_le _⟩
  | .comp f g, hl, hw => by
      intro tk htk
      simp only [Expr.serialize,List.mem_append,List.mem_singleton] at htk
      rcases htk with (h | h) | h
      · exact Expr.numbersBelow_of_le h5 f (fun l h' => hl l (by simp [Expr.labels,h']))
          (fun w h' => hw w (by simp [Expr.addresses,h'])) tk h
      · exact Expr.numbersBelow_of_le h5 g (fun l h' => hl l (by simp [Expr.labels,h']))
          (fun w h' => hw w (by simp [Expr.addresses,h'])) tk h
      · subst h
        exact ⟨by dsimp only; omega,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | .tensor f g, hl, hw => by
      intro tk htk
      simp only [Expr.serialize,List.mem_append,List.mem_singleton] at htk
      rcases htk with (h | h) | h
      · exact Expr.numbersBelow_of_le h5 f (fun l h' => hl l (by simp [Expr.labels,h']))
          (fun w h' => hw w (by simp [Expr.addresses,h'])) tk h
      · exact Expr.numbersBelow_of_le h5 g (fun l h' => hl l (by simp [Expr.labels,h']))
          (fun w h' => hw w (by simp [Expr.addresses,h'])) tk h
      · subst h
        exact ⟨by dsimp only; omega,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

/-- A word node whose code has its three numbers at most `B`. -/
def CodeBelow (B : ℕ) (nd : WordNode ℕ ℕ) : Prop :=
  (wordNodeCode nd).1 ≤ B ∧ (wordNodeCode nd).2.1 ≤ B ∧ (wordNodeCode nd).2.2 ≤ B

/-- The crossing nodes of bounded addresses have bounded codes. -/
theorem crossNodes_codes (addr : ℕ → ℕ) {B : ℕ} (h4 : 4 ≤ B) :
    ∀ (n : ℕ) (ξ : List (ℕ × Bool)), (∀ e ∈ ξ.map Prod.fst, addr e ≤ B) → n + (crossNodes addr n ξ).length ≤ B + 1 →
      ∀ nd ∈ crossNodes addr n ξ, CodeBelow B nd
  | _, [], _, _, nd, hn => by
      simp only [crossNodes,List.mem_singleton] at hn
      subst hn
      simp [CodeBelow,wordNodeCode]
  | n, (e,b) :: ξ, he, hlen, nd, hn => by
      have heB : addr e ≤ B := he e List.mem_cons_self
      have he' : ∀ e' ∈ ξ.map Prod.fst, addr e' ≤ B := fun e' h' => he e' (List.mem_cons_of_mem _ h')
      cases b
      · simp only [crossNodes,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_singleton,
          List.length_append,List.length_singleton] at hn hlen
        rcases hn with hn | rfl
        · exact crossNodes_codes addr h4 n ξ he' (by omega) nd hn
        · simp only [CodeBelow,wordNodeCode]
          omega
      · simp only [crossNodes,↓reduceIte,List.cons_append,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,
          List.length_cons,List.length_append,List.length_nil] at hn hlen
        rcases hn with rfl | hn | rfl
        · simp only [CodeBelow,wordNodeCode]
          omega
        · exact crossNodes_codes addr h4 (n + 1) ξ he' (by omega) nd hn
        · simp only [CodeBelow,wordNodeCode]
          omega

/-- The crossing node sequence of bounded addresses has bounded codes. -/
theorem crossNodesSeq_codes (addr : ℕ → ℕ) {B : ℕ} (h4 : 4 ≤ B) :
    ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))), (∀ ξ ∈ ξs, ∀ e ∈ ξ.map Prod.fst, addr e ≤ B) →
      n + (crossNodesSeq addr n ξs).length ≤ B + 1 → ∀ nd ∈ crossNodesSeq addr n ξs, CodeBelow B nd
  | _, [], _, _, nd, hn => absurd hn List.not_mem_nil
  | n, ξ :: ξs, he, hlen, nd, hn => by
      simp only [crossNodesSeq,List.mem_append,List.length_append] at hn hlen
      rcases hn with hn | hn
      · exact crossNodes_codes addr h4 n ξ (he ξ List.mem_cons_self) (by omega) nd hn
      · exact crossNodesSeq_codes addr h4 _ ξs (fun ξ' h' => he ξ' (List.mem_cons_of_mem _ h')) (by omega) nd hn

/-- **The word nodes written by the retirement of a tree** have their codes at most `B` when the letter of the
current, the addresses of the ribbons read and the new length of the program are. -/
theorem islandProgramE_codes (addr : ℕ → ℕ) (n N ℓ : ℕ) (t : RootTree) {B : ℕ} (h4 : 4 ≤ B) (hN : N ≤ B)
    (he : ∀ ξ ∈ islandLists ℓ t ++ enlargedLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e ≤ B)
    (hlen : n + (islandProgramE addr n N ℓ t).length ≤ B + 1) :
    ∀ nd ∈ islandProgramE addr n N ℓ t, CodeBelow B nd := by
  have hP : (islandProgram addr n N ℓ t).length =
      (crossNodesSeq addr (n + 2) (islandLists ℓ t)).length + 3 := by
    simp only [islandProgram,List.length_append,List.length_cons,List.length_nil]
    omega
  have hE : (islandProgramE addr n N ℓ t).length = (islandProgram addr n N ℓ t).length +
      (crossNodesSeq addr (n + (islandProgram addr n N ℓ t).length) (enlargedLists ℓ t)).length := by
    rw [islandProgramE,List.length_append]
  have h3 : crossSeqAddress addr (n + 2) (islandLists ℓ t) 3 <
      n + 2 + (crossNodesSeq addr (n + 2) (islandLists ℓ t)).length :=
    (crossSeqAddress_lt addr (n + 2) (islandLists ℓ t) 3 (by simp [islandLists,baseLists])).2
  intro nd hnd
  rw [islandProgramE] at hnd
  rcases List.mem_append.mp hnd with h | h
  · simp only [islandProgram,List.cons_append,List.nil_append,List.mem_cons,List.mem_append,
      List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | h | rfl
    · simp only [CodeBelow,wordNodeCode]
      omega
    · simp only [CodeBelow,wordNodeCode]
      omega
    · exact crossNodesSeq_codes addr h4 (n + 2) (islandLists ℓ t)
        (fun ξ h' => he ξ (List.mem_append_left _ h')) (by omega) nd h
    · simp only [CodeBelow,wordNodeCode]
      omega
  · exact crossNodesSeq_codes addr h4 _ (enlargedLists ℓ t) (fun ξ h' => he ξ (List.mem_append_right _ h'))
      (by omega) nd h

/-- The addresses of a recipe reading words of a program of length `n` are below `n`. -/
theorem Expr.addresses_lt_of_within (n : ℕ) : ∀ e : Expr, e.Within n → ∀ w ∈ e.addresses, w < n
  | .coupon _ s t, h, w, hw => by
      simp only [Expr.addresses,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact h.1
      · exact h.2
  | .identity v, h, w, hw => by
      simp only [Expr.addresses,List.mem_singleton] at hw
      rw [hw]
      exact h
  | .cup v, h, w, hw => by
      simp only [Expr.addresses,List.mem_singleton] at hw
      rw [hw]
      exact h
  | .cap v, h, w, hw => by
      simp only [Expr.addresses,List.mem_singleton] at hw
      rw [hw]
      exact h
  | .comp f g, h, w, hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact Expr.addresses_lt_of_within n f h.1 w hw
      · exact Expr.addresses_lt_of_within n g h.2 w hw
  | .tensor f g, h, w, hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact Expr.addresses_lt_of_within n f h.1 w hw
      · exact Expr.addresses_lt_of_within n g h.2 w hw

/-- The number of ports of the nodes of a state. -/
def MacroState.portCount (m : MacroState) : ℕ := (portList m.1.2.2).length

/-- **The numbers of the state after the retirement of a tree** (Lemma 14.23): those of the state, the codes of the new
words, the labels and addresses of the owner and of its island probe, its port names (ribbons of the state) and the
nesting entries (darts of the new drawing). -/
theorem ReplayTable.retireState_numbers (T : ReplayTable K) (lab : IslandShape → ℕ) (s : MacroState) (t : RootTree)
    (N chartL ω ℓ : ℕ) {B : ℕ} (h5 : 5 ≤ B) (nums : s.NumbersBelow B) (hN : N ≤ B) (hω : ω ≤ B)
    (haddr : ∀ e, s.1.address e < s.1.1.length)
    (hlab : ∀ l ∈ (t.ownerMap T lab s.1 N chartL ℓ).labels, l ≤ B)
    (hlen : (T.retireState lab s t N chartL ω ℓ).1.1.length ≤ B)
    (hports : (T.retireState lab s t N chartL ω ℓ).portCount ≤ B)
    (hportNames : ∀ p ∈ t.ports, p.1 ∈ s.1.2.1.map Prod.fst) :
    (T.retireState lab s t N chartL ω ℓ).NumbersBelow B := by
  obtain ⟨nW,nR,nV,nE,nS,nP,-⟩ := nums
  have hwlen : s.1.1.length + (islandProgramE s.1.address s.1.1.length N ℓ t).length ≤ B := by
    have e : (T.retireState lab s t N chartL ω ℓ).1.1 = s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t := rfl
    rw [e,List.length_append] at hlen
    exact hlen
  have ownerAddr : ∀ recipe, (t.owner T lab s.1 N chartL ω ℓ).1 = .inr recipe → ∀ w ∈ recipe.addresses, w ≤ B := by
    intro recipe hr w hw
    have := Expr.addresses_lt_of_within _ recipe (t.owner_within T lab s.1 N chartL ω ℓ recipe hr) w hw
    rw [List.length_append] at this
    omega
  have mapNumbers : (t.ownerMap T lab s.1 N chartL ℓ).NumbersBelow B := by
    refine Expr.numbersBelow_of_le h5 _ hlab fun w hw => ?_
    exact ownerAddr _ (RootTree.owner_fst T lab s.1 N chartL ω ℓ t) w (List.mem_append_right _ hw)
  refine ⟨?_,?_,?_,nE,?_,?_,?_⟩
  · intro nd hnd
    have hnd' : nd ∈ s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t := hnd
    rcases List.mem_append.mp hnd' with h | h
    · exact nW nd h
    · exact islandProgramE_codes s.1.address s.1.1.length N ℓ t (by omega) hN
        (fun ξ _ e _ => by have := haddr e; omega) (by omega) nd h
  · intro r hr
    have h' : r ∈ (s.1.2.1.filter fun r => decide (r.1 ∉ t.inner)) ++ [] := hr
    simp only [List.append_nil,List.mem_filter] at h'
    exact nR r h'.1
  · intro v hv
    have hv' : v ∈ eraseAll s.1.2.2 (t.nodes T) ++ [t.owner T lab s.1 N chartL ω ℓ] := hv
    rcases List.mem_append.mp hv' with h | h
    · exact nV v ((eraseAll_sublist_gen _ _).subset h)
    · rw [List.mem_singleton] at h
      subst h
      refine ⟨fun l hl => by simp [RootTree.owner] at hl,fun e he => ?_,fun p hp => ?_⟩
      · have he' := he
        rw [RootTree.owner_fst,Sum.inr.injEq] at he'
        subst he'
        refine Expr.numbersBelow_of_le h5 _ (fun l hl => ?_) (ownerAddr _ he)
        simp only [Expr.labels,List.mem_append] at hl
        rcases hl with hl | hl
        · cases hs : t.shore <;> simp [islandVacua,hs,Expr.labels] at hl <;> omega
        · exact hlab l hl
      · obtain ⟨r,hr,hrp⟩ := List.mem_map.mp (hportNames p hp)
        rw [← hrp]
        exact (nR r hr).1
  · intro st hst
    exact nS st hst
  · intro e he
    have h' : e ∈ s.probes ++ [t.ownerMap T lab s.1 N chartL ℓ] := he
    rcases List.mem_append.mp h' with h | h
    · exact nP e h
    · rw [List.mem_singleton.mp h]
      exact mapNumbers
  · intro ne hne
    have h' : ne ∈ (t.retire T lab s.1 N chartL ω ℓ).nestingOf := hne
    unfold Macro.nestingOf at h'
    obtain ⟨c,-,rfl⟩ := List.mem_map.mp h'
    refine ⟨(Nat.lt_of_lt_of_le c.isLt hports).le,fun p hp => by simp at hp⟩

/-- **The numbers after deleting a bare COPY node.** -/
theorem ReplayTable.deleteBare_numbers (T : ReplayTable K) (s : MacroState) {B : ℕ} (nums : s.NumbersBelow B)
    (hports : (T.deleteBareState s).portCount ≤ B) : (T.deleteBareState s).NumbersBelow B := by
  obtain ⟨nW,nR,nV,nE,nS,nP,-⟩ := nums
  refine ⟨nW,nR,fun v hv => nV v (List.mem_of_mem_erase hv),nE,nS,nP,?_⟩
  intro ne hne
  have h' : ne ∈ Macro.nestingOf (s.1.1,(s.1.2.1,s.1.2.2.erase (copyNode T.L []))) := hne
  unfold Macro.nestingOf at h'
  obtain ⟨c,-,rfl⟩ := List.mem_map.mp h'
  exact ⟨(Nat.lt_of_lt_of_le c.isLt hports).le,fun p hp => by simp at hp⟩

/-- Deleting a node keeps at most the ports. -/
theorem ReplayTable.deleteBare_portCount (T : ReplayTable K) (s : MacroState) :
    (T.deleteBareState s).portCount ≤ s.portCount :=
  ((List.erase_sublist).flatMap _).length_le

/-- The retirement of a tree keeps at most the ports: the contour ports of the tree replace the ports of its nodes. -/
theorem ReplayTable.retireState_portCount (T : ReplayTable K) (lab : IslandShape → ℕ) (s : MacroState) (t : RootTree)
    {word : ℕ → Word} (good : t.Good T word) (sub : (t.nodes T).Subperm s.1.2.2) (N chartL ω ℓ : ℕ) :
    (T.retireState lab s t N chartL ω ℓ).portCount ≤ s.portCount := by
  have e₁ := ((eraseAll_append_perm s.1.2.2 (t.nodes T) sub).flatMap_right
    fun v : MacroVertex => v.2.map Prod.fst).length_eq
  have e₂ := (RootTree.portList_nodes_perm good).length_eq
  show (portList (eraseAll s.1.2.2 (t.nodes T) ++ [t.owner T lab s.1 N chartL ω ℓ])).length ≤
    (portList s.1.2.2).length
  simp only [portList,List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_map] at e₁ e₂ ⊢
  simp only [RootTree.owner] at ⊢
  omega

/-- The macro size of a state: the nodes and the ports of its drawing. -/
theorem MacroState.macroSize_eq_portCount (m : MacroState) : m.1.macroSize = m.1.2.2.length + m.portCount := by
  simp only [Macro.macroSize, MacroState.portCount, portList, List.length_flatMap, List.length_map]

/-- Deleting a node keeps at most the macro size. -/
theorem ReplayTable.deleteBare_macroSize (T : ReplayTable K) (s : MacroState) :
    (T.deleteBareState s).1.macroSize ≤ s.1.macroSize := by
  have hp := T.deleteBare_portCount s
  have hn : (s.1.2.2.erase (copyNode T.L [])).length ≤ s.1.2.2.length := (List.erase_sublist).length_le
  rw [MacroState.macroSize_eq_portCount, MacroState.macroSize_eq_portCount]
  exact Nat.add_le_add hn hp

/-- The retirement of a tree with a node keeps at most the macro size: one owner replaces its nodes, and its contour
ports their ports. -/
theorem ReplayTable.retireState_macroSize (T : ReplayTable K) (lab : IslandShape → ℕ) (s : MacroState) (t : RootTree)
    {word : ℕ → Word} (good : t.Good T word) (sub : (t.nodes T).Subperm s.1.2.2) (ne : t.nodes T ≠ [])
    (N chartL ω ℓ : ℕ) : (T.retireState lab s t N chartL ω ℓ).1.macroSize ≤ s.1.macroSize := by
  have hp := T.retireState_portCount lab s t good sub N chartL ω ℓ
  have hl := length_eraseAll_of_subperm sub
  have hne : 1 ≤ (t.nodes T).length := by
    cases h : t.nodes T with
    | nil => exact absurd h ne
    | cons _ _ => simp
  have hn : (eraseAll s.1.2.2 (t.nodes T) ++ [t.owner T lab s.1 N chartL ω ℓ]).length ≤ s.1.2.2.length := by
    rw [List.length_append, List.length_singleton]
    omega
  rw [MacroState.macroSize_eq_portCount, MacroState.macroSize_eq_portCount]
  exact Nat.add_le_add hn hp

variable [DecidableEq K] {T : ReplayTable K}

/-- **A retirement step deletes a bare COPY node or retires a tree.** -/
theorem ReplayTable.retireStep_cases {X : T.FoldedExtraction} {I : ∀ b, T.IslandCompletion X b} {s s' : MacroState}
    (h : T.retireStep X I s = some s') :
    s' = T.deleteBareState s ∨
      ∃ (t : RootTree) (N chartL ω ℓ : ℕ), s' = T.retireState T.islandLabel s t N chartL ω ℓ := by
  unfold ReplayTable.retireStep at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact Or.inl (Option.some.inj h).symm
    · obtain ⟨ω,-,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨_,_,_,_,_,rfl⟩

/-- A retirement step keeps the record. -/
theorem ReplayTable.retireStep_keeps {X : T.FoldedExtraction} {I : ∀ b, T.IslandCompletion X b} {s s' : MacroState}
    (h : T.retireStep X I s = some s') : RetireKeeps s s' := by
  rcases ReplayTable.retireStep_cases h with rfl | ⟨t,N,chartL,ω,ℓ,rfl⟩
  · exact T.deleteBare_keeps s
  · exact T.retireState_keeps T.islandLabel s t N chartL ω ℓ

/-- A retirement step writes the nesting record of its drawing (Lemma 14.23). -/
theorem ReplayTable.retireStep_nesting {X : T.FoldedExtraction} {I : ∀ b, T.IslandCompletion X b} {s s' : MacroState}
    (h : T.retireStep X I s = some s') : s'.nesting = s'.1.nestingOf := by
  rcases ReplayTable.retireStep_cases h with rfl | ⟨t,N,chartL,ω,ℓ,rfl⟩ <;> rfl

/-- **The retirement keeps the record** (Lemmas 14.22 and 14.23). -/
theorem ReplayTable.retireRun_keeps (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) :
    ∀ (n : ℕ) (s : MacroState), RetireKeeps s (T.retireRun X I n s)
  | 0, s => RetireKeeps.refl s
  | n+1, s => by
      cases h : T.retireStep X I s with
      | none =>
          simp only [ReplayTable.retireRun,h]
          exact RetireKeeps.refl s
      | some s' =>
          simp only [ReplayTable.retireRun,h]
          exact (ReplayTable.retireStep_keeps h).trans (ReplayTable.retireRun_keeps X I n s')

/-- **The nesting record after the retirement** (Lemma 14.23): the record of the state when no step
is taken, and otherwise
the nesting record of the drawing. -/
theorem ReplayTable.retireRun_nesting (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) :
    ∀ (n : ℕ) (s : MacroState),
      T.retireRun X I n s = s ∨ (T.retireRun X I n s).nesting = (T.retireRun X I n s).1.nestingOf
  | 0, s => Or.inl rfl
  | n+1, s => by
      cases h : T.retireStep X I s with
      | none =>
          simp only [ReplayTable.retireRun,h,true_or]
      | some s' =>
          simp only [ReplayTable.retireRun,h]
          rcases ReplayTable.retireRun_nesting X I n s' with e | e
          · rw [e]
            exact Or.inr (ReplayTable.retireStep_nesting h)
          · exact Or.inr e

/-- **The nesting record after the retirement has at most one entry per port**, when the state's has. -/
theorem ReplayTable.retireAll_nested (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) {s : MacroState}
    (nested : s.nesting.length ≤ (portList s.1.2.2).length) :
    (T.retireAll X I s).nesting.length ≤ (portList (T.retireAll X I s).1.2.2).length := by
  rcases ReplayTable.retireRun_nesting X I s.1.2.2.length s with e | e
  · unfold ReplayTable.retireAll
    rw [e]
    exact nested
  · unfold ReplayTable.retireAll
    rw [e]
    exact Macro.length_nestingOf_le _

/-- **A relation kept by every retirement step on a written state is kept by the retirement** (for
Lemma 14.13): when every
deletion of a bare detached COPY node and every retirement of a root tree of the drawing at a detached COPY node, with
a vacuum of its shore, keeps a reflexive and transitive relation on states that write the live map, so does the
retirement. -/
theorem ReplayTable.retireRun_induction {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} (P : MacroState → MacroState → Prop) (refl : ∀ s, P s s)
    (trans : ∀ s₁ s₂ s₃, P s₁ s₂ → P s₂ s₃ → P s₁ s₃)
    (stepDel : ∀ s detached physical old, Shape T entrance M s hostIn legs detached physical old → [] ∈ detached →
      P s (T.deleteBareState s))
    (stepRet : ∀ s detached physical old (t : RootTree) (ω ℓ : ℕ),
      Shape T entrance M s hostIn legs detached physical old → t.legs ∈ detached → ℓ ∈ t.legs →
      t.Good T (macroWord s.1) → (t.nodes T).Subperm s.1.2.2 → ω ∈ T.vacua t.shore →
      P s (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ)) :
    ∀ (n : ℕ) (detached : List (List ℕ)) (s : MacroState) (physical old : List MacroVertex), detached.length ≤ n →
      Shape T entrance M s hostIn legs detached physical old → P s (T.retireRun X I n s) := by
  intro n
  induction n with
  | zero =>
      intro detached s physical old _ _
      exact refl s
  | succ n ih =>
      intro detached s physical old hlen shape
      rcases ReplayTable.retireStep_spec ι hι I cand apart col shape with
        ⟨-,step⟩ | ⟨hnil,step⟩ | ⟨t,ω,ℓ,tLegs,hℓ,good,sub,hω,range,step⟩
      · simp only [ReplayTable.retireRun,step]
        exact refl s
      · obtain ⟨shape',-⟩ := T.deleteBare_shape entrance M s hostIn legs detached physical old shape hnil
        have hlen' : (detached.erase []).length ≤ n := by
          rw [List.length_erase_of_mem hnil]
          omega
        simp only [ReplayTable.retireRun,step]
        exact trans _ _ _ (stepDel s detached physical old shape hnil) (ih _ _ _ _ hlen' shape')
      · obtain ⟨shape',-⟩ := T.retireState_shape entrance M s hostIn legs detached physical old shape t (I _)
          cubes tLegs good sub hℓ hω range
        have hlen' : (detached.erase t.legs).length ≤ n := by
          rw [List.length_erase_of_mem tLegs]
          omega
        simp only [ReplayTable.retireRun,step]
        exact trans _ _ _ (stepRet s detached physical old t ω ℓ shape tLegs hℓ good sub hω) (ih _ _ _ _ hlen' shape')

/-- **The measure of the retirement** (Lemma 14.23): when the owner of a
root tree, its words, its ports and its island probe add at most `K + 1` objects per node of the tree, the objects of
the state plus `K` times its physical nodes do not grow along the retirement. -/
theorem ReplayTable.retireRun_potential {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} (k : ℕ)
    (growth : ∀ (s : MacroState) (t : RootTree) (ω ℓ : ℕ), t.Good T (macroWord s.1) →
      ((T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).1.1.length - s.1.1.length) +
        2 + (t.owner T T.islandLabel s.1 (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).recipeCount + t.ports.length +
        (t.ownerMap T T.islandLabel s.1 (X.vacLetter ω) ((I t.shore).chartRaw ω) ℓ).nodeCount ≤
          (k + 1) * (t.nodes T).length) :
    ∀ (n : ℕ) (detached : List (List ℕ)) (s : MacroState) (physical old : List MacroVertex), detached.length ≤ n →
      Shape T entrance M s hostIn legs detached physical old →
      (T.retireRun X I n s).objectCount + k * T.physNodeCount (T.retireRun X I n s).1 ≤
        s.objectCount + k * T.physNodeCount s.1 := by
  refine ReplayTable.retireRun_induction ι hι I cand cubes apart col
    (fun a b => b.objectCount + k * T.physNodeCount b.1 ≤ a.objectCount + k * T.physNodeCount a.1)
    (fun _ => le_rfl) (fun _ _ _ h₁ h₂ => h₂.trans h₁) ?_ ?_
  · intro s detached physical old shape hnil
    have cnIn : copyNode T.L [] ∈ s.1.2.2 := shape.nodes.symm.subset
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hnil))))
    have h₁ := T.objectCount_deleteBare s cnIn
    have h₂ := T.physNodeCount_deleteBare s cnIn
    rw [← h₂,Nat.mul_add,Nat.mul_one]
    omega
  · intro s detached physical old t ω ℓ shape tLegs hℓ good sub hω
    have h₁ := T.objectCount_retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ sub
    have h₂ := T.physNodeCount_retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ good sub
    have h₃ := growth s t ω ℓ good
    rw [← h₂,Nat.mul_add]
    have h₄ : (k + 1) * (t.nodes T).length = k * (t.nodes T).length + (t.nodes T).length := by ring
    omega

/-- **The retirement keeps at most the macro size** (Lemma 14.23): every step deletes a node or
replaces the nodes of a tree
by its owner. -/
theorem ReplayTable.retireAll_macroSize {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {s : MacroState} (h : StateWithDetached T entrance M s) : (T.retireAll X I s).1.macroSize ≤ s.1.macroSize := by
  obtain ⟨hostIn,legs,detached,physical,old,shape⟩ := h
  refine ReplayTable.retireRun_induction ι hι I cand cubes apart col (fun a b => b.1.macroSize ≤ a.1.macroSize)
    (fun _ => le_rfl) (fun _ _ _ h₁ h₂ => h₂.trans h₁) (fun s _ _ _ _ _ => T.deleteBare_macroSize s)
    (fun s _ _ _ t ω ℓ _ _ hℓ good sub _ => ?_) s.1.2.2.length detached s physical old shape.detached_length_le shape
  have ℓP : ℓ ∈ portList (t.nodes T) :=
    List.count_pos_iff.mp (by rw [good.count_inner T (List.mem_append_left _ hℓ)]; omega)
  have ne : t.nodes T ≠ [] := fun e => by
    rw [e] at ℓP
    simp [portList] at ℓP
  exact T.retireState_macroSize T.islandLabel s t good sub ne _ _ _ _

/-- **The growth of the retirement** (Lemma 14.23): under the hypotheses of
`ReplayTable.retireRun_potential` with `k ≤ c`,
the retirement of a state that writes the live map, with its ledger kept, adds no decoder node, no physical node, no
macro size and no name, and its measure grows by at most `k` times the physical nodes of the state. -/
theorem ReplayTable.retireAll_moveGrowth {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    (k : ℕ)
    (growth : ∀ (s : MacroState) (t : RootTree) (ω ℓ : ℕ), t.Good T (macroWord s.1) →
      ((T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).1.1.length - s.1.1.length) +
        2 + (t.owner T T.islandLabel s.1 (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).recipeCount + t.ports.length +
        (t.ownerMap T T.islandLabel s.1 (X.vacLetter ω) ((I t.shore).chartRaw ω) ℓ).nodeCount ≤
          (k + 1) * (t.nodes T).length)
    {c n : ℕ} (hc : k ≤ c) (s : DirectState MacroState G kG) (h : StateWithDetached T entrance M s.1) :
    MoveGrowth T c n s (T.retireAll X I s.1,s.2) := by
  have hA := ReplayTable.retireAll_macroSize ι hι I cand cubes apart col h
  obtain ⟨hostIn,legs,detached,physical,old,shape⟩ := h
  have keep := ReplayTable.retireRun_keeps X I s.1.1.2.2.length s.1
  have hlen : detached.length ≤ s.1.1.2.2.length := by
    have sub : (detached.map (copyNode T.L)).Subperm s.1.1.2.2 := by
      refine List.Subperm.trans ?_ shape.nodes.symm.subperm
      have : (detached.map (copyNode T.L)).Sublist
          (M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical ++ old) :=
        (List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
      exact this.subperm
    simpa using sub.length_le
  have pot := ReplayTable.retireRun_potential ι hι I cand cubes apart col k growth s.1.1.2.2.length detached s.1
    physical old hlen shape
  have hD := keep.decoderNodeCount_le (T := T)
  have hP := keep.physNodeCount_le (T := T)
  have hN := keep.nameBound_le
  have hsq : T.physNodeCount s.1.1 ≤
      (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1) ^ 3 := by
    have := Nat.le_self_pow (n := 3) (by norm_num)
      (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1)
    omega
  have hkc : k * T.physNodeCount s.1.1 ≤
      c * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1) ^ 3 :=
    Nat.mul_le_mul hc hsq
  refine ⟨?_,?_,?_,?_,?_⟩
  · show T.decoderNodeCount (T.retireAll X I s.1).1 ≤ _
    exact hD.trans (Nat.le_add_right _ _)
  · show T.physNodeCount (T.retireAll X I s.1).1 ≤ _
    exact hP.trans (Nat.le_add_right _ _)
  · show (T.retireAll X I s.1).1.macroSize ≤ _
    exact hA.trans (Nat.le_add_right _ _)
  · dsimp only [stateMeasure,ReplayTable.retireAll]
    omega
  · show (T.retireAll X I s.1).nameBound + 1 ≤ _
    unfold ReplayTable.retireAll
    omega

/-- **The retirement keeps the typing of the route** (Lemmas 14.34, 14.36 and 14.37): every step deletes a bare COPY
node or writes the owner of a root tree at the listed types (`RootTree.owner_nodeTypedIn`). -/
theorem ReplayTable.retireAll_routeTyped {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {R : RouteTyping} (_phys : T.PhysicalOne R)
    (hisl : ∀ k ∈ coreKinds T, ∀ p, coreShapeAt T R.types T.islandLabel k p →
      R.listOne (coreLabel T T.islandLabel k) = false →
        p ∈ R.types (coreLabel T T.islandLabel k) ∧ coreLabel T T.islandLabel k ∈ R.extraLabels)
    (hvac : ∀ b, ∀ ω ∈ T.vacua b, R.listOne ω = false → (([] : Word),[(X.vacLetter ω,true)]) ∈ R.types ω)
    (hcore : ∀ k ∈ coreKinds T, ∀ p, coreShapeAt T R.types T.islandLabel k p →
      R.coreShape (coreLabel T T.islandLabel k) p)
    (hcl : ∀ b, ∀ ω ∈ T.vacua b, ([(X.vacLetter ω,true)],[(T.L.strand b,true),(T.L.strand b,false)]) ∈
      R.types (T.islandLabel (.cl (T.L.strand b) 0 ((I b).chartRaw ω))))
    {s : MacroState} (h : StateWithDetached T entrance M s) (typed : s.RouteTyped T R) :
    (T.retireAll X I s).RouteTyped T R := by
  obtain ⟨hostIn,legs,detached,physical,old,shape⟩ := h
  refine ReplayTable.retireRun_induction ι hι I cand cubes apart col
    (fun a b => a.RouteTyped T R → b.RouteTyped T R) (fun _ h => h) (fun _ _ _ h₁ h₂ h => h₂ (h₁ h)) ?_ ?_
    s.1.2.2.length detached s physical old shape.detached_length_le shape typed
  · intro s detached physical old shape' _ h
    exact routeTyped_of_typedStep T R s _ h shape'.wellFormed (T.deleteBare_typedStep R s)
  · intro s detached physical old t ω ℓ shape' _ hℓ good sub hω h
    -- the decoder nodes of the grafts are typed in the state: at their input words followed by the strand
    have hdecT : ∀ g ∈ t.grafts, R.listOne g.decoder = false →
        (([] : Word), macroWord s.1 g.input ++ [(T.L.strand t.shore,false)]) ∈ R.types g.decoder ∧
          (g.decoder ∈ T.oldLabels ∨ g.decoder ∈ R.extraLabels) := by
      intro g hg hl
      have hv : decoderNode g.decoder g.input (linkEnd g.root g.links) ∈ s.1.2.2 :=
        sub.subset (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g,hg,by simp [GraftedDecoder.nodes]⟩))
      have hc := mem_macroTypedCoupons_node hv (l := g.decoder) rfl
      have hleg : macroWord s.1 (linkEnd g.root g.links) = [(T.L.strand t.shore,false)] :=
        RootTree.Good.legWord T good hg (ReplayTable.linkEnd_mem g.root g.links)
      have key := h.1 _ hc hl
      simp only [decoderNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,portWord,Bool.false_eq_true,
        ↓reduceIte,hleg] at key
      exact ⟨key,h.2.1 _ hc hl⟩
    exact routeTyped_of_typedStep T R s _ h shape'.wellFormed
      (T.retireState_typedStep T.islandLabel R s shape'.wellFormed t good sub _ _ _ _
        (RootTree.owner_nodeTypedIn T hisl hvac hcore t (I t.shore) s shape'.wellFormed good sub hℓ hω
          (hcl t.shore ω hω) hdecT))

/-- **The numbers of the retirement** (Lemma 14.23): when the island labels, the decoders, the vacua and the letters of
their currents are at most `Λ ≤ B`, the program of the retired state and the ports of the state are at most `B ≥ 5`,
and the numbers of the state are at most `B`, so are those of the retired state. -/
theorem ReplayTable.retireAll_numbers {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {Λ : ℕ} (hΛ : ∀ b, (∀ l ∈ T.islandLabels b, l ≤ Λ) ∧ (∀ l ∈ T.decoders b, l ≤ Λ) ∧
      ∀ ω ∈ T.vacua b, ω ≤ Λ ∧ X.vacLetter ω ≤ Λ)
    {s : MacroState} (h : StateWithDetached T entrance M s) {B : ℕ} (h5 : 5 ≤ B) (hΛB : Λ ≤ B)
    (hlen : (T.retireAll X I s).1.1.length ≤ B) (hports : s.portCount ≤ B) (nums : s.NumbersBelow B) :
    (T.retireAll X I s).NumbersBelow B := by
  obtain ⟨hostIn,legs,detached,physical,old,shape⟩ := h
  have stepDel : ∀ s detached physical old, Shape T entrance M s hostIn legs detached physical old →
      [] ∈ detached → RetireKeeps s (T.deleteBareState s) ∧ (T.deleteBareState s).portCount ≤ s.portCount ∧
        ∀ B, 5 ≤ B → Λ ≤ B → (T.deleteBareState s).1.1.length ≤ B → s.portCount ≤ B → s.NumbersBelow B →
          (T.deleteBareState s).NumbersBelow B :=
    fun s _ _ _ _ _ => ⟨T.deleteBare_keeps s,T.deleteBare_portCount s,fun _ _ _ _ ha na =>
      T.deleteBare_numbers s na ((T.deleteBare_portCount s).trans ha)⟩
  have stepRet : ∀ s detached physical old (t : RootTree) (ω ℓ : ℕ),
      Shape T entrance M s hostIn legs detached physical old → t.legs ∈ detached → ℓ ∈ t.legs →
      t.Good T (macroWord s.1) → (t.nodes T).Subperm s.1.2.2 → ω ∈ T.vacua t.shore →
      RetireKeeps s (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ) ∧
        (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).portCount ≤ s.portCount ∧
        ∀ B, 5 ≤ B → Λ ≤ B →
          (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).1.1.length ≤ B →
          s.portCount ≤ B → s.NumbersBelow B →
            (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).NumbersBelow B := by
    intro s detached physical old t ω ℓ shape' _ hℓ good sub hω
    refine ⟨T.retireState_keeps T.islandLabel s t _ _ _ _,T.retireState_portCount T.islandLabel s t good sub _ _ _ _,
      fun B h5 hΛ' hc ha na => ?_⟩
    have wf := shape'.wellFormed
    have ℓP : ℓ ∈ portList (t.nodes T) :=
      List.count_pos_iff.mp (by rw [good.count_inner T (List.mem_append_left _ hℓ)]; omega)
    obtain ⟨r₀,hr₀,-⟩ := List.mem_map.mp (Macro.portList_mem s.1 wf sub ℓP)
    obtain ⟨hisl,hdec,hvac⟩ := hΛ t.shore
    refine T.retireState_numbers T.islandLabel s t _ _ _ _ h5 na ((hvac ω hω).2.trans hΛ') ((hvac ω hω).1.trans hΛ')
      (fun e => Macro.address_lt_of_mem s.1 wf hr₀ e) (fun l hl => ?_) hc
      ((T.retireState_portCount T.islandLabel s t good sub _ _ _ _).trans ha) (fun p hp => ?_)
    · rcases RootTree.ownerMap_labels T t (I t.shore) s.1 good hω ℓ l hl with h | h
      · exact (hisl l h).trans hΛ'
      · exact (hdec l h).trans hΛ'
    · obtain ⟨-,inProgram⟩ := good.port_old T hp
      exact Macro.portList_mem s.1 wf sub inProgram
  have key := ReplayTable.retireRun_induction ι hι I cand cubes apart col
    (fun a b => RetireKeeps a b ∧ b.portCount ≤ a.portCount ∧ ∀ B, 5 ≤ B → Λ ≤ B → b.1.1.length ≤ B →
      a.portCount ≤ B → a.NumbersBelow B → b.NumbersBelow B)
    (fun a => ⟨RetireKeeps.refl a,le_rfl,fun _ _ _ _ _ h => h⟩)
    (fun a b c h₁ h₂ => ⟨h₁.1.trans h₂.1,h₂.2.1.trans h₁.2.1,fun B h5 hΛ' hc ha na => by
      obtain ⟨more,e⟩ := h₂.1.words
      have hb : b.1.1.length ≤ B := by
        have := congrArg List.length e
        rw [List.length_append] at this
        omega
      exact h₂.2.2 B h5 hΛ' hc (h₁.2.1.trans ha) (h₁.2.2 B h5 hΛ' hb ha na)⟩)
    stepDel stepRet s.1.2.2.length detached s physical old shape.detached_length_le shape
  exact key.2.2 B h5 hΛB hlen hports nums

/-! ## The retirement step of a move -/

section Good

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
  {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The retirement step of a move** (Lemmas 14.22 and 14.23): from a state good at the half step `2·clock + 1`
that writes the live map after the cut with its detached trees, the retirement writes the live map, keeps the value
and gives a state good at the next clock, its word program extending that of the state. The anchor of the retired
state is a hypothesis. -/
theorem ReplayTable.retireAll_good {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false)
    {Rt : RouteTyping} {anchor : MacroState → Prop} {Λ c : ℕ} {shoreBit : Input D → ℕ → Bool}
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits} {x : Input D} {clock : ℕ}
    {s : DirectState MacroState G kG}
    (good : ReplayGoodDetached T Rt anchor Λ c shoreBit design x clock s)
    (h : StateWithDetached T (design.seed.run x).1 (liveMapAt shoreBit x (clock + 1)) s.1)
    (col : (liveMapAt shoreBit x (clock + 1)).Coloured) (hclock : 2 * clock + 1 < 2 * (trace D x).length)
    (hc : 100 ≤ c) (hanchor : anchor (T.retireAll X I s.1)) (phys : T.PhysicalOne Rt)
    (hisl : ∀ k ∈ coreKinds T, ∀ p, coreShapeAt T Rt.types T.islandLabel k p →
      Rt.listOne (coreLabel T T.islandLabel k) = false →
        p ∈ Rt.types (coreLabel T T.islandLabel k) ∧ coreLabel T T.islandLabel k ∈ Rt.extraLabels)
    (hvac : ∀ b, ∀ ω ∈ T.vacua b, Rt.listOne ω = false → (([] : Word),[(X.vacLetter ω,true)]) ∈ Rt.types ω)
    (hcore : ∀ k ∈ coreKinds T, ∀ p, coreShapeAt T Rt.types T.islandLabel k p →
      Rt.coreShape (coreLabel T T.islandLabel k) p)
    (hcl : ∀ b, ∀ ω ∈ T.vacua b, ([(X.vacLetter ω,true)],[(T.L.strand b,true),(T.L.strand b,false)]) ∈
      Rt.types (T.islandLabel (.cl (T.L.strand b) 0 ((I b).chartRaw ω))))
    (hΛ : ∀ b, (∀ l ∈ T.islandLabels b, l ≤ Λ) ∧ (∀ l ∈ T.decoders b, l ≤ Λ) ∧
      ∀ ω ∈ T.vacua b, ω ≤ Λ ∧ X.vacLetter ω ≤ Λ) :
    StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x (clock + 1)) (T.retireAll X I s.1) ∧
      stateDenote T.alphabet (T.retireAll X I s.1) = stateDenote T.alphabet s.1 ∧
      ReplayGood T Rt anchor Λ c shoreBit design x (clock + 1) (T.retireAll X I s.1,s.2) ∧
      ∃ more, (T.retireAll X I s.1).1.1 = s.1.1.1 ++ more := by
  obtain ⟨den,val⟩ := ReplayTable.retireAll_denotes ι hι I cand cubes apart col h
  have growth := ReplayTable.retireAll_moveGrowth (n := inputMeasure shoreBit x) ι hι I cand cubes apart col 100
    (fun s t ω ℓ good => T.retireState_growth T.islandLabel s t good _ _ _ _) hc s h
  have bounds : ReplayBounds T c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x)
      (2 * (clock + 1)) (T.retireAll X I s.1,s.2) := by
    rw [show 2 * (clock + 1) = 2 * clock + 1 + 1 by ring]
    exact good.bounds.step growth hclock
  have keep := ReplayTable.retireRun_keeps X I s.1.1.2.2.length s.1
  -- the bound on the numbers at the next clock
  have hB₀ : T.numberMax Λ c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x) (2 * clock + 1) ≤
      T.numberMax Λ c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x) (2 * (clock + 1)) :=
    ReplayTable.numberMax_mono (by omega)
  have hpowU := bounds.pow_measure_le_numberMax (Λ := Λ)
  have hpowS := (good.bounds.pow_measure_le_numberMax (Λ := Λ)).trans hB₀
  have hobjU : (T.retireAll X I s.1).objectCount ≤ stateMeasure ((T.retireAll X I s.1,s.2) :
      DirectState MacroState G kG) := Nat.le_add_right _ _
  have hobjS : s.1.objectCount ≤ stateMeasure s := Nat.le_add_right _ _
  have ltU := Nat.lt_two_pow_self (n := stateMeasure ((T.retireAll X I s.1,s.2) : DirectState MacroState G kG))
  have ltS := Nat.lt_two_pow_self (n := stateMeasure s)
  have h5 : 5 ≤ T.numberMax Λ c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x)
      (2 * (clock + 1)) := by
    have e1 : 5 ≤ 11 ^ (2 * (clock + 1)) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2 * (clock + 1))).trans' (by norm_num)
    have e2 := Nat.le_mul_of_pos_left (11 ^ (2 * (clock + 1)))
      (by omega : 0 < (design.seed.run x).1.nameBound + 1 + c * T.countBase c (inputMeasure shoreBit x)
        (2 * (trace D x).length) (design.seed.run x) ^ 2)
    unfold ReplayTable.numberMax
    exact e1.trans (e2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hΛB : Λ ≤ T.numberMax Λ c (inputMeasure shoreBit x) (2 * (trace D x).length) (design.seed.run x)
      (2 * (clock + 1)) := by
    unfold ReplayTable.numberMax
    exact Nat.le_add_left _ _
  have hlen : (T.retireAll X I s.1).1.1.length ≤ (T.retireAll X I s.1).objectCount := by
    unfold MacroState.objectCount
    omega
  have hports : s.1.portCount ≤ s.1.objectCount := by
    have e : s.1.portCount = (s.1.1.2.2.map fun v => v.2.length).sum := by
      simp only [MacroState.portCount,portList,List.length_flatMap,List.length_map]
    unfold MacroState.objectCount
    omega
  refine ⟨den,val,⟨ReplayTable.retireAll_routeTyped ι hι I cand cubes apart col phys hisl hvac hcore hcl h good.typed,
    hanchor,
    ReplayTable.retireAll_numbers ι hι I cand cubes apart col hΛ h h5 hΛB (by omega) (by omega)
      (good.numbers.mono hB₀),
    ReplayTable.retireAll_nested X I good.nested,
    fun i hi hb hmem => good.whiteLegs i hi hb (keep.ribbonNames _ hmem),bounds⟩,keep.words⟩

end Good

end SymPlGH.Record.Direct
