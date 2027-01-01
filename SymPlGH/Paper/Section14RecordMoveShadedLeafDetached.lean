module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafDart

/-!
# The shaded doubled leaf keeps the detached trees small (Lemma 14.22, proof of Lemma 14.23)

The operation of the shaded doubled leaf extends the expressions of the record; the only trees of nodes `detached t N`
that it writes are the closed tree of the leaf and, in the final digon, the closed tree of the hub (`DetOK`, through
every step of the operation). Each of them, in normal form, has fewer than four nodes for each leaf, and at most the
leaves of all trees of the record, `2|G|` by the run (`sl_moveSpecDetached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem slPushExprs_exprs (r : Record) : ∀ es : List ENode, (r.pushExprs es).exprs = r.exprs ++ es
  | [] => by simp [Record.pushExprs]
  | e :: es => by
    rw [Record.pushExprs, slPushExprs_exprs (r.pushExpr e) es]
    simp [Record.pushExpr]

/-- **The expressions of `r` extend those of `r₀`**, by nodes whose detached trees lie in `T`. -/
def DetOK (T : List RTree) (r₀ r : Record) : Prop :=
  ∃ es : List ENode, r.exprs = r₀.exprs ++ es ∧ ∀ t N, ENode.detached t N ∈ es → t ∈ T

namespace DetOK

variable {T : List RTree} {r₀ r : Record}

theorem self (r₀ : Record) : DetOK T r₀ r₀ := ⟨[], by simp, by simp⟩

theorem prog (h : DetOK T r₀ r) (ws : WordProgram) : DetOK T r₀ { r with program := ws } := h

theorem of_exprs {r' : Record} (h : DetOK T r₀ r) (he : r.exprs = r'.exprs) : DetOK T r₀ r' := by
  obtain ⟨es, h₁, h₂⟩ := h
  exact ⟨es, he ▸ h₁, h₂⟩

theorem push (h : DetOK T r₀ r) {es : List ENode} (hes : ∀ t N, ENode.detached t N ∈ es → t ∈ T) :
    DetOK T r₀ (r.pushExprs es) := by
  obtain ⟨fs, hf, hfT⟩ := h
  refine ⟨fs ++ es, by rw [slPushExprs_exprs, hf, List.append_assoc], fun t N hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact hfT t N hm
  · exact hes t N hm

end DetOK

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {T : List RTree} {r₀ : Record}

theorem slRotSideNode_ne (ops : KitFormOps K Kt letters bank Gen) (s : Bool) (Q : Word) (p : ℕ) (o : Option ℕ)
    (t : RTree) (N : ℕ) : rotSideNode ops s Q p o ≠ .detached t N := by
  cases o <;> simp [rotSideNode]

theorem detOK_slRotItem (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) {rf : Record × BVForm}
    (h : DetOK T r₀ rf.1) : DetOK T r₀ (slRotItem ops x rf).1 := by
  unfold slRotItem
  refine (h.prog _).push fun t N hm => ?_
  simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm
  · exact absurd hm.symm (slRotSideNode_ne ops _ _ _ _ t N)
  · exact absurd hm.symm (slRotSideNode_ne ops _ _ _ _ t N)
  all_goals cases hm

theorem detOK_slRotItems (ops : KitFormOps K Kt letters bank Gen) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm},
    DetOK T r₀ rf.1 → DetOK T r₀ (slRotItems ops l rf).1
  | [], _, h => h
  | x :: xs, _, h => detOK_slRotItems ops xs (detOK_slRotItem ops x h)

theorem detOK_slJuxtStep (ops : KitFormOps K Kt letters bank Gen) (f₂ : BVForm) {rf : Record × BVForm}
    (h : DetOK T r₀ rf.1) : DetOK T r₀ (slJuxtStep ops f₂ rf).1 := by
  refine (h.prog _).push fun t N hm => ?_
  simp only [juxtNodes, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm <;> cases hm

theorem detOK_slBoxStep (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) {t₁ : RTree} (N : ℕ)
    {r : Record} (h : DetOK T r₀ r) (ht : t₁ ∈ T) : DetOK T r₀ (slBoxStep ops scale s t₁ N r).1 := by
  refine (h.prog _).push fun t N' hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm
  · cases hm
  · cases hm; exact ht
  · cases hm
  · cases hm

theorem detOK_slBoxOf (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) {t₁ : RTree} (N : ℕ)
    {r : Record} (h : DetOK T r₀ r) (ht : t₁ ∈ T) : DetOK T r₀ (slBoxOf ops scale s t₁ N r).1 := by
  unfold slBoxOf
  split
  · refine h.push fun t N' hm => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm <;> cases hm
  · exact detOK_slBoxStep ops scale s N h ht

theorem detOK_closeStep (k p : ℕ) {rf : Record × BVForm} (h : DetOK T r₀ rf.1) : DetOK T r₀ (closeStep k p rf).1 := by
  refine h.push fun t N hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm <;> cases hm

theorem detOK_cupAtStep (k p : ℕ) {rf : Record × BVForm} (h : DetOK T r₀ rf.1) : DetOK T r₀ (cupAtStep k p rf).1 := by
  refine h.push fun t N hm => ?_
  simp only [cupNodes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm <;> cases hm

theorem detOK_slCupChain (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm},
    DetOK T r₀ rf.1 → DetOK T r₀ (slCupChain ws cs rf).1
  | [], _, h => h
  | (_, k, p, inv) :: rest, rf, h => by
    simp only [slCupChain]
    exact detOK_slCupChain ws rest (detOK_cupAtStep _ _ (h.prog _))

theorem detOK_slStubCloses : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) {rf : Record × BVForm},
    DetOK T r₀ rf.1 → DetOK T r₀ (slStubCloses cs its rf).1
  | [], _, _, h => h
  | (key, p, inv) :: rest, its, rf, h => by
    simp only [slStubCloses]
    exact detOK_slStubCloses rest _ (detOK_closeStep _ _ (h.prog _))

theorem detOK_slCloseItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm},
    DetOK T r₀ rf.1 → DetOK T r₀ (slCloseItems i₀ l rf).1
  | [], _, h => h
  | x :: xs, rf, h => by
    simp only [slCloseItems]
    exact detOK_slCloseItems i₀ xs (detOK_closeStep _ _ (h.prog _))

theorem detached_not_mem_slIdents (t : RTree) (N : ℕ) : ∀ (g : ℕ) (qs : List ℕ), ENode.detached t N ∉ slIdents g qs
  | _, [] => by simp [slIdents]
  | _, [_] => by simp [slIdents]
  | g, q :: q' :: qs => by
    have := detached_not_mem_slIdents t N (g + 1) (q' :: qs)
    simp only [slIdents, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨by simp, this, by simp⟩

theorem detOK_slRegroup (cs : List (ℕ × Bool)) {rf : Record × BVForm} (h : DetOK T r₀ rf.1) :
    DetOK T r₀ (slRegroup cs rf).1 := by
  unfold slRegroup
  split
  · exact h
  · refine (h.prog _).push fun t N hm => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (hm | hm) | hm | hm
    · exact absurd hm (detached_not_mem_slIdents t N _ _)
    · exact absurd hm (detached_not_mem_slIdents t N _ _)
    · cases hm
    · cases hm

theorem detOK_slRegroupOut (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) {rf : Record × BVForm}, DetOK T r₀ rf.1 → DetOK T r₀ (slRegroupOut V cf rf).1
  | none, _, h => h
  | some _, _, h => detOK_slRegroup _ h

theorem detOK_slRetire (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) {t t₀ : RTree} (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    {rf : Record × BVForm} (h : DetOK T r₀ rf.1)
    (ht : t ∈ T) : DetOK T r₀ (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
  unfold slRetire
  dsimp only
  exact detOK_slCloseItems _ _ (detOK_slRotItems ops _ (detOK_slJuxtStep ops _ (rf := (_, rf.2))
    (DetOK.prog (detOK_slRegroupOut V cf (detOK_slCupChain _ _ (detOK_slRegroup _
      (detOK_slBoxOf ops scale s N h ht)))) _)))

/-- **The expressions after the move**: those of the record, and nodes whose detached trees are the closed tree of
the leaf or, in the final digon, of the hub. -/
theorem detOK_shadedLeafOp (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r') :
    DetOK (if r.graph.slFinal d then [r.slLeafTree d, r.slHubTree d] else [r.slLeafTree d]) r r' := by
  set T := if r.graph.slFinal d then [r.slLeafTree d, r.slHubTree d] else [r.slLeafTree d] with hT
  have hu : r.slLeafTree d ∈ T := by rw [hT]; split <;> simp
  have h₀ : DetOK T r ({ r with program := r.slProgram d } : Record) := (DetOK.self r).prog _
  unfold shadedLeafOpAt at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i hfin
      split at h
      · cases h
      · have hh : r.slHubTree d ∈ T := by rw [hT, if_pos hfin]; simp
        cases h
        unfold DetOK
        dsimp only
        exact detOK_slRetire ops scale _ _ _ _ _ _
          (detOK_slRetire ops scale _ _ _ _ _ _ (detOK_slRotItems ops _ (detOK_slRotItems ops _ h₀)) hu) hh
    · cases h
      unfold DetOK
      dsimp only
      exact detOK_slStubCloses _ _ (detOK_slRotItems ops _
        (detOK_slRetire ops scale _ _ _ _ _ _ (detOK_slRotItems ops _ (detOK_slRotItems ops _ h₀)) hu))

end Steps

theorem sl_leafTree_norm (r : Record) (d : ℕ) : ∃ (t : RTree) (s : WordProgram × ℕ), r.slLeafTree d = (t.norm s).1 := by
  unfold Record.slLeafTree
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem sl_hubTree_norm (r : Record) (d : ℕ) : ∃ (t : RTree) (s : WordProgram × ℕ), r.slHubTree d = (t.norm s).1 := by
  unfold Record.slHubTree
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- A tree in normal form with at most `L > 0` leaves has fewer than `4 L` nodes. -/
theorem norm_out_nodes_lt {u : RTree} (hu : ∃ (t : RTree) (s : WordProgram × ℕ), u = (t.norm s).1) {L : ℕ}
    (hL : u.leaves ≤ L) (h1 : 0 < L) : u.nodes < 4 * L := by
  obtain ⟨t, s, rfl⟩ := hu
  rw [RTree.norm_leaves] at hL
  exact norm_nodes_lt t s hL h1

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The shaded doubled leaf keeps the detached trees small.** -/
theorem sl_moveSpecDetached (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) : MoveSpecDetached D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r d hH hA hs r' hop e he t N hE
  obtain ⟨hrun, -, hleaves, hcnt, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -⟩ := hH
  obtain ⟨en, hde⟩ := hden.exists_e
  have hop' : shadedLeafOpAt ops test scale r (r.graph.slDart d) = some r' := hop
  have hA' := (sl_applies_slDart hde hu hA).1
  generalize r.graph.slDart d = d₁ at hop' hA'
  clear hop hA
  have hsh := slShape_of_denotes hde hu hrun hA'
  obtain ⟨es, hex, hT⟩ := detOK_shadedLeafOp ops test scale hop'
  rw [hex] at he
  rcases List.mem_append.mp he with he | he
  · exact hs e he t N hE
  · subst hE
    have hg : 0 < 2 * gsize D x := by
      have := hA'.1
      unfold gsize
      omega
    have ht := hT t N he
    split at ht
    · rename_i hfin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · have := norm_out_nodes_lt (sl_leafTree_norm r d₁) ((sl_leafTree_leaves hsh).trans hleaves) hg
        omega
      · have := norm_out_nodes_lt (sl_hubTree_norm r d₁) ((sl_hubTree_leaves hsh hfin).trans hleaves) hg
        omega
    · simp only [List.mem_singleton] at ht
      subst ht
      have := norm_out_nodes_lt (sl_leafTree_norm r d₁) ((sl_leafTree_leaves hsh).trans hleaves) hg
      omega

end Move

end SymPlGH.Paper.Section14Record
