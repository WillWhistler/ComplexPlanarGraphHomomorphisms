module

public import SymPlGH.Even.Direct.Bigon.BigonPrepareState
public import SymPlGH.Even.Direct.Bigon.BigonTrack

/-!
# The two identity COPY nodes through the preparation

See Lemma 14.9. The two-leg COPY nodes written at step `0` of the black bigon move,
through which the two bare corners read their fresh host ribbons, are kept by every later step of the preparation: no
region of a later step contains them (`tag1Prepare_identity`). In the state of the sweep that the preparation reaches
they are among the other nodes (`tag1Prepare_identityX`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- A member of `l` outside `R` survives erasing `R`. -/
theorem mem_eraseAll_keep {α : Type} [DecidableEq α] {v : α} :
    ∀ (l R : List α), v ∈ l → v ∉ R → v ∈ eraseAll l R
  | _, [], h, _ => h
  | l, r :: rs, h, out => by
      simp only [eraseAll]
      refine mem_eraseAll_keep _ rs ?_ (fun h' => out (List.mem_cons_of_mem _ h'))
      exact (List.mem_erase_of_ne (fun e => out (by rw [e]; exact List.mem_cons_self))).mpr h

/-- Replacing a region keeps the nodes outside the region. -/
theorem Macro.replaceRegion_keepNode (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (v : MacroVertex) (hv : v ∈ m.2.2) (hR : v ∉ R) : v ∈ (m.replaceRegion R R' I fresh).2.2 :=
  List.mem_append_left _ (mem_eraseAll_keep _ _ hv hR)

/-- Every node of a link chain has four ports. -/
theorem linkNodes_length (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink), ∀ w ∈ linkNodes label prev links,
    w.2.length = 4
  | _, [], _, h => absurd h List.not_mem_nil
  | prev, (y₁,y₂,next,fr) :: rest, w, h => by
      simp only [linkNodes,List.mem_cons] at h
      rcases h with rfl | h
      · split_ifs <;> rfl
      · exact linkNodes_length label next rest w h

/-- Nodes with a different number of ports from a two-port node differ from it. -/
theorem two_ne_of_length {v w : MacroVertex} (two : v.2.length = 2) (hw : w.2.length ≠ 2) : v ≠ w :=
  fun e => hw (e ▸ two)

/-- A two-port copy node has two ports. -/
theorem copyNode_two_length (L : PhysicalLabels) (a u : ℕ) : (copyNode L [a,u]).2.length = 2 := rfl

/-- A two-leg COPY node differs from a COPY node whose second leg is another ribbon. -/
theorem copyNode_two_ne (L : PhysicalLabels) (a u x y : ℕ) (rest : List ℕ) (h : y ≠ u) :
    copyNode L [a,u] ≠ copyNode L (x :: y :: rest) := by
  intro e
  have e2 := congrArg (fun w : MacroVertex => w.2.map Prod.fst) e
  simp only [copyNode,List.map_cons,List.map_map,Function.comp_def,List.cons.injEq] at e2
  exact h e2.2.1.symm

/-- A two-leg COPY node differs from a COPY node without its second leg. -/
theorem copyNode_ne_of_not_mem (L : PhysicalLabels) (a u : ℕ) (l : List ℕ) (h : u ∉ l) :
    copyNode L [a,u] ≠ copyNode L l := by
  intro e
  have hu : (u,false) ∈ (copyNode L [a,u]).2 := by simp [copyNode]
  rw [e] at hu
  simp only [copyNode,List.mem_map,Prod.mk.injEq,and_true] at hu
  obtain ⟨x,hx,rfl⟩ := hu
  exact h hx

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Inserting a host copy keeps the old nodes. -/
theorem insertHostCopy_keepNode (m : Macro) (label r bin bout u : ℕ) (v : MacroVertex) (hv : v ∈ m.2.2)
    (two : v.2.length = 2) : v ∈ (T.insertHostCopy m label r bin bout u).2.2 :=
  Macro.replaceRegion_keepNode m _ _ _ _ v hv (by
    simp only [List.mem_singleton]; exact two_ne_of_length two (by simp [cornerNode]))

/-- Inserting a host copy adds its new copy node. -/
theorem insertHostCopy_newNode (m : Macro) (label r bin bout u : ℕ) :
    copyNode T.L [bin,u] ∈ (T.insertHostCopy m label r bin bout u).2.2 :=
  List.mem_append_right _ (by simp)

/-- Permuting a copy keeps every node other than the permuted copy. -/
theorem permCopy_keepNode (m : Macro) (l l' : List ℕ) (v : MacroVertex) (hv : v ∈ m.2.2) (h : v ≠ copyNode T.L l) :
    v ∈ (T.permCopy m l l').2.2 :=
  Macro.replaceRegion_keepNode m _ _ _ _ v hv (by simp only [List.mem_singleton]; exact h)

/-- The optional pass keeps every node outside the passed fringe leaves. -/
theorem passOpt_keepNode (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h g B B' e₀ : ℕ)
    (v : MacroVertex) (hv : v ∈ m.2.2) (two : v.2.length = 2) (hf : v ∉ fs.flatMap (FringeLeaf.nodes T)) :
    v ∈ (T.passOpt m s σ fs ℓ a b h g B B' e₀).2.2 := by
  unfold passOpt
  split_ifs
  · exact hv
  · refine Macro.replaceRegion_keepNode _ _ _ _ _ v hv ?_
    intro h'
    rcases List.mem_cons.mp h' with h' | h'
    · exact two_ne_of_length two (by simp [cornerNode]) h'
    · exact hf h'

/-- Inserting a strip keeps every node other than the replaced copy. -/
theorem insertStrip_keepNode (m : Macro) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ) (v : MacroVertex)
    (hv : v ∈ m.2.2) (h : v ≠ copyNode T.L (ra :: others)) : v ∈ (T.insertStrip m s ra ra' y y' e₀ others).2.2 :=
  Macro.replaceRegion_keepNode m _ _ _ _ v hv (by simp only [List.mem_singleton]; exact h)

/-- A node of two ports outside the COPY node read from the root, read in the reversed order, and the new COPY node,
is kept by the clearing of a stem. -/
theorem clearOpt_keepNode (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) (v : MacroVertex) (hv : v ∈ m.2.2) (two : v.2.length = 2)
    (h₁ : v ≠ copyNode T.L (root :: ts.map (·.1))) (h₂ : v ≠ copyNode T.L (root :: (ts.map (·.1)).reverse))
    (h₃ : v ≠ copyNode T.L (linkEnd root links :: (ts.map (·.2.1)).reverse)) :
    v ∈ (T.clearOpt m s root links ts B B' e₀).2.2 := by
  unfold clearOpt
  split_ifs
  · exact hv
  · refine T.permCopy_keepNode _ _ _ v ?_ h₃
    refine Macro.replaceRegion_keepNode _ _ _ _ _ v ?_ ?_
    · exact Macro.replaceRegion_keepNode _ _ _ _ _ v (T.permCopy_keepNode m _ _ v hv h₁) fun h' =>
        absurd (two.symm.trans (linkNodes_length _ root links v h')) (by decide)
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      refine ⟨?_,two_ne_of_length two (by simp [stripNode])⟩
      rw [revChain_fst]; exact h₂

/-- A two-leg COPY node whose second leg is a ribbon of no leg of the endpoint and of no name of the steps `K` and
`K + 1` is kept by the first half of the preparation of an endpoint. -/
theorem sideA_keepCopy (m : Macro) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink) (base K e₀ a u : ℕ)
    (hv : copyNode T.L [a,u] ∈ m.2.2) (hu : u ∉ ra :: others) (hK : ∀ j, u ≠ sweepName base K j)
    (hK' : ∀ j, u ≠ sweepName base (K+1) j) (hL : u ≠ linkEnd ra La) :
    copyNode T.L [a,u] ∈ (T.sideA m t ra others La base K e₀).2.2 := by
  have hO : ∀ x ∈ others, u ≠ x := fun x hx h => hu (h ▸ List.mem_cons_of_mem _ hx)
  unfold sideA
  refine T.clearOpt_keepNode _ _ _ _ _ _ _ _ _ (T.insertStrip_keepNode m t ra _ _ _ e₀ _ _ hv
    (copyNode_ne_of_not_mem _ _ _ _ hu)) rfl ?_ ?_ ?_ <;> refine copyNode_ne_of_not_mem _ _ _ _ ?_
  · rw [clearChainRev_fst]
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hK 0 h
    · exact hO u h rfl
  · rw [clearChainRev_fst]
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hK 0 h
    · exact hO u (List.mem_reverse.mp h) rfl
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact hL h
    · rw [List.mem_reverse,clearChainRev_new,List.mem_reverse] at h
      obtain ⟨j,-,e⟩ := (clearChain_fresh base (K+1) others.reverse 0).2 u (List.mem_append_left _ h)
      exact hK' j e

/-- The names of a chain of the step `K` are names of the step `K`. -/
theorem clearChainRev_new_mem {base K : ℕ} {os : List ℕ} {x : ℕ} (hx : x ∈ (clearChainRev base K os).map (·.2.1)) :
    ∃ j, x = sweepName base K j := by
  rw [clearChainRev_new,List.mem_reverse] at hx
  obtain ⟨j,-,e⟩ := (clearChain_fresh base K os.reverse 0).2 x (List.mem_append_left _ hx)
  exact ⟨j,e⟩

/-- A two-leg COPY node whose second leg is a ribbon of no leg of the endpoint and of no name of the step `K` is kept by
the second half of the preparation of the endpoint `x`. -/
theorem sideBX_keepCopy (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ a u : ℕ)
    (hv : copyNode T.L [a,u] ∈ m.2.2) (hu : u ∉ ℓ :: f :: rest) (hK : ∀ j, u ≠ sweepName base K j)
    (hL : u ≠ linkEnd f L) :
    copyNode T.L [a,u] ∈ (T.sideBX m t ℓ f rest L base K e₀).2.2 := by
  have hR : ∀ x ∈ rest, u ≠ x := fun x hx h => hu (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  have hℓ : u ≠ ℓ := fun h => hu (h ▸ List.mem_cons_self)
  have hf : u ≠ f := fun h => hu (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have newK : u ∉ (clearChainRev base K (ℓ :: rest)).map (·.2.1) := fun h => by
    obtain ⟨j,e⟩ := clearChainRev_new_mem h
    exact hK j e
  have h₀ : u ∉ ℓ :: (rest ++ [f]) := by
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false,not_or]
    exact ⟨hℓ,fun h => hR u h rfl,hf⟩
  unfold sideBX
  refine T.permCopy_keepNode _ _ _ _ ?_ (copyNode_ne_of_not_mem _ _ _ _ ?_)
  · refine T.clearOpt_keepNode _ _ _ _ _ _ _ _ _ (T.permCopy_keepNode m _ _ _ hv
      (copyNode_ne_of_not_mem _ _ _ _ h₀)) rfl ?_ ?_ ?_ <;> refine copyNode_ne_of_not_mem _ _ _ _ ?_
    · rw [clearChainRev_fst]
      simp only [List.mem_cons,not_or]
      exact ⟨hf,hℓ,fun h => hR u h rfl⟩
    · rw [clearChainRev_fst]
      simp only [List.mem_cons,List.mem_reverse,not_or]
      exact ⟨hf,hℓ,fun h => hR u h rfl⟩
    · simp only [List.mem_cons,List.mem_reverse,not_or]
      exact ⟨hL,newK⟩
  · simp only [List.mem_cons,not_or]
    exact ⟨hL,newK⟩

/-- A two-leg COPY node whose second leg is a ribbon of no leg of the endpoint and of no name of the step `K` is kept by
the second half of the preparation of the endpoint `y`. -/
theorem sideBY_keepCopy (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ a u : ℕ)
    (hv : copyNode T.L [a,u] ∈ m.2.2) (hu : u ∉ ℓ :: f :: rest) (hK : ∀ j, u ≠ sweepName base K j)
    (hL : u ≠ linkEnd f L) :
    copyNode T.L [a,u] ∈ (T.sideBY m t ℓ f rest L base K e₀).2.2 := by
  have hR : ∀ x ∈ rest, u ≠ x := fun x hx h => hu (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  have hℓ : u ≠ ℓ := fun h => hu (h ▸ List.mem_cons_self)
  have hf : u ≠ f := fun h => hu (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have newK : u ∉ (clearChainRev base K (rest ++ [ℓ])).map (·.2.1) := fun h => by
    obtain ⟨j,e⟩ := clearChainRev_new_mem h
    exact hK j e
  unfold sideBY
  refine T.permCopy_keepNode _ _ _ _ ?_ (copyNode_ne_of_not_mem _ _ _ _ ?_)
  · refine T.clearOpt_keepNode _ _ _ _ _ _ _ _ _ (T.permCopy_keepNode m _ _ _ hv
      (copyNode_ne_of_not_mem _ _ _ _ hu)) rfl ?_ ?_ ?_ <;> refine copyNode_ne_of_not_mem _ _ _ _ ?_
    · rw [clearChainRev_fst]
      simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false,not_or]
      exact ⟨hf,fun h => hR u h rfl,hℓ⟩
    · rw [clearChainRev_fst]
      simp only [List.mem_cons,List.mem_reverse,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false,not_or]
      exact ⟨hf,fun h => hR u h rfl,hℓ⟩
    · simp only [List.mem_cons,List.mem_reverse,not_or]
      exact ⟨hL,newK⟩
  · simp only [List.mem_cons,not_or]
    exact ⟨hL,newK⟩

/-- **The two identity COPY nodes through the preparation** (Lemma 14.9): the COPY nodes on `hostIn bx` and
`sweepName b 0 3` and on `hostIn ay` and `sweepName b 0 4`, written at step `0`, are nodes of the prepared
drawing. -/
theorem tag1Prepare_identity (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) :
    copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),sweepName b 0 3] ∈
        (T.tag1Prepare M hostIn legs root stem fringe d b m).2.2 ∧
      copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4] ∈
        (T.tag1Prepare M hostIn legs root stem fringe d b m).2.2 := by
  obtain ⟨nd4,inB,vbx,vby,vde,fe,se,sbx,sby,vx,vy⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have byB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have below : ∀ x ∈ m.2.1.map Prod.fst, x < b := hb
  have oldNe : ∀ x ∈ m.2.1.map Prod.fst, ∀ j, x ≠ sweepName b 0 j := fun x hx j h => by
    have := below x hx; have := sweepName_ge b 0 j; omega
  have rootD : root d ∈ m.2.1.map Prod.fst := W.copy_leg_names vx _ (W.root_mem dB)
  have rootE : root (M.face d) ∈ m.2.1.map Prod.fst := W.copy_leg_names vy _ (W.root_mem eB)
  have rootBx : root (M.rotBefore (M.pair (M.face d))) ∈ m.2.1.map Prod.fst :=
    W.copy_leg_names vx _ (vbx ▸ W.root_mem bxB)
  have rootAy : root (M.rot (M.rot (M.face d))) ∈ m.2.1.map Prod.fst :=
    W.copy_leg_names vy _ (vby ▸ W.root_mem byB)
  have osxIn : ∀ x ∈ tag1OthersX M legs root d, x ∈ m.2.1.map Prod.fst := fun x hx =>
    W.copy_leg_names vx _ ((rotateAt_perm _ _).subset (List.tail_subset _ (List.dropLast_subset _ hx)))
  have osyIn : ∀ x ∈ tag1OthersY M legs root d, x ∈ m.2.1.map Prod.fst := fun x hx =>
    W.copy_leg_names vy _ ((rotateAt_perm _ _).subset (List.drop_subset _ _ hx))
  have endE : linkEnd (root (M.face d)) (stem (M.face d)) ∈ m.2.1.map Prod.fst :=
    W.stemNames eB _ (List.mem_append_left _ (linkEnd_mem _ _))
  have endBx : linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) ∈
      m.2.1.map Prod.fst := W.stemNames bxB _ (List.mem_append_left _ (linkEnd_mem _ _))
  have endAy : linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ∈ m.2.1.map Prod.fst :=
    W.stemNames byB _ (List.mem_append_left _ (linkEnd_mem _ _))
  have endD : ∀ j, j ≠ 0 → linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2)) ≠ sweepName b 0 j := fun j hj => by
    unfold passLinks
    split_ifs
    · exact oldNe _ (W.stemNames dB _ (List.mem_append_left _ (linkEnd_mem _ _))) j
    · rw [linkEnd_append_single]; intro h; exact hj (sweepName_injective b h).2.symm
  -- the nodes of the written drawing differ from the identity nodes
  have fromM : ∀ (a j : ℕ), ∀ w ∈ m.2.2, w ≠ copyNode T.L [a,sweepName b 0 j] := fun a j w hw e => by
    have := W.wf.ports w hw (sweepName b 0 j,false) (by rw [e]; simp [copyNode])
    exact oldNe _ this j rfl
  have fd : ∀ (a j : ℕ), ∀ w ∈ (fringe d).flatMap (FringeLeaf.nodes T), w ≠ copyNode T.L [a,sweepName b 0 j] :=
    fun a j w hw => fromM a j w (W.nodeIn dB w (List.mem_append_right _ hw))
  have cv : ∀ v ∈ M.vertexReps, copyNode T.L (legs v) ∈ m.2.2 := fun v hv => W.nodes.symm.subset (by
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem hv)))))
  set m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner (M.shore d)) (legName (M.name (M.rotBefore
    (M.pair (M.face d))))) (hostIn (M.rotBefore (M.pair (M.face d)))) (hostName (M.name (M.rotBefore (M.pair
      (M.face d))))) (sweepName b 0 3) with hm₁
  set m₂ := T.insertHostCopy m₁ (T.L.corner (M.shore (M.face d))) (legName (M.name (M.rot (M.rot (M.face d)))))
    (hostIn (M.rot (M.rot (M.face d)))) (hostName (M.name (M.rot (M.rot (M.face d))))) (sweepName b 0 4)
    with hm₂
  -- the node of one bare corner through the steps after its insertion
  have through : ∀ (a j : ℕ), j ≠ 0 → copyNode T.L [a,sweepName b 0 j] ∈ m₂.2.2 →
      copyNode T.L [a,sweepName b 0 j] ∈ (T.tag1Prepare M hostIn legs root stem fringe d b m).2.2 := by
    intro a j j0 hv
    have notOld : ∀ x ∈ m.2.1.map Prod.fst, sweepName b 0 j ≠ x := fun x hx h => oldNe x hx j h.symm
    have kne : ∀ k, k ≠ 0 → ∀ j', sweepName b 0 j ≠ sweepName b k j' := fun k hk j' h =>
      hk (sweepName_injective b h).1.symm
    have chainNe : ∀ k, k ≠ 0 → ∀ (os : List ℕ) (i : ℕ),
        sweepName b 0 j ∉ ((clearChain b k os i).map (·.2.1)).reverse := fun k hk os i h => by
      obtain ⟨j',-,e⟩ := (clearChain_fresh b k os i).2 _ (List.mem_append_left _ (List.mem_reverse.mp h))
      exact kne k hk j' e
    have two := copyNode_two_length T.L a (sweepName b 0 j)
    unfold tag1Prepare
    dsimp only
    refine T.sideBY_keepCopy _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ (kne 6 (by omega)) (notOld _ endAy)
    · refine T.sideA_keepCopy _ _ _ _ _ _ _ _ _ _ ?_ ?_ (kne 4 (by omega)) (kne 5 (by omega)) (notOld _ endE)
      · refine T.sideBX_keepCopy _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ (kne 3 (by omega)) (notOld _ endBx)
        · refine T.sideA_keepCopy _ _ _ _ _ _ _ _ _ _ ?_ ?_ (kne 1 (by omega)) (kne 2 (by omega)) (endD j j0).symm
          · refine T.passOpt_keepNode _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ two (fun h' => fd a j _ h' rfl)
            exact T.permCopy_keepNode _ _ _ _ (T.permCopy_keepNode _ _ _ _ hv (fromM a j _ (cv _ vx)).symm)
              (fromM a j _ (cv _ vy)).symm
          · intro h
            rcases List.mem_cons.mp h with h | h
            · exact notOld _ rootD h
            · rcases List.mem_append.mp h with h | h
              · exact notOld _ (osxIn _ h) rfl
              · exact notOld _ rootBx (List.mem_singleton.mp h)
        · intro h
          rcases List.mem_cons.mp h with h | h
          · exact endD j j0 h.symm
          · rcases List.mem_cons.mp h with h | h
            · exact kne 2 (by omega) 1 h
            · exact chainNe 2 (by omega) _ _ h
      · intro h
        rcases List.mem_cons.mp h with h | h
        · exact notOld _ rootE h
        · rcases List.mem_cons.mp h with h | h
          · exact notOld _ rootAy h
          · exact notOld _ (osyIn _ h) rfl
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact notOld _ endE h
      · rcases List.mem_cons.mp h with h | h
        · exact kne 5 (by omega) _ h
        · exact chainNe 5 (by omega) _ _ h
  have in₁ : copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),sweepName b 0 3] ∈ m₂.2.2 :=
    T.insertHostCopy_keepNode _ _ _ _ _ _ _ (T.insertHostCopy_newNode _ _ _ _ _ _) rfl
  have in₂ : copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4] ∈ m₂.2.2 :=
    T.insertHostCopy_newNode _ _ _ _ _ _
  exact ⟨through _ 3 (by omega) in₁,through _ 4 (by omega) in₂⟩

/-- **A two-leg COPY node on a fresh host ribbon of a bare corner is among the other nodes** of a state of the
sweep. -/
theorem SweepState.copy_mem {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) (a u : ℕ)
    (hu : u = U.bin ∨ u = V.bin) (hv : copyNode T.L [a,u] ∈ m.2.2) : copyNode T.L [a,u] ∈ X := by
  have nd := St.nd
  have two := copyNode_two_length T.L a u
  have hU : U.r ≠ u := by
    rcases hu with rfl | rfl
    · have := nodup_of_count_le nd (l' := [U.r,U.bin]) fun x => by
        simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
      simpa using this
    · have := nodup_of_count_le nd (l' := [U.r,V.bin]) fun x => by
        simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
      simpa using this
  have hV : V.r ≠ u := by
    rcases hu with rfl | rfl
    · have := nodup_of_count_le nd (l' := [V.r,U.bin]) fun x => by
        simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
      simpa using this
    · have := nodup_of_count_le nd (l' := [V.r,V.bin]) fun x => by
        simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
      simpa using this
  have uLeaf : u ∉ fs.flatMap leafRibbons := by
    intro h
    rcases hu with rfl | rfl
    · exact List.disjoint_of_nodup_append nd (by simp [sideNames]) (List.mem_cons_of_mem _ h)
    · exact List.disjoint_of_nodup_append nd (by simp [sideNames]) (List.mem_cons_of_mem _ h)
  have uSide : u ∈ sideNames U V uIn ++ (uOut :: fs.flatMap leafRibbons) := by
    rcases hu with rfl | rfl <;> simp [sideNames]
  have hVn : V.n ≠ u := by
    rcases hu with rfl | rfl
    · have := nodup_of_count_le nd (l' := [V.n,U.bin]) fun x => by
        simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
      simpa using this
    · have := nodup_of_count_le nd (l' := [V.n,V.bin]) fun x => by
        simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
      simpa using this
  have hVcopy : u ∉ V.n :: (V.others ++ [V.r]) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hVn h.symm
    · rcases List.mem_append.mp h with h | h
      · exact St.others u (List.mem_append_right _ h) uSide
      · exact hV (List.mem_singleton.mp h).symm
  rcases List.mem_append.mp (St.nodes.subset hv) with h | h
  · exfalso
    simp only [sideNodes,sideNodesV,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with ((h | h | h | h) | (h | h | h | h)) | h
    · exact copyNode_two_ne T.L a u _ _ _ hU h
    · exact two_ne_of_length two (by simp [stripNode]) h
    · exact two_ne_of_length two (by simp [cornerNode]) h
    · exact two_ne_of_length two (by simp [cornerNode]) h
    · exact copyNode_ne_of_not_mem T.L a u _ hVcopy h
    · exact two_ne_of_length two (by simp [stripNode]) h
    · exact two_ne_of_length two (by simp [cornerNode]) h
    · exact two_ne_of_length two (by simp [cornerNode]) h
    · obtain ⟨f,hf,hw⟩ := List.mem_flatMap.mp h
      simp only [FringeLeaf.nodes,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hw
      rcases hw with hw | hw | hw
      · have e2 := congrArg (fun w : MacroVertex => w.2.map Prod.fst) hw
        simp only [copyNode,decoderNode,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
          List.cons.injEq] at e2
        exact uLeaf (List.mem_flatMap.mpr ⟨f,hf,by rw [e2.2.1]; simp [leafRibbons,head_mem_linkLegs]⟩)
      · exact absurd (two.symm.trans (linkNodes_length _ _ _ _ hw)) (by decide)
      · exact two_ne_of_length two (by simp [cornerNode]) hw
  · exact h

/-- **The two identity COPY nodes are among the other nodes of the state of the sweep** that the preparation
reaches (Lemma 14.9). -/
theorem tag1Prepare_identityX (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (X : List MacroVertex)
    (St : T.SweepState (T.tag1Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
      (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),sweepName b 0 3] ∈ X ∧
      copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4] ∈ X := by
  obtain ⟨h₁,h₂⟩ := T.tag1Prepare_identity M m hostIn legs physical old root stem fringe W d bb b hb
  exact ⟨St.copy_mem T _ _ (Or.inr rfl) h₁,St.copy_mem T _ _ (Or.inl rfl) h₂⟩

end ReplayTable

end SymPlGH.Record.Direct
