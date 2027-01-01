module

public import SymPlGH.Even.Direct.Bigon.BigonTag1

/-!
# The non-physical nodes through the writer of the black bigon move

See Section 14. Every region that a
step of the writer of tag 1 replaces consists of physical coupons (COPY, corners, strips, decoders), so the non-physical
nodes of a drawing (the old nodes and the grouping junctions) pass through every step: a region replacement keeps them
and adds the non-physical nodes of the new region, a renaming renames them (`nonPhys_replaceRegion`,
`nonPhys_rename`, `nonPhys_mergeRegion`). The steps of the writer add exactly their grouping junctions: two at a
strip on the empty word, two at the clearing of a stem, two at a corner pass (`nonPhys_insertStrip`,
`nonPhys_clearOpt`, `nonPhys_passOpt`, `nonPhys_sideA`, `nonPhys_sideBX`, `nonPhys_sideBY`, `nonPhys_closeFace`); a
plane slide renames them (`nonPhys_slideAfterPlane`, `nonPhys_slideBeforePlane`). Every step only extends the word
program (`ProgExtends`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The word program of `d'` extends that of `d`. -/
def ProgExtends (d d' : Macro) : Prop := ∃ more : WordProgram, d'.1 = d.1 ++ more

/-- Every program extends itself. -/
theorem ProgExtends.refl (d : Macro) : ProgExtends d d := ⟨[],by simp⟩

/-- Extension of programs is transitive. -/
theorem ProgExtends.trans {d₁ d₂ d₃ : Macro} (h₁ : ProgExtends d₁ d₂) (h₂ : ProgExtends d₂ d₃) :
    ProgExtends d₁ d₃ := by
  obtain ⟨a,ea⟩ := h₁
  obtain ⟨b,eb⟩ := h₂
  exact ⟨a ++ b,by rw [eb,ea,List.append_assoc]⟩

/-- Programs with the same word part extend each other. -/
theorem ProgExtends.of_eq {d d' : Macro} (h : d'.1 = d.1) : ProgExtends d d' := ⟨[],by simp [h]⟩

/-- An extension keeps the old words. -/
theorem ProgExtends.word {d d' : Macro} (h : ProgExtends d d') {a : ℕ} (ha : a < d.1.length) :
    d'.1.word a = d.1.word a := by
  obtain ⟨more,e⟩ := h
  rw [e]; exact WordProgram.word_append _ _ ha

/-- An extension is at least as long. -/
theorem ProgExtends.length_le {d d' : Macro} (h : ProgExtends d d') : d.1.length ≤ d'.1.length := by
  obtain ⟨more,e⟩ := h
  rw [e]; simp

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A node is physical: a coupon of COPY, of a corner, of a strip or of a decoder. -/
def physNode (v : MacroVertex) : Bool :=
  match v.1 with
  | .inl l => T.physicalLabel l
  | .inr _ => false

/-- The non-physical nodes of a list of nodes, in their order. -/
def nonPhys (L : List MacroVertex) : List MacroVertex := L.filter fun v => !T.physNode v

/-- Copy nodes are physical. -/
theorem physNode_copy (legs : List ℕ) : T.physNode (copyNode T.L legs) = true := by
  simp [physNode,copyNode,physicalLabel]

/-- Corner nodes are physical. -/
theorem physNode_corner (s : Bool) (ℓ a b : ℕ) : T.physNode (cornerNode (T.L.corner s) ℓ a b) = true := by
  cases s <;> simp [physNode,cornerNode,physicalLabel,PhysicalLabels.corner]

/-- Strip nodes are physical. -/
theorem physNode_strip (s : Bool) (a b c e : ℕ) : T.physNode (stripNode (T.strip s) a b c e) = true := by
  cases s <;> simp [physNode,stripNode,physicalLabel]

/-- Decoder nodes of the decoders of a side are physical. -/
theorem physNode_decoder (s : Bool) (δ i l : ℕ) (h : δ ∈ T.decoders s) : T.physNode (decoderNode δ i l) = true := by
  cases s <;> simp [physNode,decoderNode,physicalLabel,h]

/-- Bundle nodes are not physical. -/
theorem physNode_bundle (e₀ w B : ℕ) (ξ : List (ℕ × Bool)) : T.physNode (bundleNode e₀ w B ξ) = false := rfl

/-- Unbundle nodes are not physical. -/
theorem physNode_unbundle (e₀ w B' : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool)) :
    T.physNode (unbundleNode e₀ w B' σ ξ) = false := rfl

/-- Renaming a node does not change whether it is physical. -/
theorem physNode_rename (σ : ℕ → ℕ) (v : MacroVertex) : T.physNode (renameNode σ v) = T.physNode v := rfl

/-- The nodes of a link chain are physical. -/
theorem physNode_linkNodes (s : Bool) : ∀ (prev : ℕ) (links : List StripLink), ∀ v ∈ linkNodes (T.strip s) prev links,
    T.physNode v = true
  | _, [], _, h => absurd h List.not_mem_nil
  | prev, (y₁,y₂,next,fr) :: rest, v, h => by
      simp only [linkNodes,List.mem_cons] at h
      rcases h with rfl | h
      · split_ifs <;> exact T.physNode_strip _ _ _ _ _
      · exact physNode_linkNodes s next rest v h

/-- The nodes of a strip chain are physical. -/
theorem physNode_stripChain (s : Bool) : ∀ (y : ℕ) (ts : List (ℕ × ℕ × ℕ)), ∀ v ∈ stripChain (T.strip s) y ts,
    T.physNode v = true
  | _, [], _, h => absurd h List.not_mem_nil
  | y, (o,f,w) :: rest, v, h => by
      change v ∈ stripNode (T.strip s) o y w f :: stripChain (T.strip s) w rest at h
      rcases List.mem_cons.mp h with rfl | h
      · exact T.physNode_strip _ _ _ _ _
      · exact physNode_stripChain s w rest v h

/-- The nodes of a fringe leaf with an admissible decoder are physical. -/
theorem physNode_leaf (f : FringeLeaf) (h : f.decoder ∈ T.decoders f.shore) :
    ∀ v ∈ FringeLeaf.nodes T f, T.physNode v = true := by
  intro v hv
  simp only [FringeLeaf.nodes,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | hv | rfl
  · exact T.physNode_decoder _ _ _ _ h
  · exact T.physNode_linkNodes _ _ _ v hv
  · exact T.physNode_corner _ _ _ _

/-- The nodes of a path of fringe leaves with admissible decoders are physical. -/
theorem physNode_path (fs : List FringeLeaf) (h : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore) :
    ∀ v ∈ fs.flatMap (FringeLeaf.nodes T), T.physNode v = true := by
  intro v hv
  obtain ⟨f,hf,hv⟩ := List.mem_flatMap.mp hv
  exact T.physNode_leaf f (h f hf) v hv

/-- The non-physical nodes of a concatenation are the concatenated non-physical nodes. -/
theorem nonPhys_append (A B : List MacroVertex) : T.nonPhys (A ++ B) = T.nonPhys A ++ T.nonPhys B := by
  simp [nonPhys,List.filter_append]

/-- The empty list has no non-physical nodes. -/
theorem nonPhys_nil : T.nonPhys [] = [] := rfl

/-- A list of physical nodes has no non-physical nodes. -/
theorem nonPhys_of_phys (A : List MacroVertex) (h : ∀ v ∈ A, T.physNode v = true) : T.nonPhys A = [] := by
  unfold nonPhys
  rw [List.filter_eq_nil_iff]
  intro v hv
  simp [h v hv]

/-- Prepending a physical node does not change the non-physical nodes. -/
theorem nonPhys_cons_phys (v : MacroVertex) (A : List MacroVertex) (h : T.physNode v = true) :
    T.nonPhys (v :: A) = T.nonPhys A := by
  simp [nonPhys,List.filter_cons,h]

/-- Prepending a non-physical node prepends it to the non-physical nodes. -/
theorem nonPhys_cons_junction (v : MacroVertex) (A : List MacroVertex) (h : T.physNode v = false) :
    T.nonPhys (v :: A) = v :: T.nonPhys A := by
  simp [nonPhys,List.filter_cons,h]

/-- Erasing a physical node does not change the non-physical nodes. -/
theorem nonPhys_erase (r : MacroVertex) (hr : T.physNode r = true) {inst : BEq MacroVertex}
    [@LawfulBEq MacroVertex inst] :
    ∀ L : List MacroVertex, T.nonPhys (@List.erase MacroVertex inst L r) = T.nonPhys L
  | [] => rfl
  | a :: L => by
      by_cases e : a = r
      · subst e
        rw [@List.erase_cons_head MacroVertex inst _ a L,T.nonPhys_cons_phys _ _ hr]
      · rw [@List.erase_cons_tail MacroVertex inst r a L (by simpa using e)]
        by_cases ha : T.physNode a = true
        · rw [T.nonPhys_cons_phys _ _ ha,T.nonPhys_cons_phys _ _ ha]; exact nonPhys_erase r hr L
        · have ha' : T.physNode a = false := by simpa using ha
          rw [T.nonPhys_cons_junction _ _ ha',T.nonPhys_cons_junction _ _ ha',nonPhys_erase r hr L]

/-- Erasing a list of physical nodes does not change the non-physical nodes. -/
theorem nonPhys_eraseAll : ∀ (R : List MacroVertex), (∀ v ∈ R, T.physNode v = true) →
    ∀ L : List MacroVertex, T.nonPhys (eraseAll L R) = T.nonPhys L
  | [], _, _ => rfl
  | r :: R, h, L => by
      simp only [eraseAll]
      exact (nonPhys_eraseAll R (fun v hv => h v (List.mem_cons_of_mem _ hv)) _).trans
        (@ReplayTable.nonPhys_erase K _ _ T r (h r List.mem_cons_self) instBEqOfDecidableEq _ L)

/-- Taking non-physical nodes commutes with renaming. -/
theorem nonPhys_map_rename (σ : ℕ → ℕ) (L : List MacroVertex) :
    T.nonPhys (L.map (renameNode σ)) = (T.nonPhys L).map (renameNode σ) := by
  unfold nonPhys
  rw [List.filter_map]
  congr 1

/-- **A region of physical coupons keeps the non-physical nodes** and adds those of the new region. -/
theorem nonPhys_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (hR : ∀ v ∈ R, T.physNode v = true) :
    T.nonPhys (m.replaceRegion R R' I fresh).2.2 = T.nonPhys m.2.2 ++ T.nonPhys R' := by
  show T.nonPhys (eraseAll m.2.2 R ++ R') = _
  rw [T.nonPhys_append,T.nonPhys_eraseAll R hR]

/-- Renaming a program renames its non-physical nodes. -/
theorem nonPhys_rename (m : Macro) (σ : ℕ → ℕ) :
    T.nonPhys (m.rename σ).2.2 = (T.nonPhys m.2.2).map (renameNode σ) :=
  T.nonPhys_map_rename σ m.2.2

/-- Merging a region of physical nodes renames the non-physical nodes by the merge renaming. -/
theorem nonPhys_mergeRegion (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ))
    (hR : ∀ v ∈ R, T.physNode v = true) :
    T.nonPhys (m.mergeRegion R I pairs).2.2 = (T.nonPhys m.2.2).map (renameNode (mergeRename pairs)) := by
  show T.nonPhys ((eraseAll m.2.2 R).map (renameNode (mergeRename pairs))) = _
  rw [T.nonPhys_map_rename,T.nonPhys_eraseAll R hR]

/-! ## The steps of the writer -/

/-- Inserting a host copy does not change the non-physical nodes. -/
theorem nonPhys_insertHostCopy (m : Macro) (s : Bool) (r bin bout u : ℕ) :
    T.nonPhys (T.insertHostCopy m (T.L.corner s) r bin bout u).2.2 = T.nonPhys m.2.2 := by
  unfold insertHostCopy
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by
    intro v hv; rw [List.mem_singleton.mp hv]; exact T.physNode_corner _ _ _ _)]
  rw [T.nonPhys_cons_phys _ _ (T.physNode_corner _ _ _ _),T.nonPhys_cons_phys _ _ (T.physNode_copy _),T.nonPhys_nil,
    List.append_nil]

/-- Permuting a copy does not change the non-physical nodes. -/
theorem nonPhys_permCopy (m : Macro) (l l' : List ℕ) : T.nonPhys (T.permCopy m l l').2.2 = T.nonPhys m.2.2 := by
  unfold permCopy
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by intro v hv; rw [List.mem_singleton.mp hv]; exact T.physNode_copy _),
    T.nonPhys_cons_phys _ _ (T.physNode_copy _),T.nonPhys_nil,List.append_nil]

/-- The two junctions of a strip on the empty word. -/
def stripJ (e₀ y y' : ℕ) : List MacroVertex := [bundleNode e₀ e₀ y' [],unbundleNode e₀ e₀ y (fun e => e) []]

/-- Inserting a strip adds exactly its strip junctions to the non-physical nodes. -/
theorem nonPhys_insertStrip (m : Macro) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ) :
    T.nonPhys (T.insertStrip m s ra ra' y y' e₀ others).2.2 = T.nonPhys m.2.2 ++ stripJ e₀ y y' := by
  unfold insertStrip
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by intro v hv; rw [List.mem_singleton.mp hv]; exact T.physNode_copy _)]
  congr 1
  rw [T.nonPhys_cons_phys _ _ (T.physNode_copy _),T.nonPhys_cons_junction _ _ (T.physNode_bundle _ _ _ _),
    T.nonPhys_cons_phys _ _ (T.physNode_strip _ _ _ _ _),T.nonPhys_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),
    T.nonPhys_nil]
  rfl

/-- **The clearing of a stem adds the non-physical nodes of its written nodes** (`clearExtra`): its two grouping
junctions. -/
theorem nonPhys_clearOpt (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) :
    T.nonPhys (T.clearOpt m s root links ts B B' e₀).2.2 =
      T.nonPhys m.2.2 ++ T.nonPhys (T.clearExtra m s links ts B B' e₀) := by
  unfold clearOpt clearExtra
  split_ifs with hl
  · simp [nonPhys]
  · rw [T.nonPhys_permCopy]
    unfold clearStep bundleChainStep
    rw [T.nonPhys_replaceRegion _ _ _ _ _ (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact T.physNode_copy _
      · exact T.physNode_strip _ _ _ _ _)]
    rw [T.nonPhys_cons_phys _ _ (T.physNode_copy _),T.nonPhys_of_phys _ (T.physNode_stripChain _ _ _),List.append_nil]
    rw [T.nonPhys_replaceRegion _ _ _ _ _ (T.physNode_linkNodes _ _ _)]
    rw [show ((T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)).withCross
        (chainCross links)).2.2 = (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)).2.2 from rfl,
      T.nonPhys_permCopy]
    rw [T.nonPhys_cons_junction _ _ (T.physNode_bundle _ _ _ _),T.nonPhys_cons_phys _ _ (T.physNode_strip _ _ _ _ _),
      T.nonPhys_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),T.nonPhys_nil,T.nonPhys_append,
      T.nonPhys_cons_junction _ _ (T.physNode_bundle _ _ _ _),T.nonPhys_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),
      T.nonPhys_nil,T.nonPhys_of_phys _ (T.physNode_stripChain _ _ _),List.append_nil]
    have ha : (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)).address = m.address := by
      funext x
      simp only [Macro.address,T.permCopy_names_eq]
    have hc : (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)).crossAt (chainCross links) =
        m.crossAt (chainCross links) := by
      simp only [Macro.crossAt,ha,T.permCopy_prog]
    rw [hc]

/-- **A corner pass adds the non-physical nodes of its written nodes** (`passExtra`): its two grouping junctions. -/
theorem nonPhys_passOpt (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h g B B' e₀ : ℕ)
    (dec : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore) :
    T.nonPhys (T.passOpt m s σ fs ℓ a b h g B B' e₀).2.2 =
      T.nonPhys m.2.2 ++ T.nonPhys (T.passExtra m σ fs a h B B' e₀) := by
  have leaves : ∀ v ∈ (shiftPath a h (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T), T.physNode v = true := by
    refine T.physNode_path _ ?_
    intro g' hg'
    obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ h fs a g' hg'
    have := dec g₀ hg₀
    rw [eg]; simpa [renameLeaf] using this
  unfold passOpt passExtra
  split_ifs with hf
  · simp [nonPhys]
  · unfold passStep
    rw [T.nonPhys_replaceRegion _ _ _ _ _ (by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_corner _ _ _ _
      · exact T.physNode_path fs dec v hv)]
    congr 1
    unfold bundlePassNodes
    rw [T.nonPhys_append,T.nonPhys_cons_junction _ _ (T.physNode_bundle _ _ _ _),
      T.nonPhys_cons_phys _ _ (T.physNode_strip _ _ _ _ _),T.nonPhys_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),
      T.nonPhys_nil,T.nonPhys_append,T.nonPhys_of_phys _ leaves,
      T.nonPhys_cons_phys _ _ (T.physNode_corner _ _ _ _),T.nonPhys_nil,T.nonPhys_append,
      T.nonPhys_cons_junction _ _ (T.physNode_bundle _ _ _ _),T.nonPhys_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),
      T.nonPhys_nil,T.nonPhys_of_phys _ leaves]
    simp

/-- The non-physical nodes after side step `A` are the old ones, the strip junctions and those of
the clearing. -/
theorem nonPhys_sideA (m : Macro) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink) (base K e₀ : ℕ) :
    T.nonPhys (T.sideA m t ra others La base K e₀).2.2 = T.nonPhys m.2.2 ++
      stripJ e₀ (sweepName base K 1) (sweepName base K 2) ++
      T.nonPhys (T.clearExtra
        (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others) t
        ((sweepName base K 1,sweepName base K 2,ra,false) :: La) (clearChainRev base (K+1) others)
        (sweepName base (K+1) 0) (chainOut (sweepName base (K+1) 0) (clearChainRev base (K+1) others)) e₀) := by
  unfold sideA
  rw [T.nonPhys_clearOpt,T.nonPhys_insertStrip]

/-- The non-physical nodes after side step `BX` are the old ones and those of the clearing. -/
theorem nonPhys_sideBX (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) :
    T.nonPhys (T.sideBX m t ℓ f rest L base K e₀).2.2 = T.nonPhys m.2.2 ++
      T.nonPhys (T.clearExtra (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)) t L
        (clearChainRev base K (ℓ :: rest)) (sweepName base K 0)
        (chainOut (sweepName base K 0) (clearChainRev base K (ℓ :: rest))) e₀) := by
  unfold sideBX
  rw [T.nonPhys_permCopy,T.nonPhys_clearOpt,T.nonPhys_permCopy]

/-- The non-physical nodes after side step `BY` are the old ones and those of the clearing. -/
theorem nonPhys_sideBY (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) :
    T.nonPhys (T.sideBY m t ℓ f rest L base K e₀).2.2 = T.nonPhys m.2.2 ++
      T.nonPhys (T.clearExtra (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))) t L
        (clearChainRev base K (rest ++ [ℓ])) (sweepName base K 0)
        (chainOut (sweepName base K 0) (clearChainRev base K (rest ++ [ℓ]))) e₀) := by
  unfold sideBY
  rw [T.nonPhys_permCopy,T.nonPhys_clearOpt,T.nonPhys_permCopy]

/-- Sliding after a plane renames the non-physical nodes by a transposition. -/
theorem nonPhys_slideAfterPlane (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) (dec : f.decoder ∈ T.decoders f.shore) :
    T.nonPhys (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).2.2 =
      (T.nonPhys m.2.2).map (renameNode (Equiv.swap b₀ bin)) := by
  unfold slideAfterPlane
  rw [T.nonPhys_rename,T.nonPhys_replaceRegion _ _ _ _ _ (by
    intro v hv
    unfold slideAfterOld at hv
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | hv
    · exact T.physNode_copy _
    · exact T.physNode_strip _ _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_leaf f dec v hv)]
  rw [T.nonPhys_of_phys (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others) (by
    intro v hv
    unfold slideNewNodesAfterPlane at hv
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | hv | rfl
    · exact T.physNode_copy _
    · exact T.physNode_strip _ _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_leaf _ (by simpa [slideLeafBefore] using dec) v hv
    · exact T.physNode_corner _ _ _ _),List.append_nil]

/-- Sliding before a plane renames the non-physical nodes by a transposition. -/
theorem nonPhys_slideBeforePlane (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) (dec : f.decoder ∈ T.decoders f.shore) :
    T.nonPhys (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).2.2 =
      (T.nonPhys m.2.2).map (renameNode (Equiv.swap b₀ bout)) := by
  unfold slideBeforePlane
  rw [T.nonPhys_rename,T.nonPhys_replaceRegion _ _ _ _ _ (by
    intro v hv
    unfold slideBeforeOldPlane at hv
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | hv | rfl
    · exact T.physNode_copy _
    · exact T.physNode_strip _ _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_leaf f dec v hv
    · exact T.physNode_corner _ _ _ _)]
  rw [T.nonPhys_of_phys (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others) (by
    intro v hv
    unfold slideNewNodesPlane at hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | rfl | hv
    · exact T.physNode_copy _
    · exact T.physNode_strip _ _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_leaf _ (by simpa [slideLeaf] using dec) v hv),List.append_nil]

/-- Deleting a face does not change the non-physical nodes. -/
theorem nonPhys_deleteFace (m : Macro) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) :
    T.nonPhys (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy).2.2 = T.nonPhys m.2.2 := by
  unfold deleteFace
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by
    intro v hv
    simp only [deleteFaceNodes,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact T.physNode_copy _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_copy _)]
  rw [T.nonPhys_cons_phys _ _ (T.physNode_copy _),T.nonPhys_cons_phys _ _ (T.physNode_copy _),T.nonPhys_nil,
    List.append_nil]

/-- Closing a face adds the non-physical nodes of its clearing. -/
theorem nonPhys_closeFace (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base k e₀ : ℕ) :
    T.nonPhys (T.closeFace m s U V uIn w base k e₀).2.2 = T.nonPhys m.2.2 ++
      T.nonPhys (T.clearExtra m (!s) [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
        (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀) ++
      T.nonPhys (T.clearExtra (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)]
          (clearChain base k (V.others ++ [V.r]) 0) (sweepName base k 0)
          (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀) s
        [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0) (sweepName base (k+1) 0)
        (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀) := by
  unfold closeFace
  rw [T.nonPhys_deleteFace,T.nonPhys_clearOpt,T.nonPhys_clearOpt]

/-- Replacing a region extends the program. -/
theorem progExtends_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) :
    ProgExtends m (m.replaceRegion R R' I fresh) := ProgExtends.of_eq rfl

/-- Adding crossings extends the program. -/
theorem progExtends_withCross (m : Macro) (ξ : List (ℕ × Bool)) : ProgExtends m (m.withCross ξ) := ⟨_,rfl⟩

/-- The optional clearing extends the program. -/
theorem progExtends_clearOpt (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) : ProgExtends m (T.clearOpt m s root links ts B B' e₀) := by
  unfold clearOpt
  split_ifs
  · exact ProgExtends.refl m
  · exact ⟨_,rfl⟩

/-- The optional pass extends the program. -/
theorem progExtends_passOpt (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h g B B' e₀ : ℕ) :
    ProgExtends m (T.passOpt m s σ fs ℓ a b h g B B' e₀) := by
  unfold passOpt
  split_ifs
  · exact ProgExtends.refl m
  · exact (progExtends_withCross m _).trans (ProgExtends.of_eq rfl)

/-- Side step `A` extends the program. -/
theorem progExtends_sideA (m : Macro) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink)
    (base K e₀ : ℕ) : ProgExtends m (T.sideA m t ra others La base K e₀) := by
  unfold sideA clearOpt
  simp only [List.cons_ne_nil,↓reduceIte]
  exact ⟨_,rfl⟩

/-- Side step `BX` extends the program. -/
theorem progExtends_sideBX (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) :
    ProgExtends m (T.sideBX m t ℓ f rest L base K e₀) := by
  unfold sideBX clearOpt
  by_cases hL : L = []
  · simp only [hL,↓reduceIte]; exact ProgExtends.of_eq rfl
  · simp only [hL,↓reduceIte]; exact ⟨_,rfl⟩

/-- Side step `BY` extends the program. -/
theorem progExtends_sideBY (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) :
    ProgExtends m (T.sideBY m t ℓ f rest L base K e₀) := by
  unfold sideBY clearOpt
  by_cases hL : L = []
  · simp only [hL,↓reduceIte]; exact ProgExtends.of_eq rfl
  · simp only [hL,↓reduceIte]; exact ⟨_,rfl⟩

/-- Closing a face extends the program. -/
theorem progExtends_closeFace (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base k e₀ : ℕ) :
    ProgExtends m (T.closeFace m s U V uIn w base k e₀) :=
  ((T.progExtends_clearOpt _ _ _ _ _ _ _ _).trans (T.progExtends_clearOpt _ _ _ _ _ _ _ _)).trans
    (ProgExtends.of_eq rfl)

end ReplayTable

end SymPlGH.Record.Direct
