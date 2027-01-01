module

public import SymPlGH.Even.Direct.Bigon.BigonOldNodes
public import SymPlGH.Even.Direct.Degree.DegreeTwoNodesA

/-!
# The degree-two move of case A is typed and writes junctions on old words

Theorem 14.1 and Lemmas 14.8, 14.23 and 14.34. Every step of the writer
of case A is a typed step (`TypedStep`): the contraction of the stem of `z` (`mergeStem_typed`: its legs are internal
and the identified ribbons carry equal words), the corner pass, the two clearings, the fusion of the two corners, whose
new nodes are coupons, the reordering of the fused COPY node and the renaming (`clearFuse_typed`, `connect_typed`,
`degreeTwo_typed`), the empty word and the relisting of the two COPY nodes (`tag0WriteA_typed`), with the names of the
sweep (`tag0WriteASwept_typed`). Every step writes grouping junctions on old words and words of old and physical
letters, and renames the non-physical nodes by the contraction of the stem of `z` and the final swap of the two legs
(`OldSteps`: `clearFuse_oldSteps`, `connect_oldSteps`, `degreeTwo_oldSteps`, `tag0WriteA_oldSteps`,
`tag0WriteASwept_oldSteps`). Each step reads the hypotheses of its value theorem, through the bundles `ClearFuseHyps`,
`ConnectHyps` and `DegreeTwoHyps` and the theorems that establish them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-! ## Typed steps -/

/-- **The contraction of a stem is a typed step** (Section 14): its legs are internal to its region, and the
identified ribbons carry equal words. -/
theorem mergeStem_typed (R : RouteTyping) (m : Macro) (wf : m.WellFormed) (s : Bool) (r₀ a b : ℕ)
    (links : List StripLink) (X : List MacroVertex) (hn : m.2.2.Perm (T.stemRegion s r₀ a b links ++ X))
    (nd : (a :: b :: (linkLegs r₀ links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ links)
    (wa : macroWord m a = [(T.L.host,false)]) (wb : macroWord m b = [(T.L.host,false)]) :
    TypedStep T R m (m.mergeRegion (T.stemRegion s r₀ a b links) (linkLegs r₀ links) (stemPairs a b links)) := by
  obtain ⟨nd',internal⟩ := T.stemRegion_internal s r₀ a b links nd
  obtain ⟨-,ndP,dis⟩ := List.nodup_append.mp nd'
  refine typedStep_mergeRegion T R m wf _ _ _ ((List.sublist_append_left _ _).subperm.trans hn.symm.subperm)
    internal (fun p hp => ?_) (fun p hp => ⟨fun h => dis _ h _ (List.mem_append_left _ (List.mem_map_of_mem hp)) rfl,
      fun h => (List.nodup_append.mp ndP).2.2 _ (List.mem_map_of_mem hp) _ h rfl⟩) ndP
  simp only [stemPairs,List.mem_cons,List.mem_map] at hp
  rcases hp with rfl | ⟨l,hl,rfl⟩
  · exact wb.trans wa.symm
  · exact (cw.2 l hl).1

/-- **The clearing and fusion of a connection is a typed step** (Section 14): the two clearings, the
fusion of the two COPY nodes and corners, whose new nodes are coupons, the reordering of the fused COPY node and the
renaming. -/
theorem clearFuse_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (rx : ℕ) (Ox : List ℕ)
    (Lx : List StripLink) (cin bx : ℕ) (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ) (X : List MacroVertex)
    (H : T.ClearFuseHyps m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀ X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    TypedStep T R m (T.clearFuse m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀) := by
  obtain ⟨H₁,H₂,hn₃,distinct,apart,-,-,-,-⟩ := T.clearFuse_hyps H mates
  have t₁ := T.typedStep_clearOpt R P m H₁.wf s rx Ox Lx _ H₁.hn H₁.nd H₁.cw Bx Bx' e₀ H₁.BNew H₁.B'New H₁.BB'
    H₁.empty H₁.helen tx H₁.tsOthers H₁.tsOut H₁.tsFresh
  have t₂ := T.typedStep_clearOpt R P (T.clearOpt m s rx Lx tx Bx Bx' e₀) H₂.wf s rx' Ox' Lx' _ H₂.hn H₂.nd H₂.cw By
    By' e₀ H₂.BNew H₂.B'New H₂.BB' H₂.empty H₂.helen tx' H₂.tsOthers H₂.tsOut H₂.tsFresh
  obtain ⟨-,wf₃,-⟩ := T.clearOpt_spec (T.clearOpt m s rx Lx tx Bx Bx' e₀) H₂.wf s rx' Ox' Lx' _ H₂.hn H₂.nd H₂.cw
    H₂.wOthers By By' e₀ H₂.BNew H₂.B'New H₂.BB' H₂.empty H₂.helen mates tx' H₂.tsne H₂.tsOthers H₂.tsOut
    H₂.tsFresh H₂.ndts
  set m₃ := T.clearOpt (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Lx' tx' By By' e₀ with hm₃
  set ℓ := linkEnd rx Lx with hℓ
  set ℓ' := linkEnd rx' Lx' with hℓ'
  set O₁ := clearOthers Lx Ox tx with hO₁
  set O₂ := clearOthers Lx' Ox' tx' with hO₂
  set Rg := [copyNode T.L (ℓ :: O₁),copyNode T.L (ℓ' :: O₂),cornerNode (T.L.corner s) ℓ cin bx,
    cornerNode (T.L.corner s) ℓ' bx hx'] with hRg
  set Rg' := [copyNode T.L (ℓ :: (O₁ ++ O₂)),cornerNode (T.L.corner s) ℓ cin hx'] with hRg'
  set m₄ := m₃.replaceRegion Rg Rg' [ℓ,ℓ',bx] [(ℓ,(m₃.2.1.lookup ℓ).getD 0)] with hm₄
  have t₃ : TypedStep T R m₃ m₄ := typedStep_replaceRegion T R m₃ wf₃ Rg Rg' [ℓ,ℓ',bx]
    [(ℓ,(m₃.2.1.lookup ℓ).getD 0)] ((List.sublist_append_left _ _).subperm.trans hn₃.symm.subperm)
    (T.fuseRegion_count s ℓ ℓ' bx cin hx' O₁ O₂ distinct apart)
    (fun e he _ => by simp only [List.map_cons,List.map_nil,List.mem_singleton] at he; simp [he])
    (fun v hv => by
      simp only [hRg',List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact P.copy _ _
      · exact P.corner _ _ _ _ _)
  have t₄ := T.typedStep_permCopy_any R P m₄ (ℓ :: (O₁ ++ O₂)) (ℓ :: (O₂ ++ O₁))
  have t₅ := typedStep_rename T R (T.permCopy m₄ (ℓ :: (O₁ ++ O₂)) (ℓ :: (O₂ ++ O₁))) (Equiv.swap ℓ ℓ')
    (Equiv.swap ℓ ℓ').injective
  exact t₁.trans T (t₂.trans T (t₃.trans T (t₄.trans T t₅)))

/-- **The host ribbon and the internal ribbons of the path are ribbons of the drawing, distinct from each other and
from the fresh names of the pass** (Section 14): from the hypotheses of the connection. -/
theorem ConnectHyps.passNodup {m : Macro} {s : Bool} {rx : ℕ} {Ox : List ℕ} {Lx : List StripLink} {ax hx : ℕ}
    {fs : List FringeLeaf} {bx rx' : ℕ} {Ox' : List ℕ} {Lx' : List StripLink} {hx' : ℕ} {σ : ℕ → ℕ} {g B B' : ℕ}
    {tx : List (ℕ × ℕ × ℕ)} {Bx Bx' : ℕ} {tx' : List (ℕ × ℕ × ℕ)} {By By' e₀ : ℕ} {X₀ : List MacroVertex}
    (H : T.ConnectHyps m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ X₀) :
    (∀ e ∈ hx :: pathInternal fs, e ∈ m.2.1.map Prod.fst) ∧
      ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs))).Nodup := by
  have FA := List.nodup_append.mp H.fresh
  have ndPass : ((fs.flatMap leafOld).map σ ++ [g,B,B']).Nodup := by
    have := FA.1; simpa only [List.append_assoc] using this
  have sub : (cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans H.hn.symm.subperm
  have inI : ∀ e ∈ hx :: pathInternal fs, e ∈ m.2.1.map Prod.fst := by
    intro x hy
    refine m.portList_mem H.wf sub ?_
    rw [portList_cons]
    rcases List.mem_cons.mp hy with h | h
    · rw [h]; exact List.mem_append_left _ (by simp [cornerNode])
    · refine List.mem_append_right _ ?_
      obtain ⟨f,hf,hr⟩ := List.mem_flatMap.mp ((pathInternal_sublist fs).subset h)
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hr)
      exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩
  refine ⟨inI, ?_⟩
  have e : (fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs)) =
      ((fs.flatMap leafOld).map σ ++ [g,B,B']) ++ (hx :: pathInternal fs) := by simp
  rw [e]
  refine List.nodup_append.mpr ⟨ndPass,?_,fun x hx₁ y hy e' => ?_⟩
  · exact (List.nodup_cons.mp H.ndPath).2.sublist (pathInternal_sublist fs) |>.cons (fun h =>
      (List.nodup_cons.mp H.ndPath).1 ((pathInternal_sublist fs).subset h))
  · exact H.freshOut x (List.mem_append_left _ hx₁) (by rw [e']; exact inI y hy)

/-- **The connection is a typed step** (Section 14): the corner pass, then the clearing and fusion. -/
theorem connect_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (rx : ℕ) (Ox : List ℕ)
    (Lx : List StripLink) (ax hx : ℕ) (fs : List FringeLeaf) (bx : ℕ) (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink)
    (hx' : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ))
    (By By' e₀ : ℕ) (X₀ : List MacroVertex)
    (H : T.ConnectHyps m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    TypedStep T R m
      (T.connectWrite m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀) := by
  obtain ⟨-,-,⟨ℓOld,aOld⟩,HF⟩ := T.connect_clearFuseHyps m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx'
    tx' By By' e₀ X₀ H mates
  obtain ⟨-,ndFresh⟩ := H.passNodup
  have t₁ := T.typedStep_passOpt R P m H.wf s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ _ H.hn H.path H.ndPath
    (fun f hf => (H.shapes f hf).member) ℓOld aOld (fun x hx₁ => H.freshOut x (List.mem_append_left _ hx₁)) ndFresh
    H.empty H.helen
  exact t₁.trans T (T.clearFuse_typed R P (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) s rx Ox
    (passLinks fs Lx g B B') (passIn fs ax hx) bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀
    (X₀ ++ T.passExtra m σ fs ax hx B B' e₀) HF mates)

/-- **The degree-two move is a typed step** (Section 14), when both neighbours keep other edges: the
contraction of the stem of `z`, then the connection. -/
theorem degreeTwo_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (rz : ℕ) (Lz : List StripLink)
    (az bz : ℕ) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ) (fx fz : List FringeLeaf) (bx : ℕ)
    (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ)
    (X₀ : List MacroVertex)
    (H : T.DegreeTwoHyps m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    TypedStep T R m
      (T.degreeTwoWrite m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀) :=
  (T.mergeStem_typed R m H.wf (!s) rz az bz Lz _ H.hn H.ndz H.cwz H.waz H.wbz).trans T
    (T.connect_typed R P (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) s rx
      Ox Lx ax hx (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz))))
      (mergeRename (stemPairs az bz Lz) bx) rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀
      (X₀.map (renameNode (mergeRename (stemPairs az bz Lz))))
      (T.degreeTwo_connectHyps m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By'
        e₀ X₀ H).2 mates)

/-- **The degree-two move on a written state is a typed step** (Section 14), when both neighbours keep other
edges: the empty word, the relisting of the two COPY nodes, then the degree-two move. -/
theorem tag0WriteA_typed (R : RouteTyping) (P : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (z : M.DegreeTwoAt d) (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ))
    (By By' : ℕ)
    (fresh : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      (((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
          (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx')))).Nodup)
    (freshOut : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      ∀ x ∈ ((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
          (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))),
        x ∉ m.2.1.map Prod.fst)
    (txne : tx ≠ [])
    (txO : tx.map (·.1) = (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
      (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail)
    (txOut : chainOut Bx tx = Bx') (txne' : tx' ≠ [])
    (txO' : tx'.map (·.1) =
      (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail)
    (txOut' : chainOut By tx' = By')
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    TypedStep T R m (T.tag0WriteA M hostIn legs root stem fringe d σ g B B' tx Bx Bx' tx' By By' m) := by
  obtain ⟨sZ,sPath,sX,sX',sPhys,sYs,sFixed,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨shZ,shX',shAt⟩ := z.shores W.coloured W.shored
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  obtain ⟨-,-,-,-,-,-,X₀,H⟩ := T.tag0WriteA_degreeTwoHyps M m W.wf hostIn legs physical old root stem fringe
    W.nodes W.phys W.ends W.copyLegs W.paths W.chains W.leaves W.hostWord hostIn' W.hostOutWord W.coloured d z shZ shX'
    shAt (z.vertices W.coloured) σ g B B' tx Bx Bx' tx' By By' sZ sPath sX sX' sPhys sYs sFixed fresh freshOut txne
    txO txOut txne' txO' txOut'
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set m₀ := m.extendWords [.empty] with hm₀
  have t₀ := typedStep_extendWords T R m W.wf [.empty]
  have t₁ := T.typedStep_permCopy_any R P m₀ (legs (M.vertex dx))
    (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail)
  have t₂ := T.typedStep_permCopy_any R P (T.permCopy m₀ (legs (M.vertex dx))
      (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail)) (legs (M.vertex dx'))
    (root dx' :: (rotateAt (root dx') (legs (M.vertex dx'))).tail)
  exact t₀.trans T (t₁.trans T (t₂.trans T (T.degreeTwo_typed R P _ (M.shore dx) (root dz) (stem dz) (hostIn dz)
    (hostName (M.name dz)) (root dx) ((rotateAt (root dx) (legs (M.vertex dx))).tail) (stem dx) (hostIn dx)
    (hostName (M.name dx)) (fringe dx) (fringe dz) (hostIn dx') (root dx')
    ((rotateAt (root dx') (legs (M.vertex dx'))).tail) (stem dx') (hostName (M.name dx')) σ g B B' tx Bx Bx' tx' By
    By' m.1.length X₀ H mates)))

/-- **The writer of case A with the names of the sweep is a typed step** (Section 14): on a written state whose
COPY nodes at `x` and `x'` have other legs, when the base is above every ribbon of the drawing. -/
theorem tag0WriteASwept_typed (R : RouteTyping) (P : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (z : M.DegreeTwoAt d) (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    TypedStep T R m (T.tag0WriteASwept M hostIn legs root stem fringe d b m) := by
  obtain ⟨fresh,freshOut,ne,ne'⟩ := T.tag0WriteASwept_fresh M m hostIn legs physical old root stem fringe W d z h₁ h₂
    b hb
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set Ox := (rotateAt (root dx) (legs (M.vertex dx))).tail with hOx
  set Ox' := (rotateAt (root dx') (legs (M.vertex dx'))).tail with hOx'
  exact T.tag0WriteA_typed R P M m hostIn legs physical old root stem fringe W d z
    (tag0Rename M hostIn stem fringe d b) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0)
    (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
    (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) fresh freshOut ne (clearChain_fst b 2 Ox 0) rfl ne'
    (clearChain_fst b 3 Ox' 0) rfl mates

/-! ## Junctions on old words -/

/-- **The clearing and fusion of a connection write junctions on old words** (Section 14): the two
clearings bundle chains of old words; the fusion and the reordering of the COPY node touch coupons only, and the
renaming swaps the two legs. -/
theorem clearFuse_oldSteps (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (s : Bool) (rx : ℕ)
    (Ox : List ℕ) (Lx : List StripLink) (cin bx : ℕ) (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ) (X : List MacroVertex)
    (H : T.ClearFuseHyps m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀ X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.OldSteps ws e₀ (Equiv.swap (linkEnd rx Lx) (linkEnd rx' Lx')) m
      (T.clearFuse m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀) := by
  obtain ⟨H₁,H₂,-,-,-,-,-,-,-⟩ := T.clearFuse_hyps H mates
  have o₁ := T.oldSteps_clearOpt ws m pre (NamesOK.of_wellFormed H.wf) (lt_of_le_of_lt (Nat.zero_le _) H.helen) s rx
    Lx tx Bx Bx' e₀ (chainCross_old H.cwx)
  have o₂ := T.oldSteps_clearOpt ws (T.clearOpt m s rx Lx tx Bx Bx' e₀) (o₁.pre T pre) (NamesOK.of_wellFormed H₂.wf)
    (lt_of_le_of_lt (Nat.zero_le _) H₂.helen) s rx' Lx' tx' By By' e₀ (chainCross_old H₂.cw)
  set m₃ := T.clearOpt (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Lx' tx' By By' e₀ with hm₃
  set ℓ := linkEnd rx Lx with hℓ
  set ℓ' := linkEnd rx' Lx' with hℓ'
  set O₁ := clearOthers Lx Ox tx with hO₁
  set O₂ := clearOthers Lx' Ox' tx' with hO₂
  set Rg := [copyNode T.L (ℓ :: O₁),copyNode T.L (ℓ' :: O₂),cornerNode (T.L.corner s) ℓ cin bx,
    cornerNode (T.L.corner s) ℓ' bx hx'] with hRg
  set Rg' := [copyNode T.L (ℓ :: (O₁ ++ O₂)),cornerNode (T.L.corner s) ℓ cin hx'] with hRg'
  set m₄ := m₃.replaceRegion Rg Rg' [ℓ,ℓ',bx] [(ℓ,(m₃.2.1.lookup ℓ).getD 0)] with hm₄
  have physR : ∀ v ∈ Rg, T.physNode v = true := by
    intro v hv
    simp only [hRg,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact T.physNode_copy _
    · exact T.physNode_copy _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_corner _ _ _ _
  have physR' : ∀ v ∈ Rg', T.physNode v = true := by
    intro v hv
    simp only [hRg',List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact T.physNode_copy _
    · exact T.physNode_corner _ _ _ _
  have o₃ : T.OldSteps ws e₀ (fun x => x) m₃ m₄ :=
    OldSteps.of_adds T (AddsOldJunctions.of_eq T [] (by
      rw [hm₄,T.nonPhys_replaceRegion m₃ Rg Rg' _ _ physR,T.nonPhys_of_phys Rg' physR'])
      fun _ hv => absurd hv List.not_mem_nil) rfl
  have o₄ := T.oldSteps_permCopy ws e₀ m₄ (ℓ :: (O₁ ++ O₂)) (ℓ :: (O₂ ++ O₁))
  have o₅ : T.OldSteps ws e₀ (Equiv.swap ℓ ℓ') (T.permCopy m₄ (ℓ :: (O₁ ++ O₂)) (ℓ :: (O₂ ++ O₁)))
      ((T.permCopy m₄ (ℓ :: (O₁ ++ O₂)) (ℓ :: (O₂ ++ O₁))).rename (Equiv.swap ℓ ℓ')) :=
    OldSteps.of_adds T (AddsOldJunctions.of_rename T (T.nonPhys_rename _ _)) rfl
  exact o₁.trans T (o₂.trans T (o₃.trans T (o₄.trans T o₅)))

/-- **The connection writes junctions on old words** (Section 14): the corner pass bundles the old ribbons
of the path, then the clearing and fusion. -/
theorem connect_oldSteps (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (s : Bool) (rx : ℕ)
    (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ) (fs : List FringeLeaf) (bx : ℕ) (rx' : ℕ) (Ox' : List ℕ)
    (Lx' : List StripLink) (hx' : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ)
    (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ) (X₀ : List MacroVertex)
    (H : T.ConnectHyps m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.OldSteps ws e₀ (Equiv.swap (linkEnd rx (passLinks fs Lx g B B')) (linkEnd rx' Lx')) m
      (T.connectWrite m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀) := by
  obtain ⟨-,-,-,HF⟩ := T.connect_clearFuseHyps m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By'
    e₀ X₀ H mates
  have o₁ := T.oldSteps_passOpt ws m pre (NamesOK.of_wellFormed H.wf) (lt_of_le_of_lt (Nat.zero_le _) H.helen) s σ fs
    (linkEnd rx Lx) ax bx hx g B B' e₀ (fun f hf => (H.shapes f hf).member) (T.leafOld_old (macroWord m) fs H.shapes)
  exact o₁.trans T (T.clearFuse_oldSteps ws (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) (o₁.pre T pre) s
    rx Ox (passLinks fs Lx g B B') (passIn fs ax hx) bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀
    (X₀ ++ T.passExtra m σ fs ax hx B B' e₀) HF mates)

/-- **The degree-two move writes junctions on old words** (Section 14), when both neighbours keep other edges:
the contraction of the stem of `z` renames the non-physical nodes by its identification, then the connection. -/
theorem degreeTwo_oldSteps (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (s : Bool) (rz : ℕ)
    (Lz : List StripLink) (az bz : ℕ) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ)
    (fx fz : List FringeLeaf) (bx : ℕ) (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ)
    (X₀ : List MacroVertex)
    (H : T.DegreeTwoHyps m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.OldSteps ws e₀ (Equiv.swap (linkEnd rx (passLinks (fx ++ fz.map (FringeLeaf.renameAll
        (mergeRename (stemPairs az bz Lz)))) Lx g B B')) (linkEnd rx' Lx') ∘ mergeRename (stemPairs az bz Lz)) m
      (T.degreeTwoWrite m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀) := by
  have physR : ∀ v ∈ T.stemRegion (!s) rz az bz Lz, T.physNode v = true := by
    intro v hv
    simp only [stemRegion,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact T.physNode_copy _
    · exact T.physNode_linkNodes (!s) rz Lz v hv
    · exact T.physNode_corner _ _ _ _
  have o₁ := T.oldSteps_mergeRegion ws e₀ m (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz) physR
  exact o₁.trans T (T.connect_oldSteps ws
    (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) (o₁.pre T pre) s rx Ox Lx ax
    hx (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))) (mergeRename (stemPairs az bz Lz) bx)
    rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ (X₀.map (renameNode (mergeRename (stemPairs az bz Lz))))
    (T.degreeTwo_connectHyps m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀
      X₀ H).2 mates)

/-- **The degree-two move on a written state writes junctions on old words** (for Lemma 14.13), when
both neighbours keep
other edges: over the word program of the state, from its length on, the empty word and the relisting of the two COPY
nodes write none, then the degree-two move. -/
theorem tag0WriteA_oldSteps (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' : ℕ)
    (fresh : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      (((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
          (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx')))).Nodup)
    (freshOut : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      ∀ x ∈ ((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
          (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))),
        x ∉ m.2.1.map Prod.fst)
    (txne : tx ≠ [])
    (txO : tx.map (·.1) = (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
      (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail)
    (txOut : chainOut Bx tx = Bx') (txne' : tx' ≠ [])
    (txO' : tx'.map (·.1) =
      (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail)
    (txOut' : chainOut By tx' = By')
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let dz := M.degreeTwoBlack d
    let dx := M.pair (M.rot dz)
    let dx' := M.face dz
    let ρ := mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz))
    T.OldSteps m.1 m.1.length (Equiv.swap (linkEnd (root dx) (passLinks (fringe dx ++ (fringe dz).map
        (FringeLeaf.renameAll ρ)) (stem dx) g B B')) (linkEnd (root dx') (stem dx')) ∘ ρ) m
      (T.tag0WriteA M hostIn legs root stem fringe d σ g B B' tx Bx Bx' tx' By By' m) := by
  dsimp only
  obtain ⟨sZ,sPath,sX,sX',sPhys,sYs,sFixed,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨shZ,shX',shAt⟩ := z.shores W.coloured W.shored
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  obtain ⟨-,-,-,-,-,-,X₀,H⟩ := T.tag0WriteA_degreeTwoHyps M m W.wf hostIn legs physical old root stem fringe
    W.nodes W.phys W.ends W.copyLegs W.paths W.chains W.leaves W.hostWord hostIn' W.hostOutWord W.coloured d z shZ shX'
    shAt (z.vertices W.coloured) σ g B B' tx Bx Bx' tx' By By' sZ sPath sX sX' sPhys sYs sFixed fresh freshOut txne
    txO txOut txne' txO' txOut'
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set m₀ := m.extendWords [.empty] with hm₀
  have o₀ := T.oldSteps_extendWords m.1 m.1.length m
  have o₁ := T.oldSteps_permCopy m.1 m.1.length m₀ (legs (M.vertex dx))
    (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail)
  have o₂ := T.oldSteps_permCopy m.1 m.1.length (T.permCopy m₀ (legs (M.vertex dx))
      (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail)) (legs (M.vertex dx'))
    (root dx' :: (rotateAt (root dx') (legs (M.vertex dx'))).tail)
  have pre₂ := (o₀.trans T (o₁.trans T o₂)).pre T ⟨[],(List.append_nil _).symm⟩
  exact o₀.trans T (o₁.trans T (o₂.trans T (T.degreeTwo_oldSteps m.1 _ pre₂ (M.shore dx) (root dz) (stem dz)
    (hostIn dz) (hostName (M.name dz)) (root dx) ((rotateAt (root dx) (legs (M.vertex dx))).tail) (stem dx)
    (hostIn dx) (hostName (M.name dx)) (fringe dx) (fringe dz) (hostIn dx') (root dx')
    ((rotateAt (root dx') (legs (M.vertex dx'))).tail) (stem dx') (hostName (M.name dx')) σ g B B' tx Bx Bx' tx' By
    By' m.1.length X₀ H mates)))

/-- **The writer of case A with the names of the sweep writes junctions on old words** (for Lemma 14.13): the
non-physical nodes after the move are those before, renamed by the contraction of the stem of `z` and the swap of the
leg of the corner of `x` after the pass with the leg of `x'`, and grouping junctions on old words; the words appended to
the program have old and physical letters. -/
theorem tag0WriteASwept_oldSteps (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    T.OldSteps m.1 m.1.length (Equiv.swap (tag0LegA M hostIn root stem fringe d b)
        (linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d)))) ∘
      mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
        (stem (M.degreeTwoBlack d)))) m (T.tag0WriteASwept M hostIn legs root stem fringe d b m) := by
  obtain ⟨fresh,freshOut,ne,ne'⟩ := T.tag0WriteASwept_fresh M m hostIn legs physical old root stem fringe W d z h₁ h₂
    b hb
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set Ox := (rotateAt (root dx) (legs (M.vertex dx))).tail with hOx
  set Ox' := (rotateAt (root dx') (legs (M.vertex dx'))).tail with hOx'
  exact T.tag0WriteA_oldSteps M m hostIn legs physical old root stem fringe W d z
    (tag0Rename M hostIn stem fringe d b) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0)
    (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
    (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) fresh freshOut ne (clearChain_fst b 2 Ox 0) rfl ne'
    (clearChain_fst b 3 Ox' 0) rfl mates

end ReplayTable

end SymPlGH.Record.Direct
