module

public import SymPlGH.Even.Direct.White.WhitePetalLoopOld
public import SymPlGH.Even.Direct.OldBasedSteps
public import SymPlGH.Even.Direct.RenamedPath

/-!
# The front of the move of a white petal keeps the based words of the old ribbons

Lemmas 14.20, 14.11 and 14.23 (Section 14: the moves write whole based words between
junctions). The loop passage (`PetalConnectHyps.oldBased`, through `PetalConnectHyps.induction`): the pass and the
clearing write ribbons reading words of ribbons of the drawing or concatenated words of crossings, and the loop fusion
and the bare loop write no ribbon. So the bundled front on a written state (`tag4WriteLoop_oldBased`) keeps every
ribbon of old letters based at the source one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The ribbons crossed by a stem are ribbons of a drawing reading its strips. -/
theorem linkNodes_crossNames {m : Macro} (wf : m.WellFormed) (s : Bool) (r : ℕ) (links : List StripLink)
    (sub : ∀ v ∈ linkNodes (T.strip s) r links, v ∈ m.2.2) :
    ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst := by
  intro e he
  rw [chainCross_fst] at he
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
  have hx : linkOuter l ∈ links.flatMap (fun l => [l.1,l.2.1]) ++ (linkLegs r links).tail := by
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl,?_⟩)
    rcases linkOuter_mem l with h | h <;> rw [h] <;> simp
  obtain ⟨v,hv,hxv⟩ := List.mem_flatMap.mp (linkNodes_cover (T.strip s) r links _ hx)
  obtain ⟨p,hp,e⟩ := List.mem_map.mp hxv
  rw [← e]
  exact wf.ports v (sub v hv) p hp

variable {T} in
/-- **The loop passage keeps the based words of the old ribbons** (Lemma 14.11). -/
theorem PetalConnectHyps.oldBased {m : Macro} {s : Bool} {rx : ℕ} {Lx : List StripLink} {ax hx : ℕ}
    {fs : List FringeLeaf} {bx rb : ℕ} {Ob : List ℕ} {Lb : List StripLink} {hb : ℕ} {σ : ℕ → ℕ} {g B B' : ℕ}
    {tb : List (ℕ × ℕ × ℕ)} {Bc Bc' e₀ : ℕ} {X₀ : List MacroVertex}
    (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (based : T.OldBased m) :
    T.OldBased (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) := by
  refine H.induction mates (fun a b => T.OldBased a → T.OldBased b) (fun a b c hab hbc h => hbc (hab h)) ?_ ?_ ?_ ?_
    based
  · intro _ _ _ _ _ _ _ _ _ b₀
    exact b₀.replaceRegion _ _ _ [] fun _ hp => absurd hp List.not_mem_nil
  · intro Y hn' _ _ namesX _ b₀
    have portName : ∀ v ∈ cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T),
        ∀ x ∈ v.2.map Prod.fst, x ∈ m.2.1.map Prod.fst := by
      intro v hv x hx'
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx'
      exact H.wf.ports v (hn'.symm.subset (List.mem_append_left _ hv)) p hp
    have inF : ∀ x ∈ fs.flatMap leafRibbons, x ∈ m.2.1.map Prod.fst := by
      intro x hx'
      obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hx'
      obtain ⟨v,hv,hxv⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx')
      exact portName v (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,hv⟩)) x hxv
    refine b₀.passOpt (NamesOK.of_wellFormed H.wf) s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ (fun e he => ?_)
      (namesX _ (List.mem_append_left _ (linkEnd_mem _ _))) (fun e he => ?_)
    · obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
      exact inF e (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he⟩)
    · rcases List.mem_cons.mp he with rfl | he
      · exact portName _ List.mem_cons_self _ (by simp [cornerNode])
      · exact inF e ((pathInternal_sublist fs).subset he)
  · intro m₁ _ X wf₁ hn₁ _ _ _ _ _ _ _ _ _ _ b₁
    have sub : ∀ v ∈ copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb, v ∈ m₁.2.2 := fun v hv =>
      hn₁.symm.subset (List.mem_append_left _ hv)
    have ndL : (linkLegs rb Lb).Nodup := (List.nodup_append.mp (List.nodup_append.mp H.ndb).2.1).1
    rw [linkLegs_eq_cons_tail] at ndL
    refine b₁.clearOpt (NamesOK.of_wellFormed wf₁) s rb Lb tb Bc Bc' e₀
      (wf₁.ports _ (sub _ List.mem_cons_self) (rb,false) (by simp [copyNode]))
      (fun h => (List.nodup_cons.mp ndL).1 ((List.dropLast_sublist _).subset h))
      (T.linkNodes_crossNames wf₁ s rb Lb fun v hv => sub v (List.mem_cons_of_mem _ hv))
  · intro _ _ _ _ _ _ _ _ _ _ _ _ b₂
    exact b₂.replaceRegion _ _ _ [] fun _ hp => absurd hp List.not_mem_nil

/-- **The bundled front of the move of a petal keeps the based words of the old ribbons on a written
state** (Lemmas 14.20, 14.11 and 14.23). -/
theorem tag4WriteLoop_oldBased (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (based : T.OldBased m) :
    T.OldBased (T.tag4WriteLoop M hostIn legs root stem fringe d base m) := by
  obtain ⟨fresh,freshOut,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,-,-,-,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub
    (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh freshOut (clearChain_fst base 2 _ 0) rfl
  obtain ⟨-,-,HC⟩ := HF.connect
  obtain ⟨-,wfF,-,nodesF,-,-,-,-,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d
    w hub mates base hbase Ob₁ order nb
  have b₀ : T.OldBased (m.extendWords [.empty]) := based.extendWords (NamesOK.of_wellFormed W.wf) _
  have b₃ := HC.oldBased mates ((b₀.permCopy _ _).mergeRegion _ _ _)
  set mF := T.tag4WriteSwept M hostIn legs root stem fringe d base m with hmF
  have bF : T.OldBased mF := b₃
  have hF : NamesOK mF := NamesOK.of_wellFormed wfF
  have inCross := T.linkNodes_crossNames wfF (M.shore (M.pair d)) (tag4LoopLeg M legs root stem d base)
    (tag4LoopLinks M hostIn legs root stem fringe d base) fun v hv => nodesF.symm.subset (List.mem_append_left _ hv)
  have bw : T.OldBased (mF.withCross (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) :=
    bF.extendWords hF _
  unfold tag4WriteLoop bundleChainStep
  refine bw.replaceRegion _ _ _ _ fun p hp => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl <;> exact bF.crossAt hF inCross

end ReplayTable

end SymPlGH.Record.Direct
