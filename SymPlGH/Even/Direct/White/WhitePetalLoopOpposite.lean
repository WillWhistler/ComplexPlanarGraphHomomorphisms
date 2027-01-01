module

public import SymPlGH.Even.Direct.White.WhitePetalLoopOld
public import SymPlGH.Even.Direct.OppositeSteps
public import SymPlGH.Even.Direct.OppositePass
public import SymPlGH.Even.Direct.StemOpposite
public import SymPlGH.Even.Direct.ClearFuse

/-!
# The front of the move of a white petal keeps the two ends of the old ribbons

Lemma 14.11. The fusion of the two corners of
the hub into the loop and the bare loop act on physical ports only (`loopFuse_opposite`, `bareLoop_opposite`); so the
loop passage (`PetalConnectHyps.opposite`), the front of the move and the bundled front on a written state
(`tag4WriteLoop_opposite`) keep the two ends, unflagged and flagged, of every ribbon of old letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The loop fusion keeps the two ends of the old ribbons** (Lemma 14.11): it removes only the host ribbon between the
two corners and keeps every other port of the region. -/
theorem loopFuse_opposite (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X : List ℕ)
    (sub : [copyNode T.L (ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₁ a h,cornerNode (T.L.corner s) ℓ₂ h b].Subperm m.2.2) :
    OldOpposite T.oldLetters (T.loopFuse m s ℓ₁ ℓ₂ h a b X) := by
  refine opp.replaceRegion _ _ [h] [] sub (fun q hq hI _ => ?_) (fun e he => absurd he (by simp))
  simp only [List.mem_singleton] at hI
  simp only [copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,List.mem_cons,
    List.mem_map,List.not_mem_nil,or_false] at hq ⊢
  obtain ⟨n,f⟩ := q
  simp only [Prod.mk.injEq] at hq hI ⊢
  rcases hq with ⟨c,hc,e₁,e₂⟩ | (⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ | ⟨e₁,-⟩) | ⟨e₁,e₂⟩ | ⟨e₁,-⟩ | ⟨e₁,e₂⟩
  · exact Or.inl ⟨c,hc.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)),e₁,e₂⟩
  · exact Or.inl ⟨ℓ₁,Or.inl rfl,e₁.symm,e₂.symm⟩
  · exact Or.inr (Or.inr (Or.inl ⟨e₁,e₂⟩))
  · exact absurd e₁ hI
  · exact Or.inr (Or.inl ⟨e₁,e₂⟩)
  · exact absurd e₁ hI
  · exact Or.inr (Or.inr (Or.inr ⟨e₁,e₂⟩))

/-- **The bare loop keeps the two ends of the old ribbons** (Lemma 14.11 with a bare stem): it removes only the leg of
`P_i` and the host ribbon between the two corners and keeps every other port of the region. -/
theorem bareLoop_opposite (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ)
    (X₁ X₂ : List ℕ)
    (sub : [copyNode T.L (ℓ₂ :: (X₁ ++ ℓ₁ :: X₂)),cornerNode (T.L.corner s) ℓ₁ a h,
      cornerNode (T.L.corner s) ℓ₂ h b].Subperm m.2.2) :
    OldOpposite T.oldLetters (T.bareLoop m s ℓ₁ ℓ₂ h a b X₁ X₂) := by
  refine opp.replaceRegion _ _ [ℓ₁,h] [] sub (fun q hq hI _ => ?_) (fun e he => absurd he (by simp))
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hI
  simp only [copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,List.mem_cons,
    List.mem_map,List.not_mem_nil,or_false,List.map_append,List.map_cons] at hq ⊢
  obtain ⟨n,f⟩ := q
  simp only [Prod.mk.injEq] at hq hI ⊢
  rcases hq with (⟨e₁,e₂⟩ | hc | ⟨e₁,-⟩ | hc) | (⟨e₁,-⟩ | ⟨e₁,e₂⟩ | ⟨e₁,-⟩) | ⟨e₁,e₂⟩ | ⟨e₁,-⟩ | ⟨e₁,e₂⟩
  · exact Or.inl (Or.inl ⟨e₁,e₂⟩)
  · exact Or.inl (Or.inr (Or.inl hc))
  · exact absurd e₁ hI.1
  · exact Or.inl (Or.inr (Or.inr hc))
  · exact absurd e₁ hI.1
  · exact Or.inr (Or.inr (Or.inl ⟨e₁,e₂⟩))
  · exact absurd e₁ hI.2
  · exact Or.inr (Or.inl ⟨e₁,e₂⟩)
  · exact absurd e₁ hI.2
  · exact Or.inr (Or.inr (Or.inr ⟨e₁,e₂⟩))

variable {T} in
/-- **The loop passage keeps the two ends of the old ribbons** (Lemma 14.11). -/
theorem PetalConnectHyps.opposite {m : Macro} {s : Bool} {rx : ℕ} {Lx : List StripLink} {ax hx : ℕ}
    {fs : List FringeLeaf} {bx rb : ℕ} {Ob : List ℕ} {Lb : List StripLink} {hb : ℕ} {σ : ℕ → ℕ} {g B B' : ℕ}
    {tb : List (ℕ × ℕ × ℕ)} {Bc Bc' e₀ : ℕ} {X₀ : List MacroVertex}
    (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) := by
  have FA := List.nodup_append.mp H.fresh
  refine H.induction mates (fun a b => OldOpposite T.oldLetters a → OldOpposite T.oldLetters b)
    (fun a b c h₁ h₂ p => h₂ (h₁ p)) ?_ ?_ ?_ ?_ opp
  · intro _ _ _ _ hn' _ _ _ _ o
    exact T.bareLoop_opposite m o s rx rb bx ax hb _ _
      ((List.sublist_append_left _ _).subperm.trans hn'.symm.subperm)
  · intro Y hn _ _ _ _ o
    exact T.passOpt_opposite m H.wf o s σ fs rx Lx ax hx bx g B B' e₀ Y hn H.path H.ndPath H.shapes H.hostsOld H.whx
      (fun x hx' => H.freshOut x (List.mem_append_left _ hx')) FA.1 H.cwx
  · intro m₁ _ X wf₁ hn₁ cw₁ wO₁ BNew B'New BB' empty₁ helen₁ tsne tsFresh ndts o
    exact T.clearOpt_opposite m₁ s rb Ob Lb X Bc Bc' e₀ tb ⟨wf₁,hn₁,H.ndb,cw₁,wO₁,BNew,B'New,BB',empty₁,helen₁,tsne,
      H.tbO,H.tbOut,tsFresh,ndts⟩ o
  · intro m₂ _ Y _ hn₂ _ _ _ _ _ _ _ o
    exact T.loopFuse_opposite m₂ o s _ _ bx _ hb _ ((List.sublist_append_left _ _).subperm.trans hn₂.symm.subperm)

/-- **The bundled front of the move of a petal keeps the two ends of the old ribbons on a written
state** (for Lemma 14.13). -/
theorem tag4WriteLoop_opposite (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.tag4WriteLoop M hostIn legs root stem fringe d base m) := by
  have col := W.coloured
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col W.shored
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨fresh,freshOut,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,wf₁,-,-,-,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub
    (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh freshOut (clearChain_fst base 2 _ 0) rfl
  obtain ⟨-,-,HC⟩ := HF.connect
  obtain ⟨-,wfF,-,nodesF,-,nd,-,-,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W
    d w hub mates base hbase Ob₁ order nb
  -- the hub COPY node read from the root of `P_j`
  set b := M.face (M.rot d) with hb
  have rbIn : root b ∈ legs (M.vertex b) := by
    have p := W.copyLegs (M.vertex b) (col.vertex_mem_reps _ blt)
    exact p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨bB,by simp⟩))
  have cIn : copyNode T.L (legs (M.vertex b)) ∈ m.2.2 :=
    W.nodes.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (col.vertex_mem_reps _ blt))))))
  have o₀ := opp.extendWords (NamesOK.of_wellFormed W.wf) [.empty]
  have o₁ := T.oldOpposite_permCopy (m.extendWords [.empty]) o₀ (legs (M.vertex b))
    (root b :: (rotateAt (root b) (legs (M.vertex b))).tail) (List.singleton_sublist.mpr cIn).subperm
    fun x hx => (perm_cons_rotateAt_tail rbIn).subset hx
  have o₂ := mergeStem_opposite T _ HF.wf _ _ _ _ _ _ HF.hn HF.ndv HF.cwv HF.wav o₁
  have o₃ := HC.opposite mates o₂
  refine T.oldOpposite_bundleChainStep _ (NamesOK.of_wellFormed wfF) o₃ _ _ _ _ _ _
    ((List.sublist_append_left _ _).subperm.trans nodesF.symm.subperm) ?_
  exact (List.nodup_append.mp ((chainYs_outer_inner _).nodup_iff.mp (List.nodup_append.mp nd).2.1)).1

end ReplayTable

end SymPlGH.Record.Direct
