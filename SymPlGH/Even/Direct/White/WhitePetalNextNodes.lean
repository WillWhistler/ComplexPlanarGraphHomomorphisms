module

public import SymPlGH.Even.Direct.White.WhitePetalNextLayout

/-!
# The nodes after the move of a white leaf petal

See Lemma 14.11. The interior of the petal before the gather, `Oold`, consists of
old nodes of the bundled drawing: the old nodes renamed by the contraction of the stem of the leaf and the junctions of
the move split into `Oold` and the rest `Oout`. Then the nodes after the fold are the nodes of the live map after the
cut (`tag4WriteFold_layout`): the corners of the survivors (the corner `P_j` reading the host ribbon after the corner of
the decoder), the COPY nodes (the hub COPY node without the loop), the physical material (with the leaf of the decoder
at the dart before `pair d`) and the old nodes `Oout` with the interior reading the outer ribbon of the loop strip. With
no vacuum gathered the same holds after the loop leaves (`tag4WriteClear_layout`), the corner `P_j` reading the host
ribbon read by the fused corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The nodes outside the region of the hub split into the material away from the move, the physical nodes of the loop
passage, the interior before the gather and the rest of the old nodes. -/
theorem tag4Outer_split (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d base : ℕ) (w : M.WhitePetalAt d)
    (Oold Oout : List MacroVertex)
    (split : (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d))))) ++ T.tag4Junctions M hostIn legs root stem fringe d base m).Perm (Oold ++ Oout)) :
    (T.tag4LoopOuter M hostIn legs root stem fringe old d base m).Perm
      (Oold ++ (T.petalRestPhys M hostIn legs root stem fringe d ++ T.tag4LoopPhysical M hostIn legs root stem fringe d base ++
        Oout)) := by
  have outer := T.tag4LoopOuter_perm M hostIn legs root stem fringe old d base m
  rw [T.tag4Rest_fix M m hostIn legs physical old root stem fringe W d w] at outer
  refine outer.trans ?_
  rw [List.perm_iff_count]; intro v
  have c := split.count_eq v
  simp only [List.count_append] at c ⊢
  omega

/-- **The nodes after the fold of a white petal** (Lemma 14.11): when the interior before the gather consists of old
nodes of the bundled drawing, the nodes of the folded drawing are the corners of the live map after the cut (the corner
`P_j` reading the host ribbon `h` after the corner of the decoder), the COPY nodes, the physical material with the leaf
of the decoder, and the old nodes outside the petal with the interior reading the outer ribbon of the loop strip. -/
theorem tag4WriteFold_layout (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (X : T.FoldedExtraction) (ω r : ℕ) (IO : List ℕ) (Oold O Z : List MacroVertex) (mG : Macro) (sc : Kˣ)
    (G : T.PetalGather R (T.tag4WriteLoop M hostIn legs root stem fringe d base m) mG (M.shore (M.pair d)) X ω
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) r (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base) IO Oold O Z
      (crossWord (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m))
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) base sc)
    (Oout : List MacroVertex)
    (split : (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d))))) ++ T.tag4Junctions M hostIn legs root stem fringe d base m).Perm (Oold ++ Oout))
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG).2.2.Perm
      (M'.corners T.L (hostIn4 M hostIn d (sweepName base 5 2)) ++ M'.copies T.L (legs4 M legs root stem d base) ++
        ([] : List (List ℕ)).map (copyNode T.L) ++
        T.physical4 M M' hostIn legs root stem fringe d base
          [T.vacLeaf X (M.shore (M.pair d)) ω r (sweepName base 5 1) (tag4LoopIn M hostIn stem fringe d)
            (sweepName base 5 2)] ++
        (Oout ++ O.map (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))))) := by
  obtain ⟨-,-,-,-,nodesF,-⟩ := T.tag4WriteFold_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates
    base hbase Ob₁ order nb X ω r IO Oold O Z mG sc G
  have region := T.tag4WriteLoop_region R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb
  have outerZ : (T.tag4LoopOuter M hostIn legs root stem fringe old d base m).Perm (Oold ++ Z) := by
    have h := region.symm.trans G.before
    rw [List.append_assoc] at h
    exact (List.perm_append_left_iff _).mp h
  have Zp : Z.Perm (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base ++ Oout) :=
    (List.perm_append_left_iff Oold).mp (outerZ.symm.trans
      (T.tag4Outer_split M m hostIn legs physical old root stem fringe W d base w Oold Oout split))
  have col := W.coloured
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,sb,-⟩ := w.facts col W.shored
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have cor := T.corners4_perm M M' col W.shored hostIn d w hub step (sweepName base 5 2)
  have cop := T.copies4_perm M M' col col' W.shored legs root stem d base w hub step
  have phy := T.physical4_perm M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order step
    [T.vacLeaf X (M.shore (M.pair d)) ω r (sweepName base 5 1) (tag4LoopIn M hostIn stem fringe d) (sweepName base 5 2)]
  rw [sb] at cor
  rw [List.flatMap_append,T.shifted4_nodes,List.flatMap_singleton,T.vacLeaf_nodes] at phy
  unfold foldOut at nodesF
  rw [W.ends _ bB,List.append_nil] at nodesF
  refine nodesF.trans ?_
  unfold petalRestPhys tag4LoopPhysical petalLoopPhysical at Zp
  rw [List.perm_iff_count]; intro v
  have c₁ := Zp.count_eq v
  have c₂ := cor.count_eq v
  have c₃ := cop.count_eq v
  have c₄ := phy.count_eq v
  simp only [List.count_append,List.count_cons,List.count_nil,List.map_nil] at c₁ c₂ c₃ c₄ ⊢
  omega

/-- **The nodes after the loop around a transparent interior leaves** (Section 14): when the interior consists
of old nodes of the bundled drawing, the nodes after the move are the corners of the live map after the cut (the corner
`P_j` reading the host ribbon read by the fused corner), the COPY nodes, the physical material and the old nodes outside
the petal with the interior reading the outer ribbon of the loop strip. -/
theorem tag4WriteClear_layout (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (IO : List ℕ) (O Z : List MacroVertex)
    (C : T.PetalClearInterior (T.tag4WriteLoop M hostIn legs root stem fringe d base m) (M.shore (M.pair d))
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (tag4OtherLegs M legs root stem d base) IO O Z
      (crossWord (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m))
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))))
    (Oout : List MacroVertex)
    (split : (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d))))) ++ T.tag4Junctions M hostIn legs root stem fringe d base m).Perm (O ++ Oout))
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (T.tag4WriteClear M hostIn legs root stem fringe d base IO O m).2.2.Perm
      (M'.corners T.L (hostIn4 M hostIn d (tag4LoopIn M hostIn stem fringe d)) ++
        M'.copies T.L (legs4 M legs root stem d base) ++ ([] : List (List ℕ)).map (copyNode T.L) ++
        T.physical4 M M' hostIn legs root stem fringe d base [] ++
        (Oout ++ O.map (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))))) := by
  obtain ⟨-,-,-,-,nodesC,-⟩ := T.tag4WriteClear_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates
    base hbase Ob₁ order nb IO O Z C
  have region := T.tag4WriteLoop_region R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb
  have outerO := T.tag4Outer_split M m hostIn legs physical old root stem fringe W d base w O Oout split
  have col := W.coloured
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,sb,-⟩ := w.facts col W.shored
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have cor := T.corners4_perm M M' col W.shored hostIn d w hub step (tag4LoopIn M hostIn stem fringe d)
  have cop := T.copies4_perm M M' col col' W.shored legs root stem d base w hub step
  have phy := T.physical4_perm M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order step []
  rw [sb] at cor
  rw [List.append_nil,T.shifted4_nodes] at phy
  unfold clearOut at nodesC
  rw [List.append_nil] at nodesC
  have hn := C.hn
  unfold clearRegion at hn
  have e := W.ends _ bB
  rw [e] at nodesC region hn
  refine nodesC.trans ?_
  unfold petalRestPhys tag4LoopPhysical petalLoopPhysical at outerO
  rw [List.perm_iff_count]; intro v
  have c₀ := (region.symm.trans hn).count_eq v
  have c₁ := outerO.count_eq v
  have c₂ := cor.count_eq v
  have c₃ := cop.count_eq v
  have c₄ := phy.count_eq v
  simp only [List.count_append,List.count_cons,List.count_nil,List.map_nil] at c₀ c₁ c₂ c₃ c₄ ⊢
  omega

end ReplayTable

end SymPlGH.Record.Direct
