module

public import SymPlGH.Even.Direct.Leaf.LeafFaceCut
public import SymPlGH.Even.Direct.Bigon.BigonTag1Faces

/-!
# The face assignment of the black leaf petal

See Section 14. The black darts at the hub of a black leaf
petal, read in the rotation from `e = face d`, are `e`, the bare corner `ay` and the darts `midY` of the other legs
(`HubDarts`). The three clearings at the hub are chains at the hub (`HubDarts.chains`): the corner of `e` onto `ay` and
`midY` (the first clearing at step 5 and the clearing that closes the face at `tag2StepY`), and the bare corner `ay`
onto `midY` and `e` (step 6). Before the cut an old ribbon of the drawing that is no host ribbon keeps its face, every
other ribbon is read on the face of `pair d` (`ReplayTable.tag1Face₀`), and the three clearings place their wires on
the faces given by the clearings (`tag2Face₁`, one layer per clearing); the layers do not meet
(`tag2Face₁_off`). After the cut every ribbon is read through `LiveMap.leafRep` (`ReplayTable.tag2Face`): the white face
through `pair d`, `rot d = pair e` and `rot e` is read on the face of `rot e`, and every other face keeps its darts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The black darts at the hub of a black leaf petal, in the rotation** (Lemma 14.9): from `e = face d`, the bare
corner `ay = rot (rot e)` and the darts `midY` of the other legs. -/
structure HubDarts (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (d : ℕ) (midY : List ℕ) : Prop where
  ndY : (M.face d :: M.rot (M.rot (M.face d)) :: midY).Nodup
  folY : ∀ i ∈ M.face d :: M.rot (M.rot (M.face d)) :: midY,
    (M.face d :: M.rot (M.rot (M.face d)) :: midY).formPerm i = M.rot (M.rot i)
  memY : ∀ k, k ∈ M.face d :: M.rot (M.rot (M.face d)) :: midY ↔
    k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face d)
  othersY : tag1OthersY M legs root d = midY.map root

section Layers

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ) (midY : List ℕ)

/-- The layer of the clearing at the hub that closes the face. -/
def tag2FaceCY (r : ℕ → ℕ) : ℕ → ℕ :=
  clearedFace M r (tag1RootCY M legs root stem d b) (M.face d) (sweepName b (tag2StepY M hostIn fringe d b) 0)
    (clearChain b (tag2StepY M hostIn fringe d b)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
    (M.rot (M.rot (M.face d)) :: midY)

/-- **The face assignment of the black leaf petal before the cut** (Section 14): the three clearings at the hub
place their wires on the faces given by the clearings. -/
def tag2Face₁ (r : ℕ → ℕ) : ℕ → ℕ :=
  tag1FaceAY M legs root d b midY (tag1FaceBY M legs root stem d b midY
    (tag2FaceCY M hostIn legs root stem fringe d b midY r))

end Layers

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The face assignment after the black leaf petal** (Section 14): the assignment before the cut, read after
the cut through `leafRep`. -/
def tag2Face (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (rf : ℕ → ℕ) (d b : ℕ) (midY : List ℕ) (x : ℕ) : ℕ :=
  (dartCrosswalk M.count (M.vertexErased d)).idxOf
    (M.leafRep d (tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) x))

end ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M M' : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- The black darts at the hub of a black leaf petal in the rotation, from a written state. -/
theorem WrittenData.hub_darts (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    ∃ midY : List ℕ, HubDarts M legs root d midY := by
  obtain ⟨midY,ndY,folY,memY,-,oy⟩ := W.tag2_rotY bl hub
  exact ⟨midY,ndY,folY,memY,oy⟩

/-- The old legs of the clearing of the bare corner at the hub, read at the darts `midY` and `e`. -/
theorem HubDarts.roots_by (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    {midY : List ℕ} (D : HubDarts M legs root d midY) :
    (midY ++ [M.face d]).map (tag1RootBY M legs root stem d b) =
      tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))] := by
  obtain ⟨ndAY,-,-⟩ := T.tag2_nds M m hostIn legs physical old root stem fringe W d bl hub b hb
  have emid : M.face d ∉ midY := fun h => (List.nodup_cons.mp D.ndY).1 (List.mem_cons_of_mem _ h)
  rw [List.map_append,← tag1ChainAY_legs M legs root d b ndAY,D.othersY,List.map_map]
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    simp only [tag1RootBY,Function.comp_apply,show k ≠ M.face d from fun h => emid (h ▸ hk),↓reduceIte]
  · simp [tag1RootBY]

/-- The old legs of the clearing at the hub that closes the face, read at the darts `ay` and `midY`. -/
theorem HubDarts.roots_cy (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    {midY : List ℕ} (D : HubDarts M legs root d midY) :
    (M.rot (M.rot (M.face d)) :: midY).map (tag1RootCY M legs root stem d b) =
      (tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others := by
  obtain ⟨ndAY,ndBY,-⟩ := T.tag2_nds M m hostIn legs physical old root stem fringe W d bl hub b hb
  have aymid : M.rot (M.rot (M.face d)) ∉ midY := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp D.ndY).2).1 h
  rw [List.map_cons,← tag1ChainBY_legs M legs root stem d b ndBY,← tag1ChainAY_legs M legs root d b ndAY,
    D.othersY,List.map_map,List.map_map]
  refine congrArg₂ List.cons (ite_eq_left rfl) (List.map_congr_left fun k hk => ?_)
  simp only [tag1RootCY,Function.comp_apply,
    show k ≠ M.rot (M.rot (M.face d)) from fun h => aymid (h ▸ hk),↓reduceIte]

/-- **The three clearings at the hub of a black leaf petal as chains at the hub** (Section 14). -/
theorem HubDarts.chains (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    {midY : List ℕ} (D : HubDarts M legs root d midY) (K : ℕ) :
    ChainAt M root (M.face d) (sweepName b 5 0)
        (clearChainRev b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d))
        (M.rot (M.rot (M.face d)) :: midY) ∧
      ChainAt M (tag1RootBY M legs root stem d b) (M.rot (M.rot (M.face d))) (sweepName b 6 0)
        (clearChainRev b 6 (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))]))
        (midY ++ [M.face d]) ∧
      ChainAt M (tag1RootCY M legs root stem d b) (M.face d) (sweepName b K 0)
        (clearChain b K ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
        (M.rot (M.rot (M.face d)) :: midY) := by
  obtain ⟨ndAY,ndBY,ndCY⟩ := T.tag2_nds M m hostIn legs physical old root stem fringe W d bl hub b hb
  have rBY := D.roots_by W bl hub b hb (stem := stem)
  have rCY := D.roots_cy W bl hub b hb (stem := stem)
  have inY : ∀ k ∈ M.face d :: M.rot (M.rot (M.face d)) :: midY, k ∈ M.blackDarts :=
    fun k hk => ((D.memY k).mp hk).1
  have cycY : (M.rot (M.rot (M.face d)) :: (midY ++ [M.face d])).Nodup ∧
      ∀ i ∈ M.rot (M.rot (M.face d)) :: (midY ++ [M.face d]),
        (M.rot (M.rot (M.face d)) :: (midY ++ [M.face d])).formPerm i = M.rot (M.rot i) :=
    formPerm_rotate_cons D.ndY D.folY
  have rAY : (M.rot (M.rot (M.face d)) :: midY).map root =
      root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d := by rw [D.othersY]; rfl
  have nd₄ : (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d).Nodup := by
    have := List.nodup_reverse.mpr ndAY
    rwa [List.reverse_append,List.reverse_reverse] at this
  have nd₅ : (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))]).Nodup := by
    have := List.nodup_reverse.mpr ndBY
    rwa [List.reverse_cons,List.reverse_reverse] at this
  have inj : ∀ {f : ℕ → ℕ} {ds : List ℕ}, (ds.map f).Nodup → ∀ a ∈ ds, ∀ c ∈ ds, f a = f c → a = c :=
    fun h a ha c hc e => List.inj_on_of_nodup_map h ha hc e
  refine ⟨⟨inY _ List.mem_cons_self,fun k hk => inY k (List.mem_cons_of_mem _ hk),
      formPerm_adj D.ndY D.folY,formPerm_last D.folY,inj (by rw [rAY]; exact nd₄),
      (List.nodup_cons.mp D.ndY).2,by rw [clearChainRev_fst,rAY],clearChainRev_ndOuts b 5 _⟩,
    ⟨inY _ (List.mem_cons_of_mem _ List.mem_cons_self),fun k hk => inY k (by
        rcases List.mem_append.mp hk with h | h
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        · rw [List.mem_singleton.mp h]; exact List.mem_cons_self),formPerm_adj cycY.1 cycY.2,
      formPerm_last cycY.2,inj (by rw [rBY]; exact nd₅),(List.nodup_cons.mp cycY.1).2,
      by rw [clearChainRev_fst,rBY],clearChainRev_ndOuts b 6 _⟩,
    ⟨inY _ List.mem_cons_self,fun k hk => inY k (List.mem_cons_of_mem _ hk),
      formPerm_adj D.ndY D.folY,formPerm_last D.folY,inj (by rw [rCY]; exact ndCY),
      (List.nodup_cons.mp D.ndY).2,by rw [clearChain_fst,rCY],clearChain_ndOuts b _ _⟩⟩

/-- The step of the clearing that closes the face at the hub follows the sweep. -/
theorem tag2StepY_ge (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (d b : ℕ) :
    8 + 2 * (tag1Interval M hostIn fringe d b).length ≤ tag2StepY M hostIn fringe d b := by
  unfold tag2StepY; split_ifs <;> omega

/-! ## The layers do not meet -/

section Values

variable (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (bl : M.BlackLeafAt d)
  (hub : M.rot (M.rot (M.face d)) ≠ M.face d) {b : ℕ} (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) {midY : List ℕ}
  (D : HubDarts M legs root d midY) (r rf : ℕ → ℕ)
include W bl hub hb D

/-- **Every name other than a wire of the three clearings at the hub keeps its face through the layers**: a name below
the base, of a step without clearing, or with an odd slot. -/
theorem tag2Face₁_off (x : ℕ) (hx : x < b ∨ ∃ K' j, x = sweepName b K' j ∧
      ((K' ≠ 5 ∧ K' ≠ 6 ∧ K' ≠ tag2StepY M hostIn fringe d b) ∨ j % 2 = 1)) :
    tag2Face₁ M hostIn legs root stem fringe d b midY r x = r x := by
  obtain ⟨cAY,cBY,cCY⟩ := D.chains W bl hub b hb (tag2StepY M hostIn fringe d b)
  have col := W.coloured
  have nw : ∀ K₀, (K₀ = 5 ∨ K₀ = 6 ∨ K₀ = tag2StepY M hostIn fringe d b) →
      x < b ∨ ∃ K' j, x = sweepName b K' j ∧ (K' ≠ K₀ ∨ j % 2 = 1) := by
    intro K₀ hK
    rcases hx with lt | ⟨K',j,e,h⟩
    · exact Or.inl lt
    · refine Or.inr ⟨K',j,e,?_⟩
      rcases h with h | h
      · left; omega
      · right; exact h
  unfold tag2Face₁ tag1FaceAY tag1FaceBY tag2FaceCY
  rw [cAY.off col _ x (not_mem_stepWires (clearChainRev_wires b 5 _) (nw 5 (by omega))),
    cBY.off col _ x (not_mem_stepWires (clearChainRev_wires b 6 _) (nw 6 (by omega))),
    cCY.off col _ x (not_mem_stepWires (clearChain_wires b (tag2StepY M hostIn fringe d b) _)
      (nw (tag2StepY M hostIn fringe d b) (by omega)))]

omit W bl hub hb D in
/-- The face assignment agrees on the wires of the first clearing on the `Y` side. -/
theorem tag2Face₁_agreeAY : ∀ x ∈ sweepName b 5 0 ::
      (clearChainRev b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)).map (·.2.2),
    tag2Face₁ M hostIn legs root stem fringe d b midY r x =
      clearedFace M (tag1FaceBY M legs root stem d b midY (tag2FaceCY M hostIn legs root stem fringe d b midY r))
        root (M.face d) (sweepName b 5 0)
        (clearChainRev b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d))
        (M.rot (M.rot (M.face d)) :: midY) x := fun _ _ => rfl

/-- The face assignment agrees on the wires of the second clearing on the `Y` side. -/
theorem tag2Face₁_agreeBY : ∀ x ∈ sweepName b 6 0 ::
      (clearChainRev b 6 (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))])).map (·.2.2),
    tag2Face₁ M hostIn legs root stem fringe d b midY r x =
      clearedFace M (tag2FaceCY M hostIn legs root stem fringe d b midY r)
        (tag1RootBY M legs root stem d b) (M.rot (M.rot (M.face d))) (sweepName b 6 0)
        (clearChainRev b 6 (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))]))
        (midY ++ [M.face d]) x := by
  intro x hx
  obtain ⟨cAY,-,-⟩ := D.chains W bl hub b hb 0
  exact cAY.off W.coloured _ x (wire_other (clearChainRev_wires b 6 _) (by omega) (clearChainRev_wires b 5 _) hx)

/-- The face assignment agrees on the wires of the closing clearing on the `Y` side. -/
theorem tag2Face₁_agreeCY : ∀ x ∈ sweepName b (tag2StepY M hostIn fringe d b) 0 ::
      (clearChain b (tag2StepY M hostIn fringe d b)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.2),
    tag2Face₁ M hostIn legs root stem fringe d b midY r x =
      clearedFace M r (tag1RootCY M legs root stem d b) (M.face d) (sweepName b (tag2StepY M hostIn fringe d b) 0)
        (clearChain b (tag2StepY M hostIn fringe d b)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
        (M.rot (M.rot (M.face d)) :: midY) x := by
  intro x hx
  obtain ⟨cAY,cBY,-⟩ := D.chains W bl hub b hb 0
  have ge := tag2StepY_ge M hostIn fringe d b
  have w := clearChain_wires b (tag2StepY M hostIn fringe d b)
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others)
  unfold tag2Face₁ tag1FaceAY tag1FaceBY
  rw [cAY.off W.coloured _ x (wire_other w (by omega) (clearChainRev_wires b 5 _) hx),
    cBY.off W.coloured _ x (wire_other w (by omega) (clearChainRev_wires b 6 _) hx)]
  rfl

/-- An old ribbon of the drawing of old letters keeps its face before the cut. -/
theorem tag2Face₁_old {x : ℕ} (hx : x ∈ m.2.1.map Prod.fst) (hw : ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) :
    tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) x = rf x := by
  rw [tag2Face₁_off W bl hub hb D _ x (Or.inl (hb x hx))]
  unfold tag1Face₀
  refine ite_eq_left ⟨hb x hx,fun e => ?_⟩
  exact T.physicalLetters.2.2 (hw (T.L.host,false) (by rw [e]; exact List.mem_singleton_self _))

/-- A host ribbon of the drawing is read on `pair d` before the cut. -/
theorem tag2Face₁_host {x : ℕ} (hx : x ∈ m.2.1.map Prod.fst) (hw : macroWord m x = [(T.L.host,false)]) :
    tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) x = M.pair d := by
  rw [tag2Face₁_off W bl hub hb D _ x (Or.inl (hb x hx))]
  unfold tag1Face₀
  exact ite_eq_right fun h => h.2 hw

/-- A name of a step without clearing at the hub, or with an odd slot, is read on `pair d` before the cut. -/
theorem tag2Face₁_step (K' j : ℕ) (h : (K' ≠ 5 ∧ K' ≠ 6 ∧ K' ≠ tag2StepY M hostIn fringe d b) ∨ j % 2 = 1) :
    tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) (sweepName b K' j) = M.pair d := by
  rw [tag2Face₁_off W bl hub hb D _ _ (Or.inr ⟨K',j,rfl,h⟩)]
  unfold tag1Face₀
  exact ite_eq_right fun h' => by have := sweepName_ge b K' j; omega

end Values

end SymPlGH.Record.Direct
