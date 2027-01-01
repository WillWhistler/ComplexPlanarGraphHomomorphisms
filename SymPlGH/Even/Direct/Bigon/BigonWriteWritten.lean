module

public import SymPlGH.Even.Direct.Bigon.BigonNextSeparate
public import SymPlGH.Even.Direct.Bigon.BigonNextAssembly
public import SymPlGH.Even.Direct.Bigon.BigonTag1CopyRot

/-!
# The written data after the black bigon move

See Section 14. The drawing written by the black bigon move writes the live
map
after the cut (`tag1Write_written`): its nodes are the corners and COPY nodes of the live map after the cut, the
physical
material after the move and the non-physical nodes; the stems end at the corner legs and the COPY legs are the roots at
their vertex, in the order of the rotation (`tag1_copyRot`); the host paths pass the fringe leaves; the stems, the
leaves and the host ribbons carry their words; the ribbons are separated as in a written state. The old legs of each
clearing of the move are distinct (`tag1_nds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The old legs of each of the six clearings of the black bigon move are distinct** (Lemma 14.9): the other legs at
`x` and `y` and the roots of the bare corners are distinct, the new legs of a clearing are distinct names of its step,
and the corner legs lie below the base. -/
theorem tag1_nds (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse).Nodup ∧
    ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup ∧
    ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]).Nodup ∧
    ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup ∧
    (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup ∧
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).Nodup := by
  obtain ⟨-,inB,-,vay,-,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨-,-,aye,-,-⟩ := bb.afterFace W.coloured W.shored
  obtain ⟨px₂,py₂⟩ := tag1_legsPerm M legs root d hrx hry
  obtain ⟨-,ndM,-⟩ := blackBigon_separation T m hostIn legs physical old root stem fringe W d bb _ ayB vay aye
    (tag1OthersX M legs root d) (tag1OthersY M legs root d) px₂ py₂
  -- the other legs and the root of the bare corner at each vertex are distinct
  have ndX : (root (M.rotBefore (M.pair (M.face d))) :: tag1OthersX M legs root d).Nodup :=
    nodup_of_count_le ndM fun x => by
      rw [linkLegs_eq_cons_tail (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d))))]
      simp only [List.count_append,List.count_cons,List.count_nil]
      omega
  have ndY : (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d).Nodup :=
    nodup_of_count_le ndM fun x => by
      rw [linkLegs_eq_cons_tail (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d))))]
      simp only [List.count_append,List.count_cons,List.count_nil]
      omega
  -- the corner legs lie below the base, the new legs at or above it
  have legLow : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) < b := fun i hi => by
    rw [W.ends i hi]; exact hb _ (W.names_of_black T hi).1
  have newGe : ∀ t j, b ≤ sweepName b t j := fun t j => sweepName_ge b t j
  refine ⟨(List.Perm.cons _ (List.reverse_perm _)).nodup_iff.mpr ndX,?_,?_,
    ((List.perm_append_singleton _ _).trans (List.Perm.cons _ (List.reverse_perm _))).nodup_iff.mpr ndY,?_,?_⟩
  · -- the second clearing at `x`
    obtain ⟨nd,names⟩ := clearChain_new_nodup b 2 (tag1OthersX M legs root d).reverse 2
    have hR : (tag1RestX M legs root d b).reverse =
        (clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1) := by
      unfold tag1RestX; rw [List.reverse_reverse]
    rw [hR]
    refine List.nodup_append.mpr ⟨nd,List.nodup_singleton _,fun a ha c hc e => ?_⟩
    rw [List.mem_singleton.mp hc] at e
    obtain ⟨j,-,rfl⟩ := names a ha
    unfold passLinks at e
    split_ifs at e
    · have := legLow d dB
      have := newGe 2 j
      omega
    · rw [linkEnd_append_single] at e
      have := (sweepName_injective b e).1
      omega
  · -- the closing clearing at `x`
    obtain ⟨nd,names⟩ := clearChain_new_nodup b 3 (tag1RestX M legs root d b).reverse 0
    show (((clearChain b 3 (tag1RestX M legs root d b).reverse 0).map (·.2.1)).reverse ++
      [linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d))))]).Nodup
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr nd,List.nodup_singleton _,fun a ha c hc e => ?_⟩
    rw [List.mem_singleton.mp hc] at e
    obtain ⟨j,-,rfl⟩ := names a (List.mem_reverse.mp ha)
    have := legLow _ bxB
    have := newGe 3 j
    omega
  · -- the second clearing at `y`
    obtain ⟨nd,names⟩ := clearChain_new_nodup b 5 (tag1OthersY M legs root d).reverse 0
    have hR : (tag1RestY M legs root d b).reverse =
        (clearChain b 5 (tag1OthersY M legs root d).reverse 0).map (·.2.1) := by
      unfold tag1RestY; rw [List.reverse_reverse]
    rw [hR]
    refine List.nodup_cons.mpr ⟨fun h => ?_,nd⟩
    obtain ⟨j,-,e⟩ := names _ h
    have := legLow _ eB
    have := newGe 5 j
    omega
  · -- the closing clearing at `y`
    obtain ⟨nd,names⟩ := clearChain_new_nodup b 6 (tag1RestY M legs root d b).reverse 2
    show (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ::
      ((clearChain b 6 (tag1RestY M legs root d b).reverse 2).map (·.2.1)).reverse).Nodup
    refine List.nodup_cons.mpr ⟨fun h => ?_,List.nodup_reverse.mpr nd⟩
    obtain ⟨j,-,e⟩ := names _ (List.mem_reverse.mp h)
    have := legLow _ ayB
    have := newGe 6 j
    omega

/-- **The state after the black bigon move** (Section 14): the drawing written by `tag1Write` writes the live
map after the cut. -/
theorem tag1Write_written (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    WrittenData T M' (T.tag1Write M hostIn legs root stem fringe d b m) (hostInBigon M hostIn legs root stem fringe d b)
      (legsBigon M hostIn legs root stem fringe d b) (T.physicalBigon M M' hostIn legs root stem fringe d b)
      (T.nonPhys (T.tag1Write M hostIn legs root stem fringe d b m).2.2) (rootBigon M hostIn legs root stem fringe d b)
      (stemBigon M hostIn legs root stem fringe d b) (fringeBigon M hostIn legs root stem fringe d b) := by
  obtain ⟨ndAX,ndBX,ndCX,ndAY,ndBY,ndCY⟩ := T.tag1_nds M m hostIn legs physical old root stem fringe W d bb b hb hrx hry
  obtain ⟨sO,sY,sA,sL⟩ := T.tag1_separate M M' m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
    ndAX ndBX ndAY ndBY col' step
  exact { wf := (T.tag1Write_value M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry).2.1
          coloured := col'
          shored := sh'
          nodes := T.tag1Write_nodes M M' m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP
            ndAX ndBX ndCX ndAY ndBY ndCY col' step
          phys := List.Perm.refl _
          ends := T.tag1_ends M M' m hostIn legs physical old root stem fringe W d bb b step
          copyLegs := T.tag1_copyLegs M M' m hostIn legs physical old root stem fringe W d bb b hrx hry ndAX ndBX ndCX
            ndAY ndBY ndCY col' step
          copy_rot := T.tag1_copyRot M M' m hostIn legs physical old root stem fringe W d bb b hrx hry ndAX ndBX ndCX
            ndAY ndBY ndCY col' step
          paths := T.tag1_paths M M' m hostIn legs physical old root stem fringe W d bb b hb step
          chains := T.tag1_chains M M' m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP ndAX
            ndBX ndAY ndBY step
          leaves := T.tag1_leaves M M' m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP step
          hostWord := T.tag1_hostWord M M' m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP
            step
          hostOutWord := T.tag1_hostOutWord M M' m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
            oldNP step
          stemOld := sO
          stemYs := sY
          stemsApart := sA
          leafOlds := sL }

end ReplayTable

end SymPlGH.Record.Direct
