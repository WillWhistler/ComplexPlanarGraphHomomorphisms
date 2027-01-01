module

public import SymPlGH.Even.Direct.Bigon.BigonNextKeep
public import SymPlGH.Even.Direct.Bigon.BigonPrepWords

/-!
# The words of the moved strips in the written drawing of the black bigon move

See Section 14. The strips that the four clearings of the preparation
moved onto the other legs at `x` and `y` are other nodes of the sweep; their ribbons written by the preparation keep
their words to the written drawing (`tag1_stripPortKeep`). The two clearings that close the face write new legs with
the strand letters of their shores and wires that read the crossed words of the two strips at the end of the sweep,
words of old letters based at the source one; the two merges keep them (`tag1_closeWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The ribbons of the strips moved by the preparation keep their words to the written drawing** (Lemma 14.9): a port
of one of the strips that the four clearings moved onto the other legs, named at a step of the preparation, keeps its
name and its word from the prepared drawing to the written one. -/
theorem tag1_stripPortKeep (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    ∀ v ∈ T.tag1StripsAX M legs root d b ++ T.tag1StripsBX M legs root d b ++ T.tag1StripsAY M legs root d b ++
        T.tag1StripsBY M legs root d b, ∀ p ∈ v.2, ∀ K j, K ≠ 0 → K < 8 → p.1 = sweepName b K j →
      p.1 ∈ (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m) p.1 =
          macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) p.1 := by
  intro v hv p hp K j hK0 hK8 hpK
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have rp := T.tag1Prepare_restPhys M m hostIn legs physical old root stem fringe W d bb b hrx hry oldNP X St
  have vRest : v ∈ T.tag1PrepRest M hostIn legs root stem fringe d b := by
    unfold tag1PrepRest
    simp only [List.mem_append] at hv ⊢
    tauto
  have vX : v ∈ X := (List.mem_filter.mp (rp.symm.subset vRest)).1
  have hbx := hb _ (W.names_of_black T bxB).2
  have ge := sweepName_ge b K j
  refine T.tag1Write_keepX M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St v vX p hp ?_
    ?_ ?_
  · rw [hpK]
    refine sweepTrackName_fix _ b _ 8 _ _ _ _ (fun k' hk' h => ?_) (fun h => ?_) (fun h => ?_)
    · have := (sweepName_injective b h).1; omega
    · have h' : sweepName b K j = sweepName b 0 4 := h
      have := (sweepName_injective b h').1; omega
    · have h' : sweepName b K j = hostName (M.name (M.rotBefore (M.pair (M.face d)))) := h
      omega
  · rw [hpK]; intro h; have := (sweepName_injective b h).1; omega
  · rw [hpK]; intro h; have := (sweepName_injective b h).1; omega


/-- **The words written by the closing in the written drawing of the black bigon move** (Section 14): the new
legs of the clearing at `x` carry the strand letter of its shore, its wires, the bundle included, read one word of old
letters based at the source one; likewise at `y`. -/
theorem tag1_closeWords (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    (∀ x ∈ (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
        ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map (·.2.1),
      x ∈ (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m) x =
          [(T.L.strand (!M.shore (M.face d)),false)]) ∧
    (∀ y ∈ sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0 ::
        (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
          ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map
          (·.2.2),
      y ∈ (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m) y =
          macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
            (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)) ∧
    (∀ a ∈ macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
      (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
      (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)) ∧
    (∀ x ∈ (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1),
      x ∈ (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m) x =
          [(T.L.strand (M.shore (M.face d)),false)]) ∧
    (∀ y ∈ sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0 ::
        (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.2),
      y ∈ (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m) y =
          macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
            (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)) ∧
    (∀ a ∈ macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
      (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
      (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)) := by
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hbx := hb _ (W.names_of_black T bxB).2
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨X',Sf,-,-,-,lV,wV,lU,wU,-⟩ :=
    T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  obtain ⟨er,eo,vr,vo⟩ := sweepEnd_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨-,-,-,-,uold,ubased,-,-⟩ := Sf.wordsU
  obtain ⟨-,-,-,-,vold,vbased,-,-⟩ := Sf.wordsV
  rw [er,eo] at lU wU
  rw [vr,vo] at lV wV
  have KM := T.tag1Merge_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  -- the names written by the closing are none of the two merged ribbons
  have img := sweepTrackName_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (fun k' hk' h => by
      have h' : sweepName b 0 4 = sweepName b k' 1 := h
      have := (sweepName_injective b h').1; omega)
    (fun k' hk' h => by
      have h' : hostName (M.name (M.rotBefore (M.pair (M.face d)))) = sweepName b k' 1 := h
      have := sweepName_ge b k' 1; omega)
    (fun h => by
      have h' : sweepName b 0 4 = hostName (M.name (M.rotBefore (M.pair (M.face d)))) := h
      have := sweepName_ge b 0 4; omega)
  have notMerged : ∀ k j, 8 + 2 * (tag1Interval M hostIn fringe d b).length ≤ k →
      sweepName b k j ≠ sweepName b 0 3 ∧
        sweepName b k j ≠ tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) := by
    intro k j hk
    refine ⟨fun h => by have := (sweepName_injective b h).1; omega,fun h => ?_⟩
    have h' : sweepName b k j = sweepTrackName (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
        (tag1SideY M legs root stem d b).bin := h
    rcases img with e | ⟨k',-,hk',e⟩
    · rw [e] at h'
      have h'' : sweepName b k j = sweepName b 0 4 := h'
      have := (sweepName_injective b h'').1; omega
    · rw [e] at h'
      have := (sweepName_injective b h').1; omega
  have kV0 := KM _ (wV _ List.mem_cons_self).1 (notMerged _ 0 le_rfl).1 (notMerged _ 0 le_rfl).2
  have kU0 := KM _ (wU _ List.mem_cons_self).1 (notMerged _ 0 (Nat.le_succ _)).1 (notMerged _ 0 (Nat.le_succ _)).2
  refine ⟨fun x hx => ?_,fun y hy => ?_,?_,?_,fun x hx => ?_,fun y hy => ?_,?_,?_⟩
  · obtain ⟨j,-,e⟩ := (clearChain_fresh b _ _ 0).2 x (List.mem_append_left _ hx)
    subst e
    have k := KM _ (lV _ hx).1 (notMerged _ j le_rfl).1 (notMerged _ j le_rfl).2
    exact ⟨k.1,k.2.trans (lV _ hx).2⟩
  · obtain ⟨j,rfl⟩ := clearChain_wiresNamed b _ _ y hy
    have k := KM _ (wV _ hy).1 (notMerged _ j le_rfl).1 (notMerged _ j le_rfl).2
    exact ⟨k.1,k.2.trans ((wV _ hy).2.trans ((wV _ List.mem_cons_self).2.symm.trans kV0.2.symm))⟩
  · rw [kV0.2,(wV _ List.mem_cons_self).2]
    refine old_crossWord _ _ _ fun e he => ?_
    simp [chainCross,linkOuter] at he
    rw [he]; exact vold
  · rw [kV0.2,(wV _ List.mem_cons_self).2]
    refine pathChain_crossWord _ _ _ fun e he => ?_
    simp [chainCross,linkOuter] at he
    rw [he]; exact vbased
  · obtain ⟨j,-,e⟩ := (clearChain_fresh b _ _ 0).2 x (List.mem_append_left _ hx)
    subst e
    have k := KM _ (lU _ hx).1 (notMerged _ j (Nat.le_succ _)).1 (notMerged _ j (Nat.le_succ _)).2
    exact ⟨k.1,k.2.trans (lU _ hx).2⟩
  · obtain ⟨j,rfl⟩ := clearChain_wiresNamed b _ _ y hy
    have k := KM _ (wU _ hy).1 (notMerged _ j (Nat.le_succ _)).1 (notMerged _ j (Nat.le_succ _)).2
    exact ⟨k.1,k.2.trans ((wU _ hy).2.trans ((wU _ List.mem_cons_self).2.symm.trans kU0.2.symm))⟩
  · rw [kU0.2,(wU _ List.mem_cons_self).2]
    refine old_crossWord _ _ _ fun e he => ?_
    simp [chainCross,linkOuter] at he
    rw [he]; exact uold
  · rw [kU0.2,(wU _ List.mem_cons_self).2]
    refine pathChain_crossWord _ _ _ fun e he => ?_
    simp [chainCross,linkOuter] at he
    rw [he]; exact ubased

end ReplayTable

end SymPlGH.Record.Direct
