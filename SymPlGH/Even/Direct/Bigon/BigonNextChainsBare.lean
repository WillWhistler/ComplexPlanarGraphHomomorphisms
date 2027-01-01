module

public import SymPlGH.Even.Direct.Bigon.BigonNextChainsY

/-!
# The stems of the bare corners after the black bigon move

See Lemma 14.9. After the black bigon move the bare corner `bx` carries one strip,
the last strip of the clearing that closes the face at `x`, on the leg of its corner, and `ay` the first strip of the
clearing at `y`; both carry their words (`tag1_chainBX`, `tag1_chainAY`). The corner legs of the two endpoints of the
sweep are named ribbons apart from the other side ribbons, with the strand words of their shores
(`SweepState.cornerLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The corner legs of the two endpoints of a state of the sweep** are ribbons of the drawing, none of the side
ribbons
the closing removes, with the strand words of their shores. -/
theorem SweepState.cornerLegs {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) :
    (V.r ∈ m.2.1.map Prod.fst ∧ V.r ∉ [U.n,V.n,V.ℓ,U.ℓ,uIn,uOut] ∧ macroWord m V.r = [(T.L.strand (!s),false)]) ∧
    (U.r ∈ m.2.1.map Prod.fst ∧ U.r ∉ [U.n,V.n,V.ℓ,U.ℓ,uIn,uOut] ∧ macroWord m U.r = [(T.L.strand s,false)]) := by
  have ndV := nodup_of_count_le St.nd (l' := [V.r,U.n,V.n,V.ℓ,U.ℓ,uIn,uOut]) fun x => by
    simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
  have ndU := nodup_of_count_le St.nd (l' := [U.r,U.n,V.n,V.ℓ,U.ℓ,uIn,uOut]) fun x => by
    simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
  exact ⟨⟨St.namesIn T _ (by simp [sideNames]),(List.nodup_cons.mp ndV).1,St.wordsV.2.2.1⟩,
    ⟨St.namesIn T _ (by simp [sideNames]),(List.nodup_cons.mp ndU).1,St.wordsU.2.2.1⟩⟩

/-- **The host ribbons out of the two bare corners in a state of the sweep** are ribbons of the drawing, none of the
side ribbons the closing removes, with the host word. -/
theorem SweepState.corner_hosts {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) :
    (V.bout ∈ m.2.1.map Prod.fst ∧ V.bout ∉ [U.n,V.n,V.ℓ,U.ℓ,uIn,uOut] ∧ macroWord m V.bout = [(T.L.host,false)]) ∧
    (U.bout ∈ m.2.1.map Prod.fst ∧ U.bout ∉ [U.n,V.n,V.ℓ,U.ℓ,uIn,uOut] ∧ macroWord m U.bout = [(T.L.host,false)]) := by
  have ndV := nodup_of_count_le St.nd (l' := [V.bout,U.n,V.n,V.ℓ,U.ℓ,uIn,uOut]) fun x => by
    simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
  have ndU := nodup_of_count_le St.nd (l' := [U.bout,U.n,V.n,V.ℓ,U.ℓ,uIn,uOut]) fun x => by
    simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
  exact ⟨⟨St.namesIn T _ (by simp [sideNames]),(List.nodup_cons.mp ndV).1,St.wordsV.2.2.2.2.2.2.2⟩,
    ⟨St.namesIn T _ (by simp [sideNames]),(List.nodup_cons.mp ndU).1,St.wordsU.2.2.2.2.2.2.2⟩⟩

/-- **The corner legs of the two bare corners keep the strand words to the written drawing** (Lemma 14.9): through the
sweep they are the corner legs of its two endpoints; the closing and the two merges keep them. -/
theorem tag1_bareLegs (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
        (linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d))))) =
      [(T.L.strand (!M.shore (M.face d)),false)] ∧
    macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
        (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d))))) =
      [(T.L.strand (M.shore (M.face d)),false)] := by
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨X',Sf,-,-,keepC,-,-,-,-⟩ :=
    T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  obtain ⟨er,-,vr,-⟩ := sweepEnd_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨⟨vIn',vOut,vW⟩,⟨uIn',uOut,uW⟩⟩ := Sf.cornerLegs T
  have KM := T.tag1Merge_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have img := sweepTrackName_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (fun k' hk' h => by
      have h' : sweepName b 0 4 = sweepName b k' 1 := h
      have := (sweepName_injective b h').1; omega)
    (fun k' hk' h => by
      have h' : hostName (M.name (M.rotBefore (M.pair (M.face d)))) = sweepName b k' 1 := h
      have := hb _ (W.names_of_black T bxB).2; have := sweepName_ge b k' 1; omega)
    (fun h => by
      have h' : sweepName b 0 4 = hostName (M.name (M.rotBefore (M.pair (M.face d)))) := h
      have := hb _ (W.names_of_black T bxB).2; have := sweepName_ge b 0 4; omega)
  -- an old name is none of the two merged ribbons
  have low : ∀ x, x < b → x ≠ sweepName b 0 3 ∧
      x ≠ tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) := by
    intro x hx
    refine ⟨fun h => by have := sweepName_ge b 0 3; omega,fun h => ?_⟩
    have h' : x = sweepTrackName (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
        (tag1SideY M legs root stem d b).bin := h
    rcases img with e | ⟨k',-,-,e⟩
    · rw [e] at h'
      have h'' : x = sweepName b 0 4 := h'
      have := sweepName_ge b 0 4; omega
    · rw [e] at h'
      have := sweepName_ge b k' 1; omega
  have lowBx : linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) < b :=
    hb _ (W.stemNames bxB _ (List.mem_append_left _ (linkEnd_mem _ _)))
  have lowAy : linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) < b :=
    hb _ (W.stemNames ayB _ (List.mem_append_left _ (linkEnd_mem _ _)))
  rw [vr] at vIn' vOut vW
  rw [er] at uIn' uOut uW
  have kV := keepC _ vIn' vOut
  have kU := keepC _ uIn' uOut
  have mV := KM _ kV.1 (low _ lowBx).1 (low _ lowBx).2
  have mU := KM _ kU.1 (low _ lowAy).1 (low _ lowAy).2
  exact ⟨mV.2.trans (kV.2.trans vW),mU.2.trans (kU.2.trans uW)⟩

/-- **The stem of the bare corner `bx` after the black bigon move carries its words** (Section 14): the last
strip of the closing clearing at `x`, on the leg of the corner of `bx`. -/
theorem tag1_chainBX (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ChainWords (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)) T.oldLetters T.letterPath
      (T.L.strand (M.shore d)) (tag1Root M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))))
      (tag1Stem M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d)))) := by
  obtain ⟨-,-,-,-,-,-,se',-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have hstr : T.L.strand (!M.shore (M.face d)) = T.L.strand (M.shore d) := by rw [se']; simp
  obtain ⟨lCX,wCX,oCX,pCX,-,-,-,-⟩ :=
    T.tag1_closeWords M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨wr,-⟩ := T.tag1_bareLegs M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have rFst : linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) ∈
      (tag1ChainCX M hostIn legs root stem fringe d b).map (·.1) := by
    unfold tag1ChainCX
    rw [revChain_fst,clearChain_fst]
    exact List.mem_reverse.mpr (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨lC,hlC,lC₃,-,lC₁,lC₂,lCleg,-⟩ := clearLinks_lookup
    (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0) (tag1ChainCX M hostIn legs root stem fringe d b)
    _ rFst
  have hR : tag1Root M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))) =
      clearLeg (tag1ChainCX M hostIn legs root stem fringe d b)
        (linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d))))) := by
    simp only [tag1Root,↓reduceIte]
  have hS : tag1Stem M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))) = [lC] := by
    simp only [tag1Stem,↓reduceIte]
    rw [hlC]; rfl
  rw [hR,hS]
  refine chainWords_cons ?_ ?_ ?_
  · have legMem : clearLeg (tag1ChainCX M hostIn legs root stem fringe d b)
        (linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d))))) ∈
        (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
          ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map
          (·.2.1) := by
      have h := lCleg
      unfold tag1ChainCX at h ⊢
      rw [revChain_new] at h
      exact List.mem_reverse.mp h
    exact (lCX _ legMem).2.trans (by rw [hstr])
  · have out : ∀ y ∈ (tag1ChainCX M hostIn legs root stem fringe d b).map (·.2.2),
        y ∈ sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0 ::
          (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
            ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map
            (·.2.2) := fun y hy => by
      unfold tag1ChainCX at hy; rw [revChain_out] at hy; exact List.mem_cons_of_mem _ hy
    have w₁ := (wCX lC.1 (by
      rcases List.mem_cons.mp lC₁ with h | h
      · rw [h]; exact List.mem_cons_self
      · exact out _ h)).2
    have w₂ := (wCX lC.2.1 (out _ lC₂)).2
    refine ⟨w₂.trans w₁.symm,?_,?_⟩
    · rw [w₁]; exact oCX
    · rw [w₁]; exact pCX
  · rw [lC₃]
    refine ⟨fun e he => ?_,fun l hl => absurd hl List.not_mem_nil⟩
    simp only [linkLegs,List.mem_singleton] at he
    rw [he,wr,hstr]

/-- **The stem of the bare corner `ay` after the black bigon move carries its words** (Section 14): the first
strip of the closing clearing at `y`, on the leg of the corner of `ay`. -/
theorem tag1_chainAY (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ChainWords (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)) T.oldLetters T.letterPath
      (T.L.strand (M.shore (M.face d))) (tag1Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
      (tag1Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d)))) := by
  obtain ⟨nd4,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have nd := nd4
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd
  obtain ⟨-,-,bxay⟩ := nd
  obtain ⟨-,-,-,-,lCY,wCY,oCY,pCY⟩ :=
    T.tag1_closeWords M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,wr⟩ := T.tag1_bareLegs M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have rFst : linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ∈
      (tag1ChainCY M hostIn legs root stem fringe d b).map (·.1) := by
    unfold tag1ChainCY
    rw [revChain_fst,clearChain_fst]
    exact List.mem_reverse.mpr List.mem_cons_self
  obtain ⟨lC,hlC,lC₃,-,lC₁,lC₂,lCleg,-⟩ := clearLinks_lookup
    (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
    (tag1ChainCY M hostIn legs root stem fringe d b) _ rFst
  have hR : tag1Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) =
      clearLeg (tag1ChainCY M hostIn legs root stem fringe d b)
        (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d))))) := by
    simp only [tag1Root,Ne.symm bxay,↓reduceIte]
  have hS : tag1Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) = [lC] := by
    simp only [tag1Stem,Ne.symm bxay,↓reduceIte]
    rw [hlC]; rfl
  rw [hR,hS]
  refine chainWords_cons ?_ ?_ ?_
  · have legMem : clearLeg (tag1ChainCY M hostIn legs root stem fringe d b)
        (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d))))) ∈
        (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1) := by
      have h := lCleg
      unfold tag1ChainCY at h ⊢
      rw [revChain_new] at h
      exact List.mem_reverse.mp h
    exact (lCY _ legMem).2
  · have out : ∀ y ∈ (tag1ChainCY M hostIn legs root stem fringe d b).map (·.2.2),
        y ∈ sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0 ::
          (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
            ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.2) :=
      fun y hy => by
        unfold tag1ChainCY at hy; rw [revChain_out] at hy; exact List.mem_cons_of_mem _ hy
    have w₁ := (wCY lC.1 (by
      rcases List.mem_cons.mp lC₁ with h | h
      · rw [h]; exact List.mem_cons_self
      · exact out _ h)).2
    have w₂ := (wCY lC.2.1 (out _ lC₂)).2
    refine ⟨w₂.trans w₁.symm,?_,?_⟩
    · rw [w₁]; exact oCY
    · rw [w₁]; exact pCY
  · rw [lC₃]
    refine ⟨fun e he => ?_,fun l hl => absurd hl List.not_mem_nil⟩
    simp only [linkLegs,List.mem_singleton] at he
    rw [he,wr]

/-- **The stems after the black bigon move carry their words** (Section 14): at every black dart after the
cut the legs of the stem carry the strand letter of its shore and every strip one word of old letters based at the
source one on its two `Y` ribbons. -/
theorem tag1_chains (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (ndAX : (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse).Nodup)
    (ndBX : ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup)
    (ndAY : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup)
    (ndBY : (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, ChainWords (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)) T.oldLetters
      T.letterPath (T.L.strand (M'.shore k)) (rootBigon M hostIn legs root stem fringe d b k)
      (stemBigon M hostIn legs root stem fringe d b k) := by
  intro k hk
  obtain ⟨klt,oB,od,oe⟩ := blackBigon_survivor W.coloured bb step hk
  obtain ⟨nd4,-,-,-,-,-,-,sbx,say,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have nd := nd4
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd
  obtain ⟨-,-,bxay⟩ := nd
  rw [step.shore k klt]
  show ChainWords _ _ _ (T.L.strand (M.shore (srcBigon M d k)))
      (tag1Root M hostIn legs root stem fringe d b (srcBigon M d k))
    (tag1Stem M hostIn legs root stem fringe d b (srcBigon M d k))
  have col := W.coloured
  set o := srcBigon M d k
  have olt : o < M.count := ((M.mem_blackDarts o).mp oB).1
  by_cases h₁ : o = M.rotBefore (M.pair (M.face d))
  · rw [h₁,sbx]
    exact T.tag1_chainBX M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  by_cases h₂ : o = M.rot (M.rot (M.face d))
  · rw [h₂,say]
    exact T.tag1_chainAY M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  by_cases hx : M.vertex o = M.vertex d
  · have dlt : d < M.count := ((M.mem_blackDarts d).mp
      ((blackBigon_darts T m hostIn legs physical old root stem fringe W d bb).2.1 d (by simp))).1
    rw [shore_of_vertex col W.shored olt dlt hx]
    exact T.tag1_chainX M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP ndAX ndBX o oB od
      h₁ hx
  by_cases hy : M.vertex o = M.vertex (M.face d)
  · have elt : M.face d < M.count := ((M.mem_blackDarts _).mp
      ((blackBigon_darts T m hostIn legs physical old root stem fringe W d bb).2.1 _
        (List.mem_cons_of_mem _ List.mem_cons_self))).1
    rw [shore_of_vertex col W.shored olt elt hy]
    exact T.tag1_chainY M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP ndAY ndBY o oB oe
      h₂ hy
  · have hR : tag1Root M hostIn legs root stem fringe d b o = root o := by
      simp only [tag1Root,h₁,h₂,hx,hy,↓reduceIte]
    have hS : tag1Stem M hostIn legs root stem fringe d b o = stem o := by
      simp only [tag1Stem,h₁,h₂,hx,hy,↓reduceIte]
    rw [hR,hS]
    have restW := T.tag1_restWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP o oB od
      oe h₁ h₂
    exact ChainWords.of_eqOn (fun e he => (restW e he).2) (W.chains o oB)

end ReplayTable

end SymPlGH.Record.Direct
