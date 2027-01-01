module

public import SymPlGH.Even.Direct.Bigon.BigonTag1FaceChains

@[expose] public section

attribute [local simp] Function.swap

/-!
# The face assignment of the black bigon move before the cut

See Section 14. Before the cut, an old ribbon of the drawing
that is no host ribbon keeps its face, and every other ribbon, a host ribbon or a name written by the move, is read on
the face of `pair d` (`ReplayTable.tag1Face₀`): the slides and the merges of the move only exchange such names. The six
clearings of the move then place their wires on the faces given by the clearings (`tag1Face₁`, one layer
`clearedFace` per clearing). The wires of a clearing are names of its step with an even slot (`clearChain_wires`), so
the layers do not meet (`tag1Face₁_off`) and each clearing is read on its own layer (`tag1Face₁_agreeAX` …
`tag1Face₁_agreeCY`). The strips of the first two clearings at a vertex that lie on the corner of the face and on the
bare corner read and write the wires named by the writer (`tag1_lookAX`, `tag1_lookBX`, `tag1_lookAY`,
`tag1_lookBY`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-! ## The wires of a clearing of a step -/

/-- The outputs of the clearing chain are the sweep names at even offsets after the start. -/
theorem clearChain_outs_even (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ), ∀ x ∈ (clearChain base K os i).map (·.2.2),
    ∃ t, x = sweepName base K (i + 2 * t + 2)
  | [], _, x, hx => by simp [clearChain] at hx
  | o :: os, i, x, hx => by
      simp only [clearChain,List.map_cons,List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨0,by simp⟩
      · obtain ⟨t,rfl⟩ := clearChain_outs_even base K os (i+2) x hx
        exact ⟨t+1,by congr 1; ring⟩

/-- The wires of a clearing chain of a step are names of the step with an even slot. -/
theorem clearChain_wires (base K : ℕ) (os : List ℕ) :
    ∀ x ∈ sweepName base K 0 :: (clearChain base K os 0).map (·.2.2), ∃ j, x = sweepName base K j ∧ j % 2 = 0 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨0,rfl,rfl⟩
  · obtain ⟨t,rfl⟩ := clearChain_outs_even base K os 0 x hx
    exact ⟨0 + 2 * t + 2,rfl,by omega⟩

/-- The initial sweep name and the outputs of the reversed clearing chain are sweep names of even
index. -/
theorem clearChainRev_wires (base K : ℕ) (os : List ℕ) :
    ∀ x ∈ sweepName base K 0 :: (clearChainRev base K os).map (·.2.2), ∃ j, x = sweepName base K j ∧ j % 2 = 0 := by
  rw [clearChainRev_out]; exact clearChain_wires base K os.reverse

/-- A name below the base, of another step, or with an odd slot is no wire of a clearing of a step. -/
theorem not_mem_stepWires {base K : ℕ} {Ws : List ℕ} (hW : ∀ x ∈ Ws, ∃ j, x = sweepName base K j ∧ j % 2 = 0)
    {x : ℕ} (hx : x < base ∨ ∃ K' j, x = sweepName base K' j ∧ (K' ≠ K ∨ j % 2 = 1)) : x ∉ Ws := by
  intro h
  obtain ⟨j,rfl,hj⟩ := hW _ h
  rcases hx with lt | ⟨K',j',e,h'⟩
  · have := sweepName_ge base K j; omega
  · obtain ⟨e₁,e₂⟩ := sweepName_injective base e
    rcases h' with h' | h'
    · exact h' e₁.symm
    · omega

/-- The assignment of a clearing keeps the faces of the names that are not its wires. -/
theorem ChainAt.off {M : LiveMap} (col : M.Coloured) {root : ℕ → ℕ} {c B : ℕ} {ts : List (ℕ × ℕ × ℕ)} {ds : List ℕ}
    (h : ChainAt M root c B ts ds) (rf : ℕ → ℕ) (x : ℕ) (hx : x ∉ B :: ts.map (·.2.2)) :
    clearedFace M rf root c B ts ds x = rf x :=
  (chainFaces M col rf root h.hc ds h.dsB h.adj h.last h.rootInj h.ndDs ts h.tsOthers B h.ndOuts).2.1 x hx

/-! ## The face assignment -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The face assignment of the black bigon move before its clearings**: an old ribbon of the drawing that is no host
ribbon keeps its face, every other ribbon is read on the face of `pair d`. -/
def tag1Face₀ (M : LiveMap) (m : Macro) (rf : ℕ → ℕ) (d b e : ℕ) : ℕ :=
  if e < b ∧ macroWord m e ≠ [(T.L.host,false)] then rf e else M.pair d

end ReplayTable

section Layers

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ) (midX midY : List ℕ)

/-- The step of the clearing that closes the face at `x`; the one at `y` is the next step. -/
abbrev tag1CloseStep : ℕ := 8 + 2 * (tag1Interval M hostIn fringe d b).length

/-- The layer of the first clearing at `x`. -/
def tag1FaceAX (r : ℕ → ℕ) : ℕ → ℕ :=
  clearedFace M r root d (sweepName b 2 0)
    (clearChainRev b 2 (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (midX ++ [M.rotBefore (M.pair (M.face d))])

/-- The layer of the clearing of the bare corner `bx`. -/
def tag1FaceBX (r : ℕ → ℕ) : ℕ → ℕ :=
  clearedFace M r (tag1RootBX M legs root stem fringe d b) (M.rotBefore (M.pair (M.face d))) (sweepName b 3 0)
    (clearChainRev b 3 (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2)) :: tag1RestX M legs root d b)) (d :: midX)

/-- The layer of the clearing that closes the face at `x`. -/
def tag1FaceCX (r : ℕ → ℕ) : ℕ → ℕ :=
  clearedFace M r (tag1RootCX M legs root stem fringe d b) d (sweepName b (tag1CloseStep M hostIn fringe d b) 0)
    (clearChain b (tag1CloseStep M hostIn fringe d b)
      ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0)
    (midX ++ [M.rotBefore (M.pair (M.face d))])

/-- The layer of the first clearing at `y`. -/
def tag1FaceAY (r : ℕ → ℕ) : ℕ → ℕ :=
  clearedFace M r root (M.face d) (sweepName b 5 0)
    (clearChainRev b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d))
    (M.rot (M.rot (M.face d)) :: midY)

/-- The layer of the clearing of the bare corner `ay`. -/
def tag1FaceBY (r : ℕ → ℕ) : ℕ → ℕ :=
  clearedFace M r (tag1RootBY M legs root stem d b) (M.rot (M.rot (M.face d))) (sweepName b 6 0)
    (clearChainRev b 6 (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))]))
    (midY ++ [M.face d])

/-- The layer of the clearing that closes the face at `y`. -/
def tag1FaceCY (r : ℕ → ℕ) : ℕ → ℕ :=
  clearedFace M r (tag1RootCY M legs root stem d b) (M.face d) (sweepName b (tag1CloseStep M hostIn fringe d b + 1) 0)
    (clearChain b (tag1CloseStep M hostIn fringe d b + 1)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
    (M.rot (M.rot (M.face d)) :: midY)

/-- The layers below the first clearing at `x`. -/
def tag1FaceBelowAX (r : ℕ → ℕ) : ℕ → ℕ :=
  tag1FaceBX M legs root stem fringe d b midX (tag1FaceCX M hostIn legs root stem fringe d b midX
    (tag1FaceAY M legs root d b midY (tag1FaceBY M legs root stem d b midY
      (tag1FaceCY M hostIn legs root stem fringe d b midY r))))

/-- **The face assignment of the black bigon move before the cut** (Section 14): the six clearings place their
wires on the faces given by the clearings. -/
def tag1Face₁ (r : ℕ → ℕ) : ℕ → ℕ :=
  tag1FaceAX M legs root d b midX (tag1FaceBelowAX M hostIn legs root stem fringe d b midX midY r)

end Layers

/-! ## The strips at the corners of the face and the bare corners -/

section Looks

variable (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- The strip of the first clearing at `x` on the bare corner `bx` reads the incoming wire. -/
theorem tag1_lookAX :
    (clearLinks (sweepName b 2 0) (tag1ChainAX M legs root d b)).lookup (root (M.rotBefore (M.pair (M.face d)))) =
      some (sweepName b 2 0,sweepName b 2 2,root (M.rotBefore (M.pair (M.face d))),false) := by
  rw [tag1ChainAX_eq]
  exact clearLinks_head (sweepName b 2 0) (root (M.rotBefore (M.pair (M.face d))),sweepName b 2 1,sweepName b 2 2)
    (clearChain b 2 (tag1OthersX M legs root d).reverse 2)

/-- The strip of the second clearing at `y` on the corner of `e` reads the incoming wire: the strip of `U`. -/
theorem tag1_lookBY :
    (clearLinks (sweepName b 6 0) (tag1ChainBY M legs root stem d b)).lookup
        (linkEnd (root (M.face d)) (stem (M.face d))) =
      some ((tag1SideY M legs root stem d b).y₁,(tag1SideY M legs root stem d b).y₂,
        linkEnd (root (M.face d)) (stem (M.face d)),false) := by
  rw [tag1ChainBY_eq]
  exact clearLinks_head (sweepName b 6 0) (linkEnd (root (M.face d)) (stem (M.face d)),sweepName b 6 1,sweepName b 6 2)
    (clearChain b 6 (tag1RestY M legs root d b).reverse 2)

/-- The strip of the second clearing at `x` on the corner of `d` is the strip of `V`. -/
theorem tag1_lookBX (nd : ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup) :
    (clearLinks (sweepName b 3 0) (tag1ChainBX M legs root stem fringe d b)).lookup
        (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))) =
      some ((tag1SideX M legs root stem fringe d b).y₁,(tag1SideX M legs root stem fringe d b).y₂,
        linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)),
        false) := by
  rw [tag1ChainBX_eq,clearChain_append_single]
  have out : linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) ∉
      (clearChain b 3 (tag1RestX M legs root d b).reverse 0).map (·.1) := by
    rw [clearChain_fst]
    intro h
    exact (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  rw [clearLinks_append_single _ _ _ _ _ out,chainOut_clearChain]
  simp [tag1SideX,tag1RestX]

/-- The strip of the first clearing at `y` on the bare corner `ay` reads and writes the last wires of the chain. -/
theorem tag1_lookAY (nd : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup) :
    (clearLinks (sweepName b 5 0) (tag1ChainAY M legs root d b)).lookup (root (M.rot (M.rot (M.face d)))) =
      some (sweepName b 5 (2 * (tag1OthersY M legs root d).length),
        sweepName b 5 (2 * (tag1OthersY M legs root d).length + 2),root (M.rot (M.rot (M.face d))),false) := by
  rw [tag1ChainAY_eq,clearChain_append_single]
  have out : root (M.rot (M.rot (M.face d))) ∉ (clearChain b 5 (tag1OthersY M legs root d).reverse 0).map (·.1) := by
    rw [clearChain_fst]
    intro h
    exact (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  rw [clearLinks_append_single _ _ _ _ _ out,chainOut_clearChain]
  simp

end Looks

/-! ## The layers do not meet -/

section Values

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
  (bb : M.BlackBigonAt d) {b : ℕ} (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) {midX midY : List ℕ}
  (D : Tag1Darts M legs root d midX midY) (r : ℕ → ℕ)
include W bb hb D

/-- **Every name other than a wire of the six clearings keeps its face through the layers**: a name below the base, of
a step without clearing, or with an odd slot. -/
theorem tag1Face₁_off (x : ℕ) (hx : x < b ∨ ∃ K' j, x = sweepName b K' j ∧
      ((K' ≠ 2 ∧ K' ≠ 3 ∧ K' ≠ tag1CloseStep M hostIn fringe d b ∧ K' ≠ 5 ∧ K' ≠ 6 ∧
        K' ≠ tag1CloseStep M hostIn fringe d b + 1) ∨ j % 2 = 1)) :
    tag1Face₁ M hostIn legs root stem fringe d b midX midY r x = r x := by
  obtain ⟨cAX,cBX,cCX,cAY,cBY,cCY⟩ := D.chains W bb b hb
  have col := W.coloured
  have nw : ∀ K₀, (K₀ = 2 ∨ K₀ = 3 ∨ K₀ = tag1CloseStep M hostIn fringe d b ∨ K₀ = 5 ∨ K₀ = 6 ∨
      K₀ = tag1CloseStep M hostIn fringe d b + 1) → x < b ∨ ∃ K' j, x = sweepName b K' j ∧ (K' ≠ K₀ ∨ j % 2 = 1) := by
    intro K₀ hK
    rcases hx with lt | ⟨K',j,e,h⟩
    · exact Or.inl lt
    · refine Or.inr ⟨K',j,e,?_⟩
      rcases h with h | h
      · left; omega
      · right; exact h
  unfold tag1Face₁ tag1FaceBelowAX tag1FaceAX tag1FaceBX tag1FaceCX tag1FaceAY tag1FaceBY tag1FaceCY
  rw [cAX.off col _ x (not_mem_stepWires (clearChainRev_wires b 2 _) (nw 2 (by omega))),
    cBX.off col _ x (not_mem_stepWires (clearChainRev_wires b 3 _) (nw 3 (by omega))),
    cCX.off col _ x (not_mem_stepWires (clearChain_wires b (tag1CloseStep M hostIn fringe d b) _)
      (nw (tag1CloseStep M hostIn fringe d b) (by omega))),
    cAY.off col _ x (not_mem_stepWires (clearChainRev_wires b 5 _) (nw 5 (by omega))),
    cBY.off col _ x (not_mem_stepWires (clearChainRev_wires b 6 _) (nw 6 (by omega))),
    cCY.off col _ x (not_mem_stepWires (clearChain_wires b (tag1CloseStep M hostIn fringe d b + 1) _)
      (nw (tag1CloseStep M hostIn fringe d b + 1) (by omega)))]

omit W bb hb D in
/-- A wire of a step is no wire of another step. -/
theorem wire_other {K₀ K₁ : ℕ} {Ws : List ℕ} (hW : ∀ x ∈ Ws, ∃ j, x = sweepName b K₀ j ∧ j % 2 = 0) (ne : K₀ ≠ K₁)
    {Ws' : List ℕ} (hW' : ∀ x ∈ Ws', ∃ j, x = sweepName b K₁ j ∧ j % 2 = 0) {x : ℕ} (hx : x ∈ Ws) : x ∉ Ws' := by
  obtain ⟨j,rfl,-⟩ := hW x hx
  exact not_mem_stepWires hW' (Or.inr ⟨K₀,j,rfl,Or.inl ne⟩)

omit W bb hb D in
/-- The face assignment agrees on the wires of the first clearing on the `X` side. -/
theorem tag1Face₁_agreeAX : ∀ x ∈ sweepName b 2 0 ::
      (clearChainRev b 2 (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))])).map (·.2.2),
    tag1Face₁ M hostIn legs root stem fringe d b midX midY r x =
      clearedFace M (tag1FaceBelowAX M hostIn legs root stem fringe d b midX midY r) root d (sweepName b 2 0)
        (clearChainRev b 2 (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
        (midX ++ [M.rotBefore (M.pair (M.face d))]) x := fun _ _ => rfl

/-- The face assignment agrees on the wires of the second clearing on the `X` side. -/
theorem tag1Face₁_agreeBX : ∀ x ∈ sweepName b 3 0 ::
      (clearChainRev b 3 (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
        (sweepName b 0 2)) :: tag1RestX M legs root d b)).map (·.2.2),
    tag1Face₁ M hostIn legs root stem fringe d b midX midY r x =
      clearedFace M (tag1FaceCX M hostIn legs root stem fringe d b midX (tag1FaceAY M legs root d b midY
          (tag1FaceBY M legs root stem d b midY (tag1FaceCY M hostIn legs root stem fringe d b midY r))))
        (tag1RootBX M legs root stem fringe d b) (M.rotBefore (M.pair (M.face d))) (sweepName b 3 0)
        (clearChainRev b 3 (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
          (sweepName b 0 2)) :: tag1RestX M legs root d b)) (d :: midX) x := by
  intro x hx
  obtain ⟨cAX,-,-,-,-,-⟩ := D.chains W bb b hb
  exact cAX.off W.coloured _ x
    (wire_other (clearChainRev_wires b 3 _) (by omega) (clearChainRev_wires b 2 _) hx)

/-- The face assignment agrees on the wires of the closing clearing on the `X` side. -/
theorem tag1Face₁_agreeCX : ∀ x ∈ sweepName b (tag1CloseStep M hostIn fringe d b) 0 ::
      (clearChain b (tag1CloseStep M hostIn fringe d b)
        ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map (·.2.2),
    tag1Face₁ M hostIn legs root stem fringe d b midX midY r x =
      clearedFace M (tag1FaceAY M legs root d b midY (tag1FaceBY M legs root stem d b midY
          (tag1FaceCY M hostIn legs root stem fringe d b midY r)))
        (tag1RootCX M legs root stem fringe d b) d (sweepName b (tag1CloseStep M hostIn fringe d b) 0)
        (clearChain b (tag1CloseStep M hostIn fringe d b)
          ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0)
        (midX ++ [M.rotBefore (M.pair (M.face d))]) x := by
  intro x hx
  obtain ⟨cAX,cBX,-,-,-,-⟩ := D.chains W bb b hb
  have w := clearChain_wires b (tag1CloseStep M hostIn fringe d b)
    ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r])
  unfold tag1Face₁ tag1FaceBelowAX tag1FaceAX tag1FaceBX
  rw [cAX.off W.coloured _ x (wire_other w (by simp only [tag1CloseStep]; omega) (clearChainRev_wires b 2 _) hx),
    cBX.off W.coloured _ x (wire_other w (by simp only [tag1CloseStep]; omega) (clearChainRev_wires b 3 _) hx)]
  rfl

/-- The face assignment agrees on the wires of the first clearing on the `Y` side. -/
theorem tag1Face₁_agreeAY : ∀ x ∈ sweepName b 5 0 ::
      (clearChainRev b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)).map (·.2.2),
    tag1Face₁ M hostIn legs root stem fringe d b midX midY r x =
      clearedFace M (tag1FaceBY M legs root stem d b midY (tag1FaceCY M hostIn legs root stem fringe d b midY r))
        root (M.face d) (sweepName b 5 0)
        (clearChainRev b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d))
        (M.rot (M.rot (M.face d)) :: midY) x := by
  intro x hx
  obtain ⟨cAX,cBX,cCX,-,-,-⟩ := D.chains W bb b hb
  have w := clearChainRev_wires b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
  unfold tag1Face₁ tag1FaceBelowAX tag1FaceAX tag1FaceBX tag1FaceCX
  rw [cAX.off W.coloured _ x (wire_other w (by omega) (clearChainRev_wires b 2 _) hx),
    cBX.off W.coloured _ x (wire_other w (by omega) (clearChainRev_wires b 3 _) hx),
    cCX.off W.coloured _ x (wire_other w (by omega) (clearChain_wires b _ _) hx)]
  rfl

/-- The face assignment agrees on the wires of the second clearing on the `Y` side. -/
theorem tag1Face₁_agreeBY : ∀ x ∈ sweepName b 6 0 ::
      (clearChainRev b 6 (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))])).map (·.2.2),
    tag1Face₁ M hostIn legs root stem fringe d b midX midY r x =
      clearedFace M (tag1FaceCY M hostIn legs root stem fringe d b midY r)
        (tag1RootBY M legs root stem d b) (M.rot (M.rot (M.face d))) (sweepName b 6 0)
        (clearChainRev b 6 (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))]))
        (midY ++ [M.face d]) x := by
  intro x hx
  obtain ⟨cAX,cBX,cCX,cAY,-,-⟩ := D.chains W bb b hb
  have w := clearChainRev_wires b 6 (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))])
  unfold tag1Face₁ tag1FaceBelowAX tag1FaceAX tag1FaceBX tag1FaceCX tag1FaceAY
  rw [cAX.off W.coloured _ x (wire_other w (by omega) (clearChainRev_wires b 2 _) hx),
    cBX.off W.coloured _ x (wire_other w (by omega) (clearChainRev_wires b 3 _) hx),
    cCX.off W.coloured _ x (wire_other w (by omega) (clearChain_wires b _ _) hx),
    cAY.off W.coloured _ x (wire_other w (by omega) (clearChainRev_wires b 5 _) hx)]
  rfl

/-- The face assignment agrees on the wires of the closing clearing on the `Y` side. -/
theorem tag1Face₁_agreeCY : ∀ x ∈ sweepName b (tag1CloseStep M hostIn fringe d b + 1) 0 ::
      (clearChain b (tag1CloseStep M hostIn fringe d b + 1)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.2),
    tag1Face₁ M hostIn legs root stem fringe d b midX midY r x =
      clearedFace M r (tag1RootCY M legs root stem d b) (M.face d)
        (sweepName b (tag1CloseStep M hostIn fringe d b + 1) 0)
        (clearChain b (tag1CloseStep M hostIn fringe d b + 1)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
        (M.rot (M.rot (M.face d)) :: midY) x := by
  intro x hx
  obtain ⟨cAX,cBX,cCX,cAY,cBY,-⟩ := D.chains W bb b hb
  have w := clearChain_wires b (tag1CloseStep M hostIn fringe d b + 1)
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others)
  unfold tag1Face₁ tag1FaceBelowAX tag1FaceAX tag1FaceBX tag1FaceCX tag1FaceAY tag1FaceBY
  rw [cAX.off W.coloured _ x (wire_other w (by simp only [tag1CloseStep]; omega) (clearChainRev_wires b 2 _) hx),
    cBX.off W.coloured _ x (wire_other w (by simp only [tag1CloseStep]; omega) (clearChainRev_wires b 3 _) hx),
    cCX.off W.coloured _ x (wire_other w (by simp only [tag1CloseStep]; omega) (clearChain_wires b _ _) hx),
    cAY.off W.coloured _ x (wire_other w (by simp only [tag1CloseStep]; omega) (clearChainRev_wires b 5 _) hx),
    cBY.off W.coloured _ x (wire_other w (by simp only [tag1CloseStep]; omega) (clearChainRev_wires b 6 _) hx)]
  rfl

end Values

end SymPlGH.Record.Direct
