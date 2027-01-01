module

public import SymPlGH.Even.Direct.Bigon.BigonTag1Rot
public import SymPlGH.Even.Direct.StemClearFaces
public import SymPlGH.Even.Direct.Bigon.BigonWriteWritten

@[expose] public section

attribute [local simp] Function.swap

/-!
# The six clearings of the black bigon move at their vertices

See Section 14. A clearing chain at a vertex (`ChainAt`) moves the
stem of a cleared black dart `c` onto the black darts of the other legs, read in the rotation from the dart after `c`;
its wires lie on the faces given by `chainFaces`, read through any face assignment that agrees on them
(`ChainAt.faces`). The black darts at the two endpoints, read in the rotation, are `d`, the darts `midX` of the other
legs and `bx` at `x`, and `e = face d`, `ay` and the darts `midY` at `y` (`Tag1Darts`). The black bigon move clears
three stems at each endpoint (`Tag1Darts.chains`): at `x` the corner of `d` onto `midX` and `bx` (the first clearing and
the clearing that closes the face), and the bare corner `bx` onto `d` and `midX`; at `y` the corner of `e` onto `ay` and
`midY` (the first and the closing clearing) and the bare corner `ay` onto `midY` and `e`. The old legs of the later
clearings are the new legs of the earlier ones (`tag1RootBX`, `tag1RootCX`, `tag1RootBY`, `tag1RootCY`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Cycles

/-- Consecutive entries of a list read as a cycle follow each other. -/
theorem formPerm_adj {L : List ℕ} (nd : L.Nodup) {r : ℕ → ℕ} (fol : ∀ i ∈ L, L.formPerm i = r i)
    (pre : List ℕ) (a b : ℕ) (post : List ℕ) (e : L = pre ++ a :: b :: post) : r a = b := by
  have ha : a ∈ L := by rw [e]; simp
  have hn : pre.length + 1 < L.length := by rw [e]; simp
  have h₁ : L[pre.length]'(by omega) = a := by subst e; simp
  have h₂ : L[pre.length + 1]'hn = b := by subst e; simp [List.getElem_append_right]
  rw [← fol a ha,← h₁,List.formPerm_apply_lt_getElem L nd pre.length hn,h₂]

/-- The last entry of a list read as a cycle is followed by the first. -/
theorem formPerm_last {c : ℕ} {ds : List ℕ} {r : ℕ → ℕ} (fol : ∀ i ∈ c :: ds, (c :: ds).formPerm i = r i)
    (z : ℕ) (hz : ds.getLast? = some z) : r z = c := by
  have hl : (c :: ds).getLast (List.cons_ne_nil c ds) = z := by
    rcases List.eq_nil_or_concat ds with h | ⟨init,y,h⟩
    · subst h; simp at hz
    · subst h; simp at hz ⊢; exact hz
  have zIn : z ∈ c :: ds := hl ▸ List.getLast_mem _
  rw [← fol z zIn,← hl,List.formPerm_apply_getLast]

/-- A cycle read from its second entry. -/
theorem formPerm_rotate_cons {a : ℕ} {l : List ℕ} (nd : (a :: l).Nodup) {r : ℕ → ℕ}
    (fol : ∀ i ∈ a :: l, (a :: l).formPerm i = r i) :
    (l ++ [a]).Nodup ∧ ∀ i ∈ l ++ [a], (l ++ [a]).formPerm i = r i := by
  have e : (a :: l).rotate 1 = l ++ [a] := by simp
  refine ⟨by rw [← e]; exact List.nodup_rotate.mpr nd,fun i hi => ?_⟩
  rw [← e,List.formPerm_rotate_one _ nd]
  exact fol i (by simp at hi ⊢; tauto)

/-- A cycle read from its last entry. -/
theorem formPerm_cons_of_concat {a : ℕ} {l : List ℕ} (nd : (l ++ [a]).Nodup) {r : ℕ → ℕ}
    (fol : ∀ i ∈ l ++ [a], (l ++ [a]).formPerm i = r i) :
    (a :: l).Nodup ∧ ∀ i ∈ a :: l, (a :: l).formPerm i = r i := by
  have nd' : (a :: l).Nodup := (List.perm_append_singleton a l).nodup_iff.mp nd
  have e : (a :: l).rotate 1 = l ++ [a] := by simp
  refine ⟨nd',fun i hi => ?_⟩
  rw [← List.formPerm_rotate_one _ nd',e]
  exact fol i (by simp at hi ⊢; tauto)

end Cycles

/-- **A clearing chain at a vertex** (for Lemma 14.13): the cleared black dart `c`, the black darts
`ds` of the other legs
read in the rotation from the dart after `c`, distinct and with distinct old legs `root`, the chain `ts` on these legs
and its incoming wire `B`, the wires distinct. -/
structure ChainAt (M : LiveMap) (root : ℕ → ℕ) (c B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (ds : List ℕ) : Prop where
  hc : c ∈ M.blackDarts
  dsB : ∀ k ∈ ds, k ∈ M.blackDarts
  adj : ∀ (pre : List ℕ) (a b : ℕ) (post : List ℕ), c :: ds = pre ++ a :: b :: post → M.rot (M.rot a) = b
  last : ∀ z, ds.getLast? = some z → M.rot (M.rot z) = c
  rootInj : ∀ a ∈ ds, ∀ b ∈ ds, root a = root b → a = b
  ndDs : ds.Nodup
  tsOthers : ts.map (·.1) = ds.map root
  ndOuts : (B :: ts.map (·.2.2)).Nodup

/-- **The faces of the wires of a clearing chain** (Section 14), read through any face assignment `G` that
agrees on them with the assignment of the clearing: the incoming wire on the face before `c`, the wire written on a
dart `k` on the face before `k`, the wire it reads on the face after `k`, and the outgoing wire on the face after
`c`. -/
theorem ChainAt.faces {M : LiveMap} (col : M.Coloured) {root : ℕ → ℕ} {c B : ℕ} {ts : List (ℕ × ℕ × ℕ)}
    {ds : List ℕ} (h : ChainAt M root c B ts ds) (rf G : ℕ → ℕ)
    (agree : ∀ x ∈ B :: ts.map (·.2.2), G x = clearedFace M rf root c B ts ds x) :
    G B = M.rotBefore c ∧
    (∀ k ∈ ds, ∃ a, (clearLinks B (revChain ts)).lookup (root k) = some (a,clearedOut root B ts k,root k,false) ∧
      M.SameFace (M.pair k) (G a) ∧ G (clearedOut root B ts k) = M.rotBefore k) ∧
    (∀ x ∈ ts.map (·.2.2), ∃ k ∈ ds, G x = M.rotBefore k) ∧
    (ds ≠ [] → M.SameFace (M.pair c) (G (chainOut B ts))) := by
  obtain ⟨rfB,-,perK,surj,faceB⟩ := chainFaces M col rf root h.hc ds h.dsB h.adj h.last h.rootInj h.ndDs ts
    h.tsOthers B h.ndOuts
  have revIn : ∀ k ∈ ds, root k ∈ (revChain ts).map (·.1) := fun k hk => by
    rw [revChain_fst,h.tsOthers,List.mem_reverse]; exact List.mem_map_of_mem hk
  refine ⟨(agree B List.mem_cons_self).trans rfB,fun k hk => ?_,fun x hx => ?_,fun ne => ?_⟩
  · obtain ⟨a,ha,fa,fo⟩ := perK k hk
    obtain ⟨l,hl,-,-,l₁,l₂,-,-⟩ := clearLinks_lookup B (revChain ts) (root k) (revIn k hk)
    rw [ha] at hl
    obtain rfl := Option.some.inj hl
    rw [revChain_out] at l₁ l₂
    exact ⟨a,ha,by rw [agree a l₁]; exact fa,by rw [agree _ (List.mem_cons_of_mem _ l₂)]; exact fo⟩
  · obtain ⟨k,hk,e⟩ := surj x hx
    exact ⟨k,hk,(agree x (List.mem_cons_of_mem _ hx)).trans e⟩
  · have cm : chainOut B ts ∈ B :: ts.map (·.2.2) := by
      rcases chainOut_mem_out B ts with e | ⟨t,ht,e⟩
      · rw [e]; exact List.mem_cons_self
      · rw [e]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem ht)
    rw [agree _ cm]; exact faceB ne

/-- The incoming wire of a clearing chain of a step is apart from its outputs. -/
theorem clearChain_ndOuts (base K : ℕ) (os : List ℕ) :
    (sweepName base K 0 :: (clearChain base K os 0).map (·.2.2)).Nodup := by
  obtain ⟨names,nd⟩ := clearChain_outs base K os 0
  refine List.nodup_cons.mpr ⟨fun h => ?_,nd⟩
  obtain ⟨j,hj,e⟩ := names _ h
  have := (sweepName_injective base e).2
  omega

/-- The initial sweep name and the outputs of the reversed clearing chain are distinct. -/
theorem clearChainRev_ndOuts (base K : ℕ) (os : List ℕ) :
    (sweepName base K 0 :: (clearChainRev base K os).map (·.2.2)).Nodup := by
  rw [clearChainRev_out]; exact clearChain_ndOuts base K os.reverse

/-- The strip of a clearing chain at its last old leg reads the outgoing wire of the chain before it. -/
theorem clearLinks_append_single (y : ℕ) (pre : List (ℕ × ℕ × ℕ)) (o f w : ℕ) (hu : o ∉ pre.map (·.1)) :
    (clearLinks y (pre ++ [(o,f,w)])).lookup o = some (chainOut y pre,w,o,false) := by
  induction pre generalizing y with
  | nil => simp [clearLinks,chainOut]
  | cons p rest ih =>
      obtain ⟨o',f',w'⟩ := p
      have ne : o ≠ o' := fun e => hu (by simp [e])
      simp only [List.cons_append,clearLinks,chainOut]
      rw [lookup_skip _ _ _ _ ne]
      exact ih w' (fun h => hu (List.mem_cons_of_mem _ h))

section Tag1Chains

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- The old legs of the second clearing at `x`: the corner leg of `d` after the first clearing, and the new legs of the
first clearing. -/
def tag1RootBX (k : ℕ) : ℕ :=
  if k = d then linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
  else clearLeg (tag1ChainAX M legs root d b) (root k)

/-- The old legs of the clearing that closes the face at `x`: the corner leg of the bare corner after its clearing, and
the new legs of the second clearing. -/
def tag1RootCX (k : ℕ) : ℕ :=
  if k = M.rotBefore (M.pair (M.face d)) then (tag1SideX M legs root stem fringe d b).r
  else clearLeg (tag1ChainBX M legs root stem fringe d b) (clearLeg (tag1ChainAX M legs root d b) (root k))

/-- The old legs of the second clearing at `y`: the corner leg of `e` after the first clearing, and the new legs of the
first clearing. -/
def tag1RootBY (k : ℕ) : ℕ :=
  if k = M.face d then linkEnd (root (M.face d)) (stem (M.face d))
  else clearLeg (tag1ChainAY M legs root d b) (root k)

/-- The old legs of the clearing that closes the face at `y`. -/
def tag1RootCY (k : ℕ) : ℕ :=
  if k = M.rot (M.rot (M.face d)) then (tag1SideY M legs root stem d b).r
  else clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root k))

end Tag1Chains

/-- **The black darts at the two endpoints of a black bigon, in the rotation** (Lemma 14.9): at `x` from `d`, the darts
`midX` of the other legs and `bx` last; at `y` from `e = face d`, `ay` and the darts `midY` of the other legs. -/
structure Tag1Darts (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (d : ℕ) (midX midY : List ℕ) : Prop where
  ndX : (d :: (midX ++ [M.rotBefore (M.pair (M.face d))])).Nodup
  folX : ∀ i ∈ d :: (midX ++ [M.rotBefore (M.pair (M.face d))]),
    (d :: (midX ++ [M.rotBefore (M.pair (M.face d))])).formPerm i = M.rot (M.rot i)
  memX : ∀ k, k ∈ d :: (midX ++ [M.rotBefore (M.pair (M.face d))]) ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex d
  othersX : tag1OthersX M legs root d = midX.map root
  ndY : (M.face d :: M.rot (M.rot (M.face d)) :: midY).Nodup
  folY : ∀ i ∈ M.face d :: M.rot (M.rot (M.face d)) :: midY,
    (M.face d :: M.rot (M.rot (M.face d)) :: midY).formPerm i = M.rot (M.rot i)
  memY : ∀ k, k ∈ M.face d :: M.rot (M.rot (M.face d)) :: midY ↔
    k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face d)
  othersY : tag1OthersY M legs root d = midY.map root

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- A written state gives the dart lists of the black bigon move at `d`. -/
theorem WrittenData.tag1_darts (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bb : M.BlackBigonAt d) : ∃ midX midY : List ℕ, Tag1Darts M legs root d midX midY := by
  obtain ⟨midX,ndX,folX,memX,-,ox⟩ := W.tag1_rotX bb
  obtain ⟨midY,ndY,folY,memY,-,oy⟩ := W.tag1_rotY bb
  exact ⟨midX,midY,ndX,folX,memX,ox,ndY,folY,memY,oy⟩

/-- **The six clearings of the black bigon move as chains at their vertices** (Section 14). -/
theorem Tag1Darts.chains (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bb : M.BlackBigonAt d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) {midX midY : List ℕ}
    (D : Tag1Darts M legs root d midX midY) :
    ChainAt M root d (sweepName b 2 0)
        (clearChainRev b 2 (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
        (midX ++ [M.rotBefore (M.pair (M.face d))]) ∧
      ChainAt M (tag1RootBX M legs root stem fringe d b) (M.rotBefore (M.pair (M.face d))) (sweepName b 3 0)
        (clearChainRev b 3 (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
          (sweepName b 0 2)) :: tag1RestX M legs root d b)) (d :: midX) ∧
      ChainAt M (tag1RootCX M legs root stem fringe d b) d
        (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
        (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
          ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0)
        (midX ++ [M.rotBefore (M.pair (M.face d))]) ∧
      ChainAt M root (M.face d) (sweepName b 5 0)
        (clearChainRev b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d))
        (M.rot (M.rot (M.face d)) :: midY) ∧
      ChainAt M (tag1RootBY M legs root stem d b) (M.rot (M.rot (M.face d))) (sweepName b 6 0)
        (clearChainRev b 6 (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))]))
        (midY ++ [M.face d]) ∧
      ChainAt M (tag1RootCY M legs root stem d b) (M.face d)
        (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
        (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
        (M.rot (M.rot (M.face d)) :: midY) := by
  have hrx := W.tag1_hrx bb
  have hry := W.tag1_hry bb
  obtain ⟨ndAX,ndBX,ndCX,ndAY,ndBY,ndCY⟩ := T.tag1_nds M m hostIn legs physical old root stem fringe W d bb b hb hrx hry
  have inX : ∀ k ∈ d :: (midX ++ [M.rotBefore (M.pair (M.face d))]), k ∈ M.blackDarts :=
    fun k hk => ((D.memX k).mp hk).1
  have inY : ∀ k ∈ M.face d :: M.rot (M.rot (M.face d)) :: midY, k ∈ M.blackDarts :=
    fun k hk => ((D.memY k).mp hk).1
  have ndX := D.ndX
  have ndY := D.ndY
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at ndX ndY
  obtain ⟨⟨dmid,-⟩,ndMidBx⟩ := ndX
  obtain ⟨⟨-,emid⟩,aymid,-⟩ := ndY
  have bxMid : M.rotBefore (M.pair (M.face d)) ∉ midX := fun h =>
    (List.nodup_append.mp ndMidBx).2.2 _ h _ List.mem_cons_self rfl
  -- the cycles of the darts at the two vertices
  have cycX : (M.rotBefore (M.pair (M.face d)) :: d :: midX).Nodup ∧
      ∀ i ∈ M.rotBefore (M.pair (M.face d)) :: d :: midX,
        (M.rotBefore (M.pair (M.face d)) :: d :: midX).formPerm i = M.rot (M.rot i) :=
    formPerm_cons_of_concat (a := M.rotBefore (M.pair (M.face d))) (l := d :: midX) D.ndX D.folX
  have cycY : (M.rot (M.rot (M.face d)) :: (midY ++ [M.face d])).Nodup ∧
      ∀ i ∈ M.rot (M.rot (M.face d)) :: (midY ++ [M.face d]),
        (M.rot (M.rot (M.face d)) :: (midY ++ [M.face d])).formPerm i = M.rot (M.rot i) :=
    formPerm_rotate_cons D.ndY D.folY
  -- the old legs
  have rAX : (midX ++ [M.rotBefore (M.pair (M.face d))]).map root =
      tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))] := by rw [D.othersX]; simp
  have rBX : (d :: midX).map (tag1RootBX M legs root stem fringe d b) =
      linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) ::
        tag1RestX M legs root d b := by
    rw [List.map_cons,← tag1ChainAX_legs M legs root d b ndAX,D.othersX,List.map_map]
    refine congrArg₂ List.cons (by simp [tag1RootBX]) (List.map_congr_left fun k hk => ?_)
    simp only [tag1RootBX,Function.comp_apply,show k ≠ d from fun h => dmid (h ▸ hk),↓reduceIte]
  have rCX : (midX ++ [M.rotBefore (M.pair (M.face d))]).map (tag1RootCX M legs root stem fringe d b) =
      (tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r] := by
    rw [List.map_append,← tag1ChainBX_legs M legs root stem fringe d b ndBX,← tag1ChainAX_legs M legs root d b ndAX,
      D.othersX,List.map_map,List.map_map]
    refine congrArg₂ HAppend.hAppend (List.map_congr_left fun k hk => ?_) (by simp [tag1RootCX])
    simp only [tag1RootCX,Function.comp_apply,
      show k ≠ M.rotBefore (M.pair (M.face d)) from fun h => bxMid (h ▸ hk),↓reduceIte]
  have rAY : (M.rot (M.rot (M.face d)) :: midY).map root =
      root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d := by rw [D.othersY]; simp
  have rBY : (midY ++ [M.face d]).map (tag1RootBY M legs root stem d b) =
      tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))] := by
    rw [List.map_append,← tag1ChainAY_legs M legs root d b ndAY,D.othersY,List.map_map]
    refine congrArg₂ HAppend.hAppend (List.map_congr_left fun k hk => ?_) (by simp [tag1RootBY])
    simp only [tag1RootBY,Function.comp_apply,show k ≠ M.face d from fun h => emid (h ▸ hk),↓reduceIte]
  have rCY : (M.rot (M.rot (M.face d)) :: midY).map (tag1RootCY M legs root stem d b) =
      (tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others := by
    rw [List.map_cons,← tag1ChainBY_legs M legs root stem d b ndBY,← tag1ChainAY_legs M legs root d b ndAY,
      D.othersY,List.map_map,List.map_map]
    refine congrArg₂ List.cons (by simp [tag1RootCY]) (List.map_congr_left fun k hk => ?_)
    simp only [tag1RootCY,Function.comp_apply,
      show k ≠ M.rot (M.rot (M.face d)) from fun h => aymid (h ▸ hk),↓reduceIte]
  -- the old legs of each clearing are distinct
  have nd₁ : (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]).Nodup := by
    have := List.nodup_reverse.mpr ndAX
    simpa using this
  have nd₂ : (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) ::
      tag1RestX M legs root d b).Nodup := by
    have := List.nodup_reverse.mpr ndBX
    simpa using this
  have nd₄ : (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d).Nodup := by
    have := List.nodup_reverse.mpr ndAY
    simpa using this
  have nd₅ : (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))]).Nodup := by
    have := List.nodup_reverse.mpr ndBY
    simpa using this
  have inj : ∀ {f : ℕ → ℕ} {ds : List ℕ}, (ds.map f).Nodup → ∀ a ∈ ds, ∀ c ∈ ds, f a = f c → a = c :=
    fun h a ha c hc e => List.inj_on_of_nodup_map h ha hc e
  refine ⟨⟨inX d List.mem_cons_self,fun k hk => inX k (List.mem_cons_of_mem _ hk),
      formPerm_adj D.ndX D.folX,formPerm_last D.folX,inj (by rw [rAX]; exact nd₁),
      (List.nodup_cons.mp D.ndX).2,by rw [clearChainRev_fst,rAX],clearChainRev_ndOuts b 2 _⟩,
    ⟨inX _ (by simp),fun k hk => inX k (((List.sublist_append_left midX _).cons_cons d).subset hk),
      formPerm_adj cycX.1 cycX.2,formPerm_last cycX.2,
      inj (by rw [rBX]; exact nd₂),(List.nodup_cons.mp cycX.1).2,by rw [clearChainRev_fst,rBX],
      clearChainRev_ndOuts b 3 _⟩,
    ⟨inX d List.mem_cons_self,fun k hk => inX k (List.mem_cons_of_mem _ hk),
      formPerm_adj D.ndX D.folX,formPerm_last D.folX,inj (by rw [rCX]; exact ndCX),
      (List.nodup_cons.mp D.ndX).2,by rw [clearChain_fst,rCX],clearChain_ndOuts b _ _⟩,
    ⟨inY _ List.mem_cons_self,fun k hk => inY k (List.mem_cons_of_mem _ hk),
      formPerm_adj D.ndY D.folY,formPerm_last D.folY,inj (by rw [rAY]; exact nd₄),
      (List.nodup_cons.mp D.ndY).2,by rw [clearChainRev_fst,rAY],clearChainRev_ndOuts b 5 _⟩,
    ⟨inY _ (by simp),fun k hk => inY k ((List.mem_append.mp hk).elim
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        (fun h => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))),formPerm_adj cycY.1 cycY.2,
      formPerm_last cycY.2,inj (by rw [rBY]; exact nd₅),(List.nodup_cons.mp cycY.1).2,
      by rw [clearChainRev_fst,rBY],clearChainRev_ndOuts b 6 _⟩,
    ⟨inY _ List.mem_cons_self,fun k hk => inY k (List.mem_cons_of_mem _ hk),
      formPerm_adj D.ndY D.folY,formPerm_last D.folY,inj (by rw [rCY]; exact ndCY),
      (List.nodup_cons.mp D.ndY).2,by rw [clearChain_fst,rCY],clearChain_ndOuts b _ _⟩⟩

end SymPlGH.Record.Direct
