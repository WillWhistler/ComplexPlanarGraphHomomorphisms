module

public import SymPlGH.Even.Direct.Degree.DegreeTwoShape
public import SymPlGH.Even.Direct.White.WhiteBigonAt

/-!
# The node layout of a white bigon in a written state

See Section 14. In a state that writes the live map the nodes
of the drawing are the corners of the black darts, the COPY nodes, the stems, the fringe leaves and the old
nodes. At a white bigon the corners and fringe leaves of the two deleted corners `pD` (shore L) and `qD`
(shore R) are listed first, then the corners of the two surviving corners `qS = face pD` and
`pS = face qD`, then everything else (`whiteBigon_nodes`); this is the layout the two clearing passes of
Theorem 14.10 and the merge of Theorem 14.10 read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The node layout of a white bigon** (Section 14). -/
theorem whiteBigon_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap)
    (nodes : List MacroVertex) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (hn : nodes.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++ physical ++ old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (pD qD qS pS : ℕ) (darts : [pD,qD,qS,pS].Nodup) (inB : ∀ i ∈ [pD,qD,qS,pS], i ∈ M.blackDarts) :
    let S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)
    let F := fun i => (fringe i).flatMap (FringeLeaf.nodes T)
    nodes.Perm ((M.cornerOf T.L hostIn pD :: F pD) ++ ((M.cornerOf T.L hostIn qD :: F qD) ++
      (M.cornerOf T.L hostIn qS :: M.cornerOf T.L hostIn pS :: (F qS ++ F pS ++
        [pD,qD,qS,pS].flatMap S ++
        (M.blackDarts.filter fun i => decide (i ∉ [pD,qD,qS,pS])).map (M.cornerOf T.L hostIn) ++
        M.copies T.L legs ++
        (M.blackDarts.filter fun i => decide (i ∉ [pD,qD,qS,pS])).flatMap (fun i => S i ++ F i) ++
        old)))) := by
  intro S F
  have bSplit := perm_split M.blackDarts [pD,qD,qS,pS] M.blackDarts_nodup darts inB
  have corners : (M.corners T.L hostIn).Perm
      ([pD,qD,qS,pS].map (M.cornerOf T.L hostIn) ++
        (M.blackDarts.filter fun i => decide (i ∉ [pD,qD,qS,pS])).map (M.cornerOf T.L hostIn)) := by
    rw [← List.map_append]; exact bSplit.map _
  have phys : physical.Perm ([pD,qD,qS,pS].flatMap (fun i => S i ++ F i) ++
      (M.blackDarts.filter fun i => decide (i ∉ [pD,qD,qS,pS])).flatMap (fun i => S i ++ F i)) := by
    rw [← List.flatMap_append]; exact hPhys.trans (bSplit.flatMap_right _)
  refine hn.trans ?_
  have big := ((corners.append (List.Perm.refl (M.copies T.L legs))).append
    (List.Perm.refl ([] : List MacroVertex))).append phys |>.append (List.Perm.refl old)
  simp only [List.map_nil,List.append_nil] at big ⊢
  refine big.trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,
    List.count_cons,List.count_nil]
  omega

/-- The deleted corner of the shore L of a white bigon. -/
def LiveMap.bigonP (M : LiveMap) (d : ℕ) : ℕ := if M.shore (M.pair d) then M.pair (M.face d) else M.pair d

/-- The deleted corner of the shore R of a white bigon. -/
def LiveMap.bigonQ (M : LiveMap) (d : ℕ) : ℕ := if M.shore (M.pair d) then M.pair d else M.pair (M.face d)

/-- **The four corners of a white bigon by shore** (Theorem 14.10): the deleted corners `pD` (shore L) and `qD`
(shore R) and the surviving corners `face pD` (shore R, after `pD` in its black face) and `face qD` (shore L)
are four distinct black darts; `pD` and `face qD` lie at one vertex, `qD` and `face pD` at the other. -/
theorem LiveMap.WhiteBigonAt.byShore {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d) :
    let pD := M.bigonP d; let qD := M.bigonQ d
    (pD ∈ M.blackDarts ∧ qD ∈ M.blackDarts ∧ M.face pD ∈ M.blackDarts ∧ M.face qD ∈ M.blackDarts) ∧
      (M.shore pD = false ∧ M.shore qD = true ∧ M.shore (M.face pD) = true ∧ M.shore (M.face qD) = false) ∧
      [pD,qD,M.face pD,M.face qD].Nodup ∧
      (M.vertex pD = M.vertex (M.face qD) ∧ M.vertex qD = M.vertex (M.face pD) ∧ M.vertex pD ≠ M.vertex qD) := by
  intro pD qD
  obtain ⟨elt,-,fe,pd,rd,pe,re,bp₁,br₁,bp₂,br₂,fp₁,fp₂⟩ := b.facts col
  obtain ⟨nd0,-⟩ := b.distinct col sh
  obtain ⟨v₁,v₂,v₃⟩ := b.vertices col sh
  obtain ⟨s₁,s₂,s₃⟩ := b.shores col sh
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  unfold pD qD LiveMap.bigonP LiveMap.bigonQ
  cases hs : M.shore (M.pair d)
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [fp₁,fp₂]
    refine ⟨⟨memB _ pd bp₁,memB _ pe bp₂,memB _ rd br₁,memB _ re br₂⟩,⟨hs,?_,?_,?_⟩,?_,⟨v₁.symm,v₂,?_⟩⟩
    · rw [s₂,hs]; rfl
    · rw [s₁,hs]; rfl
    · rw [s₃,hs]
    · exact nd0.perm (List.Perm.cons _ (List.Perm.swap _ _ _))
    · rw [v₂]; exact v₃
  · simp only [↓reduceIte]
    rw [fp₁,fp₂]
    refine ⟨⟨memB _ pe bp₂,memB _ pd bp₁,memB _ re br₂,memB _ rd br₁⟩,⟨?_,hs,?_,?_⟩,?_,⟨v₂,v₁.symm,?_⟩⟩
    · rw [s₂,hs]; rfl
    · rw [s₃,hs]
    · rw [s₁,hs]; rfl
    · refine nd0.perm (List.Perm.symm ?_)
      exact (List.Perm.swap _ _ _).trans
        (List.Perm.cons _ (List.perm_middle (l₁ := [M.pair (M.face d),M.rot (M.face d)]) (l₂ := [])))
    · rw [v₂]; exact fun e => v₃ e.symm

end SymPlGH.Record.Direct
