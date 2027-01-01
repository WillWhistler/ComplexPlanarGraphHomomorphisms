module

public import SymPlGH.Even.Direct.Tag3.Tag3Recipes
public import SymPlGH.Even.Direct.White.WhiteBigonMove

/-!
# The growth of the drawing through the chord of a white bigon

See Section 14. The move read as one chord
replaces the old region of the chord by the COPY nodes without the deleted roots, the interior, the surviving corner and
the unfolded segment, three nodes for every corner of the segment (`tag3WriteChord_grows`). The segment has a corner
for every dart of the run of the merged face and for every fringe leaf on it, so at most the black darts and the
fringe leaves (`chordSeg_le`). The new nodes are coupons of COPY, of corners and of strips, grouping junctions and the
renamed interior: no decoder (`tag3WriteChord_decoders`), at most the new nodes physical (`tag3WriteChord_phys`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The unfolded fresh ribbons are at most four per segment. -/
theorem length_unfoldFresh_le (m : Macro) (aW : ℕ) : ∀ ts : List SegTerm, (unfoldFresh m aW ts).length ≤ 4 * ts.length
  | [] => le_rfl
  | [_] => by simp [unfoldFresh]
  | t :: t' :: ts => by
      have := length_unfoldFresh_le m aW (t' :: ts)
      simp only [unfoldFresh, List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega

/-- There is one fringe term per leaf. -/
theorem length_fringeTerms (base : ℕ) : ∀ (j : ℕ) (fs : List FringeLeaf), (fringeTerms base j fs).length = fs.length
  | _, [] => rfl
  | j, f :: fs => by simp only [fringeTerms, List.length_cons, length_fringeTerms base (j + 1) fs]

/-- The chord terms are one per chord leg plus one per fringe leaf. -/
theorem length_chordTerms (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ) : ∀ (j : ℕ) (os : List ℕ),
    (chordTerms M fringe base j os).length = (os.map fun o => 1 + (fringe o).length).sum
  | _, [] => rfl
  | j, o :: os => by
      simp only [chordTerms, List.length_cons, List.length_append, length_fringeTerms,
        length_chordTerms M fringe base (j + 1 + (fringe o).length) os, List.map_cons, List.sum_cons]
      omega

/-- Sums over a sublist up to permutation are at most the full sum. -/
theorem sum_le_of_subperm {l L : List ℕ} (h : l.Subperm L) (F : ℕ → ℕ) : (l.map F).sum ≤ (L.map F).sum := by
  obtain ⟨l', p, s⟩ := h
  rw [← (p.map F).sum_eq]
  exact nodeSum_sublist_le' (s.map F)
where
  nodeSum_sublist_le' : ∀ {a b : List ℕ}, a.Sublist b → a.sum ≤ b.sum
    | _, _, .slnil => le_rfl
    | _, _, .cons x h => by have := nodeSum_sublist_le' h; simp only [List.sum_cons]; omega
    | _, _, .cons_cons x h => by have := nodeSum_sublist_le' h; simp only [List.sum_cons]; omega

/-- **The segment of a chord** has at most a corner for every black dart and for every fringe leaf (Theorem 14.10). -/
theorem chordSeg_le {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (bg : M.WhiteBigonAt d) (fringe : ℕ → List FringeLeaf) (base : ℕ) :
    (chordSeg M fringe base d).length ≤ M.blackDarts.length + leafTotal M fringe (fun _ => 1) := by
  obtain ⟨q, -, -, -, nd, inB, -, -, -⟩ := chordDarts_facts col sh bg
  have sub : (M.chordDarts d).Subperm M.blackDarts := List.subperm_of_subset nd inB
  unfold chordSeg
  rw [length_chordTerms]
  have h₁ := sum_le_of_subperm sub fun o => 1 + (fringe o).length
  have e : (M.blackDarts.map fun o => 1 + (fringe o).length).sum =
      M.blackDarts.length + leafTotal M fringe (fun _ => 1) := by
    unfold leafTotal
    rw [List.sum_map_add]
    congr 1
    · simp
    · congr 1
      refine List.map_congr_left fun k _ => ?_
      simp
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- There are three unfolded nodes per segment. -/
theorem length_unfoldNodes (e₀ aW : ℕ) : ∀ (h yIn b yOut : ℕ) (ts : List SegTerm),
    (T.unfoldNodes e₀ aW h yIn b yOut ts).length = 3 * ts.length
  | _, _, _, _, [] => rfl
  | _, _, _, _, [_] => rfl
  | h, yIn, b, yOut, t :: t' :: ts => by
      have := length_unfoldNodes e₀ aW t.x t.y b yOut (t' :: ts)
      simp only [unfoldNodes, List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega

/-- The unfolded nodes are not decoder nodes. -/
theorem decNode_unfoldNodes (e₀ aW : ℕ) : ∀ (h yIn b yOut : ℕ) (ts : List SegTerm),
    ∀ v ∈ T.unfoldNodes e₀ aW h yIn b yOut ts, T.decNode v = false
  | _, _, _, _, [], _, hv => absurd hv List.not_mem_nil
  | h, yIn, b, yOut, [t], v, hv => by
      simp only [unfoldNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact T.decNode_strip _ _ _ _ _
      · rfl
      · exact T.decNode_corner _ _ _ _
  | h, yIn, b, yOut, t :: t' :: ts, v, hv => by
      simp only [unfoldNodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | rfl | rfl) | hv
      · exact T.decNode_strip _ _ _ _ _
      · rfl
      · exact T.decNode_corner _ _ _ _
      · exact decNode_unfoldNodes e₀ aW t.x t.y b yOut (t' :: ts) v hv

/-- The unfolded chord has the new nodes plus three per segment plus three. -/
theorem length_chordUnfolded (legsX legsY : List ℕ) (Onew : List MacroVertex) (n : ChordNames) (e₀ aW : ℕ)
    (ts : List SegTerm) : (T.chordUnfolded legsX legsY Onew n e₀ aW ts).length = Onew.length + 3 * ts.length + 3 := by
  simp only [chordUnfolded, List.length_append, List.length_cons, List.length_nil, length_unfoldNodes,
    List.length_map]
  omega

/-- The fresh ribbons of a chord segment are bounded. -/
theorem length_chordSegFresh (m : Macro) (n : ChordNames) (IO : List ℕ) (aW : ℕ) (ts : List SegTerm) :
    (chordSegFresh m n IO aW ts).length ≤ IO.length + 4 * ts.length + 2 := by
  have := length_unfoldFresh_le m aW (ts.map SegTerm.xOut)
  simp only [chordSegFresh, List.length_append, List.length_cons, List.length_map, List.length_singleton,
    List.length_nil] at this ⊢
  omega

/-- The chord preparation grows the drawing by at most one node. -/
theorem chordPrepared_grows (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d : ℕ) (m : Macro) :
    Grows m (chordPrepared M fringe base d m) 0 0 1 0 :=
  ((Grows.rename _ m).trans (Grows.extendWords _ _)).mono (by omega) (by omega) (by simp) (by omega)

/-- **The growth of the drawing through the chord**: the interior, three nodes for every corner of the segment and
three more; the internal ribbons of the chord, four for every corner and two more; one word. -/
theorem tag3WriteChord_grows (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (base : ℕ) (m : Macro) :
    ∃ c, Grows m (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m)
      (Oold.length + 3 * (chordSeg M fringe base d).length + 3) (IO.length + 4 * (chordSeg M fringe base d).length + 2)
      1 c := by
  have g₁ := chordPrepared_grows M fringe base d m
  have g₂ := Grows.replaceRegion (chordPrepared M fringe base d m)
    (segCorners T.L (chordNamesOf M hostIn root d e₁ u w e₃ base).d (chordRest M fringe base d) ++
      T.chordOld ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
        ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)) Oold
        (chordNamesOf M hostIn root d e₁ u w e₃ base))
    (T.chordUnfolded ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
      ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d))
      (chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold) (chordNamesOf M hostIn root d e₁ u w e₃ base)
      m.1.length (m.address e₃) (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d))
    ((liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d).map SegTerm.out ++
      (chordNamesOf M hostIn root d e₁ u w e₃ base).oldInner IO)
    (chordSegFresh (chordPrepared M fringe base d m) (chordNamesOf M hostIn root d e₁ u w e₃ base) IO (m.address e₃)
      (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d))
  have hs := chordSeg_eq M fringe base d
  have hn := T.length_chordUnfolded ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
    ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d))
    (chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold) (chordNamesOf M hostIn root d e₁ u w e₃ base)
    m.1.length (m.address e₃) (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d)
  have hf := length_chordSegFresh (chordPrepared M fringe base d m) (chordNamesOf M hostIn root d e₁ u w e₃ base) IO
    (m.address e₃) (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d)
  have hs' : (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d).length =
      (chordSeg M fringe base d).length := by rw [hs]
  have hO : (chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold).length = Oold.length := by
    simp [chordInterior]
  exact ⟨_, (g₁.trans g₂).mono (by omega) (by omega) (by omega) le_rfl⟩

/-- **The physical nodes after the chord** are at most those before and the new nodes. -/
theorem tag3WriteChord_phys (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (base : ℕ) (m : Macro) :
    T.physNodeCount (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) ≤
      T.physNodeCount m + Oold.length + 3 * (chordSeg M fringe base d).length + 3 := by
  rw [T.physNodeCount_eq, T.physNodeCount_eq]
  unfold tag3WriteChord tag3WriteChordSeg
  refine (nodeSum_replaceRegion_le _ _ _ _ _ _).trans ?_
  have e : nodeSum (indic T.physNode) (chordPrepared M fringe base d m).2.2 = nodeSum (indic T.physNode) m.2.2 := by
    unfold chordPrepared
    rw [Macro.extendWords]
    exact nodeSum_rename _ _ (fun v => rfl) m
  rw [e]
  have l := nodeSum_le_mul_length (indic T.physNode) 1 (T.chordUnfolded
    ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
    ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d))
    (chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold) (chordNamesOf M hostIn root d e₁ u w e₃ base)
    m.1.length (m.address e₃) (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d))
    (fun v _ => indic_le_one _ v)
  rw [T.length_chordUnfolded] at l
  have hs : (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d).length =
      (chordSeg M fringe base d).length := by rw [chordSeg_eq]
  have hO : (chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold).length = Oold.length := by
    simp [chordInterior]
  omega

/-- **No decoder is written by the chord** when its interior has none. -/
theorem tag3WriteChord_decoders (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (base : ℕ) (m : Macro)
    (hO : ∀ v ∈ Oold, T.decNode v = false) :
    T.decoderNodeCount (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) ≤
      T.decoderNodeCount m := by
  rw [T.decoderNodeCount_eq, T.decoderNodeCount_eq]
  unfold tag3WriteChord tag3WriteChordSeg
  refine (nodeSum_replaceRegion_le _ _ _ _ _ _).trans ?_
  have e : nodeSum (indic T.decNode) (chordPrepared M fringe base d m).2.2 = nodeSum (indic T.decNode) m.2.2 := by
    unfold chordPrepared
    rw [Macro.extendWords]
    exact nodeSum_rename _ _ (fun v => rfl) m
  rw [e]
  have z : nodeSum (indic T.decNode) (T.chordUnfolded
      ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
      ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d))
      (chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold) (chordNamesOf M hostIn root d e₁ u w e₃ base)
      m.1.length (m.address e₃) (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d)) = 0 := by
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    simp only [chordUnfolded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl) | hv) | rfl | hv
    · simp [indic, T.decNode_copy]
    · simp [indic, T.decNode_copy]
    · obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
      show indic T.decNode v' = 0
      simp [indic, hO v' hv']
    · simp [indic, T.decNode_corner]
    · simp [indic, T.decNode_unfoldNodes _ _ _ _ _ _ _ v hv]
  omega

end ReplayTable

end SymPlGH.Record.Direct
