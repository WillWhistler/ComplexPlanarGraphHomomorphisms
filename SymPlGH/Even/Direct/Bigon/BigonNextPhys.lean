module

public import SymPlGH.Even.Direct.Bigon.BigonNextNodes
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAWords
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAWritten
public import SymPlGH.Even.Direct.Seed.SeedSiteRows

/-!
# The strips moved by the clearings of the black bigon move

See Lemma 14.9. A clearing moves the chain on one leg of a COPY node onto the other
legs, one strip each; read at the old legs, the strips of the moved chain are the strips the darts there receive
(`clearChain_sum_first`, `clearChain_sum_last`), and the new legs are the old legs read through `clearLeg`
(`clearChain_legs_first`, `clearChain_legs_last`). The stem of a dart at `x` other than `bx` after the black bigon move
is the strip of each of the three clearings there followed by its old stem (`tag1Stem_x`), and likewise at `y`
(`tag1Stem_y`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The strip written by a clearing at one of its old legs is one node. -/
theorem clearPrefix_length (label yIn r : ℕ) (ts : List (ℕ × ℕ × ℕ)) (hr : r ∈ ts.map (·.1)) :
    (linkNodes label (clearLeg ts r) ((clearLinks yIn ts).lookup r).toList).length = 1 := by
  obtain ⟨l,hl,-⟩ := clearLinks_lookup yIn ts r hr
  rw [hl]
  obtain ⟨y₁,y₂,n,f⟩ := l
  simp [linkNodes]

/-- **The strips of a clearing chain after its first leg**, read at the old legs. -/
theorem clearChain_sum_first (label base K r : ℕ) (os : List ℕ) (i : ℕ) (nd : (r :: os).Nodup) :
    os.flatMap (fun o => linkNodes label (clearLeg (clearChain base K (r :: os) i) o)
        ((clearLinks (sweepName base K i) (clearChain base K (r :: os) i)).lookup o).toList) =
      stripChain label (sweepName base K (i+2)) (clearChain base K os (i+2)) := by
  have h := stripChain_clearLinks label (sweepName base K i) (clearChain base K (r :: os) i)
    (by rw [clearChain_fst]; exact nd)
  rw [clearChain_fst,List.flatMap_cons] at h
  have e : stripChain label (sweepName base K i) (clearChain base K (r :: os) i) =
      [stripNode label r (sweepName base K i) (sweepName base K (i+2)) (sweepName base K (i+1))] ++
        stripChain label (sweepName base K (i+2)) (clearChain base K os (i+2)) := by
    simp [clearChain,stripChain]
  rw [e] at h
  have len := clearPrefix_length label (sweepName base K i) r (clearChain base K (r :: os) i)
    (by rw [clearChain_fst]; exact List.mem_cons_self)
  exact ((List.append_inj h.symm (by rw [len]; rfl)).2)

/-- **The strips of a clearing chain before its last leg**, read at the old legs. -/
theorem clearChain_sum_last (label base K r : ℕ) (os : List ℕ) (i : ℕ) (nd : (os ++ [r]).Nodup) :
    os.flatMap (fun o => linkNodes label (clearLeg (clearChain base K (os ++ [r]) i) o)
        ((clearLinks (sweepName base K i) (clearChain base K (os ++ [r]) i)).lookup o).toList) =
      stripChain label (sweepName base K i) (clearChain base K os i) := by
  have h := stripChain_clearLinks label (sweepName base K i) (clearChain base K (os ++ [r]) i)
    (by rw [clearChain_fst]; exact nd)
  rw [clearChain_fst,List.flatMap_append,List.flatMap_singleton] at h
  conv at h => lhs; rw [clearChain_append_single,stripChain_append_single]
  have len := clearPrefix_length label (sweepName base K i) r (clearChain base K (os ++ [r]) i)
    (by rw [clearChain_fst]; simp)
  exact ((List.append_inj' h.symm (by rw [len]; rfl)).1)

/-- **The new legs of a clearing chain after its first leg** are its old legs read through `clearLeg`. -/
theorem clearChain_legs_first (base K r : ℕ) (os : List ℕ) (i : ℕ) (nd : (r :: os).Nodup) :
    os.map (clearLeg (clearChain base K (r :: os) i)) = (clearChain base K os (i+2)).map (·.2.1) := by
  have h := clearChain_legs (clearChain base K (r :: os) i) (by rw [clearChain_fst]; exact nd)
  rw [clearChain_fst] at h
  simp only [clearChain,List.map_cons] at h
  exact (List.cons.inj h).2.symm

/-- **The new legs of a clearing chain before its last leg** are its old legs read through `clearLeg`. -/
theorem clearChain_legs_last (base K r : ℕ) (os : List ℕ) (i : ℕ) (nd : (os ++ [r]).Nodup) :
    os.map (clearLeg (clearChain base K (os ++ [r]) i)) = (clearChain base K os i).map (·.2.1) := by
  have h := clearChain_legs (clearChain base K (os ++ [r]) i) (by rw [clearChain_fst]; exact nd)
  rw [clearChain_fst,List.map_append,List.map_singleton] at h
  conv at h => lhs; rw [clearChain_append_single,List.map_append,List.map_singleton]
  exact ((List.append_inj' h (by simp)).1).symm

/-- The strips of a chain moved through a COPY node in the reverse order of its legs, read at the old legs. -/
theorem revChain_sum (label yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)) (nd : (ts.map (·.1)).Nodup) :
    ((ts.map (·.1)).reverse.flatMap fun o => linkNodes label (clearLeg (revChain ts) o)
        ((clearLinks yIn (revChain ts)).lookup o).toList) = stripChain label yIn (revChain ts) := by
  rw [stripChain_clearLinks label yIn (revChain ts) (by rw [revChain_fst]; exact List.nodup_reverse.mpr nd),
    revChain_fst]

section Chains

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- The first clearing chain on the `X` side unfolds as a clearing chain of the root and the other
strips. -/
theorem tag1ChainAX_eq : tag1ChainAX M legs root d b =
    clearChain b 2 (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse) 0 := by
  unfold tag1ChainAX
  rw [revChain_clearChainRev,List.reverse_append,List.reverse_singleton,List.singleton_append]

/-- The second clearing chain on the `X` side unfolds as a clearing chain of the remaining strips
and the linked end. -/
theorem tag1ChainBX_eq : tag1ChainBX M legs root stem fringe d b =
    clearChain b 3 ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]) 0 := by
  unfold tag1ChainBX
  rw [revChain_clearChainRev,List.reverse_cons]

/-- The first clearing chain on the `Y` side unfolds as a clearing chain of the other strips and the
root. -/
theorem tag1ChainAY_eq : tag1ChainAY M legs root d b =
    clearChain b 5 ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]) 0 := by
  unfold tag1ChainAY
  rw [revChain_clearChainRev,List.reverse_cons]

/-- The second clearing chain on the `Y` side unfolds as a clearing chain of the linked end and the
remaining strips. -/
theorem tag1ChainBY_eq : tag1ChainBY M legs root stem d b =
    clearChain b 6 (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse) 0 := by
  unfold tag1ChainBY
  rw [revChain_clearChainRev,List.reverse_append,List.reverse_singleton,List.singleton_append]

/-- The new legs of the other legs at `x` after the first clearing there. -/
theorem tag1ChainAX_legs (nd : (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse).Nodup) :
    (tag1OthersX M legs root d).map (clearLeg (tag1ChainAX M legs root d b)) = tag1RestX M legs root d b := by
  have h : (tag1OthersX M legs root d).reverse.map (clearLeg (tag1ChainAX M legs root d b)) =
      (clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1) := by
    rw [tag1ChainAX_eq]; exact clearChain_legs_first b 2 _ _ 0 nd
  unfold tag1RestX
  rw [← h,List.map_reverse,List.reverse_reverse]

/-- The new legs of the other legs at `x` after the second clearing there. -/
theorem tag1ChainBX_legs (nd : ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup) :
    (tag1RestX M legs root d b).map (clearLeg (tag1ChainBX M legs root stem fringe d b)) =
      (tag1SideX M legs root stem fringe d b).others := by
  have h : (tag1RestX M legs root d b).reverse.map (clearLeg (tag1ChainBX M legs root stem fringe d b)) =
      (clearChain b 3 (tag1RestX M legs root d b).reverse 0).map (·.2.1) := by
    rw [tag1ChainBX_eq]; exact clearChain_legs_last b 3 _ _ 0 nd
  show _ = ((clearChain b 3 (tag1RestX M legs root d b).reverse 0).map (·.2.1)).reverse
  rw [← h,List.map_reverse,List.reverse_reverse]

/-- The new legs of the other legs at `y` after the first clearing there. -/
theorem tag1ChainAY_legs (nd : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup) :
    (tag1OthersY M legs root d).map (clearLeg (tag1ChainAY M legs root d b)) = tag1RestY M legs root d b := by
  have h : (tag1OthersY M legs root d).reverse.map (clearLeg (tag1ChainAY M legs root d b)) =
      (clearChain b 5 (tag1OthersY M legs root d).reverse 0).map (·.2.1) := by
    rw [tag1ChainAY_eq]; exact clearChain_legs_last b 5 _ _ 0 nd
  unfold tag1RestY
  rw [← h,List.map_reverse,List.reverse_reverse]

/-- The new legs of the other legs at `y` after the second clearing there. -/
theorem tag1ChainBY_legs
    (nd : (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup) :
    (tag1RestY M legs root d b).map (clearLeg (tag1ChainBY M legs root stem d b)) =
      (tag1SideY M legs root stem d b).others := by
  have h : (tag1RestY M legs root d b).reverse.map (clearLeg (tag1ChainBY M legs root stem d b)) =
      (clearChain b 6 (tag1RestY M legs root d b).reverse 2).map (·.2.1) := by
    rw [tag1ChainBY_eq]; exact clearChain_legs_first b 6 _ _ 0 nd
  show _ = ((clearChain b 6 (tag1RestY M legs root d b).reverse 2).map (·.2.1)).reverse
  rw [← h,List.map_reverse,List.reverse_reverse]

end Chains

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Sums

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- The strips moved by the first clearing at `x`, read at the other legs. -/
theorem tag1ChainAX_sum (nd : (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse).Nodup) :
    ((tag1OthersX M legs root d).reverse.flatMap fun o => linkNodes (T.strip (M.shore d))
        (clearLeg (tag1ChainAX M legs root d b) o)
        ((clearLinks (sweepName b 2 0) (tag1ChainAX M legs root d b)).lookup o).toList) =
      T.tag1StripsAX M legs root d b := by
  rw [tag1ChainAX_eq]
  exact clearChain_sum_first _ b 2 _ _ 0 nd

/-- The strips moved by the second clearing at `x`, read at the other legs. -/
theorem tag1ChainBX_sum (nd : ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup) :
    ((tag1RestX M legs root d b).reverse.flatMap fun o => linkNodes (T.strip (M.shore d))
        (clearLeg (tag1ChainBX M legs root stem fringe d b) o)
        ((clearLinks (sweepName b 3 0) (tag1ChainBX M legs root stem fringe d b)).lookup o).toList) =
      T.tag1StripsBX M legs root d b := by
  rw [tag1ChainBX_eq]
  exact clearChain_sum_last _ b 3 _ _ 0 nd

/-- The strips moved by the first clearing at `y`, read at the other legs. -/
theorem tag1ChainAY_sum (nd : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup) :
    ((tag1OthersY M legs root d).reverse.flatMap fun o => linkNodes (T.strip (M.shore (M.face d)))
        (clearLeg (tag1ChainAY M legs root d b) o)
        ((clearLinks (sweepName b 5 0) (tag1ChainAY M legs root d b)).lookup o).toList) =
      T.tag1StripsAY M legs root d b := by
  rw [tag1ChainAY_eq]
  exact clearChain_sum_last _ b 5 _ _ 0 nd

/-- The strips moved by the second clearing at `y`, read at the other legs. -/
theorem tag1ChainBY_sum
    (nd : (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup) :
    ((tag1RestY M legs root d b).reverse.flatMap fun o => linkNodes (T.strip (M.shore (M.face d)))
        (clearLeg (tag1ChainBY M legs root stem d b) o)
        ((clearLinks (sweepName b 6 0) (tag1ChainBY M legs root stem d b)).lookup o).toList) =
      T.tag1StripsBY M legs root d b := by
  rw [tag1ChainBY_eq]
  exact clearChain_sum_first _ b 6 _ _ 0 nd

/-- The strips moved by the clearing that closes the face at `x`, read at the legs there. -/
theorem tag1ChainCX_sum (nd : ((tag1SideX M legs root stem fringe d b).others ++
      [(tag1SideX M legs root stem fringe d b).r]).Nodup) :
    (((tag1SideX M legs root stem fringe d b).r :: (tag1SideX M legs root stem fringe d b).others.reverse).flatMap
        fun o => linkNodes (T.strip (!M.shore (M.face d))) (clearLeg (tag1ChainCX M hostIn legs root stem fringe d b) o)
          ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
            (tag1ChainCX M hostIn legs root stem fringe d b)).lookup o).toList) =
      stripChain (T.strip (!M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
        (tag1ChainCX M hostIn legs root stem fringe d b) := by
  have h := revChain_sum (T.strip (!M.shore (M.face d)))
    (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
    (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
      ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0)
    (by rw [clearChain_fst]; exact nd)
  rw [clearChain_fst,List.reverse_append,List.reverse_singleton,List.singleton_append] at h
  exact h

/-- The strips moved by the clearing that closes the face at `y`, read at the legs there. -/
theorem tag1ChainCY_sum (nd : ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).Nodup) :
    (((tag1SideY M legs root stem d b).others.reverse ++ [(tag1SideY M legs root stem d b).r]).flatMap
        fun o => linkNodes (T.strip (M.shore (M.face d))) (clearLeg (tag1ChainCY M hostIn legs root stem fringe d b) o)
          ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
            (tag1ChainCY M hostIn legs root stem fringe d b)).lookup o).toList) =
      stripChain (T.strip (M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
        (tag1ChainCY M hostIn legs root stem fringe d b) := by
  have h := revChain_sum (T.strip (M.shore (M.face d)))
    (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
    (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
    (by rw [clearChain_fst]; exact nd)
  rw [clearChain_fst,List.reverse_cons] at h
  exact h

end Sums

end ReplayTable

section Stems

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- **The stem of a dart at `x` after the black bigon move**: the strips of the three clearings there, then its old
stem. -/
theorem tag1Stem_x (label o : ℕ) (h₁ : o ≠ M.rotBefore (M.pair (M.face d))) (h₂ : o ≠ M.rot (M.rot (M.face d)))
    (hx : M.vertex o = M.vertex d) :
    linkNodes label (tag1Root M hostIn legs root stem fringe d b o) (tag1Stem M hostIn legs root stem fringe d b o) =
      linkNodes label (clearLeg (tag1ChainCX M hostIn legs root stem fringe d b)
          (clearLeg (tag1ChainBX M legs root stem fringe d b) (clearLeg (tag1ChainAX M legs root d b) (root o))))
        ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
          (tag1ChainCX M hostIn legs root stem fringe d b)).lookup (clearLeg (tag1ChainBX M legs root stem fringe d b)
            (clearLeg (tag1ChainAX M legs root d b) (root o)))).toList ++
      linkNodes label (clearLeg (tag1ChainBX M legs root stem fringe d b) (clearLeg (tag1ChainAX M legs root d b) (root o)))
        ((clearLinks (sweepName b 3 0) (tag1ChainBX M legs root stem fringe d b)).lookup
          (clearLeg (tag1ChainAX M legs root d b) (root o))).toList ++
      linkNodes label (clearLeg (tag1ChainAX M legs root d b) (root o))
        ((clearLinks (sweepName b 2 0) (tag1ChainAX M legs root d b)).lookup (root o)).toList ++
      linkNodes label (root o) (stem o) := by
  simp only [tag1Root,tag1Stem,h₁,h₂,hx,↓reduceIte]
  rw [List.append_assoc,List.append_assoc,linkNodes_clearPrefix,linkNodes_clearPrefix,linkNodes_clearPrefix]
  simp only [List.append_assoc]

/-- **The stem of a dart at `y` after the black bigon move**: the strips of the three clearings there, then its old
stem. -/
theorem tag1Stem_y (label o : ℕ) (h₁ : o ≠ M.rotBefore (M.pair (M.face d))) (h₂ : o ≠ M.rot (M.rot (M.face d)))
    (hnx : M.vertex o ≠ M.vertex d) (hy : M.vertex o = M.vertex (M.face d)) :
    linkNodes label (tag1Root M hostIn legs root stem fringe d b o) (tag1Stem M hostIn legs root stem fringe d b o) =
      linkNodes label (clearLeg (tag1ChainCY M hostIn legs root stem fringe d b)
          (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))))
        ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
          (tag1ChainCY M hostIn legs root stem fringe d b)).lookup (clearLeg (tag1ChainBY M legs root stem d b)
            (clearLeg (tag1ChainAY M legs root d b) (root o)))).toList ++
      linkNodes label (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)))
        ((clearLinks (sweepName b 6 0) (tag1ChainBY M legs root stem d b)).lookup
          (clearLeg (tag1ChainAY M legs root d b) (root o))).toList ++
      linkNodes label (clearLeg (tag1ChainAY M legs root d b) (root o))
        ((clearLinks (sweepName b 5 0) (tag1ChainAY M legs root d b)).lookup (root o)).toList ++
      linkNodes label (root o) (stem o) := by
  have hed : M.vertex (M.face d) ≠ M.vertex d := fun h => hnx (hy.trans h)
  simp only [tag1Root,tag1Stem,h₁,h₂,hnx,hy,hed,↓reduceIte]
  rw [List.append_assoc,List.append_assoc,linkNodes_clearPrefix,linkNodes_clearPrefix,linkNodes_clearPrefix]
  simp only [List.append_assoc]

/-- The stem of a dart away from `x` and `y` is kept by the black bigon move. -/
theorem tag1Stem_rest (label o : ℕ) (h₁ : o ≠ M.rotBefore (M.pair (M.face d))) (h₂ : o ≠ M.rot (M.rot (M.face d)))
    (hnx : M.vertex o ≠ M.vertex d) (hny : M.vertex o ≠ M.vertex (M.face d)) :
    linkNodes label (tag1Root M hostIn legs root stem fringe d b o) (tag1Stem M hostIn legs root stem fringe d b o) =
      linkNodes label (root o) (stem o) := by
  simp only [tag1Root,tag1Stem,h₁,h₂,hnx,hny,↓reduceIte]

/-- The stem of the bare corner `bx` after the black bigon move: the last strip of the closing clearing at `x`. -/
theorem tag1Stem_bx (label : ℕ) :
    linkNodes label (tag1Root M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))))
        (tag1Stem M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d)))) =
      linkNodes label (clearLeg (tag1ChainCX M hostIn legs root stem fringe d b)
          (tag1SideX M legs root stem fringe d b).r)
        ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
          (tag1ChainCX M hostIn legs root stem fringe d b)).lookup (tag1SideX M legs root stem fringe d b).r).toList := by
  simp only [tag1Root,tag1Stem,↓reduceIte]
  rfl

/-- The stem of the bare corner `ay` after the black bigon move: the first strip of the closing clearing at `y`. -/
theorem tag1Stem_ay (label : ℕ) (ne : M.rot (M.rot (M.face d)) ≠ M.rotBefore (M.pair (M.face d))) :
    linkNodes label (tag1Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
        (tag1Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d)))) =
      linkNodes label (clearLeg (tag1ChainCY M hostIn legs root stem fringe d b)
          (tag1SideY M legs root stem d b).r)
        ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
          (tag1ChainCY M hostIn legs root stem fringe d b)).lookup (tag1SideY M legs root stem d b).r).toList := by
  simp only [tag1Root,tag1Stem,ne,↓reduceIte]
  rfl

end Stems

end SymPlGH.Record.Direct
