module

public import SymPlGH.Even.Direct.PhysPart
public import SymPlGH.Even.Direct.Bigon.BigonPrepareState

/-!
# The physical nodes after the preparation of the black bigon move

See Lemma 14.9. Through the preparation of the black bigon move the physical nodes
of a written state become the two endpoints of the sweep (`sideNodes`, `sideNodesV`), the interval of leaves, and the
rest `tag1PrepRest`: the physical nodes away from the four darts of the move, the two-leg COPY nodes of the bare
corners, and the strips that the four clearings moved onto the other legs of the two endpoints
(`tag1Prepare_physOf`). So the physical nodes among the other nodes of the state of the sweep are those of
`tag1PrepRest` (`tag1Prepare_restPhys`).

* `tag1RestX`, `tag1RestY`, `tag1StripsAX`, `tag1StripsBX`, `tag1StripsAY`, `tag1StripsBY`, `tag1PrepRest`.
* `tag1Pre₃`, `tag1Pre₄`, `tag1Pre₅`, `tag1Pre₆`, `tag1Pre₇`: the drawings along the preparation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The chain of a clearing crossing the legs `os ++ [r]` from the last: the strip on `r` first. -/
theorem stripChain_clearRev_last (label base K : ℕ) (os : List ℕ) (r : ℕ) :
    stripChain label (sweepName base K 0) (revChain (clearChainRev base K (os ++ [r]))) =
      stripNode label r (sweepName base K 0) (sweepName base K 2) (sweepName base K 1) ::
        stripChain label (sweepName base K 2) (clearChain base K os.reverse 2) := by
  rw [revChain_clearChainRev,List.reverse_append,List.reverse_singleton,List.singleton_append]
  rfl

/-- The chain of a clearing crossing the legs `r :: os` from the last: the strip on `r` last. -/
theorem stripChain_clearRev_first (label base K : ℕ) (os : List ℕ) (r : ℕ) :
    stripChain label (sweepName base K 0) (revChain (clearChainRev base K (r :: os))) =
      stripChain label (sweepName base K 0) (clearChain base K os.reverse 0) ++
        [stripNode label r (sweepName base K (2 * os.length)) (sweepName base K (2 * os.length + 2))
          (sweepName base K (2 * os.length + 1))] := by
  rw [revChain_clearChainRev,List.reverse_cons,clearChain_append_single,stripChain_append_single]
  simp only [List.length_reverse,Nat.zero_add]
  rw [show sweepName base K 0 = sweepName base K (0 + 0) from rfl,chainOut_clearChain]
  simp only [List.length_reverse,Nat.zero_add]

/-- The new legs of a clearing crossing the legs `os ++ [r]` from the last. -/
theorem clearChainRev_new_last (base K : ℕ) (os : List ℕ) (r : ℕ) :
    (clearChainRev base K (os ++ [r])).map (·.2.1) =
      ((clearChain base K os.reverse 2).map (·.2.1)).reverse ++ [sweepName base K 1] := by
  rw [clearChainRev_new,List.reverse_append,List.reverse_singleton,List.singleton_append]
  simp [clearChain]

/-- The new legs of a clearing crossing the legs `r :: os` from the last. -/
theorem clearChainRev_new_first (base K : ℕ) (os : List ℕ) (r : ℕ) :
    (clearChainRev base K (r :: os)).map (·.2.1) =
      sweepName base K (2 * os.length + 1) :: ((clearChain base K os.reverse 0).map (·.2.1)).reverse := by
  rw [clearChainRev_new,List.reverse_cons,clearChain_append_single]
  simp

/-- The new legs of the other legs at `x` after the first clearing there. -/
def tag1RestX (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (d b : ℕ) : List ℕ :=
  ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse

/-- The new legs of the other legs at `y` after the first clearing there. -/
def tag1RestY (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (d b : ℕ) : List ℕ :=
  ((clearChain b 5 (tag1OthersY M legs root d).reverse 0).map (·.2.1)).reverse

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Pre

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- The strips moved onto the other legs at `x` by the first clearing there. -/
def tag1StripsAX : List MacroVertex :=
  stripChain (T.strip (M.shore d)) (sweepName b 2 2) (clearChain b 2 (tag1OthersX M legs root d).reverse 2)

/-- The strips moved onto the other legs at `x` by the second clearing there. -/
def tag1StripsBX : List MacroVertex :=
  stripChain (T.strip (M.shore d)) (sweepName b 3 0) (clearChain b 3 (tag1RestX M legs root d b).reverse 0)

/-- The strips moved onto the other legs at `y` by the first clearing there. -/
def tag1StripsAY : List MacroVertex :=
  stripChain (T.strip (M.shore (M.face d))) (sweepName b 5 0) (clearChain b 5 (tag1OthersY M legs root d).reverse 0)

/-- The strips moved onto the other legs at `y` by the second clearing there. -/
def tag1StripsBY : List MacroVertex :=
  stripChain (T.strip (M.shore (M.face d))) (sweepName b 6 2) (clearChain b 6 (tag1RestY M legs root d b).reverse 2)

/-- **The physical other nodes after the preparation of the black bigon move**: the physical nodes away from the four
darts, the two-leg COPY nodes of the bare corners, and the strips moved onto the other legs of `x` and `y`. -/
def tag1PrepRest : List MacroVertex :=
  blackBigonRest T M hostIn legs [] root stem fringe d ++
    [copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),sweepName b 0 3],
      copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4]] ++
    T.tag1StripsAX M legs root d b ++ T.tag1StripsBX M legs root d b ++ T.tag1StripsAY M legs root d b ++
    T.tag1StripsBY M legs root d b

/-- The drawing after the two two-leg COPY nodes of the bare corners and the two readings of the COPY nodes from the
corners of the face. -/
def tag1Pre₃ (m : Macro) : Macro :=
  T.permCopy (T.permCopy (T.insertHostCopy (T.insertHostCopy (m.extendWords [.empty]) (T.L.corner (M.shore d))
      (legName (M.name (M.rotBefore (M.pair (M.face d))))) (hostIn (M.rotBefore (M.pair (M.face d))))
      (hostName (M.name (M.rotBefore (M.pair (M.face d))))) (sweepName b 0 3))
      (T.L.corner (M.shore (M.face d))) (legName (M.name (M.rot (M.rot (M.face d)))))
      (hostIn (M.rot (M.rot (M.face d)))) (hostName (M.name (M.rot (M.rot (M.face d))))) (sweepName b 0 4))
      (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
    (legs (M.vertex (M.face d))) (rotateAt (root (M.face d)) (legs (M.vertex (M.face d))))

/-- The drawing after the pass of the corner of `d`. -/
def tag1Pre₄ (m : Macro) : Macro :=
  T.passOpt (T.tag1Pre₃ M hostIn legs root d b m) (M.shore d) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d)
    (linkEnd (root d) (stem d)) (hostIn d) (hostIn (M.face d)) (hostName (M.name d)) (sweepName b 0 0)
    (sweepName b 0 1) (sweepName b 0 2) m.1.length

/-- The drawing after the first half of the preparation of `x`. -/
def tag1Pre₅ (m : Macro) : Macro :=
  T.sideA (T.tag1Pre₄ M hostIn legs root stem fringe d b m) (M.shore d) (root d)
    (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))])
    (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1 m.1.length

/-- The drawing after the preparation of `x`. -/
def tag1Pre₆ (m : Macro) : Macro :=
  T.sideBX (T.tag1Pre₅ M hostIn legs root stem fringe d b m) (M.shore d)
    (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)))
    (sweepName b 2 1) (((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse)
    ((sweepName b 2 0,sweepName b 2 2,root (M.rotBefore (M.pair (M.face d))),false) ::
      stem (M.rotBefore (M.pair (M.face d)))) b 3 m.1.length

/-- The drawing after the first half of the preparation of `y`. -/
def tag1Pre₇ (m : Macro) : Macro :=
  T.sideA (T.tag1Pre₆ M hostIn legs root stem fringe d b m) (M.shore (M.face d)) (root (M.face d))
    (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) (stem (M.face d)) b 4 m.1.length

end Pre

/-- **The first half of the preparation of an endpoint, on the physical nodes**: the COPY node and the stem of the
corner of the face give way to the chain moved onto the other legs and the COPY node read from the corner leg. -/
theorem physOf_sideA (m : Macro) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink) (base K e₀ : ℕ)
    (P : List MacroVertex)
    (h : (T.physOf m.2.2).Perm (copyNode T.L (ra :: others) :: (linkNodes (T.strip t) ra La ++ P))) :
    (T.physOf (T.sideA m t ra others La base K e₀).2.2).Perm
      (P ++ (stripChain (T.strip t) (sweepName base (K+1) 0) (revChain (clearChainRev base (K+1) others)) ++
        [copyNode T.L (linkEnd ra La :: (clearChainRev base (K+1) others).map (·.2.1))])) := by
  set m₁ := T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others with hm₁
  have h₁ : (T.physOf m₁.2.2).Perm ((linkNodes (T.strip t) ra La ++ P) ++
      [copyNode T.L (sweepName base K 0 :: others),
        stripNode (T.strip t) ra (sweepName base K 1) (sweepName base K 2) (sweepName base K 0)]) :=
    T.physOf_step (R := [copyNode T.L (ra :: others)]) (fun v hv => by
      rw [List.mem_singleton.mp hv]; exact T.physNode_copy _) h
      (fun X hn => T.physOf_insertStrip m t ra _ _ _ e₀ others X hn)
  have h₂ : (T.physOf (T.clearOpt m₁ t (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La)
      (clearChainRev base (K+1) others) (sweepName base (K+1) 0)
      (chainOut (sweepName base (K+1) 0) (clearChainRev base (K+1) others)) e₀).2.2).Perm
      (P ++ ((if ((sweepName base K 1,sweepName base K 2,ra,false) :: La : List StripLink) = [] then [] else
        stripChain (T.strip t) (sweepName base (K+1) 0) (revChain (clearChainRev base (K+1) others))) ++
        [copyNode T.L (linkEnd (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ::
          clearOthers ((sweepName base K 1,sweepName base K 2,ra,false) :: La) others
            (clearChainRev base (K+1) others))])) := by
    refine T.physOf_step (R := copyNode T.L (sweepName base K 0 :: others) :: linkNodes (T.strip t) (sweepName base K 0)
      ((sweepName base K 1,sweepName base K 2,ra,false) :: La)) (fun v hv => ?_) (h₁.trans ?_)
      (fun X hn => T.physOf_clearOpt m₁ t _ others _ _ _ _ e₀ X hn (clearChainRev_fst base (K+1) others) rfl)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
    · rw [List.perm_iff_count]; intro v
      simp only [linkNodes,Bool.false_eq_true,↓reduceIte,List.count_append,List.count_cons,List.count_nil,
        List.cons_append]
      omega
  refine h₂.trans (List.Perm.of_eq ?_)
  simp only [clearOthers,List.cons_ne_nil,↓reduceIte,linkEnd]

/-- **The second half of the preparation of the endpoint `x`, on the physical nodes**: the COPY node read from the bare
corner and its stem give way to the chain moved onto the corner of the face and the other legs, and the COPY node read
from the new leg of the corner of the face. -/
theorem physOf_sideBX (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ)
    (P : List MacroVertex) (lne : L ≠ [])
    (h : (T.physOf m.2.2).Perm (copyNode T.L (ℓ :: (rest ++ [f])) :: (linkNodes (T.strip t) f L ++ P))) :
    (T.physOf (T.sideBX m t ℓ f rest L base K e₀).2.2).Perm
      (P ++ (stripChain (T.strip t) (sweepName base K 0) (revChain (clearChainRev base K (ℓ :: rest))) ++
        [copyNode T.L (sweepName base K (2 * rest.length + 1) ::
          (((clearChain base K rest.reverse 0).map (·.2.1)).reverse ++ [linkEnd f L]))])) := by
  set m₁ := T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest) with hm₁
  have h₁ : (T.physOf m₁.2.2).Perm ((linkNodes (T.strip t) f L ++ P) ++ [copyNode T.L (f :: ℓ :: rest)]) :=
    T.physOf_step (R := [copyNode T.L (ℓ :: (rest ++ [f]))]) (fun v hv => by
      rw [List.mem_singleton.mp hv]; exact T.physNode_copy _) h (fun X hn => T.physOf_permCopy m _ _ X hn)
  set m₂ := T.clearOpt m₁ t f L (clearChainRev base K (ℓ :: rest)) (sweepName base K 0)
    (chainOut (sweepName base K 0) (clearChainRev base K (ℓ :: rest))) e₀ with hm₂
  have h₂ : (T.physOf m₂.2.2).Perm (P ++ ((if L = [] then [] else
      stripChain (T.strip t) (sweepName base K 0) (revChain (clearChainRev base K (ℓ :: rest)))) ++
      [copyNode T.L (linkEnd f L :: clearOthers L (ℓ :: rest) (clearChainRev base K (ℓ :: rest)))])) := by
    refine T.physOf_step (R := copyNode T.L (f :: ℓ :: rest) :: linkNodes (T.strip t) f L) (fun v hv => ?_)
      (h₁.trans ?_) (fun X hn => T.physOf_clearOpt m₁ t f (ℓ :: rest) L _ _ _ e₀ X hn
        (clearChainRev_fst base K (ℓ :: rest)) rfl)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
    · rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append]
      omega
  have e₂ : (if L = [] then [] else
      stripChain (T.strip t) (sweepName base K 0) (revChain (clearChainRev base K (ℓ :: rest)))) =
      stripChain (T.strip t) (sweepName base K 0) (revChain (clearChainRev base K (ℓ :: rest))) :=
    ite_eq_right_iff.mpr fun h => absurd h lne
  have e₃ : clearOthers L (ℓ :: rest) (clearChainRev base K (ℓ :: rest)) =
      (clearChainRev base K (ℓ :: rest)).map (·.2.1) := by simp only [clearOthers,lne,↓reduceIte]
  rw [e₂,e₃] at h₂
  have h₃ := T.physOf_step (m := m₂)
    (m' := T.permCopy m₂ (linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (fun p : ℕ × ℕ × ℕ => p.2.1))
      (sweepName base K (2 * rest.length + 1) :: (((clearChain base K rest.reverse 0).map (·.2.1)).reverse ++
        [linkEnd f L])))
    (R := [copyNode T.L (linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (fun p : ℕ × ℕ × ℕ => p.2.1))])
    (P := P ++ stripChain (T.strip t) (sweepName base K 0) (revChain (clearChainRev base K (ℓ :: rest))))
    (fun v hv => by rw [List.mem_singleton.mp hv]; exact T.physNode_copy _)
    (h₂.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega))
    (fun X hn => T.physOf_permCopy m₂ _ _ X hn)
  exact h₃.trans (by
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega)

/-- **The second half of the preparation of the endpoint `y`, on the physical nodes.** -/
theorem physOf_sideBY (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ)
    (P : List MacroVertex) (lne : L ≠ [])
    (h : (T.physOf m.2.2).Perm (copyNode T.L (ℓ :: f :: rest) :: (linkNodes (T.strip t) f L ++ P))) :
    (T.physOf (T.sideBY m t ℓ f rest L base K e₀).2.2).Perm
      (P ++ (stripChain (T.strip t) (sweepName base K 0) (revChain (clearChainRev base K (rest ++ [ℓ]))) ++
        [copyNode T.L (sweepName base K 1 :: linkEnd f L ::
            ((clearChain base K rest.reverse 2).map (·.2.1)).reverse)])) := by
  set m₁ := T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ])) with hm₁
  have h₁ : (T.physOf m₁.2.2).Perm ((linkNodes (T.strip t) f L ++ P) ++ [copyNode T.L (f :: (rest ++ [ℓ]))]) :=
    T.physOf_step (R := [copyNode T.L (ℓ :: f :: rest)]) (fun v hv => by
      rw [List.mem_singleton.mp hv]; exact T.physNode_copy _) h (fun X hn => T.physOf_permCopy m _ _ X hn)
  set m₂ := T.clearOpt m₁ t f L (clearChainRev base K (rest ++ [ℓ])) (sweepName base K 0)
    (chainOut (sweepName base K 0) (clearChainRev base K (rest ++ [ℓ]))) e₀ with hm₂
  have h₂ : (T.physOf m₂.2.2).Perm (P ++ ((if L = [] then [] else
      stripChain (T.strip t) (sweepName base K 0) (revChain (clearChainRev base K (rest ++ [ℓ])))) ++
      [copyNode T.L (linkEnd f L :: clearOthers L (rest ++ [ℓ]) (clearChainRev base K (rest ++ [ℓ])))])) := by
    refine T.physOf_step (R := copyNode T.L (f :: (rest ++ [ℓ])) :: linkNodes (T.strip t) f L) (fun v hv => ?_)
      (h₁.trans ?_) (fun X hn => T.physOf_clearOpt m₁ t f (rest ++ [ℓ]) L _ _ _ e₀ X hn
        (clearChainRev_fst base K (rest ++ [ℓ])) rfl)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
    · rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append]
      omega
  have e₂ : (if L = [] then [] else
      stripChain (T.strip t) (sweepName base K 0) (revChain (clearChainRev base K (rest ++ [ℓ])))) =
      stripChain (T.strip t) (sweepName base K 0) (revChain (clearChainRev base K (rest ++ [ℓ]))) :=
    ite_eq_right_iff.mpr fun h => absurd h lne
  have e₃ : clearOthers L (rest ++ [ℓ]) (clearChainRev base K (rest ++ [ℓ])) =
      (clearChainRev base K (rest ++ [ℓ])).map (·.2.1) := by simp only [clearOthers,lne,↓reduceIte]
  rw [e₂,e₃] at h₂
  have h₃ := T.physOf_step (m := m₂)
    (m' := T.permCopy m₂ (linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (fun p : ℕ × ℕ × ℕ => p.2.1))
      (sweepName base K 1 :: linkEnd f L :: ((clearChain base K rest.reverse 2).map (·.2.1)).reverse))
    (R := [copyNode T.L (linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (fun p : ℕ × ℕ × ℕ => p.2.1))])
    (P := P ++ stripChain (T.strip t) (sweepName base K 0) (revChain (clearChainRev base K (rest ++ [ℓ]))))
    (fun v hv => by rw [List.mem_singleton.mp hv]; exact T.physNode_copy _)
    (h₂.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega))
    (fun X hn => T.physOf_permCopy m₂ _ _ X hn)
  exact h₃.trans (by
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega)

/-- The rest of the black bigon move with old nodes is the move with no old nodes followed by the
old nodes. -/
theorem blackBigonRest_old (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) :
    blackBigonRest T M hostIn legs old root stem fringe d =
      blackBigonRest T M hostIn legs [] root stem fringe d ++ old := by
  simp only [blackBigonRest,List.append_nil]

/-- The nodes of the rest of a written state at a black bigon, its old nodes left out, are physical. -/
theorem physNode_blackBigonRest (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ)
    (dec : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore)
    (bxB : M.rotBefore (M.pair (M.face d)) ∈ M.blackDarts) (ayB : M.rot (M.rot (M.face d)) ∈ M.blackDarts) :
    ∀ v ∈ blackBigonRest T M hostIn legs [] root stem fringe d, T.physNode v = true := by
  intro v hv
  simp only [blackBigonRest,List.append_nil,List.mem_append] at hv
  rcases hv with (((h | h) | h) | h) | h
  · exact T.physNode_path _ (dec _ bxB) v h
  · exact T.physNode_path _ (dec _ ayB) v h
  · obtain ⟨i,-,rfl⟩ := List.mem_map.mp h
    exact T.physNode_corner (M.shore i) _ _ _
  · obtain ⟨w,-,rfl⟩ := List.mem_map.mp h
    exact T.physNode_copy _
  · obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · exact T.physNode_linkNodes _ _ _ v h
    · exact T.physNode_path _ (dec i (List.mem_filter.mp hi).1) v h

/-- **The physical nodes of a written state at a black bigon** (Section 14): the two COPY nodes and the four
corners of the move, the stems and leaves of the four darts, and the physical rest. -/
theorem tag1_physOf_start (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d)
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (T.physOf m.2.2).Perm (copyNode T.L (legs (M.vertex d)) :: copyNode T.L (legs (M.vertex (M.face d))) ::
      M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn (M.face d) ::
      M.cornerOf T.L hostIn (M.rotBefore (M.pair (M.face d))) :: M.cornerOf T.L hostIn (M.rot (M.rot (M.face d))) ::
      (linkNodes (T.strip (M.shore d)) (root d) (stem d) ++
        linkNodes (T.strip (M.shore (M.rotBefore (M.pair (M.face d))))) (root (M.rotBefore (M.pair (M.face d))))
          (stem (M.rotBefore (M.pair (M.face d)))) ++
        linkNodes (T.strip (M.shore (M.face d))) (root (M.face d)) (stem (M.face d)) ++
        linkNodes (T.strip (M.shore (M.rot (M.rot (M.face d))))) (root (M.rot (M.rot (M.face d))))
          (stem (M.rot (M.rot (M.face d)))) ++
        (fringe d).flatMap (FringeLeaf.nodes T) ++ (fringe (M.face d)).flatMap (FringeLeaf.nodes T) ++
        blackBigonRest T M hostIn legs [] root stem fringe d)) := by
  have L := blackBigon_layout T m hostIn legs physical old root stem fringe W d bb
  dsimp only at L
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dec : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore := fun i hi f hf =>
    (W.leaves i hi f hf).1
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have rest := T.physNode_blackBigonRest M hostIn legs root stem fringe d dec bxB ayB
  refine (T.physOf_perm L).trans (List.Perm.of_eq ?_)
  rw [blackBigonRest_old,show ∀ (A B C : List MacroVertex) (v₁ v₂ v₃ v₄ v₅ v₆ : MacroVertex),
      v₁ :: v₂ :: v₃ :: v₄ :: v₅ :: v₆ :: (A ++ (B ++ C)) = (v₁ :: v₂ :: v₃ :: v₄ :: v₅ :: v₆ :: (A ++ B)) ++ C from
    fun A B C v₁ v₂ v₃ v₄ v₅ v₆ => by simp,T.physOf_append,T.physOf_of_nonPhys old oldNP,List.append_nil]
  refine T.physOf_of_phys _ fun v hv => ?_
  simp only [List.mem_cons,List.mem_append] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | ((((((h | h) | h) | h) | h) | h) | h)
  · exact T.physNode_copy _
  · exact T.physNode_copy _
  · exact T.physNode_corner (M.shore d) _ _ _
  · exact T.physNode_corner (M.shore (M.face d)) _ _ _
  · exact T.physNode_corner (M.shore (M.rotBefore (M.pair (M.face d)))) _ _ _
  · exact T.physNode_corner (M.shore (M.rot (M.rot (M.face d)))) _ _ _
  · exact T.physNode_linkNodes _ _ _ v h
  · exact T.physNode_linkNodes _ _ _ v h
  · exact T.physNode_linkNodes _ _ _ v h
  · exact T.physNode_linkNodes _ _ _ v h
  · exact T.physNode_path _ (dec d dB) v h
  · exact T.physNode_path _ (dec _ eB) v h
  · exact rest v h

/-- **The physical nodes after the two two-leg COPY nodes and the two readings of the COPY nodes** (Lemma 14.9). -/
theorem tag1_physOf_pre₃ (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (T.physOf (T.tag1Pre₃ M hostIn legs root d b m).2.2).Perm
      (copyNode T.L (rotateAt (root d) (legs (M.vertex d))) ::
        copyNode T.L (rotateAt (root (M.face d)) (legs (M.vertex (M.face d)))) ::
        M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn (M.face d) ::
        (linkNodes (T.strip (M.shore d)) (root d) (stem d) ++
          linkNodes (T.strip (M.shore (M.rotBefore (M.pair (M.face d))))) (root (M.rotBefore (M.pair (M.face d))))
            (stem (M.rotBefore (M.pair (M.face d)))) ++
          linkNodes (T.strip (M.shore (M.face d))) (root (M.face d)) (stem (M.face d)) ++
          linkNodes (T.strip (M.shore (M.rot (M.rot (M.face d))))) (root (M.rot (M.rot (M.face d))))
            (stem (M.rot (M.rot (M.face d)))) ++
          (fringe d).flatMap (FringeLeaf.nodes T) ++ (fringe (M.face d)).flatMap (FringeLeaf.nodes T) ++
          blackBigonRest T M hostIn legs [] root stem fringe d ++
          [cornerNode (T.L.corner (M.shore d)) (legName (M.name (M.rotBefore (M.pair (M.face d)))))
              (sweepName b 0 3) (hostName (M.name (M.rotBefore (M.pair (M.face d))))),
            copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),sweepName b 0 3],
            cornerNode (T.L.corner (M.shore (M.face d))) (legName (M.name (M.rot (M.rot (M.face d)))))
              (sweepName b 0 4) (hostName (M.name (M.rot (M.rot (M.face d))))),
            copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4]])) := by
  obtain ⟨-,-,-,-,-,-,-,sbx,say,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have p₀ := T.tag1_physOf_start M m hostIn legs physical old root stem fringe W d bb oldNP
  set e := M.face d with he
  set bx := M.rotBefore (M.pair e) with hbx
  set ay := M.rot (M.rot e) with hay
  set B := linkNodes (T.strip (M.shore d)) (root d) (stem d) ++
    linkNodes (T.strip (M.shore bx)) (root bx) (stem bx) ++ linkNodes (T.strip (M.shore e)) (root e) (stem e) ++
    linkNodes (T.strip (M.shore ay)) (root ay) (stem ay) ++ (fringe d).flatMap (FringeLeaf.nodes T) ++
    (fringe e).flatMap (FringeLeaf.nodes T) ++ blackBigonRest T M hostIn legs [] root stem fringe d with hB
  have cbx : M.cornerOf T.L hostIn bx =
      cornerNode (T.L.corner (M.shore d)) (legName (M.name bx)) (hostIn bx) (hostName (M.name bx)) := by
    unfold LiveMap.cornerOf; rw [LiveMap.cornerLabel_eq,sbx]
  have cay : M.cornerOf T.L hostIn ay =
      cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) := by
    unfold LiveMap.cornerOf; rw [LiveMap.cornerLabel_eq,say]
  rw [cbx,cay] at p₀
  set Cx := copyNode T.L (legs (M.vertex d)) with hCx
  set Cy := copyNode T.L (legs (M.vertex e)) with hCy
  set cd := M.cornerOf T.L hostIn d with hcd
  set ce := M.cornerOf T.L hostIn e with hce
  set cbx₀ := cornerNode (T.L.corner (M.shore d)) (legName (M.name bx)) (hostIn bx) (hostName (M.name bx))
  set cay₀ := cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
  set cbx₁ := cornerNode (T.L.corner (M.shore d)) (legName (M.name bx)) (sweepName b 0 3) (hostName (M.name bx))
  set idx := copyNode T.L [hostIn bx,sweepName b 0 3]
  set cay₁ := cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (sweepName b 0 4) (hostName (M.name ay))
  set idy := copyNode T.L [hostIn ay,sweepName b 0 4]
  set m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner (M.shore d)) (legName (M.name bx)) (hostIn bx)
    (hostName (M.name bx)) (sweepName b 0 3) with hm₁
  set m₂ := T.insertHostCopy m₁ (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
    (sweepName b 0 4) with hm₂
  set m₃ := T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))) with hm₃
  have p₁ : (T.physOf m₁.2.2).Perm ((Cx :: Cy :: cd :: ce :: cay₀ :: B) ++ [cbx₁,idx]) :=
    T.physOf_step (R := [cbx₀]) (fun v hv => by
      rw [List.mem_singleton.mp hv]; exact T.physNode_corner _ _ _ _)
      (p₀.trans (List.perm_iff_count.mpr fun v => by
        simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
      (fun X hn => T.physOf_insertHostCopy (m.extendWords [.empty]) (M.shore d) _ _ _ _ X hn)
  have p₂ : (T.physOf m₂.2.2).Perm ((Cx :: Cy :: cd :: ce :: (B ++ [cbx₁,idx])) ++ [cay₁,idy]) :=
    T.physOf_step (R := [cay₀]) (fun v hv => by
      rw [List.mem_singleton.mp hv]; exact T.physNode_corner _ _ _ _)
      (p₁.trans (List.perm_iff_count.mpr fun v => by
        simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
      (fun X hn => T.physOf_insertHostCopy m₁ (M.shore e) _ _ _ _ X hn)
  have p₃ : (T.physOf m₃.2.2).Perm ((Cy :: cd :: ce :: (B ++ [cbx₁,idx] ++ [cay₁,idy])) ++
      [copyNode T.L (rotateAt (root d) (legs (M.vertex d)))]) :=
    T.physOf_step (R := [Cx]) (fun v hv => by rw [List.mem_singleton.mp hv]; exact T.physNode_copy _)
      (p₂.trans (List.perm_iff_count.mpr fun v => by
        simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]))
      (fun X hn => T.physOf_permCopy m₂ _ _ X hn)
  have p₄ : (T.physOf (T.tag1Pre₃ M hostIn legs root d b m).2.2).Perm
      ((cd :: ce :: (B ++ [cbx₁,idx] ++ [cay₁,idy] ++ [copyNode T.L (rotateAt (root d) (legs (M.vertex d)))])) ++
        [copyNode T.L (rotateAt (root e) (legs (M.vertex e)))]) :=
    T.physOf_step (R := [Cy]) (fun v hv => by rw [List.mem_singleton.mp hv]; exact T.physNode_copy _)
      (p₃.trans (List.perm_iff_count.mpr fun v => by
        simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]))
      (fun X hn => T.physOf_permCopy m₃ _ _ X hn)
  refine p₄.trans (List.perm_iff_count.mpr fun v => ?_)
  simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
  omega

/-- **The physical nodes after the preparation of the black bigon move** (Lemma 14.9): the two endpoints of the sweep,
the interval of leaves, and `tag1PrepRest`. -/
theorem tag1Prepare_physOf (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (T.physOf (T.tag1Prepare M hostIn legs root stem fringe d b m).2.2).Perm
      (T.sideNodes (M.shore (M.face d)) (tag1SideY M legs root stem d b) (hostIn (M.face d))
          (hostName (M.name (M.face d))) ++
        T.sideNodesV (!M.shore (M.face d)) (tag1SideX M legs root stem fringe d b)
          (passIn (fringe d) (hostIn d) (hostName (M.name d))) (hostIn (M.face d)) ++
        (tag1Interval M hostIn fringe d b).flatMap (FringeLeaf.nodes T) ++
        T.tag1PrepRest M hostIn legs root stem fringe d b) := by
  obtain ⟨-,inB,-,-,-,fe,se',sbx,say,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hse : (!M.shore (M.face d)) = M.shore d := by rw [se']; simp
  have p₃ := T.tag1_physOf_pre₃ M m hostIn legs physical old root stem fringe W d bb b oldNP
  rw [hrx,hry,sbx,say] at p₃
  -- the corners in the form of the legs of their stems
  have cdEq : M.cornerOf T.L hostIn d = cornerNode (T.L.corner (M.shore d)) (linkEnd (root d) (stem d)) (hostIn d)
      (hostName (M.name d)) := by
    unfold LiveMap.cornerOf; rw [LiveMap.cornerLabel_eq,W.ends d dB]
  have ceEq : M.cornerOf T.L hostIn (M.face d) = cornerNode (T.L.corner (M.shore (M.face d)))
      (linkEnd (root (M.face d)) (stem (M.face d))) (hostIn (M.face d)) (hostName (M.name (M.face d))) := by
    unfold LiveMap.cornerOf; rw [LiveMap.cornerLabel_eq,W.ends _ eB]
  rw [cdEq,ceEq,← W.ends _ bxB,← W.ends _ ayB] at p₃
  -- the endpoints, the interval and the rest, written out
  simp only [sideNodes,sideNodesV,tag1SideX,tag1SideY,tag1Interval,tag1PrepRest,hse,List.flatMap_append]
  -- names
  set e := M.face d with he
  set bx := M.rotBefore (M.pair e) with hbx
  set ay := M.rot (M.rot e) with hay
  set sd := M.shore d with hsd
  set se := M.shore e with hseD
  set osx := tag1OthersX M legs root d with hosx
  set osy := tag1OthersY M legs root d with hosy
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  set restx := ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse with hrestx
  set resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse with hresty
  -- blocks
  set Sd := linkNodes (T.strip sd) (root d) (stem d) with hSd
  set Sbx := linkNodes (T.strip sd) (root bx) (stem bx) with hSbx
  set Se := linkNodes (T.strip se) (root e) (stem e) with hSe
  set Say := linkNodes (T.strip se) (root ay) (stem ay) with hSay
  set Fd := (fringe d).flatMap (FringeLeaf.nodes T) with hFd
  set Fe := (fringe e).flatMap (FringeLeaf.nodes T) with hFe
  set R0 := blackBigonRest T M hostIn legs [] root stem fringe d with hR0
  set cbx₁ := cornerNode (T.L.corner sd) (linkEnd (root bx) (stem bx)) (sweepName b 0 3) (hostName (M.name bx))
    with hcbx₁
  set idx := copyNode T.L [hostIn bx,sweepName b 0 3] with hidx
  set cay₁ := cornerNode (T.L.corner se) (linkEnd (root ay) (stem ay)) (sweepName b 0 4) (hostName (M.name ay))
    with hcay₁
  set idy := copyNode T.L [hostIn ay,sweepName b 0 4] with hidy
  set ce := cornerNode (T.L.corner se) (linkEnd (root e) (stem e)) (hostIn e) (hostName (M.name e)) with hce
  set CX := copyNode T.L (root d :: (osx ++ [root bx])) with hCX
  set CY := copyNode T.L (root e :: root ay :: osy) with hCY
  -- the pass of the corner of `d`
  set cdP := cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d) (hostName (M.name d)) with hcdP
  have hb₀ : fringe d = [] → hostIn e = hostName (M.name d) := fun h => by
    have p := W.paths d dB; rw [h] at p; exact p
  have decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves d dB f hf).1
  set σ := passName b 0 5 ((fringe d).flatMap leafOld) with hσ
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set sh := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) with hsh
  set pS := T.passStrip sd (fringe d) (linkEnd (root d) (stem d)) (sweepName b 0 0) (sweepName b 0 1)
    (sweepName b 0 2) with hpS
  set cd₄ := cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) with hcd₄
  have p₄ : (T.physOf (T.tag1Pre₄ M hostIn legs root stem fringe d b m).2.2).Perm
      ((CX :: CY :: ce :: (Sd ++ Sbx ++ Se ++ Say ++ Fe ++ R0 ++ [cbx₁,idx,cay₁,idy])) ++
        (sh.flatMap (FringeLeaf.nodes T) ++ (pS ++ [cd₄]))) :=
    T.physOf_step (R := cdP :: Fd) (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact T.physNode_corner _ _ _ _
        · exact T.physNode_path _ decD v hv)
      (p₃.trans (List.perm_iff_count.mpr fun v => by
        simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
      (fun X hn => T.physOf_passOpt _ sd σ (fringe d) (root d) (stem d) (hostIn d) (hostIn e) (hostName (M.name d))
        (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length X hn hb₀ decD)
  -- the first half of the preparation of `x`
  have hLaN : linkNodes (T.strip sd) (root d) La = Sd ++ pS := T.linkNodes_passLinks _ _ _ _ _ _ _
  have p₅' := T.physOf_sideA (T.tag1Pre₄ M hostIn legs root stem fringe d b m) sd (root d) (osx ++ [root bx]) La b 1
    m.1.length (CY :: ce :: (Sbx ++ Se ++ Say ++ Fe ++ R0 ++ [cbx₁,idx,cay₁,idy] ++
      sh.flatMap (FringeLeaf.nodes T) ++ [cd₄]))
    (p₄.trans (by
      rw [hLaN,List.perm_iff_count]; intro v
      simp only [hCX,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
  rw [stripChain_clearRev_last,clearChainRev_new_last,← hrestx] at p₅'
  have p₅ : (T.physOf (T.tag1Pre₅ M hostIn legs root stem fringe d b m).2.2).Perm
      ((CY :: ce :: (Sbx ++ Se ++ Say ++ Fe ++ R0 ++ [cbx₁,idx,cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++
        [cd₄])) ++ ((stripNode (T.strip sd) (root bx) (sweepName b 2 0) (sweepName b 2 2) (sweepName b 2 1) ::
          T.tag1StripsAX M legs root d b) ++
          [copyNode T.L (linkEnd (root d) La :: (restx ++ [sweepName b 2 1]))])) := p₅'
  -- the second half of the preparation of `x`
  have hLBx : linkNodes (T.strip sd) (sweepName b 2 1) ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) =
      stripNode (T.strip sd) (root bx) (sweepName b 2 0) (sweepName b 2 2) (sweepName b 2 1) :: Sbx := by
    simp only [linkNodes,Bool.false_eq_true,↓reduceIte,hSbx]
  have p₆' := T.physOf_sideBX (T.tag1Pre₅ M hostIn legs root stem fringe d b m) sd (linkEnd (root d) La)
    (sweepName b 2 1) restx ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) b 3 m.1.length
    (CY :: ce :: (Se ++ Say ++ Fe ++ R0 ++ [cbx₁,idx,cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄] ++
      T.tag1StripsAX M legs root d b)) (List.cons_ne_nil _ _)
    (p₅.trans (by
      rw [hLBx,List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
  rw [stripChain_clearRev_first] at p₆'
  have p₆ : (T.physOf (T.tag1Pre₆ M hostIn legs root stem fringe d b m).2.2).Perm
      ((CY :: ce :: (Se ++ Say ++ Fe ++ R0 ++ [cbx₁,idx,cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄] ++
        T.tag1StripsAX M legs root d b)) ++ ((T.tag1StripsBX M legs root d b ++
          [stripNode (T.strip sd) (linkEnd (root d) La) (sweepName b 3 (2 * restx.length))
            (sweepName b 3 (2 * restx.length + 2)) (sweepName b 3 (2 * restx.length + 1))]) ++
          [copyNode T.L (sweepName b 3 (2 * restx.length + 1) ::
            (((clearChain b 3 restx.reverse 0).map (·.2.1)).reverse ++ [linkEnd (root bx) (stem bx)]))])) := p₆'
  -- the first half of the preparation of `y`
  have p₇' := T.physOf_sideA (T.tag1Pre₆ M hostIn legs root stem fringe d b m) se (root e) (root ay :: osy) (stem e) b 4
    m.1.length (ce :: (Say ++ Fe ++ R0 ++ [cbx₁,idx,cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄] ++
      T.tag1StripsAX M legs root d b ++ (T.tag1StripsBX M legs root d b ++
        [stripNode (T.strip sd) (linkEnd (root d) La) (sweepName b 3 (2 * restx.length))
          (sweepName b 3 (2 * restx.length + 2)) (sweepName b 3 (2 * restx.length + 1))]) ++
        [copyNode T.L (sweepName b 3 (2 * restx.length + 1) ::
          (((clearChain b 3 restx.reverse 0).map (·.2.1)).reverse ++ [linkEnd (root bx) (stem bx)]))]))
    (p₆.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [hSe,hCY,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
  rw [stripChain_clearRev_first,clearChainRev_new_first,← hresty] at p₇'
  have p₇ : (T.physOf (T.tag1Pre₇ M hostIn legs root stem fringe d b m).2.2).Perm
      ((ce :: (Say ++ Fe ++ R0 ++ [cbx₁,idx,cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄] ++
        T.tag1StripsAX M legs root d b ++ (T.tag1StripsBX M legs root d b ++
          [stripNode (T.strip sd) (linkEnd (root d) La) (sweepName b 3 (2 * restx.length))
            (sweepName b 3 (2 * restx.length + 2)) (sweepName b 3 (2 * restx.length + 1))]) ++
          [copyNode T.L (sweepName b 3 (2 * restx.length + 1) ::
            (((clearChain b 3 restx.reverse 0).map (·.2.1)).reverse ++ [linkEnd (root bx) (stem bx)]))])) ++
        ((T.tag1StripsAY M legs root d b ++ [stripNode (T.strip se) (root ay) (sweepName b 5 (2 * osy.length))
          (sweepName b 5 (2 * osy.length + 2)) (sweepName b 5 (2 * osy.length + 1))]) ++
          [copyNode T.L (linkEnd (root e) (stem e) :: sweepName b 5 (2 * osy.length + 1) :: resty)])) := p₇'
  -- the second half of the preparation of `y`
  have hLBy : linkNodes (T.strip se) (sweepName b 5 (2 * osy.length + 1))
      ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) =
      stripNode (T.strip se) (root ay) (sweepName b 5 (2 * osy.length)) (sweepName b 5 (2 * osy.length + 2))
        (sweepName b 5 (2 * osy.length + 1)) :: Say := by
    simp only [linkNodes,Bool.false_eq_true,↓reduceIte,hSay]
  have p₈ := T.physOf_sideBY (T.tag1Pre₇ M hostIn legs root stem fringe d b m) se (linkEnd (root e) (stem e))
    (sweepName b 5 (2 * osy.length + 1)) resty
    ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) b 6 m.1.length
    (ce :: (Fe ++ R0 ++ [cbx₁,idx,cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄] ++
      T.tag1StripsAX M legs root d b ++ (T.tag1StripsBX M legs root d b ++
        [stripNode (T.strip sd) (linkEnd (root d) La) (sweepName b 3 (2 * restx.length))
          (sweepName b 3 (2 * restx.length + 2)) (sweepName b 3 (2 * restx.length + 1))]) ++
        [copyNode T.L (sweepName b 3 (2 * restx.length + 1) ::
          (((clearChain b 3 restx.reverse 0).map (·.2.1)).reverse ++ [linkEnd (root bx) (stem bx)]))] ++
        T.tag1StripsAY M legs root d b)) (List.cons_ne_nil _ _)
    (p₇.trans (by
      rw [hLBy,List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
  rw [stripChain_clearRev_last] at p₈
  have p₉ : (T.physOf (T.tag1Prepare M hostIn legs root stem fringe d b m).2.2).Perm
      ((ce :: (Fe ++ R0 ++ [cbx₁,idx,cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄] ++
        T.tag1StripsAX M legs root d b ++ (T.tag1StripsBX M legs root d b ++
          [stripNode (T.strip sd) (linkEnd (root d) La) (sweepName b 3 (2 * restx.length))
            (sweepName b 3 (2 * restx.length + 2)) (sweepName b 3 (2 * restx.length + 1))]) ++
          [copyNode T.L (sweepName b 3 (2 * restx.length + 1) ::
            (((clearChain b 3 restx.reverse 0).map (·.2.1)).reverse ++ [linkEnd (root bx) (stem bx)]))] ++
          T.tag1StripsAY M legs root d b)) ++
        ((stripNode (T.strip se) (linkEnd (root e) (stem e)) (sweepName b 6 0) (sweepName b 6 2) (sweepName b 6 1) ::
          T.tag1StripsBY M legs root d b) ++
          [copyNode T.L (sweepName b 6 1 :: linkEnd (root ay) (stem ay) ::
            ((clearChain b 6 resty.reverse 2).map (·.2.1)).reverse)])) := p₈
  refine p₉.trans (List.perm_iff_count.mpr fun v => ?_)
  simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
  omega

end ReplayTable

end SymPlGH.Record.Direct
