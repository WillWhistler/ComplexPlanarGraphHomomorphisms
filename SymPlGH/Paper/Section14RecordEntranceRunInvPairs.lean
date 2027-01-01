module

public import SymPlGH.Paper.Section14RecordEntranceRunInvFaces

/-!
# The pairs of sectors and the faces of the record of `D₀` (Lemma 14.21): their cuts

Along the walk of an unshaded face the shores alternate and the walk has even length, so that the walk against its
direction, taken two at a time, gives pairs with the sector of the right shore first (`walk_reverse_shore`,
`mem_pairTrees`). In a pair the first closing closes the leg `W_{R,1}` of the box of the edge against the incidence
leg `W_{R,1}^∨` of the right sector, and the second the leg `W_{L,1}` of the box against the incidence leg
`W_{L,1}^∨` of the left sector (`pair_legs`). So the content of every face has its cuts (`faceTree_cuts`, `withScalars_cuts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ) (K : RecordKit)

attribute [local irreducible] dartTree


/-! ## The shores along a walk -/

theorem walk_shore_pow (k : ℕ) (d : IDart x) :
    shoreSide (ihost x ((facePerm x ^ k) d)) = if k % 2 = 0 then shoreSide (ihost x d) else !shoreSide (ihost x d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, facePerm_eq, Equiv.Perm.mul_apply, shore_face, ← facePerm_eq, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), Bool.not_not]

/-- **A face walk has even length.** -/
theorem even_period (d : IDart x) : Function.minimalPeriod (facePerm x) d % 2 = 0 := by
  have hp : ((facePerm x) ^ Function.minimalPeriod (facePerm x) d) d = d := by
    rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod _ _
  have := walk_shore_pow x (Function.minimalPeriod (facePerm x) d) d
  rw [hp] at this
  by_contra h
  rw [if_neg h] at this
  cases hs : shoreSide (ihost x d) <;> rw [hs] at this <;> simp at this

theorem length_faceWalk (d : IDart x) : (faceWalk x d).length = Function.minimalPeriod (facePerm x) d := by
  simp [faceWalk]

/-- **Against the walk from the first dart of a face, the darts at even places are at the right shore.** -/
theorem walk_reverse_shore (d : IDart x) (hd : d ∈ faceStarts x) (k : ℕ) (hk : k < (faceWalk x d).reverse.length) :
    shoreSide (ihost x ((faceWalk x d).reverse[k])) = decide (k % 2 = 0) := by
  have hs : shoreSide (ihost x d) = false := by
    simp only [faceStarts, List.mem_filter, decide_eq_true_eq] at hd
    exact (atLeft_iff x d).mp hd.2.2.1
  have he := even_period x d
  rw [List.length_reverse, length_faceWalk] at hk
  rw [List.getElem_reverse]
  simp only [faceWalk, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  rw [walk_shore_pow, hs]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [if_neg (by omega)]; simp [h]
  · rw [if_pos (by omega)]; simp [h]

/-- **The pairs of a list of alternating shores have the right shore first.** -/
theorem mem_pairTrees : ∀ (l : List (IDart x)), (∀ k (hk : k < l.length), shoreSide (ihost x l[k]) = decide (k % 2 = 0)) →
    ∀ t ∈ pairTrees C x wt l, ∃ dR dL, dR ∈ l ∧ dL ∈ l ∧ shoreSide (ihost x dR) = true ∧
      shoreSide (ihost x dL) = false ∧ t = pairTree C x wt dR dL
  | dR :: dL :: l, h, t, ht => by
    simp only [pairTrees, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨dR, dL, by simp, by simp, h 0 (by simp), h 1 (by simp), rfl⟩
    · obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := mem_pairTrees l (fun k hk => by
        have := h (k + 2) (by simp; omega)
        rw [show (k + 2) % 2 = k % 2 from Nat.add_mod_right k 2] at this
        exact this) t ht
      exact ⟨a, b, by simp [ha], by simp [hb], h1, h2, h3⟩
  | [], _, t, ht => by simp [pairTrees] at ht
  | [_], _, t, ht => by simp [pairTrees] at ht

/-! ## The items of a pair -/

/-- **The incidence leg of a sector is the dual of the leaf of its wire `W_{s,1}`.** -/
theorem incItem_dual (d : IDart x) (hd : icol x d = false) :
    ∃ p, incItem x d = .node p false ∧ p < (entranceAt C x wt).program.length ∧
      (entranceAt C x wt).program.word p = WordNode.dualWord ((entranceAt C x wt).program.word (dartKeep x d)) :=
  ⟨_, rfl, entrance_keepDual_lt C x wt (ihost x d) (sectorIndex x d) (sectorIndex_lt x d hd),
    word_keepDual C x wt (ihost x d) (sectorIndex x d) (sectorIndex_lt x d hd)⟩

theorem dartKeep_lt (d : IDart x) (hd : icol x d = false) : dartKeep x d < (entranceAt C x wt).program.length :=
  entrance_keepNode_lt C x wt (ihost x d) (sectorIndex x d) (sectorIndex_lt x d hd)

theorem splitItems_prefix (ws : WordProgram) : ∀ (a b : List Item), (∀ it ∈ a, (it.word ws).length = 1) →
    splitItems ws a.length (a ++ b) = some (a, b)
  | [], b, _ => by cases b <;> simp [splitItems]
  | it :: a, b, h => by
    have h1 := h it (by simp)
    have ih := splitItems_prefix ws a b fun i hi => h i (by simp [hi])
    simp [splitItems, h1, ih]

/-- **A pair of sectors, generically**: the box of the edge rotated, the sector of the right shore, the closing of
`W_{R,1}` against the incidence leg of that sector, the rotation, the sector of the left shore and the closing of
`W_{L,1}` against its incidence leg. -/
theorem pair_generic (ws : WordProgram) (e : ℕ) (tR tL : ETree) (cR cL : List Item) (pR pL ct cf n : ℕ)
    (hn : n = cR.length) (eR : tR.legsT K ws = some ([], Item.node pR false :: cR))
    (eL : tL.legsT K ws = some ([], Item.node pL false :: cL)) (cR1 : tR.Cuts K ws) (cL1 : tL.Cuts K ws)
    (hct : ct < ws.length) (hcf : cf < ws.length) (w1 : (ws.word ct).length = 1) (w2 : (ws.word cf).length = 1)
    (wR : ws.word pR = WordNode.dualWord (ws.word ct)) (wL : ws.word pL = WordNode.dualWord (ws.word cf))
    (oR : ∀ it ∈ cR, (it.word ws).length = 1) :
    (ETree.close (.juxt (.rot (.close (.juxt (.rot (.node (.fixed e [] [ct, cf])) 1) tR) 1 ct) 1) tL) n cf).Cuts K ws ∧
      (ETree.close (.juxt (.rot (.close (.juxt (.rot (.node (.fixed e [] [ct, cf])) 1) tR) 1 ct) 1) tL) n
        cf).legsT K ws = some ([], cR ++ cL) := by
  have wpR : (ws.word pR).length = 1 := by rw [wR]; simp [WordNode.dualWord, w1]
  have wpL : (ws.word pL).length = 1 := by rw [wL]; simp [WordNode.dualWord, w2]
  have hrE : (ETree.rot (.node (.fixed e [] [ct, cf])) 1).legsT K ws =
      some ([], [Item.node cf false, Item.node ct false]) := by
    rw [legsT_rot, legs_fixed]
    simp only [List.map_cons, List.map_nil, Option.bind_some, eq_self_iff_true, if_true]
    rw [split_one ws ct _ w1]
    rfl
  have hj1 : (ETree.juxt (.rot (.node (.fixed e [] [ct, cf])) 1) tR).legsT K ws =
      some ([], Item.node cf false :: Item.node ct false :: Item.node pR false :: cR) := by
    rw [legsT_juxt, hrE, eR]; rfl
  have cut1 : CloseCuts ws 1 ct (Item.node cf false :: Item.node ct false :: Item.node pR false :: cR) := by
    refine ⟨([Item.node cf false], Item.node ct false :: Item.node pR false :: cR), split_one ws cf _ w2,
      ([Item.node ct false, Item.node pR false], cR), ?_, ?_⟩
    · rw [w1]; exact split_two ws ct pR false false cR w1 wpR
    · simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, wR]
  have hc1 : (ETree.close (.juxt (.rot (.node (.fixed e [] [ct, cf])) 1) tR) 1 ct).legsT K ws =
      some ([], Item.node cf false :: cR) := by
    rw [legsT_close, hj1]
    simp only [Option.bind_some]
    rw [split_one ws cf _ w2]
    simp only [Option.bind_some]
    rw [w1, show 2 * 1 = 2 from rfl, split_two ws ct pR false false cR w1 wpR]
    simp only [Option.bind_some]
    rw [if_pos (by simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, wR])]
    rfl
  have oC : ∀ it ∈ Item.node cf false :: cR, (it.word ws).length = 1 := by
    intro it hit
    rcases List.mem_cons.mp hit with rfl | h
    · exact w2
    · exact oR it h
  have hr2 : (ETree.rot (.close (.juxt (.rot (.node (.fixed e [] [ct, cf])) 1) tR) 1 ct) 1).legsT K ws =
      some ([], cR ++ [Item.node cf false]) := by
    rw [legsT_rot, hc1]
    simp only [Option.bind_some, eq_self_iff_true, if_true]
    rw [split_one ws cf _ w2]
    rfl
  have hj2 : (ETree.juxt (.rot (.close (.juxt (.rot (.node (.fixed e [] [ct, cf])) 1) tR) 1 ct) 1) tL).legsT K ws =
      some ([], cR ++ (Item.node cf false :: Item.node pL false :: cL)) := by
    rw [legsT_juxt, hr2, eL]
    simp
  have o2 : ∀ it ∈ cR ++ (Item.node cf false :: Item.node pL false :: cL), it ∈ cR ∨ it = Item.node cf false ∨
      it = Item.node pL false ∨ it ∈ cL := by
    intro it hit
    simp only [List.mem_append, List.mem_cons] at hit
    tauto
  have sa2 : splitItems ws n (cR ++ (Item.node cf false :: Item.node pL false :: cL)) =
      some (cR, Item.node cf false :: Item.node pL false :: cL) := by
    subst hn; exact splitItems_prefix ws cR _ oR
  have cut2 : CloseCuts ws n cf (cR ++ (Item.node cf false :: Item.node pL false :: cL)) := by
    refine ⟨(cR, Item.node cf false :: Item.node pL false :: cL), sa2,
      ([Item.node cf false, Item.node pL false], cL), ?_, ?_⟩
    · rw [w2]; exact split_two ws cf pL false false cL w2 wpL
    · simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, wL]
  refine ⟨⟨⟨⟨⟨⟨⟨cuts_fixed K e _ ws (fun p hp => ?_), fun y hy => ?_⟩, cR1⟩, hct, fun y hy => ?_⟩,
    fun y hy => ?_⟩, cL1⟩, hcf, fun y hy => ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hct
    · exact hcf
  · rw [legs_fixed] at hy; cases hy; simp only [List.map_cons, List.map_nil]; rw [split_one ws ct _ w1]; rfl
  · rw [hj1] at hy; cases hy; exact cut1
  · rw [hc1] at hy; cases hy; rw [split_one ws cf _ w2]; rfl
  · rw [hj2] at hy; cases hy; exact cut2
  · rw [legsT_close, hj2]
    simp only [Option.bind_some]
    rw [sa2]
    simp only [Option.bind_some]
    rw [w2, show 2 * 1 = 2 from rfl, split_two ws cf pL false false cL w2 wpL]
    simp only [Option.bind_some]
    rw [if_pos (by simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, wL])]

/-- **The items of a pair of sectors**: one leg on a node of the program for each item of its two darts, and the pair
has its cuts. -/
theorem pair_legs (dR dL : IDart x) (hR : icol x dR = false) (hL : icol x dL = false)
    (sR : shoreSide (ihost x dR) = true) (sL : shoreSide (ihost x dL) = false) :
    (pairTree C x wt dR dL).Cuts K (entranceAt C x wt).program ∧ ∃ l,
      (pairTree C x wt dR dL).legsT K (entranceAt C x wt).program = some ([], l) ∧
      l.length = (dartItems x dR).length + (dartItems x dL).length ∧
      ∀ it ∈ l, NodeItem (entranceAt C x wt).program it := by
  unfold pairTree pairTreeN
  obtain ⟨cR1, cR, eR, lR, nR⟩ := sector_legs C x wt K dR hR
  obtain ⟨cL1, cL, eL, lL, nL⟩ := sector_legs C x wt K dL hL
  obtain ⟨pR, iR, pRl, wR⟩ := incItem_dual C x wt dR hR
  obtain ⟨pL, iL, pLl, wL⟩ := incItem_dual C x wt dL hL
  rw [iR] at eR
  rw [iL] at eL
  have hCt := dartKeep_lt C x wt dR hR
  have hCf := dartKeep_lt C x wt dL hL
  have hw := fun p (hp : p < (entranceAt C x wt).program.length) =>
    length_word_of_leaves _ (entrance_programOfLeaves C x wt) p hp
  obtain ⟨h1, h2⟩ := pair_generic K (entranceAt C x wt).program C.edgeBox (dartTree C x wt dR) (dartTree C x wt dL)
    cR cL pR pL (dartKeep x dR) (dartKeep x dL) (dartItems x dR).length lR.symm eR eL cR1 cL1 hCt hCf
    (hw _ hCt) (hw _ hCf) wR wL (fun it hit => item_word_one C x wt it (nR it hit))
  refine ⟨h1, cR ++ cL, h2, ?_, ?_⟩
  · simp only [List.length_append]; omega
  · intro it hit
    rcases List.mem_append.mp hit with h | h
    · exact nR it h
    · exact nL it h

/-! ## The faces -/

theorem cuts_foldl_juxt : ∀ (ts : List ETree) (t : ETree), t.Cuts K (entranceAt C x wt).program → (∀ u ∈ ts, u.Cuts K (entranceAt C x wt).program) →
    (ts.foldl ETree.juxt t).Cuts K (entranceAt C x wt).program
  | [], _, h, _ => h
  | u :: ts, t, h, hs => cuts_foldl_juxt ts (t.juxt u) ⟨h, hs u (by simp)⟩ fun w hw => hs w (by simp [hw])

/-- **The content of a face has its cuts.** -/
theorem faceTree_cuts (d : IDart x) (hd : d ∈ faceStarts x) : (faceTree C x wt d).Cuts K (entranceAt C x wt).program := by
  unfold faceTree juxtAll
  have hall : ∀ u ∈ pairTrees C x wt (faceWalk x d).reverse, u.Cuts K (entranceAt C x wt).program := by
    intro u hu
    obtain ⟨dR, dL, hR, hL, sR, sL, rfl⟩ := mem_pairTrees C x wt _ (walk_reverse_shore x d hd) u hu
    have hR' : dR ∈ (faceStarts x).flatMap (faceWalk x) :=
      List.mem_flatMap.mpr ⟨d, hd, List.mem_reverse.mp hR⟩
    have hL' : dL ∈ (faceStarts x).flatMap (faceWalk x) :=
      List.mem_flatMap.mpr ⟨d, hd, List.mem_reverse.mp hL⟩
    exact (pair_legs C x wt K dR dL (icol_of_mem_walks x dR hR') (icol_of_mem_walks x dL hL') sR sL).1
  cases hp : pairTrees C x wt (faceWalk x d).reverse with
  | nil => exact ⟨rfl, fun p hp => by simp at hp⟩
  | cons t ts =>
    rw [hp] at hall
    exact cuts_foldl_juxt C x wt K ts t (hall t (by simp)) fun u hu => hall u (by simp [hu])

theorem withScalars_cuts : ∀ (cs : List ℕ) (t : ETree), t.Cuts K (entranceAt C x wt).program → (withScalars t cs).Cuts K (entranceAt C x wt).program
  | [], _, h => h
  | c :: cs, t, h => by
    unfold withScalars
    rw [List.foldl_cons]
    exact withScalars_cuts cs (ETree.scalar c t) h

end Instance

end SymPlGH.Paper.Section14Record
