module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipe
public import SymPlGH.Paper.Section14RecordDeadCrossValue

/-!
# The cups of the removed crossings on the box of a closed tree (Lemma 14.22, proof of Lemma 14.23)

The box of a closed tree in normal form reads the dual of the contour of the tree with its crossings on legs that end
nowhere removed. The cups given back on the box (`slCupVal`) are placed so that the box reads the dual of the whole
contour: peeled off from the outside, the last cup placed is that of a removed crossing whose two sides stand next to
each other in what is left of the contour, at the letter after which the items following its far side are read
(`Peel`). At the index list read off the legs of the contour reversed, the box with its cups is the box at the legs
of what is left, times the cups joining the two sides of each removed crossing (`peel_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The near side of a crossing (key, node, passage) as an item. -/
def nearItem (x : ℕ × ℕ × Bool) : RItem := ⟨x.1, some false, x.2.1⟩

/-- The far side of a crossing (key, node, passage) as an item. -/
def farItem (x : ℕ × ℕ × Bool) : RItem := ⟨x.1, some true, x.2.1⟩

/-- **The removed crossings peeled off a list of items**, each with the letter of its cup: the sides of the first
crossing stand next to each other, the near side first, the letter of its cup is the number of legs of the items after
them, and the rest is peeled off what is left. -/
inductive Peel (ws : WordProgram) (nm : Naming) :
    List (RItem × (ℕ × Bool)) → List ((ℕ × ℕ × Bool) × ℕ) → List (RItem × (ℕ × Bool)) → Prop
  | nil (I : List (RItem × (ℕ × Bool))) : Peel ws nm I [] I
  | cons {I A B J : List (RItem × (ℕ × Bool))} {T : List ((ℕ × ℕ × Bool) × ℕ)} (x : ℕ × ℕ × Bool) (k : ℕ)
      (hI : I = A ++ [(nearItem x, (x.2.1, !x.2.2)), (farItem x, (x.2.1, x.2.2))] ++ B)
      (hk : k = (readingLegs ws nm (B.map Prod.fst)).length)
      (hT : Peel ws nm (A ++ B) T J) : Peel ws nm I ((x, k) :: T) J

/-- The cups of peeled crossings, in the order in which they are placed (the last peeled first). -/
def peelCups (T : List ((ℕ × ℕ × Bool) × ℕ)) : List (ℕ × ℕ × ℕ × Bool) :=
  T.reverse.map fun y => (0, y.2, y.1.2.1, y.1.2.2)

theorem slCupVal_append_one (dim : ℕ → ℕ) (ws : WordProgram) :
    ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (c : ℕ × ℕ × ℕ × Bool) (V : NVal),
      slCupVal dim ws (l ++ [c]) V =
        NVal.insertOut c.2.1 (NVal.cupOf (WordNode.dualWord (crossWord ws c.2.2.1 c.2.2.2))) (slCupVal dim ws l V)
  | [], _, _ => rfl
  | (_, _, _, _) :: rest, c, V => by
    simp only [List.cons_append, slCupVal]
    exact slCupVal_append_one dim ws rest c _

theorem length_crossWord_dead (ws : WordProgram) (p : ℕ) (inv : Bool) :
    (crossWord ws p inv).length = (ws.word p).length := by
  unfold crossWord; split <;> simp [WordNode.dualWord]

theorem readingLegs_append_sl (ws : WordProgram) (nm : Naming) (a b : List RItem) :
    readingLegs ws nm (a ++ b) = readingLegs ws nm a ++ readingLegs ws nm b := by
  simp [readingLegs]

theorem legs_nearItem (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) :
    (nearItem x).legs ws nm = deadNear ws nm x := by
  simp [RItem.legs, nearItem, deadNear, RItem.sideCode, length_crossWord_dead]

theorem legs_farItem (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) :
    (farItem x).legs ws nm = deadFar ws nm x := by
  simp [RItem.legs, farItem, deadFar, RItem.sideCode, length_crossWord_dead]

theorem length_deadNear (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) :
    (deadNear ws nm x).length = (crossWord ws x.2.1 x.2.2).length := length_names _ _ _ _ _

theorem length_deadFar (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) :
    (deadFar ws nm x).length = (crossWord ws x.2.1 x.2.2).length := length_names _ _ _ _ _

/-- **The box with the cups of the peeled crossings**: at the legs of the items reversed, the box at the legs of
what is left reversed, times the cups of the peeled crossings. -/
theorem peel_value (dim : ℕ → ℕ) (ws : WordProgram) (nm : Naming) {I J : List (RItem × (ℕ × Bool))}
    {T : List ((ℕ × ℕ × Bool) × ℕ)} (h : Peel ws nm I T J) (V : NVal) (ℓ : ℕ → ℕ) :
    (slCupVal dim ws (peelCups T) V).f ((readingLegs ws nm (I.map Prod.fst)).map ℓ).reverse [] =
      V.f ((readingLegs ws nm (J.map Prod.fst)).map ℓ).reverse [] * deadVal ws nm ℓ (T.map Prod.fst) := by
  induction h with
  | nil I => simp [peelCups, slCupVal, deadVal]
  | @cons I A B J T x k hI hk _ ih =>
    subst hI hk
    have e : peelCups ((x, (readingLegs ws nm (B.map Prod.fst)).length) :: T) =
        peelCups T ++ [(0, (readingLegs ws nm (B.map Prod.fst)).length, x.2.1, x.2.2)] := by
      simp [peelCups]
    rw [e, slCupVal_append_one]
    set W := WordNode.dualWord (crossWord ws x.2.1 x.2.2) with hW
    have hWl : W.length = (crossWord ws x.2.1 x.2.2).length := by simp [hW, WordNode.dualWord]
    set n' := (deadNear ws nm x).map ℓ
    set f' := (deadFar ws nm x).map ℓ
    set a' := (readingLegs ws nm (A.map Prod.fst)).map ℓ
    set b' := (readingLegs ws nm (B.map Prod.fst)).map ℓ
    have hn : n'.length = W.length := by simp [n', length_deadNear, hWl]
    have hf : f'.length = W.length := by simp [f', length_deadFar, hWl]
    have ho : ((readingLegs ws nm ((A ++ [(nearItem x, (x.2.1, !x.2.2)), (farItem x, (x.2.1, x.2.2))] ++ B).map
        Prod.fst)).map ℓ).reverse =
        b'.reverse ++ (f'.reverse ++ n'.reverse) ++ a'.reverse := by
      simp only [List.map_append, readingLegs_append_sl, List.reverse_append, a', b', n', f']
      simp [readingLegs, legs_nearItem, legs_farItem, List.append_assoc]
    have hb : (readingLegs ws nm (B.map Prod.fst)).length = b'.reverse.length := by simp [b']
    rw [ho]
    show (NVal.cupOf W).f (((b'.reverse ++ (f'.reverse ++ n'.reverse) ++ a'.reverse).drop
        (readingLegs ws nm (B.map Prod.fst)).length).take (NVal.cupOf W).tgt.length) [] *
      (slCupVal dim ws (peelCups T) V).f ((b'.reverse ++ (f'.reverse ++ n'.reverse) ++ a'.reverse).take
        (readingLegs ws nm (B.map Prod.fst)).length ++ (b'.reverse ++ (f'.reverse ++ n'.reverse) ++ a'.reverse).drop
          ((readingLegs ws nm (B.map Prod.fst)).length + (NVal.cupOf W).tgt.length)) [] = _
    have hc : (NVal.cupOf W).tgt.length = (f'.reverse ++ n'.reverse).length := by
      simp [NVal.cupOf, WordNode.dualWord, hn, hf]
    rw [hc, hb, List.append_assoc, List.drop_left, List.take_left, List.take_left,
      ← List.length_append, show b'.reverse ++ (f'.reverse ++ n'.reverse ++ a'.reverse) =
        (b'.reverse ++ (f'.reverse ++ n'.reverse)) ++ a'.reverse by simp, List.drop_left]
    have hrest : b'.reverse ++ a'.reverse = ((readingLegs ws nm ((A ++ B).map Prod.fst)).map ℓ).reverse := by
      simp [readingLegs_append_sl, a', b']
    rw [hrest, ih]
    have hcup : (NVal.cupOf W).f (f'.reverse ++ n'.reverse) [] = deadCup ws nm ℓ x := by
      simp only [NVal.cupOf, deadCup]
      have l1 : (f'.reverse ++ n'.reverse).drop W.length = n'.reverse := by
        rw [← hf, ← List.length_reverse, List.drop_left]
      have l2 : (f'.reverse ++ n'.reverse).take W.length = f'.reverse := by
        rw [← hf, ← List.length_reverse, List.take_left]
      rw [l1, l2, List.reverse_reverse]
      simp [n', f']
    rw [hcup]
    simp only [List.map_cons, deadVal, List.prod_cons]
    ring

theorem slCupTgt_append_one (ws : WordProgram) :
    ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (c : ℕ × ℕ × ℕ × Bool) (W : Word),
      slCupTgt ws (l ++ [c]) W =
        (slCupTgt ws l W).take c.2.1 ++ slCupWord ws c.2.2.1 c.2.2.2 ++ (slCupTgt ws l W).drop c.2.1
  | [], _, _ => rfl
  | (_, _, _, _) :: rest, c, W => by
    simp only [List.cons_append, slCupTgt]
    exact slCupTgt_append_one ws rest c _

theorem slCupsFit_append_one (ws : WordProgram) :
    ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (c : ℕ × ℕ × ℕ × Bool) (W : Word), SlCupsFit ws l W →
      c.2.2.1 < ws.length → c.2.1 ≤ (slCupTgt ws l W).length → SlCupsFit ws (l ++ [c]) W
  | [], c, W, _, hp, hk => ⟨hp, hk, trivial⟩
  | (_, _, _, _) :: rest, c, W, ⟨h₁, h₂, h₃⟩, hp, hk => ⟨h₁, h₂, slCupsFit_append_one ws rest c _ h₃ hp hk⟩

/-- An item read with its node: the node of the entry of the contour is the node of the item. -/
def ZAligned (I : List (RItem × (ℕ × Bool))) : Prop := ∀ z ∈ I, z.2.1 = z.1.node

theorem length_readingLegs_aligned (ws : WordProgram) (nm : Naming) :
    ∀ (B : List (RItem × (ℕ × Bool))), ZAligned B →
      (readingLegs ws nm (B.map Prod.fst)).length = (itemsString ws (B.map Prod.snd)).length
  | [], _ => rfl
  | z :: B, h => by
    have ih := length_readingLegs_aligned ws nm B fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hz := h z List.mem_cons_self
    simp only [List.map_cons, readingLegs, List.flatMap_cons, List.length_append, itemsString] at ih ⊢
    rw [ih, RItem.legs, length_names, length_crossWord_dead, hz]

theorem dualWord_crossWord_not (ws : WordProgram) (p : ℕ) (inv : Bool) :
    WordNode.dualWord (crossWord ws p (!inv)) = crossWord ws p inv := by
  rw [dualWord_crossWord]
  cases inv <;> simp [crossWord]

/-- **The string of the box with the cups of the peeled crossings**: the cups fit, and the string is the dual of the
string of the contour. -/
theorem peel_tgt (ws : WordProgram) (nm : Naming) {I J : List (RItem × (ℕ × Bool))}
    {T : List ((ℕ × ℕ × Bool) × ℕ)} (h : Peel ws nm I T J) (hal : ZAligned I) (hT : ∀ y ∈ T, y.1.2.1 < ws.length) :
    SlCupsFit ws (peelCups T) (WordNode.dualWord (itemsString ws (J.map Prod.snd))) ∧
      slCupTgt ws (peelCups T) (WordNode.dualWord (itemsString ws (J.map Prod.snd))) =
        WordNode.dualWord (itemsString ws (I.map Prod.snd)) := by
  induction h with
  | nil I => exact ⟨trivial, rfl⟩
  | @cons I A B J T x k hI hk _ ih =>
    subst hI hk
    have halAB : ZAligned (A ++ B) := fun z hz => hal z (by
      rcases List.mem_append.mp hz with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h)
    have halB : ZAligned B := fun z hz => hal z (List.mem_append_right _ hz)
    obtain ⟨hfit, htgt⟩ := ih halAB fun y hy => hT y (List.mem_cons_of_mem _ hy)
    have e : peelCups ((x, (readingLegs ws nm (B.map Prod.fst)).length) :: T) =
        peelCups T ++ [(0, (readingLegs ws nm (B.map Prod.fst)).length, x.2.1, x.2.2)] := by
      simp [peelCups]
    have hl : (readingLegs ws nm (B.map Prod.fst)).length =
        (WordNode.dualWord (itemsString ws (B.map Prod.snd))).length := by
      rw [length_readingLegs_aligned ws nm B halB]; simp [WordNode.dualWord]
    have hsplit : WordNode.dualWord (itemsString ws ((A ++ B).map Prod.snd)) =
        WordNode.dualWord (itemsString ws (B.map Prod.snd)) ++ WordNode.dualWord (itemsString ws (A.map Prod.snd)) := by
      simp [itemsString, dualWord_append_sl]
    rw [e]
    refine ⟨slCupsFit_append_one ws _ _ _ hfit (hT _ List.mem_cons_self) ?_, ?_⟩
    · rw [htgt, hsplit, hl]; simp
    · rw [slCupTgt_append_one, htgt, hsplit]
      simp only
      rw [hl, List.take_left, List.drop_left]
      simp only [List.map_append, List.map_cons, List.map_nil, itemsString, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, dualWord_append_sl, slCupWord, dualWord_crossWord_not, List.append_assoc]

/-! ## The removed crossings of a tree peeled off its contour -/

namespace Peel

variable {ws : WordProgram} {nm : Naming}

theorem prefixed (P : List (RItem × (ℕ × Bool))) {I J : List (RItem × (ℕ × Bool))} {T : List ((ℕ × ℕ × Bool) × ℕ)}
    (h : Peel ws nm I T J) : Peel ws nm (P ++ I) T (P ++ J) := by
  induction h with
  | nil I => exact .nil _
  | @cons I A B J T x k hI hk _ ih =>
    refine .cons (A := P ++ A) (B := B) x k (by rw [hI]; simp) hk ?_
    simpa using ih

theorem then_ {I J L : List (RItem × (ℕ × Bool))} {T₁ T₂ : List ((ℕ × ℕ × Bool) × ℕ)} (h₁ : Peel ws nm I T₁ J)
    (h₂ : Peel ws nm J T₂ L) : Peel ws nm I (T₁ ++ T₂) L := by
  induction h₁ with
  | nil I => exact h₂
  | cons x k hI hk _ ih => exact .cons x k hI hk (ih h₂)

end Peel

mutual
/-- **The items of a tree with the entries of its contour**, in contour order. -/
def RTree.zitems : RTree → List (RItem × (ℕ × Bool))
  | .equality cs => cs.zitems
  | .crossing key p inv c =>
    (⟨key, some false, p⟩, (p, !inv)) :: (c.zitems ++ [(⟨key, some true, p⟩, (p, inv))])
  | .readout key _ p _ => [(⟨key, none, p⟩, (p, false))]
  | .corner _ => []

/-- The items of a forest with the entries of its contour. -/
def RForest.zitems : RForest → List (RItem × (ℕ × Bool))
  | .nil => []
  | .cons t rest => t.zitems ++ rest.zitems
end

mutual
theorem RTree.zitems_fst : ∀ t : RTree, t.zitems.map Prod.fst = t.ritems
  | .equality cs => RForest.zitems_fst cs
  | .crossing key p inv c => by simp [RTree.zitems, RTree.ritems, RTree.zitems_fst c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.zitems_fst : ∀ cs : RForest, cs.zitems.map Prod.fst = cs.ritems
  | .nil => rfl
  | .cons t rest => by simp [RForest.zitems, RForest.ritems, RTree.zitems_fst t, RForest.zitems_fst rest]
end

mutual
theorem RTree.zitems_snd : ∀ t : RTree, t.zitems.map Prod.snd = t.contour
  | .equality cs => RForest.zitems_snd cs
  | .crossing key p inv c => by simp [RTree.zitems, RTree.contour, RTree.zitems_snd c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.zitems_snd : ∀ cs : RForest, cs.zitems.map Prod.snd = cs.contour
  | .nil => rfl
  | .cons t rest => by simp [RForest.zitems, RForest.contour, RTree.zitems_snd t, RForest.zitems_snd rest]
end

mutual
theorem RTree.zitems_aligned : ∀ t : RTree, ZAligned t.zitems
  | .equality cs => RForest.zitems_aligned cs
  | .crossing key p inv c => by
    intro z hz
    simp only [RTree.zitems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hz | rfl
    · rfl
    · exact RTree.zitems_aligned c z hz
    · rfl
  | .readout _ _ _ _ => by intro z hz; simp [RTree.zitems] at hz; subst hz; rfl
  | .corner _ => by intro z hz; simp [RTree.zitems] at hz

theorem RForest.zitems_aligned : ∀ cs : RForest, ZAligned cs.zitems
  | .nil => by intro z hz; simp [RForest.zitems] at hz
  | .cons t rest => by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact RTree.zitems_aligned t z hz
    · exact RForest.zitems_aligned rest z hz
end

mutual
theorem RTree.zitems_clearStubs_leafless : ∀ t : RTree, t.leaves = 0 → t.clearStubs.zitems = []
  | .equality cs, h => RForest.zitems_clearStubs_leafless cs h
  | .crossing _ _ _ c, h => by
    have hc : c.leaves = 0 := h
    simp [RTree.clearStubs, hc, RTree.zitems, RForest.zitems]
  | .readout _ _ _ _, h => absurd h (by simp [RTree.leaves])
  | .corner _, h => absurd h (by simp [RTree.leaves])

theorem RForest.zitems_clearStubs_leafless : ∀ cs : RForest, cs.leaves = 0 → cs.clearStubs.zitems = []
  | .nil, _ => rfl
  | .cons t rest, h => by
    obtain ⟨h₁, h₂⟩ := RForest.leaves_cons_eq_zero h
    simp [RForest.clearStubs, RForest.zitems, RTree.zitems_clearStubs_leafless t h₁,
      RForest.zitems_clearStubs_leafless rest h₂]
end

mutual
/-- **The removed crossings of a tree in the order in which they are peeled off**, inside first and from the left,
each with the number of legs of the items after its far side (the suffix `S` read after the tree). -/
def RTree.deadPeel (ws : WordProgram) (nm : Naming) :
    RTree → List (RItem × (ℕ × Bool)) → List ((ℕ × ℕ × Bool) × ℕ)
  | .equality cs, S => cs.deadPeel ws nm S
  | .crossing key p inv c, S =>
    c.deadPeel ws nm ((⟨key, some true, p⟩, (p, inv)) :: S) ++
      (if c.leaves = 0 then [((key, p, inv), (readingLegs ws nm (S.map Prod.fst)).length)] else [])
  | .readout _ _ _ _, _ => []
  | .corner _, _ => []

/-- The removed crossings of a forest in the order in which they are peeled off. -/
def RForest.deadPeel (ws : WordProgram) (nm : Naming) :
    RForest → List (RItem × (ℕ × Bool)) → List ((ℕ × ℕ × Bool) × ℕ)
  | .nil, _ => []
  | .cons t rest, S => t.deadPeel ws nm (rest.zitems ++ S) ++ rest.deadPeel ws nm S
end

mutual
theorem RTree.deadPeel_fst (ws : WordProgram) (nm : Naming) :
    ∀ (t : RTree) (S : List (RItem × (ℕ × Bool))), (t.deadPeel ws nm S).map Prod.fst = t.deadCross
  | .equality cs, S => RForest.deadPeel_fst ws nm cs S
  | .crossing key p inv c, S => by
    simp only [RTree.deadPeel, RTree.deadCross, List.map_append, RTree.deadPeel_fst ws nm c]
    split <;> rfl
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.deadPeel_fst (ws : WordProgram) (nm : Naming) :
    ∀ (cs : RForest) (S : List (RItem × (ℕ × Bool))), (cs.deadPeel ws nm S).map Prod.fst = cs.deadCross
  | .nil, _ => rfl
  | .cons t rest, S => by
    simp only [RForest.deadPeel, RForest.deadCross, List.map_append, RTree.deadPeel_fst ws nm t,
      RForest.deadPeel_fst ws nm rest]
end

mutual
/-- **The removed crossings of a tree peel off its contour**, between any prefix and suffix, leaving the contour of
the tree with its crossings on legs that end nowhere removed. -/
theorem RTree.peel (ws : WordProgram) (nm : Naming) : ∀ (t : RTree) (P S : List (RItem × (ℕ × Bool))),
    Peel ws nm (P ++ t.zitems ++ S) (t.deadPeel ws nm S) (P ++ t.clearStubs.zitems ++ S)
  | .equality cs, P, S => RForest.peel ws nm cs P S
  | .crossing key p inv c, P, S => by
    have ih := RTree.peel ws nm c (P ++ [(⟨key, some false, p⟩, (p, !inv))]) ((⟨key, some true, p⟩, (p, inv)) :: S)
    by_cases hl : c.leaves = 0
    · simp only [RTree.deadPeel, hl, if_true, RTree.clearStubs, RTree.zitems, RForest.zitems, List.append_nil]
      rw [RTree.zitems_clearStubs_leafless c hl] at ih
      have h₂ : Peel ws nm (P ++ [(⟨key, some false, p⟩, (p, !inv))] ++ [] ++
          (⟨key, some true, p⟩, (p, inv)) :: S) [((key, p, inv), (readingLegs ws nm (S.map Prod.fst)).length)]
          (P ++ S) :=
        .cons (A := P) (B := S) (key, p, inv) _ (by simp [nearItem, farItem]) rfl (.nil _)
      have := ih.then_ h₂
      simpa using this
    · simp only [RTree.deadPeel, hl, if_false, List.append_nil, RTree.clearStubs, RTree.zitems]
      simpa using ih
  | .readout _ _ _ _, P, S => by simpa [RTree.deadPeel, RTree.clearStubs] using Peel.nil (ws := ws) (nm := nm) _
  | .corner _, P, S => by simpa [RTree.deadPeel, RTree.clearStubs] using Peel.nil (ws := ws) (nm := nm) _

theorem RForest.peel (ws : WordProgram) (nm : Naming) : ∀ (cs : RForest) (P S : List (RItem × (ℕ × Bool))),
    Peel ws nm (P ++ (RTree.equality cs).zitems ++ S) (cs.deadPeel ws nm S)
      (P ++ (RTree.equality cs).clearStubs.zitems ++ S)
  | .nil, P, S => by simpa [RForest.deadPeel, RTree.clearStubs, RForest.clearStubs] using Peel.nil (ws := ws) (nm := nm) _
  | .cons t rest, P, S => by
    have h₁ := RTree.peel ws nm t P (rest.zitems ++ S)
    have h₂ := RForest.peel ws nm rest (P ++ t.clearStubs.zitems) S
    simp only [RTree.zitems, RTree.clearStubs] at h₂
    have := h₁.then_ (by simpa using h₂)
    simpa [RForest.deadPeel, RTree.zitems, RTree.clearStubs, RForest.clearStubs, RForest.zitems] using this
end

/-! ## The positions of the far sides of the removed crossings -/

/-- The position of the far side of the crossing with key `κ` in a list of items with entries of a contour. -/
def zfpos (L : List (RItem × (ℕ × Bool))) (κ : ℕ) : ℕ :=
  (L.map Prod.fst).findIdx fun it => decide (it.key = κ ∧ it.side = some true)

theorem zfpos_append_of_not {A B : List (RItem × (ℕ × Bool))} {κ : ℕ}
    (h : ∀ z ∈ A, ¬ (z.1.key = κ ∧ z.1.side = some true)) : zfpos (A ++ B) κ = A.length + zfpos B κ := by
  induction A with
  | nil => simp [zfpos]
  | cons z A ih =>
    have hz := h z List.mem_cons_self
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [zfpos, List.cons_append, List.map_cons, List.findIdx_cons] at ih' ⊢
    rw [if_neg (by simpa using hz), ih']
    simp; omega

theorem zfpos_append_of_lt {A B : List (RItem × (ℕ × Bool))} {κ : ℕ} (h : zfpos A κ < A.length) :
    zfpos (A ++ B) κ = zfpos A κ := by
  simp only [zfpos, List.map_append] at h ⊢
  rw [List.findIdx_append, if_pos (by simpa using h)]

mutual
theorem RTree.zitems_keys : ∀ (t : RTree), ∀ z ∈ t.zitems, z.1.key ∈ t.keys
  | .equality cs => RForest.zitems_keys cs
  | .crossing key p inv c => by
    intro z hz
    simp only [RTree.zitems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hz | rfl
    · simp [RTree.keys]
    · exact List.mem_cons_of_mem _ (RTree.zitems_keys c z hz)
    · simp [RTree.keys]
  | .readout _ _ _ _ => by intro z hz; simp [RTree.zitems] at hz; subst hz; simp [RTree.keys]
  | .corner _ => by intro z hz; simp [RTree.zitems] at hz

theorem RForest.zitems_keys : ∀ (cs : RForest), ∀ z ∈ cs.zitems, z.1.key ∈ cs.keys
  | .nil => by intro z hz; simp [RForest.zitems] at hz
  | .cons t rest => by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_append_left _ (RTree.zitems_keys t z hz)
    · exact List.mem_append_right _ (RForest.zitems_keys rest z hz)
end

mutual
theorem RTree.deadCross_key : ∀ (t : RTree) {x : ℕ × ℕ × Bool}, x ∈ t.deadCross → x.1 ∈ t.keys
  | .equality cs, _, h => RForest.deadCross_key cs h
  | .crossing key p inv c, x, h => by
    simp only [RTree.deadCross, List.mem_append] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (RTree.deadCross_key c h)
    · split at h
      · simp only [List.mem_singleton] at h; subst h; simp [RTree.keys]
      · simp at h
  | .readout _ _ _ _, _, h => by simp [RTree.deadCross] at h
  | .corner _, _, h => by simp [RTree.deadCross] at h

theorem RForest.deadCross_key : ∀ (cs : RForest) {x : ℕ × ℕ × Bool}, x ∈ cs.deadCross → x.1 ∈ cs.keys
  | .nil, _, h => by simp [RForest.deadCross] at h
  | .cons t rest, x, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (RTree.deadCross_key t h)
    · exact List.mem_append_right _ (RForest.deadCross_key rest h)
end

theorem RTree.deadPeel_key (ws : WordProgram) (nm : Naming) (t : RTree) (S : List (RItem × (ℕ × Bool)))
    {y : (ℕ × ℕ × Bool) × ℕ} (hy : y ∈ t.deadPeel ws nm S) : y.1.1 ∈ t.keys := by
  have : y.1 ∈ t.deadCross := by rw [← RTree.deadPeel_fst ws nm t S]; exact List.mem_map_of_mem hy
  exact RTree.deadCross_key t this

theorem RForest.deadPeel_key (ws : WordProgram) (nm : Naming) (cs : RForest) (S : List (RItem × (ℕ × Bool)))
    {y : (ℕ × ℕ × Bool) × ℕ} (hy : y ∈ cs.deadPeel ws nm S) : y.1.1 ∈ cs.keys := by
  have : y.1 ∈ cs.deadCross := by rw [← RForest.deadPeel_fst ws nm cs S]; exact List.mem_map_of_mem hy
  exact RForest.deadCross_key cs this

/-- The far side of each peeled crossing stands in the tree, and the letter of its cup counts the legs after it. -/
def PeelAt (ws : WordProgram) (nm : Naming) (Z S : List (RItem × (ℕ × Bool)))
    (T : List ((ℕ × ℕ × Bool) × ℕ)) : Prop :=
  (∀ y ∈ T, zfpos (Z ++ S) y.1.1 < Z.length ∧
    y.2 = (readingLegs ws nm (((Z ++ S).drop (zfpos (Z ++ S) y.1.1 + 1)).map Prod.fst)).length) ∧
  T.Pairwise fun a b => zfpos (Z ++ S) a.1.1 < zfpos (Z ++ S) b.1.1

mutual
/-- **The far sides of the removed crossings stand in contour order of their peeling**, with the letters of their
cups. -/
theorem RTree.peelAt (ws : WordProgram) (nm : Naming) : ∀ (t : RTree) (S : List (RItem × (ℕ × Bool))),
    t.keys.Nodup → PeelAt ws nm t.zitems S (t.deadPeel ws nm S)
  | .equality cs, S, h => RForest.peelAt ws nm cs S h
  | .crossing key p inv c, S, h => by
    have hnd : key ∉ c.keys ∧ c.keys.Nodup := by simpa [RTree.keys] using h
    set S' := (⟨key, some true, p⟩, (p, inv)) :: S with hS'
    obtain ⟨ih₁, ih₂⟩ := RTree.peelAt ws nm c S' hnd.2
    have hL : (RTree.crossing key p inv c).zitems ++ S =
        (⟨key, some false, p⟩, (p, !inv)) :: (c.zitems ++ S') := by simp [RTree.zitems, hS']
    have hlen : (RTree.crossing key p inv c).zitems.length = c.zitems.length + 2 := by simp [RTree.zitems]
    have hpos : ∀ κ, zfpos ((RTree.crossing key p inv c).zitems ++ S) κ = zfpos (c.zitems ++ S') κ + 1 := by
      intro κ; rw [hL]; simp [zfpos, List.findIdx_cons]
    have hself : zfpos (c.zitems ++ S') key = c.zitems.length := by
      rw [zfpos_append_of_not fun z hz hk => hnd.1 (by rw [← hk.1]; exact RTree.zitems_keys c z hz)]
      simp [zfpos, hS', List.findIdx_cons]
    have hc : ∀ y ∈ c.deadPeel ws nm S', zfpos ((RTree.crossing key p inv c).zitems ++ S) y.1.1 <
          (RTree.crossing key p inv c).zitems.length ∧
        y.2 = (readingLegs ws nm ((((RTree.crossing key p inv c).zitems ++ S).drop
          (zfpos ((RTree.crossing key p inv c).zitems ++ S) y.1.1 + 1)).map Prod.fst)).length := by
      intro y hy
      obtain ⟨a, b⟩ := ih₁ y hy
      refine ⟨by rw [hpos, hlen]; omega, ?_⟩
      rw [b, hpos, hL]
      rfl
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [RTree.deadPeel, List.mem_append] at hy
      rcases hy with hy | hy
      · exact hc y hy
      · split at hy
        · simp only [List.mem_singleton] at hy
          subst hy
          refine ⟨by rw [hpos, hself, hlen]; omega, ?_⟩
          rw [hpos, hself, hL]
          simp [hS']
        · simp at hy
    · simp only [RTree.deadPeel]
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · refine List.Pairwise.imp_of_mem ?_ ih₂
        intro a b _ _ hab; rw [hpos, hpos]; omega
      · split <;> simp
      · intro a ha b hb
        split at hb
        · simp only [List.mem_singleton] at hb
          subst hb
          rw [hpos, hpos, hself]
          have := (ih₁ a ha).1
          omega
        · simp at hb
  | .readout _ _ _ _, S, _ => ⟨by simp [RTree.deadPeel], by simp [RTree.deadPeel]⟩
  | .corner _, S, _ => ⟨by simp [RTree.deadPeel], by simp [RTree.deadPeel]⟩

theorem RForest.peelAt (ws : WordProgram) (nm : Naming) : ∀ (cs : RForest) (S : List (RItem × (ℕ × Bool))),
    cs.keys.Nodup → PeelAt ws nm cs.zitems S (cs.deadPeel ws nm S)
  | .nil, S, _ => ⟨by simp [RForest.deadPeel], by simp [RForest.deadPeel]⟩
  | .cons t rest, S, h => by
    have hnd : t.keys.Nodup ∧ rest.keys.Nodup ∧ ∀ a ∈ t.keys, ∀ b ∈ rest.keys, a ≠ b := by
      simpa [RForest.keys, List.nodup_append] using h
    obtain ⟨it₁, it₂⟩ := RTree.peelAt ws nm t (rest.zitems ++ S) hnd.1
    obtain ⟨ir₁, ir₂⟩ := RForest.peelAt ws nm rest S hnd.2.1
    have hL : (RForest.cons t rest).zitems ++ S = t.zitems ++ (rest.zitems ++ S) := by
      simp [RForest.zitems]
    have hlen : (RForest.cons t rest).zitems.length = t.zitems.length + rest.zitems.length := by
      simp [RForest.zitems]
    have hr : ∀ y ∈ rest.deadPeel ws nm S, zfpos ((RForest.cons t rest).zitems ++ S) y.1.1 =
        t.zitems.length + zfpos (rest.zitems ++ S) y.1.1 := by
      intro y hy
      rw [hL, zfpos_append_of_not]
      intro z hz hk
      exact hnd.2.2 _ (RTree.zitems_keys t z hz) _ (RForest.deadPeel_key ws nm rest S hy) hk.1
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [RForest.deadPeel, List.mem_append] at hy
      rcases hy with hy | hy
      · obtain ⟨a, b⟩ := it₁ y hy
        rw [hL]
        exact ⟨by rw [hlen]; omega, b⟩
      · obtain ⟨a, b⟩ := ir₁ y hy
        refine ⟨by rw [hr y hy, hlen]; omega, ?_⟩
        rw [b, hr y hy, hL, show t.zitems.length + zfpos (rest.zitems ++ S) y.1.1 + 1 =
          t.zitems.length + (zfpos (rest.zitems ++ S) y.1.1 + 1) by omega]
        have hd : ∀ (A L : List (RItem × (ℕ × Bool))) (n : ℕ), (A ++ L).drop (A.length + n) = L.drop n := by
          intro A L n
          induction A with
          | nil => simp
          | cons z A ih => simpa [Nat.succ_add] using ih
        rw [hd]
    · simp only [RForest.deadPeel]
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · rw [hL]; exact it₂
      · refine List.Pairwise.imp_of_mem ?_ ir₂
        intro a b ha hb hab; rw [hr a ha, hr b hb]; omega
      · intro a ha b hb
        rw [hr b hb, hL]
        have := (it₁ a ha).1
        omega
end

/-! ## The cups of the removed crossings of the closed tree -/

theorem slCupVal_snd (dim : ℕ → ℕ) (ws : WordProgram) :
    ∀ (l l' : List (ℕ × ℕ × ℕ × Bool)), l.map Prod.snd = l'.map Prod.snd → ∀ V, slCupVal dim ws l V = slCupVal dim ws l' V
  | [], [], _, _ => rfl
  | (_, k, p, inv) :: l, (_, k', p', inv') :: l', h, V => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := h
    simp only [slCupVal]
    exact slCupVal_snd dim ws l l' h _

theorem slCupTgt_snd (ws : WordProgram) :
    ∀ (l l' : List (ℕ × ℕ × ℕ × Bool)), l.map Prod.snd = l'.map Prod.snd → ∀ W, slCupTgt ws l W = slCupTgt ws l' W
  | [], [], _, _ => rfl
  | (_, k, p, inv) :: l, (_, k', p', inv') :: l', h, W => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := h
    simp only [slCupTgt]
    exact slCupTgt_snd ws l l' h _

theorem slCupsFit_snd (ws : WordProgram) :
    ∀ (l l' : List (ℕ × ℕ × ℕ × Bool)), l.map Prod.snd = l'.map Prod.snd → ∀ W, SlCupsFit ws l W → SlCupsFit ws l' W
  | [], [], _, _, h => h
  | (_, k, p, inv) :: l, (_, k', p', inv') :: l', h, W, hf => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := h
    exact ⟨hf.1, hf.2.1, slCupsFit_snd ws l l' h _ hf.2.2⟩

theorem eq_of_pairwise_lt_of_mem {α : Type} (f : α → ℕ) :
    ∀ {l : List α}, l.Pairwise (fun a b => f a < f b) → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: l, h, a, ha, b, hb, hab => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with e₁ | ha' <;> rcases List.mem_cons.mp hb with e₂ | hb'
    · rw [e₁, e₂]
    · rw [e₁] at hab; exact absurd hab (Nat.ne_of_lt (h₁ b hb'))
    · rw [e₂] at hab; exact absurd hab.symm (Nat.ne_of_lt (h₁ a ha'))
    · exact eq_of_pairwise_lt_of_mem f h₂ a ha' b hb' hab

theorem length_itemsString_aligned' (ws : WordProgram) (nm : Naming) (B : List (RItem × (ℕ × Bool)))
    (h : ZAligned B) :
    (itemsString ws (B.map Prod.snd)).length = (readingLegs ws nm (B.map Prod.fst)).length :=
  (length_readingLegs_aligned ws nm B h).symm

/-- **The cups given back on the box of a closed tree are those of its peeled removed crossings**: when the crossings
of the steps on the keys of the tree are the removed crossings of the tree, `slStubCups` places, in order, the cups of
`peelCups` at the same letters, for the same nodes and passages. -/
theorem slStubCups_snd (ws : WordProgram) (nm : Naming) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool))
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross) :
    (slStubCups ws t₀ stubs).map Prod.snd = (peelCups (t₀.deadPeel ws nm [])).map Prod.snd := by
  obtain ⟨hA, hP⟩ := RTree.peelAt ws nm t₀ [] hk
  set T := t₀.deadPeel ws nm [] with hT
  set pos : ℕ → ℕ := fun k => t₀.ritems.findIdx fun it => decide (it.key = k ∧ it.side = some true) with hpos
  have hpz : ∀ k, pos k = zfpos (t₀.zitems ++ []) k := by
    intro k; simp [hpos, zfpos, RTree.zitems_fst]
  have hD : t₀.deadCross = T.map Prod.fst := (RTree.deadPeel_fst ws nm t₀ []).symm
  set le : ℕ × ℕ × Bool → ℕ × ℕ × Bool → Bool := fun a b => decide (pos b.1 ≤ pos a.1) with hle
  have hPD : (T.map Prod.fst).Pairwise fun a b => pos a.1 < pos b.1 := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ hP
    intro a b h; rw [hpz, hpz]; exact h
  have hsort : (T.map Prod.fst).mergeSort le = (T.map Prod.fst).reverse := by
    refine List.Perm.eq_of_pairwise (le := fun a b => le a b = true) ?_ ?_ ?_ ?_
    · intro a b ha hb h₁ h₂
      have ha' : a ∈ T.map Prod.fst := (List.mergeSort_perm _ _).mem_iff.mp ha
      have hb' : b ∈ T.map Prod.fst := List.mem_reverse.mp hb
      simp only [hle, decide_eq_true_eq] at h₁ h₂
      exact eq_of_pairwise_lt_of_mem (fun x => pos x.1) hPD a ha' b hb' (by omega)
    · exact List.pairwise_mergeSort (fun a b c h₁ h₂ => by simp only [hle, decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [hle, Bool.or_eq_true, decide_eq_true_eq]; omega) _
    · rw [List.pairwise_reverse]
      refine List.Pairwise.imp ?_ hPD
      intro a b h; simp only [hle, decide_eq_true_eq]; omega
    · exact (List.mergeSort_perm _ _).trans (List.reverse_perm _).symm
  unfold slStubCups
  simp only []
  rw [hmine, hD]
  change (List.map _ ((T.map Prod.fst).mergeSort le)).map Prod.snd = _
  rw [hsort, peelCups, ← List.map_reverse, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun y hy => ?_
  have hy' : y ∈ T := List.mem_reverse.mp hy
  obtain ⟨-, hk2⟩ := hA y hy'
  simp only [Function.comp_apply]
  refine Prod.ext ?_ rfl
  show slLetters ws (t₀.contour.drop (pos y.1.1 + 1)) = y.2
  rw [hk2, hpz, slLetters, ← RTree.zitems_snd, ← List.map_drop, List.append_nil]
  refine length_itemsString_aligned' ws nm _ fun z hz => RTree.zitems_aligned t₀ z (List.mem_of_mem_drop hz)

end SymPlGH.Paper.Section14Record
