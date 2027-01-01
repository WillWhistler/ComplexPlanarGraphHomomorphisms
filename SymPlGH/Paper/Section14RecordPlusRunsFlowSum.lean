module

public import SymPlGH.Paper.Section14RecordPlusRunsFlowBalance

/-!
# The balance of the expansion with markers (Lemma 14.40, (R1))

`flow_balance`: for a set `C` of letters closed under the joins and a weight of the letters of the datum that changes
its sign at the dual letter (and agrees on two letters read forwards that are colour letters or not together), the
weight that the expansion with markers reads at its target, less what it reads at its source (in the words of the
expansion with identities at the legs), is the sum of the values of its ends in `C`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {wt : Fin P.R.letters → ℤ}
  {C : ℕ × ℕ → Prop}

/-- **The weight changes its sign at the dual letter**, and agrees on two letters read alike that are colour letters
or not together. -/
structure WeightOK (Cat : PlusCatalogue P) (wt : Fin P.R.letters → ℤ) : Prop where
  dual : ∀ a ∈ Cat.letters, wt (P.X.letterOf (a.1, !a.2)) = -wt (P.X.letterOf a)
  same : ∀ a ∈ Cat.letters, ∀ b ∈ Cat.letters, a.2 = b.2 → Cat.isColour a = Cat.isColour b →
    wt (P.X.letterOf a) = wt (P.X.letterOf b)

theorem length_lettersAt (o m : ℕ) (b : Bool) : (lettersAt o m b).length = m := by simp [lettersAt]

/-! ## The leaves -/

section Leaves

variable (hw : WeightOK Cat wt) (hl : Cat.WordsListed r.program)
include hw hl

theorem cup_balance (o : ℕ) (p : ℕ × Bool) :
    slotSum C wt (lettersAt o (portWordAt (Cat.plusProgram r.program) p).length false ++
        (lettersAt o (portWordAt (Cat.plusProgram r.program) p).length true).reverse)
      ((portWordAt (Cat.plusProgram r.program) p ++
        WordNode.dualWord (portWordAt (Cat.plusProgram r.program) p)).map P.X.letterOf) = 0 := by
  set W := portWordAt (Cat.plusProgram r.program) p with hW
  have hlist : ∀ a ∈ W, a ∈ Cat.letters := PlusCatalogue.portWordAt_listed hl p
  rw [List.map_append, slotSum_append (by simp [lettersAt])]
  have hd : (WordNode.dualWord W).map P.X.letterOf =
      ((W.map fun a : Letter => (a.1, !a.2)).map P.X.letterOf).reverse := by
    simp [WordNode.dualWord, List.map_reverse]
  rw [hd, slotSum_reverse (by simp [lettersAt]),
    slotSum_congr _ (L := lettersAt o W.length true) (L' := lettersAt o W.length false) (by simp [lettersAt]) (fun k hk hk' => by simp [lettersAt]),
    slotSum_neg _ (W := W.map P.X.letterOf) (W' := (W.map fun a : Letter => (a.1, !a.2)).map P.X.letterOf) (by simp) (fun k hk hk' => by
      simp only [List.getElem_map]
      exact hw.dual _ (hlist _ (List.getElem_mem _)))]
  ring

theorem cap_balance (o : ℕ) (p : ℕ × Bool) :
    slotSum C wt ((lettersAt o (portWordAt (Cat.plusProgram r.program) p).length true).reverse ++
        lettersAt o (portWordAt (Cat.plusProgram r.program) p).length false)
      ((WordNode.dualWord (portWordAt (Cat.plusProgram r.program) p) ++
        portWordAt (Cat.plusProgram r.program) p).map P.X.letterOf) = 0 := by
  set W := portWordAt (Cat.plusProgram r.program) p with hW
  have hlist : ∀ a ∈ W, a ∈ Cat.letters := PlusCatalogue.portWordAt_listed hl p
  have hd : (WordNode.dualWord W).map P.X.letterOf =
      ((W.map fun a : Letter => (a.1, !a.2)).map P.X.letterOf).reverse := by
    simp [WordNode.dualWord, List.map_reverse]
  rw [List.map_append, slotSum_append (by rw [hd]; simp [lettersAt]), hd, slotSum_reverse (by simp [lettersAt]),
    slotSum_congr _ (L := lettersAt o W.length true) (L' := lettersAt o W.length false) (by simp [lettersAt]) (fun k hk hk' => by simp [lettersAt]),
    slotSum_neg _ (W := W.map P.X.letterOf) (W' := (W.map fun a : Letter => (a.1, !a.2)).map P.X.letterOf) (by simp) (fun k hk hk' => by
      simp only [List.getElem_map]
      exact hw.dual _ (hlist _ (List.getElem_mem _)))]
  ring

omit hw hl in
/-- **A crossing reads at its target what it reads at its source**: its source `Y A` continues to its target `B Y`
by the rotation, `A` and `B` of one weight. -/
theorem table_balance {l : ℕ} {s t : ℕ × Bool} {o : ℕ} {Y : Word} {A B : Letter}
    (hs : portWordAt (Cat.plusProgram r.program) s = Y ++ [A]) (ht : portWordAt (Cat.plusProgram r.program) t = B :: Y)
    (hcont : ∀ j, tableCont (Cat.plusProgram r.program) s (Y.length + 1) j = (j + Y.length) % (Y.length + 1))
    (hAB : wt (P.X.letterOf A) = wt (P.X.letterOf B))
    (hC : ∀ x y φ, RunJoins (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o x y φ → (C x ↔ C y)) :
    slotSum C wt (runTgt (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o)
        ((portWordAt (Cat.plusProgram r.program) t).map P.X.letterOf) =
      slotSum C wt (runSrc (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o)
        ((portWordAt (Cat.plusProgram r.program) s).map P.X.letterOf) := by
  have hjoin : ∀ j < Y.length + 1, (C (o, Y.length + 1 + j) ↔ C (o, (j + Y.length) % (Y.length + 1))) := by
    intro j hj
    refine hC _ _ false ⟨j, by rw [ht]; simpa using hj, ?_, ?_, rfl⟩
    · rw [hs]; simp
    · rw [hs, List.length_append, List.length_singleton, hcont]
  simp only [runTgt, runSrc, lettersAt, hs, ht, List.length_append, List.length_singleton, List.length_cons,
    List.length_nil, Nat.zero_add]
  conv_lhs => rw [List.range_succ_eq_map]
  conv_rhs => rw [List.range_succ]
  simp only [List.map_cons, List.map_map, List.map_append, List.map_singleton, List.map_cons]
  rw [slotSum_cons, slotSum_append (by simp)]
  have h0 := hjoin 0 (by omega)
  simp only [Nat.add_zero, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self _)] at h0
  rw [slotSum_congr _ (L' := (List.range Y.length).map fun i => ((o, i), false)) (by simp) (fun k hk hk' => by
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    have := hjoin (k + 1) (by simp at hk; omega)
    rw [show (k + 1 + Y.length) % (Y.length + 1) = k by
      rw [show k + 1 + Y.length = k + (Y.length + 1) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by simp at hk; omega)] at this
    exact this)]
  rw [slotSum_cons]
  simp only [List.map_nil, slotSum_nil_left, add_zero, Nat.add_zero]
  by_cases hc : C (o, Y.length)
  · rw [if_pos (h0.mpr hc), if_pos hc, hAB]; ring
  · rw [if_neg (fun h => hc (h0.mp h)), if_neg hc]; ring

end Leaves

/-! ## The legs of a local tensor -/

section Legs

variable (Cat K r wt C)

theorem portWordAt_leafDual {a : Letter} (ha : a ∈ Cat.letters) :
    portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, true) = [(a.1, !a.2)] := by
  simp [portWordAt, Cat.word_leafAddr r.program a ha, WordNode.dualWord]

theorem portWordAt_empty :
    portWordAt (Cat.plusProgram r.program) (Cat.emptyAddr r.program, false) = [] := by
  simp [portWordAt, Cat.word_emptyAddr]

theorem legTag_eq (i j o : ℕ) (a : Letter) : Cat.legTag r.program i j o a =
    .table (legCode i j o) (Cat.leafAddr r.program a, true) (Cat.leafAddr r.program a, true) := rfl

theorem markerVal_legCode {i j : ℕ} {u v : Word} (hQ : Record.legWords Cat K r i j = some (u, v)) (o : ℕ) :
    markerVal Cat K r wt (legCode i j o) = if o < u.length then -wt (P.X.letterOf ((u ++ v).getD o (0, false)))
      else wt (P.X.letterOf ((u ++ v).getD o (0, false))) := by
  unfold markerVal
  rw [legOfCode_legCode]
  simp only
  rw [hQ]

theorem ends_legTag (i j o off : ℕ) (a : Letter) :
    tagEnds Cat K r wt (Cat.legTag r.program i j off a) o = [((o, 0), markerVal Cat K r wt (legCode i j off))] := by
  rw [legTag_eq]
  simp [tagEnds, leavesFrom, endEntries]

/-- **The source legs of a local tensor**: their ends carry the weights of their letters with the sign `-`. -/
theorem src_legs (i j : ℕ) {u v : Word} (hQ : Record.legWords Cat K r i j = some (u, v)) :
    ∀ (w : Word) (off o : ℕ), (∀ a ∈ w, a ∈ Cat.letters) →
      (∀ k (hk : k < w.length), (u ++ v)[off + k]? = some w[k] ∧ off + k < u.length) →
      (runSrc (Cat.plusProgram r.program) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o).length = w.length ∧
      endSum C (tagEnds Cat K r wt (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o) =
        -slotSum C wt (runSrc (Cat.plusProgram r.program) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o)
          (w.map P.X.letterOf)
  | [], off, o, _, _ => by
      simp [PlusCatalogue.readsAt, runSrc, tagEnds, leavesFrom, endEntries, lettersAt, portWordAt_empty]
  | a :: w, off, o, hl, hk => by
      have ha := hl a (List.mem_cons_self ..)
      obtain ⟨h1, h2⟩ := src_legs i j hQ w (off + 1) (o + 1) (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        (fun k hk' => by
          have := hk (k + 1) (by simpa using hk')
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
      obtain ⟨hk1, hk2⟩ := hk 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hk1 hk2
      have hsrc : runSrc (Cat.plusProgram r.program) (Cat.legTag r.program i j off a) o = [((o, 0), false)] := by
        rw [legTag_eq]; simp [runSrc, lettersAt, portWordAt_leafDual Cat r ha]
      have hlc : leafCount (Cat.legTag r.program i j off a) = 1 := by rw [legTag_eq]; rfl
      simp only [PlusCatalogue.readsAt, runSrc, ends_tensor, hsrc, hlc, endSum_append, ends_legTag, List.map_cons]
      refine ⟨by simp [h1], ?_⟩
      rw [List.singleton_append, slotSum_cons, endSum_cons, endSum_nil, h2, markerVal_legCode Cat K r wt hQ,
        if_pos hk2, List.getD_eq_getElem?_getD, hk1, Option.getD_some]
      dsimp only
      split_ifs <;> ring

/-- **The target legs of a local tensor**: their ends carry the weights of their letters. -/
theorem tgt_legs (i j : ℕ) {u v : Word} (hQ : Record.legWords Cat K r i j = some (u, v)) :
    ∀ (w : Word) (off o : ℕ), (∀ a ∈ w, a ∈ Cat.letters) →
      (∀ k (hk : k < w.length), (u ++ v)[off + k]? = some w[k] ∧ u.length ≤ off + k) →
      (∀ x y φ, RunJoins (Cat.plusProgram r.program) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o x y φ →
        (C x ↔ C y)) →
      (runTgt (Cat.plusProgram r.program) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o).length = w.length ∧
      endSum C (tagEnds Cat K r wt (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o) =
        slotSum C wt (runTgt (Cat.plusProgram r.program) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o)
          (w.map P.X.letterOf)
  | [], off, o, _, _, _ => by
      simp [PlusCatalogue.readsAt, runTgt, tagEnds, leavesFrom, endEntries, lettersAt, portWordAt_empty]
  | a :: w, off, o, hl, hk, hC => by
      have ha := hl a (List.mem_cons_self ..)
      have hlc : leafCount (Cat.legTag r.program i j off a) = 1 := by rw [legTag_eq]; rfl
      obtain ⟨h1, h2⟩ := tgt_legs i j hQ w (off + 1) (o + 1) (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        (fun k hk' => by
          have := hk (k + 1) (by simpa using hk')
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
        (fun x y φ h => hC x y φ (by
          simp only [PlusCatalogue.readsAt, RunJoins, hlc]; exact Or.inr h))
      obtain ⟨hk1, hk2⟩ := hk 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hk1 hk2
      have htgt : runTgt (Cat.plusProgram r.program) (Cat.legTag r.program i j off a) o = [((o, 1), false)] := by
        rw [legTag_eq]; simp [runTgt, portWordAt_leafDual Cat r ha]
      have hj : C (o, 1) ↔ C (o, 0) := by
        refine hC _ _ false ?_
        simp only [PlusCatalogue.readsAt, RunJoins]
        left
        rw [legTag_eq]
        refine ⟨0, by simp [portWordAt_leafDual Cat r ha], by simp [portWordAt_leafDual Cat r ha], ?_, rfl⟩
        simp [tableCont]
      simp only [PlusCatalogue.readsAt, runTgt, ends_tensor, htgt, hlc, endSum_append, ends_legTag, List.map_cons]
      refine ⟨by simp [h1], ?_⟩
      rw [List.singleton_append, slotSum_cons, endSum_cons, endSum_nil, h2, markerVal_legCode Cat K r wt hQ,
        if_neg (show ¬ off < u.length by omega), List.getD_eq_getElem?_getD, hk1, Option.getD_some]
      dsimp only
      by_cases hc : C (o, 0)
      · rw [if_pos hc, if_pos (hj.mpr hc)]; ring
      · rw [if_neg hc, if_neg (fun h => hc (hj.mp h))]; ring

/-- **The words of the legs** in the expansion with identities at the legs. -/
theorem legs_typed (i j : ℕ) : ∀ (w : Word) (off : ℕ) {R' : CExpr P.R.signature} {U V : List (Fin P.R.letters)},
    (∀ a ∈ w, a ∈ Cat.letters) →
    LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) R' →
    CExpr.Typed P.X (Cat.plusProgram r.program) R' U V → U = w.map P.X.letterOf ∧ V = w.map P.X.letterOf
  | [], off, R', U, V, _, hL, hT => by
      simp only [PlusCatalogue.readsAt] at hL
      have hR' := legRel_plain_inv (fun d ⟨i', j', o', a', h, _⟩ => by simp [PlusCatalogue.legTag] at h)
        (fun f g h => by cases h) (fun f g h => by cases h) hL
      subst hR'
      obtain ⟨rfl, rfl⟩ := typed_identity_inv hT
      simp [portW, portWordAt_empty]
  | a :: w, off, R', U, V, hl, hL, hT => by
      have ha := hl a (List.mem_cons_self ..)
      simp only [PlusCatalogue.readsAt] at hL
      obtain ⟨d, R'', rfl, hd, hR''⟩ := legRel_tensor_inv
        (fun f g d ⟨i', j', o', a', h, _⟩ => by simp [PlusCatalogue.legTag] at h) hL
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, T1, T2⟩ := typed_tensor_inv hT
      obtain ⟨h3, h4⟩ := legs_typed i j w (off + 1) (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hR'' T2
      have hdd : d = .identity (Cat.leafAddr r.program a, false) := by
        rw [legTag_eq] at hd
        cases hd with
        | plain h => simp [PlainLeaf] at h
        | leg h =>
            obtain ⟨i', j', o', a', h1, rfl⟩ := h
            simp only [PlusCatalogue.legTag, CExpr.table.injEq, Prod.mk.injEq, and_true] at h1
            simp [PlusCatalogue.idLeg, h1.2.1]
      subst hdd
      obtain ⟨rfl, rfl⟩ := typed_identity_inv T1
      simp [portW, portWordAt, Cat.word_leafAddr r.program a ha, h3, h4]

end Legs

/-! ## The balance -/

section Balance

variable (hw : WeightOK Cat wt) (hl : Cat.WordsListed r.program)
include hw hl

omit hw hl in
theorem not_legPair_of_ne {c : CExpr P.R.signature} (h : ∀ l s t, c ≠ .table l s t) :
    ∀ d, ¬ LegPair (Cat.legTag r.program) (Cat.idLeg r.program) c d := by
  rintro d ⟨i, j, o, a, rfl, -⟩
  exact h _ _ _ rfl

omit hw hl in
theorem comp_not_legPair (f g d : CExpr P.R.signature) :
    ¬ LegPair (Cat.legTag r.program) (Cat.idLeg r.program) (.comp f g) d := by
  rintro ⟨i, j, o, a, h, -⟩
  simp [PlusCatalogue.legTag] at h

omit hw hl in
theorem tensor_not_legPair (f g d : CExpr P.R.signature) :
    ¬ LegPair (Cat.legTag r.program) (Cat.idLeg r.program) (.tensor f g) d := by
  rintro ⟨i, j, o, a, h, -⟩
  simp [PlusCatalogue.legTag] at h

/-- **The balance of the expansion with markers**: the weight read at the target, less the weight read at the
source, in the words of the expansion with identities at the legs, is the sum of the values of the ends in `C`. -/
theorem flow_balance : ∀ {c : CExpr P.R.signature}, Blk Cat r.program (recQ Cat K r) c →
    ∀ {c' : CExpr P.R.signature} {U V : List (Fin P.R.letters)} {o : ℕ},
    LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) c c' →
    CExpr.Typed P.X (Cat.plusProgram r.program) c' U V →
    (∀ x y φ, RunJoins (Cat.plusProgram r.program) c o x y φ → (C x ↔ C y)) →
    (runSrc (Cat.plusProgram r.program) c o).length = U.length ∧
      (runTgt (Cat.plusProgram r.program) c o).length = V.length ∧
      slotSum C wt (runTgt (Cat.plusProgram r.program) c o) V - slotSum C wt (runSrc (Cat.plusProgram r.program) c o) U =
        endSum C (tagEnds Cat K r wt c o) := by
  intro c hB
  induction hB with
  | plain hc =>
      rename_i c
      intro c' U V o hL hT hC
      cases c with
      | identity p =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_identity_inv hT
          simp [runSrc, runTgt, tagEnds, leavesFrom, endEntries, lettersAt, portW]
      | cup p =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_cup_inv hT
          refine ⟨by simp [runSrc], by simp [runTgt, lettersAt, WordNode.dualWord], ?_⟩
          have hb := cup_balance (C := C) hw hl o p
          simp only [runTgt, runSrc]
          rw [hb]
          simp [tagEnds, leavesFrom, endEntries]
      | cap p =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_cap_inv hT
          refine ⟨by simp [runSrc, lettersAt, WordNode.dualWord], by simp [runTgt], ?_⟩
          have hb := cap_balance (C := C) hw hl o p
          simp only [runTgt, runSrc]
          rw [hb]
          simp [tagEnds, leavesFrom, endEntries]
      | table l s t =>
          obtain ⟨hs2, ht2, q, hq, b, hst⟩ := hc
          have hR : ∀ d, ¬ LegPair (Cat.legTag r.program) (Cat.idLeg r.program) (.table l s t) d := by
            rintro d ⟨i, j, o', a, h, -⟩
            simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h
            rw [h.2.1] at hs2
            cases hs2
          obtain rfl := legRel_plain_inv hR (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_table_inv hT
          refine ⟨by simp [runSrc, lettersAt], by simp [runTgt], ?_⟩
          have hends : tagEnds Cat K r wt (.table l s t) o = [] := by
            simp [tagEnds, leavesFrom, endEntries, hs2]
          rw [hends, endSum_nil, sub_eq_zero]
          obtain ⟨s1, s2⟩ := s
          obtain ⟨t1, t2⟩ := t
          simp only at hs2 ht2
          subst hs2 ht2
          set Y := (Cat.plusProgram r.program).word (Cat.portNode r.program q b) with hY
          rcases hst with ⟨sc, cc, hs1, ht1⟩ | ⟨M, N, hM, hN, hM2, hN2, hcol, hs1, ht1⟩
          · simp only at hs1 ht1
            subst hs1 ht1
            refine table_balance (Y := Y) (A := Cat.colourLetter sc cc) (B := Cat.colourLetter sc cc) ?_ ?_ ?_ rfl hC
            · simp [portWordAt, Cat.word_catAddr r.program q hq, hY]
            · simp [portWordAt, Cat.word_catAddr r.program q hq, hY]
            · intro j
              simp only [tableCont, Bool.false_eq_true, ite_false]
              rw [PlusCatalogue.node_catAddr r.program q hq b sc cc]
              simp only [Cat.word_leafAddr r.program _ (Cat.colourLetter_mem sc cc), List.length_singleton, ite_true]
              congr 1
          · simp only at hs1 ht1
            subst hs1 ht1
            refine table_balance (Y := Y) (A := M) (B := N) ?_ ?_ ?_
              (hw.same M hM N hN (hM2.trans hN2.symm) hcol.symm) hC
            · simp [portWordAt, Cat.word_transAddr r.program q hq b M hM, hY]
            · simp [portWordAt, Cat.word_transAddr r.program q hq b N hN, hY]
            · intro j
              simp only [tableCont, Bool.false_eq_true, ite_false]
              rw [PlusCatalogue.node_transAddr r.program q hq b M hM]
              simp only [Cat.word_leafAddr r.program _ hM, List.length_singleton, ite_true]
              congr 1
      | read a =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_read_inv hT
          have h01 : C (o, 1) ↔ C (o, 0) := hC (o, 1) (o, 0) false ⟨rfl, rfl, rfl⟩
          simp [runSrc, runTgt, lettersAt, tagEnds, leavesFrom, endEntries, slotSum, h01]
      | _ => exact absurd hc id
  | occ hQ hu hv =>
      rename_i i j k u v
      intro c' U V o hL hT hC
      simp only [PlusCatalogue.wrapOcc] at hL hC ⊢
      obtain ⟨R1, X1, rfl, h1, h2⟩ := legRel_comp_inv (comp_not_legPair (r := r)) hL
      obtain ⟨O1, R2, rfl, h3, h4⟩ := legRel_comp_inv (comp_not_legPair (r := r)) h2
      obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) h3
      obtain ⟨V1, T1, T2⟩ := typed_comp_inv hT
      obtain ⟨V2, T3, T4⟩ := typed_comp_inv T2
      obtain ⟨rfl, -⟩ := legs_typed Cat r i j u 0 hu h1 T1
      obtain ⟨-, rfl⟩ := legs_typed Cat r i j v u.length hv h4 T4
      have hQ' : Record.legWords Cat K r i j = some (u, v) := hQ
      obtain ⟨s1, s2⟩ := src_legs Cat K r wt C i j hQ' u 0 o hu (fun k hk => ⟨by
          rw [Nat.zero_add, List.getElem?_append_left hk, List.getElem?_eq_getElem hk], by omega⟩)
      obtain ⟨t1, t2⟩ := tgt_legs Cat K r wt C i j hQ' v u.length
        (o + leafCount (Cat.readsAt r.program (Cat.legTag r.program i j) 0 u) + 1) hv
        (fun k hk => ⟨by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hk], by omega⟩)
        (fun x y φ h => hC x y φ (Or.inr (Or.inl (Or.inr (Or.inl h)))))
      simp only [runSrc, runTgt, ends_comp, endSum_append]
      have hocc : tagEnds Cat K r wt (CExpr.occ (S := P.R.signature) k)
          (o + leafCount (Cat.readsAt r.program (Cat.legTag r.program i j) 0 u)) = [] := by
        simp [tagEnds, leavesFrom, endEntries]
      simp only [leafCount] at t1 t2 ⊢
      rw [hocc, endSum_nil]
      refine ⟨by simp [s1], by simp [t1], ?_⟩
      rw [← t2, s2]
      ring
  | comp hf hg ihf ihg =>
      rename_i f g
      intro c' U V o hL hT hC
      obtain ⟨f', g', rfl, hLf, hLg⟩ := legRel_comp_inv (comp_not_legPair (r := r)) hL
      obtain ⟨V1, Tf, Tg⟩ := typed_comp_inv hT
      obtain ⟨a1, a2, a3⟩ := ihf hLf Tf (fun x y φ h => hC x y φ (Or.inl h))
      obtain ⟨b1, b2, b3⟩ := ihg hLg Tg (o := o + leafCount f) (fun x y φ h => hC x y φ (Or.inr (Or.inl h)))
      have hcancel : slotSum C wt (runTgt (Cat.plusProgram r.program) f o) V1 =
          slotSum C wt (runSrc (Cat.plusProgram r.program) g (o + leafCount f)) V1 := by
        refine slotSum_congr V1 (by rw [a2, b1]) (fun k hk hk' => ?_)
        refine hC _ _ _ (Or.inr (Or.inr ⟨k, (runTgt (Cat.plusProgram r.program) f o)[k].2,
          (runSrc (Cat.plusProgram r.program) g (o + leafCount f))[k].2, ?_, ?_, rfl⟩))
        · rw [List.getElem?_eq_getElem hk]
        · rw [List.getElem?_eq_getElem hk']
      simp only [runSrc, runTgt, ends_comp, endSum_append]
      refine ⟨a1, b2, ?_⟩
      rw [← a3, ← b3, hcancel]
      ring
  | tensor hf hg ihf ihg =>
      rename_i f g
      intro c' U V o hL hT hC
      obtain ⟨f', g', rfl, hLf, hLg⟩ := legRel_tensor_inv (tensor_not_legPair (r := r)) hL
      obtain ⟨U1, U2, V1, V2, rfl, rfl, Tf, Tg⟩ := typed_tensor_inv hT
      obtain ⟨a1, a2, a3⟩ := ihf hLf Tf (fun x y φ h => hC x y φ (Or.inl h))
      obtain ⟨b1, b2, b3⟩ := ihg hLg Tg (o := o + leafCount f) (fun x y φ h => hC x y φ (Or.inr h))
      simp only [runSrc, runTgt, ends_tensor, endSum_append]
      refine ⟨by simp [a1, b1], by simp [a2, b2], ?_⟩
      rw [slotSum_append a2, slotSum_append a1, ← a3, ← b3]
      ring

end Balance

end SymPlGH.Paper.Section14Record
