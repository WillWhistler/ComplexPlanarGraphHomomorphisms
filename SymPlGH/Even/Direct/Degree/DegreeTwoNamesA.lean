module

public import SymPlGH.Even.Direct.Degree.DegreeTwoWordsA

/-!
# The names written by the move of case A stay small

Lemmas 14.8 and 14.23 (the polynomial size of the replay). The move of case A writes its new ribbons in the
slots `sweepName b k j` of the steps `k ≤ 3`, at slots `j` bounded by the number of the passed old ribbons and of the
other legs of the two COPY nodes it clears (the passed olds renamed by their index, `tag0Rename`). So every ribbon of
the written drawing is below the base or at most `b + 3 (2N + 7)²`, `N` that count (`tag0WriteASwept_names_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- A sweep name is at most the base plus a quadratic term in its indices. -/
theorem sweepName_le (b k j : ℕ) : sweepName b k j ≤ b + 3 * (k + j + 1) ^ 2 := by
  unfold sweepName
  have h := Nat.pair_lt_max_add_one_sq k j
  have : (max k j + 1) ^ 2 ≤ (k + j + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- The new ribbons of a clearing chain are slots of its step below `i + 2 · length`. -/
theorem clearChain_slots (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ), ∀ t ∈ clearChain base K os i,
    (∃ j, j ≤ i + 2 * os.length ∧ t.2.1 = sweepName base K j) ∧
      (∃ j, j ≤ i + 2 * os.length ∧ t.2.2 = sweepName base K j)
  | [], _, t, ht => absurd ht (by simp [clearChain])
  | o :: os, i, t, ht => by
      simp only [clearChain, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨⟨i + 1, by simp only [List.length_cons]; omega, rfl⟩, ⟨i + 2, by simp only [List.length_cons]; omega, rfl⟩⟩
      · obtain ⟨⟨j, hj, e⟩, ⟨j', hj', e'⟩⟩ := clearChain_slots base K os (i + 2) t ht
        exact ⟨⟨j, by simp only [List.length_cons]; omega, e⟩, ⟨j', by simp only [List.length_cons]; omega, e'⟩⟩

/-- Every middle of a chain is the output of one of its triples. -/
theorem chainMiddles_mem_out : ∀ (ts : List (ℕ × ℕ × ℕ)) (x : ℕ), x ∈ chainMiddles ts → ∃ t ∈ ts, x = t.2.2
  | [], _, h => absurd h (by simp [chainMiddles])
  | [_], _, h => absurd h (by simp [chainMiddles])
  | t :: t' :: rest, x, h => by
      simp only [chainMiddles, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨t, List.mem_cons_self, rfl⟩
      · obtain ⟨u, hu, e⟩ := chainMiddles_mem_out (t' :: rest) x h
        exact ⟨u, List.mem_cons_of_mem _ hu, e⟩

/-- The output of a chain is its input or the output of one of its triples. -/
theorem chainOut_mem_out : ∀ (y : ℕ) (ts : List (ℕ × ℕ × ℕ)), chainOut y ts = y ∨ ∃ t ∈ ts, chainOut y ts = t.2.2
  | _, [] => Or.inl rfl
  | _, t :: rest => by
      rcases chainOut_mem_out t.2.2 rest with h | ⟨u, hu, e⟩
      · exact Or.inr ⟨t, List.mem_cons_self, h⟩
      · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, e⟩

/-- Every name of a clearing at the step `K` is a slot below `2 · length`. -/
theorem clearNames_le (b K : ℕ) (os : List ℕ) (x : ℕ)
    (hx : x = sweepName b K 0 ∨ x = chainOut (sweepName b K 0) (clearChain b K os 0) ∨
      x ∈ chainMiddles (clearChain b K os 0) ∨ x ∈ (clearChain b K os 0).map (·.2.1)) :
    ∃ j, j ≤ 2 * os.length ∧ x = sweepName b K j := by
  rcases hx with rfl | h | h | h
  · exact ⟨0, Nat.zero_le _, rfl⟩
  · rcases chainOut_mem_out _ _ with e | ⟨t, ht, e⟩
    · exact ⟨0, Nat.zero_le _, h.trans e⟩
    · obtain ⟨j, hj, e'⟩ := (clearChain_slots b K os 0 t ht).2
      exact ⟨j, by omega, h.trans (e.trans e')⟩
  · obtain ⟨t, ht, rfl⟩ := chainMiddles_mem_out _ x h
    obtain ⟨j, hj, e'⟩ := (clearChain_slots b K os 0 t ht).2
    exact ⟨j, by omega, e'⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, hj, e'⟩ := (clearChain_slots b K os 0 t ht).1
    exact ⟨j, by omega, e'⟩

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The names of the move of case A, for a property of names** (for Lemma 14.13): every ribbon of the written drawing
has the property `P` when the ribbons of the drawing, the end of the stem of `x'` and the slots `sweepName b k j` of
the steps `k ≤ 3` at `j ≤ 2N + 3` have it, `N` the number of the passed old ribbons and of the other legs of the two
cleared COPY nodes. -/
theorem tag0WriteASwept_names_in (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
      (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail ≠ [])
    (h₂ : (rotateAt (root (M.face (M.degreeTwoBlack d)))
      (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail ≠ [])
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) {P : ℕ → Prop} (hold : ∀ e ∈ m.2.1.map Prod.fst, P e)
    (hℓ : P (linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d)))))
    (hslot : ∀ k ≤ 3, ∀ j ≤ 2 * (((tag0PathA M hostIn stem fringe d).flatMap leafOld).length +
        (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
          (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail.length +
        (rotateAt (root (M.face (M.degreeTwoBlack d)))
          (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail.length) + 3,
      P (sweepName b k j)) :
    ∀ e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst, P e := by
  intro e he
  have hw := (T.tag0WriteASwept_words M m hostIn legs physical old root stem fringe W d z h₁ h₂ b hb).1 e he
  rcases hw with ⟨hm, -⟩ | hF
  · exact hold e hm
  rcases hF with ⟨-, hA | ⟨hB, -⟩ | ⟨-, hC, -⟩ | ⟨-, hD, -⟩⟩ | ⟨-, hE⟩
  · obtain ⟨e', he', rfl, -⟩ := hA
    have := oldIndex_lt he'
    exact hslot 0 (by omega) _ (by omega)
  · rcases hB with rfl | rfl
    · exact hslot 0 (by omega) 1 (by omega)
    · exact hslot 0 (by omega) 2 (by omega)
  · obtain ⟨j, hj, rfl⟩ := clearNames_le b 2 _ e (by tauto)
    exact hslot 2 (by omega) j (by omega)
  · obtain ⟨j, hj, rfl⟩ := clearNames_le b 3 _ e (by tauto)
    exact hslot 3 (by omega) j (by omega)
  · rcases hE with rfl | h | h | rfl
    · exact hslot 0 (by omega) 0 (by omega)
    · obtain ⟨j, hj, rfl⟩ := clearNames_le b 2 _ e (Or.inr (Or.inr (Or.inr h)))
      exact hslot 2 (by omega) j (by omega)
    · obtain ⟨j, hj, rfl⟩ := clearNames_le b 3 _ e (Or.inr (Or.inr (Or.inr h)))
      exact hslot 3 (by omega) j (by omega)
    · exact hℓ

/-- **The names of the move of case A** (Section 14): every ribbon of the written drawing is below the base, or
at most `b + 3 (2N + 7)²` with `N` the number of the passed old ribbons and of the other legs of the two cleared COPY
nodes. -/
theorem tag0WriteASwept_names_le (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
      (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail ≠ [])
    (h₂ : (rotateAt (root (M.face (M.degreeTwoBlack d)))
      (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail ≠ [])
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b)
    (hℓ : linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))) < b) :
    ∀ e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst, e < b ∨
      e ≤ b + 3 * (2 * (((tag0PathA M hostIn stem fringe d).flatMap leafOld).length +
        (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
          (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail.length +
        (rotateAt (root (M.face (M.degreeTwoBlack d)))
          (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail.length) + 7) ^ 2 := by
  set N := ((tag0PathA M hostIn stem fringe d).flatMap leafOld).length +
    (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
      (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail.length +
    (rotateAt (root (M.face (M.degreeTwoBlack d)))
      (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail.length with hN
  refine tag0WriteASwept_names_in T M m hostIn legs physical old root stem fringe W d z h₁ h₂ b hb
    (P := fun e => e < b ∨ e ≤ b + 3 * (2 * N + 7) ^ 2) (fun e he => Or.inl (hb e he)) (Or.inl hℓ)
    (fun k hk j hj => Or.inr ?_)
  have := sweepName_le b k j
  have : (k + j + 1) ^ 2 ≤ (2 * N + 7) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- **The move of case A extends the word program** of the drawing: the written drawing keeps every stored word at
its address and appends the new ones. -/
theorem tag0WriteASwept_words_prefix (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    m.1 <+: (T.tag0WriteASwept M hostIn legs root stem fringe d b m).1 := by
  simp only [tag0WriteASwept, tag0WriteA, degreeTwoWrite, connectWrite, clearFuse, passOpt, passStep, clearOpt,
    clearStep, bundleChainStep, permCopy, Macro.replaceRegion, Macro.mergeRegion, Macro.rename, Macro.extendWords,
    Macro.withCross]
  split_ifs <;> simp [List.append_assoc]

end SymPlGH.Record.Direct
