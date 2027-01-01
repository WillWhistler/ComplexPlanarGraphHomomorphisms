module

public import SymPlGH.Even.Direct.OrbitKeysOwnerVals

/-!
# The intervals of copies are written at seeds

See Lemma 14.34.

The letter `j` of a word of the blocks is the letter at the start of the block plus `j` (`blockLetters_getElem?`). An
interval of copies is written by an isolated interval for its least coordinates above the length of the target, where
the word of values holds the seeds; so every interval of copies of the reconstruction lies in one word of the blocks,
and the value at the state of each of its letters is the seed of that state (`recFold_prov`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

/-- **The letter `j` of a word of the blocks** is the letter at the start of its block plus `j`. -/
theorem blockLetters_getElem? (ws : WordProgram) : ∀ (base : ℕ) (as : List ℕ) {b : ℕ × ℕ × ℕ},
    b ∈ blocksFrom ws base as → ∀ j < b.2.2, (blockLetters (blocksFrom ws base as))[b.2.1 - base + j]? = some (b.1, j)
  | _, [], _, h => by simp [blocksFrom] at h
  | base, a :: as, b, h => by
      intro j hj
      have hl : blockLetters (blocksFrom ws base (a :: as)) =
          (List.range (ws.word a).length).map (fun i => (a, i)) ++
            blockLetters (blocksFrom ws (base + (ws.word a).length) as) := by
        simp [blocksFrom, blockLetters]
      rw [hl]
      simp only [blocksFrom, List.mem_cons] at h
      rcases h with rfl | h
      · rw [List.getElem?_append_left (by simpa using hj)]
        simp [hj]
      · have hb := (blocksFrom_mem ws _ as h).1
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        rw [show b.2.1 - base + j - (ws.word a).length = b.2.1 - (base + (ws.word a).length) + j by omega]
        exact blockLetters_getElem? ws _ as h j hj

/-- **An isolated interval writes the seeds of its least coordinates**, one record. -/
theorem cexpandG_iso_seed (fp : List (FnNode Bool)) (u : List (ℕ × Bool)) {w : ℕ} {ρ : Bool} {f o : ℕ}
    (ho : o < (if ρ then (w + 1) / 2 else w)) :
    (cexpandG (seedWriter seed0) u ((CRecord.iso w ρ f).map (codeV fp)))[u.length + o]? =
      some (seed0 (u.length + o)) := by
  have how : o < w := by split_ifs at ho <;> omega
  have hpart : (valPartG (seedWriter seed0) u ((CRecord.iso w ρ f).map (codeV fp))).length = w :=
    length_seedWriter _ _ _ _ _
  rw [cexpandG, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp only [CRecord.map, valPartG, seedWriter]
  rw [getElem?_seedWord _ _ _ _ _ how, ite_eq_right]
  rintro ⟨hρ, hlt⟩
  simp only [hρ, ↓reduceIte] at ho
  omega

variable {P Rk : List (ℕ × Bool)} {pb L N : ℕ} {blocks : List (ℕ × ℕ × ℕ)} {kA : ℕ → ℕ × Bool}
  {rk : List (ℕ × ℕ × ℕ) → List (ℕ × Bool)} (fp : List (FnNode Bool))

/-- **Every interval of copies of the reconstruction lies in one word of the blocks, at seeds**: an interval written by
the records lies in a block, and the final word of values holds the seed at the state of each of its letters. -/
theorem recFold_prov (hS : SrcFacts P pb L N blocks kA rk) :
    ∀ (rs : List (CRecord ℕ)) (st : KSt) (u : List (ℕ × Bool)), KInv P Rk kA rk st u →
      (∀ i, ∀ w ρ f, rs[i]? = some (.iso w ρ f) → ∀ o < (if ρ then (w + 1) / 2 else w),
        (((rs.take i).map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) u).length + o < L + N) →
      (∃ rest, Rk = rk (rs.foldl (recStep pb L blocks (bitOf fp)) st).2.1 ++ rest) →
      ∀ iv ∈ (rs.foldl (recStep pb L blocks (bitOf fp)) st).2.1, iv ∈ st.2.1 ∨
        ∃ b ∈ blocks, b.1 = iv.1 ∧ iv.2.1 + iv.2.2 ≤ b.2.2 ∧ ∀ j < iv.2.2,
          ((rs.map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) u)[L + b.2.1 + iv.2.1 + j]? =
            some (seed0 (L + b.2.1 + iv.2.1 + j))
  | [], st, u, _, _, _ => fun iv hiv => Or.inl (by simpa using hiv)
  | r :: rs, st, u, hI, hlow, hRk => by
      intro iv hiv
      obtain ⟨e, he⟩ := recFold_reps_ext (pb := pb) (L := L) (blocks := blocks) (bitOf fp) rs
        (recStep pb L blocks (bitOf fp) st r)
      have hRk1 : ∃ rest, Rk = rk (recStep pb L blocks (bitOf fp) st r).2.1 ++ rest := by
        obtain ⟨rest, hrest⟩ := hRk
        refine ⟨rk e ++ rest, ?_⟩
        rw [hrest, List.foldl_cons, he, hS.add, List.append_assoc]
      have hlow0 : ∀ w ρ f, r = .iso w ρ f → ∀ o < (if ρ then (w + 1) / 2 else w), u.length + o < L + N :=
        fun w ρ f hr o ho => by simpa using hlow 0 w ρ f (by simp [hr]) o ho
      obtain ⟨hI1, -, -⟩ := recStep_ok fp hS hI r hlow0 hRk1
      have ih := recFold_prov hS rs _ _ hI1 (fun i w ρ f hi o ho => by
        have := hlow (i + 1) w ρ f (by simpa using hi) o ho
        simpa [List.take_succ_cons] using this) (by simpa using hRk)
      rw [List.foldl_cons] at hiv
      rcases ih iv hiv with h1 | h1
      · -- an interval of the first record or before it
        obtain ⟨e2, he2⟩ := foldl_cexpandG_ext (seedWriter seed0) (rs.map (CRecord.map (codeV fp)))
          (cexpandG (seedWriter seed0) u (r.map (codeV fp)))
        cases r with
        | move l s ρ f => exact Or.inl (by simpa [recStep] using h1)
        | batch k t sl img => cases img <;> exact Or.inl (by simpa [recStep] using h1)
        | iso w ρ f =>
            simp only [recStep, isoPart] at h1
            have h1' : iv ∈ st.2.1 ++ repIvs blocks (st.2.2.1 + min (if ρ then (w + 1) / 2 else w) (L - st.2.2.1) - L)
                (st.2.2.1 + (if ρ then (w + 1) / 2 else w) - L) := by
              cases ρ <;> simpa [isoLower] using h1
            rcases List.mem_append.mp h1' with h2 | h2
            · exact Or.inl h2
            · right
              have hP0 := hI.len
              generalize hh : (if ρ = true then (w + 1) / 2 else w) = h at h2
              unfold repIvs at h2
              obtain ⟨b, hb, hbv⟩ := List.mem_filterMap.mp h2
              split_ifs at hbv with hc
              simp only [Option.some.injEq] at hbv
              subst hbv
              refine ⟨b, hb, rfl, by simp only; omega, fun j hj => ?_⟩
              simp only at hj ⊢
              set y := L + b.2.1 + (max (st.2.2.1 + min h (L - st.2.2.1) - L) b.2.1 - b.2.1) + j with hy
              have ho : y - u.length < (if ρ = true then (w + 1) / 2 else w) := by rw [hh]; omega
              have hyo : u.length + (y - u.length) = y := by omega
              have hseed := cexpandG_iso_seed fp u (f := f) ho
              rw [hyo] at hseed
              rw [List.map_cons, List.foldl_cons, he2,
                List.getElem?_append_left (List.getElem?_eq_some_iff.mp hseed).1, hseed]
      · right
        obtain ⟨b, hb, h2, h3, h4⟩ := h1
        exact ⟨b, hb, h2, h3, fun j hj => by simpa using h4 j hj⟩

end SymPlGH.Record.Direct.OrbitKeys
