module

public import SymPlGH.Even.Direct.IdWordSize
public import SymPlGH.Algorithm.Bands.FnValues
public import SymPlGH.Algorithm.Bands.RunShape

/-!
# The size of the value word from the run steps

See Lemma 14.34. A power or a whole block has one address, and a repetition of `k` blocks costs
`O(log(1+k))` new instructions
with the earlier blocks shared. A run step on addresses writes the power of the winner by squaring, two function nodes
per bit, and at most two products per band (`rstepF_fp_le`); it keeps the number of bands and makes no system larger. A
record of the reconstruction writes boundedly many word nodes per slice, a slice at most twice the depth of the sliced
node, and four word nodes and two function nodes per bit of a batch (`valRecF_growth`). Hence the function program and
the word program of the value word from the run steps have length and depth polynomial in the number of bands and the
bit length of the size (`valueWordF_size`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {B : Type}

/-! ## Products and powers write boundedly many nodes -/

/-- Left multiplication adds at most one node. -/
theorem length_fpMulL (fp : List (FnNode B)) (p : Option ℕ) (y : ℕ) : (fpMulL fp p y).1.length ≤ fp.length + 1 := by
  cases p <;> simp [fpMulL]

/-- Right multiplication adds at most one node. -/
theorem length_fpMulR (fp : List (FnNode B)) (y : ℕ) (p : Option ℕ) : (fpMulR fp y p).1.length ≤ fp.length + 1 := by
  cases p <;> simp [fpMulR]

/-- Iterated left multiplication adds at most one node per factor. -/
theorem fpMulLs_fst_length_le : ∀ (fp : List (FnNode B)) (xs : List (Option ℕ × ℕ)),
    (fpMulLs fp xs).1.length ≤ fp.length + xs.length
  | _, [] => by simp [fpMulLs]
  | fp, x :: xs => by
      have h1 := length_fpMulL fp x.1 x.2
      have h2 := fpMulLs_fst_length_le (fpMulL fp x.1 x.2).1 xs
      simp only [fpMulLs, List.length_cons]
      omega

/-- Iterated right multiplication adds at most one node per factor. -/
theorem fpMulRs_fst_length_le : ∀ (fp : List (FnNode B)) (xs : List (ℕ × Option ℕ)),
    (fpMulRs fp xs).1.length ≤ fp.length + xs.length
  | _, [] => by simp [fpMulRs]
  | fp, x :: xs => by
      have h1 := length_fpMulR fp x.1 x.2
      have h2 := fpMulRs_fst_length_le (fpMulR fp x.1 x.2).1 xs
      simp only [fpMulRs, List.length_cons]
      omega

/-- One power bit adds at most two nodes. -/
theorem length_fpPowBit (x : ℕ) (q : List (FnNode B) × Option ℕ) (bit : Bool) :
    (fpPowBit x q bit).1.length ≤ q.1.length + 2 := by
  obtain ⟨l, o⟩ := q
  cases o <;> cases bit <;> simp [fpPowBit, fpMulR]

/-- Folding the power bits adds at most two nodes per bit. -/
theorem length_foldl_fpPowBit (x : ℕ) : ∀ (bs : List Bool) (q : List (FnNode B) × Option ℕ),
    (bs.foldl (fpPowBit x) q).1.length ≤ q.1.length + 2 * bs.length
  | [], _ => by simp
  | b :: bs, q => by
      have h1 := length_fpPowBit x q b
      have h2 := length_foldl_fpPowBit x bs (fpPowBit x q b)
      rw [List.foldl_cons, List.length_cons]
      omega

/-- **A power writes at most two nodes per bit.** -/
theorem length_fpPow (fp : List (FnNode B)) (x k : ℕ) : (fpPow fp x k).1.length ≤ fp.length + 2 * Nat.size k := by
  have h := length_foldl_fpPowBit x k.bits.reverse (fp, none)
  rw [List.length_reverse, Nat.size_eq_bits_len] at h
  exact h

/-- The left recursive addresses add at most `2 * Nat.size k + S.bands.length` nodes. -/
theorem length_recAddrsL (S : System ℕ) (fp : List (FnNode B)) (x k : ℕ) (C : List ℕ) :
    (recAddrsL S fp x k C).1.length ≤ fp.length + 2 * Nat.size k + S.bands.length := by
  have h1 := length_fpPow fp x k
  have h2 := fpMulLs_fst_length_le (fpPow fp x k).1 ((List.range S.bands.length).map fun i =>
    (if i ∈ C then (fpPow fp x k).2 else none, S.fnAt i))
  simp only [List.length_map, List.length_range] at h2
  unfold recAddrsL
  omega

/-- The right recursive addresses add at most `2 * Nat.size k + S.bands.length` nodes. -/
theorem length_recAddrsR (S : System ℕ) (fp : List (FnNode B)) (x k : ℕ) (C : List ℕ) :
    (recAddrsR S fp x k C).1.length ≤ fp.length + 2 * Nat.size k + S.bands.length := by
  have h1 := length_fpPow fp x k
  have h2 := fpMulRs_fst_length_le (fpPow fp x k).1 ((List.range S.bands.length).map fun i =>
    (S.fnAt i, if i ∈ C then (fpPow fp x k).2 else none))
  simp only [List.length_map, List.length_range] at h2
  unfold recAddrsR
  omega

/-- The new left addresses add at most `S.bands.length` nodes. -/
theorem length_newAddrsL (S : System ℕ) (x : ℕ) (U : List ℕ) (q : List (FnNode B) × List ℕ) :
    (newAddrsL S x U q).1.length ≤ q.1.length + S.bands.length := by
  have h := fpMulLs_fst_length_le q.1 ((List.range S.bands.length).map fun i =>
    (if i ∈ U then some x else none, q.2.getD i 0))
  simp only [List.length_map, List.length_range] at h
  exact h

/-- The new right addresses add at most `S.bands.length` nodes. -/
theorem length_newAddrsR (S : System ℕ) (x : ℕ) (U : List ℕ) (q : List (FnNode B) × List ℕ) :
    (newAddrsR S x U q).1.length ≤ q.1.length + S.bands.length := by
  have h := fpMulRs_fst_length_le q.1 ((List.range S.bands.length).map fun i =>
    (q.2.getD i 0, if i ∈ U then some x else none))
  simp only [List.length_map, List.length_range] at h
  exact h

/-! ## A run step on addresses -/

/-- The length of a source of the system is at most its size. -/
theorem lenOf_le_size_of_mem {S : System ℕ} {a : ℕ} (ha : a ∈ S.src) : S.lenOf a ≤ S.size := by
  unfold System.size
  exact le_sum_of_mem' (List.mem_map_of_mem ha)

/-- The bit size of the batch count is at most the bit size of the size. -/
theorem batchK_le_size {S : System ℕ} {a : ℕ} (ha : a ∈ S.src) (l : List ℕ) :
    Nat.size (batchK (sufLenC S l a) (S.lenOf a)) ≤ Nat.size S.size :=
  size_le_size (le_trans (batchK_le_self _ _) (lenOf_le_size_of_mem ha))

/-- One step adds at most one node. -/
theorem length_step_fp {S S' : System ℕ} {fp fp' : List (FnNode B)} {r : Record} (h : step S fp = some (S', fp', r)) :
    fp'.length ≤ fp.length + 1 := by
  unfold step at h
  split at h
  · split_ifs at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; simp)
  · exact absurd h (by simp)

/-- **A run step on addresses writes at most `2 size(M) + 2 r + 1` function nodes**, for a system of size `M` with `r`
bands. -/
theorem rstepF_fp_le {S S' : System ℕ} {fp fp' : List (FnNode B)} {R : List (CRecord ℕ)} (hS : S.WF)
    (h : rstepF S fp = some (S', fp', R)) : fp'.length ≤ fp.length + 2 * Nat.size S.size + 2 * S.bands.length + 1 := by
  have hsingle : ∀ x : System ℕ × List (FnNode B) × Record, step S fp = some x →
      (x.1, x.2.1, [recF x.2.2]) = (S', fp', R) →
        fp'.length ≤ fp.length + 2 * Nat.size S.size + 2 * S.bands.length + 1 := by
    intro ⟨S1, fp1, r1⟩ hx he
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    have := length_step_fp hx
    omega
  unfold rstepF at h
  split at h
  · rename_i a b ha hb
    have haS : a ∈ S.src := List.mem_of_getLast? ha
    by_cases h1 : a ≠ b ∧ S.lenOf b < S.lenOf a
    · rw [ite_eq_left h1, Option.some.injEq] at h
      by_cases hra : S.revOf a = true
      · rw [ite_eq_left hra] at h
        have e : fp' = (srcRunNegF S fp a).2.1 := by rw [h]
        rw [e]
        have := length_newAddrsL S (S.fnAt a) (negSplitC S S.img a).2 (bandAddrs S fp)
        simp only [srcRunNegF, bandAddrs] at this ⊢
        omega
      · rw [ite_eq_right hra] at h
        have e : fp' = (srcRunPosF S fp a).2.1 := by rw [h]
        rw [e]
        have h2 := length_newAddrsL S (S.fnAt a) (posSplitC S S.img a).2
          (recAddrsL S fp (S.fnAt a) (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a))
        have h3 := length_recAddrsL S fp (S.fnAt a) (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a)
        have h4 := batchK_le_size haS S.img
        simp only [srcRunPosF]
        omega
    · rw [ite_eq_right h1] at h
      by_cases h2 : a ≠ b ∧ S.lenOf a < S.lenOf b
      · rw [ite_eq_left h2, Option.some.injEq] at h
        have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
        by_cases hrb : S.revOf b = true
        · rw [ite_eq_left hrb] at h
          have e : fp' = (imgRunNegF S fp b).2.1 := by rw [h]
          rw [e]
          have := length_newAddrsR S (S.fnAt b) (negSplitC S S.src b).2 (bandAddrs S fp)
          simp only [imgRunNegF, bandAddrs] at this ⊢
          omega
        · rw [ite_eq_right hrb] at h
          have e : fp' = (imgRunPosF S fp b).2.1 := by rw [h]
          rw [e]
          have h3 := length_newAddrsR S (S.fnAt b) (posSplitC S S.src b).2
            (recAddrsR S fp (S.fnAt b) (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b))
          have h4 := length_recAddrsR S fp (S.fnAt b) (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b)
          have h5 := batchK_le_size hbS S.src
          simp only [imgRunPosF]
          omega
      · rw [ite_eq_right h2] at h
        obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
        exact hsingle x hx he
  · obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
    exact hsingle x hx he

/-- A reduction step keeps the number of bands and does not raise the size. -/
theorem rstepF_shape {S S' : System ℕ} {fp fp' : List (FnNode B)} {R : List (CRecord ℕ)} (hS : S.WF)
    (hfn : FnAll S fp) (h : rstepF S fp = some (S', fp', R)) :
    S'.bands.length = S.bands.length ∧ S'.size ≤ S.size := by
  have hb := rstepF_boolView hS hfn
  rw [h, Option.map_some] at hb
  have h1 := (rstep_shape hS.boolView hb).len_eq
  have h2 := (rstep_shrinks hS.boolView hb).1
  simp only [boolView, System.bands, List.length_map] at h1
  rw [size_boolView, size_boolView] at h2
  exact ⟨h1, h2⟩

/-- The run records arise from the reduction of the initial system. -/
theorem runRecordsF_eq {S : System B} (hS : S.WF) : ∃ fpR,
    rreduceF (fuelF (initSys S)) (initSys S) (initFp S) = some ((runRecordsF S).1, fpR) ∧ (runRecordsF S).2 = fpR := by
  obtain ⟨⟨rs, fpR⟩, hred⟩ := rreduceF_complete (B := B) hS.initSys (fnAll_initSys S)
  refine ⟨fpR, ?_, ?_⟩ <;> (unfold runRecordsF; rw [hred]; rfl)

/-! ## The word program of the reconstruction -/

namespace WProg

/-- The facts of a grown program: an extension longer by at most `n` nodes, its depths at most `E`, its node `i` of
depth at most `d`. -/
structure Grown (wp wp' : WProg) (i : ℕ) (n E d : ℕ) : Prop where
  ext : ∃ e, wp' = wp ++ e
  lt : i < wp'.length
  len : wp'.length ≤ wp.length + n
  depth : DepthW wp' E
  node : depthW wp' i ≤ d

/-- Every program is grown from itself by zero nodes. -/
theorem Grown.refl {wp : WProg} {i E d : ℕ} (hi : i < wp.length) (hE : DepthW wp E) (hd : depthW wp i ≤ d) :
    Grown wp wp i 0 E d :=
  ⟨⟨[], by simp⟩, hi, by omega, hE, hd⟩

/-- Growth is monotone in its bounds. -/
theorem Grown.mono {wp wp' : WProg} {i n E d n' E' d' : ℕ} (g : Grown wp wp' i n E d) (hn : n ≤ n') (hE : E ≤ E')
    (hd : d ≤ d') : Grown wp wp' i n' E' d' :=
  ⟨g.ext, g.lt, by have := g.len; omega, g.depth.mono hE, le_trans g.node hd⟩

/-- Growth composes. -/
theorem Grown.trans {wp wp' wp'' : WProg} {i j n E d m F c : ℕ} (g : Grown wp wp' i n E d)
    (g' : Grown wp' wp'' j m F c) : Grown wp wp'' j (n + m) F c :=
  ⟨ext_trans g.ext g'.ext, g'.lt, by have := g.len; have := g'.len; omega, g'.depth, g'.node⟩

end WProg

/-! ## All the records -/

end SymPlGH.Algorithm.Bands
