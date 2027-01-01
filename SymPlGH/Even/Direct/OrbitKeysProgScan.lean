module

public import SymPlGH.Even.Direct.OrbitKeysProgRec

/-!
# The lengths of the word before the records, as a program

See Lemma 14.34.

The length of the word grows at every record of the run steps (`lenStep`), the only number of the reconstruction of
the keys that grows by factors. The lengths before the records (`lensFrom`) are computed by one fold whose numbers gain
at most twice the bits of each record (`lenStep_size`, `scan_prefixBound`); the reconstruction then reads the length of
each record off its entry (`recStepE`, `foldl_recStepD_E`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Record.Direct.CompileProg (NB BB cSlB LNB cRCB crecBits crecCode crecCodeProgram crecCodeProgram_run
  crecBits_size recBitsOKF_of_size nsz_le_self ifProgram ifProgram_run listBitEncoding_size_eq_sum)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run minP minP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run appP appP_run singleProgram singleProgram_run)

/-! ## The length of the word -/

/-- **The length of the word after a record**, from the length before it. -/
def lenStep (len : ℕ) : CRecord ℕ → ℕ
  | .iso w _ _ => len + w
  | .move l s _ _ => len + min l (len - s)
  | .batch k _ sl img =>
      if img then len + k * min (sl.map fun x => x.2.1).sum len
      else len + k * (sl.map fun x => min x.2.1 (len - x.1)).sum

/-- The length after the offset record step is the length step. -/
theorem recStepD_len (n R pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (st : KSt) (r : CRecord ℕ) :
    (recStepD n R pb L blocks bits st r).2.2.1 = lenStep st.2.2.1 r := by
  obtain ⟨d, rl, len, q⟩ := st
  cases r with
  | iso w ρ f => rfl
  | move l s ρ f => rfl
  | batch k t sl img => cases img <;> rfl

/-- **The lengths of the word before the records.** -/
def lensFrom : ℕ → List (CRecord ℕ) → List ℕ
  | _, [] => []
  | len, r :: rs => len :: lensFrom (lenStep len r) rs

/-- The state of the reconstruction without the length: the nodes, the intervals of copies and the pair. -/
abbrev ESt := List KNode × List (ℕ × ℕ × ℕ) × (ℕ × ℕ)

/-- **One record of the reconstruction with its length read off the entry.** -/
def recStepE (n R pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (st : ESt) (e : CRecord ℕ × ℕ) : ESt :=
  ((recStepD n R pb L blocks bits (st.1, st.2.1, e.2, st.2.2) e.1).1,
    (recStepD n R pb L blocks bits (st.1, st.2.1, e.2, st.2.2) e.1).2.1,
    (recStepD n R pb L blocks bits (st.1, st.2.1, e.2, st.2.2) e.1).2.2.2)

/-- **The reconstruction is the fold with the lengths read off the entries.** -/
theorem foldl_recStepD_E (n R pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) :
    ∀ (rs : List (CRecord ℕ)) (d : List KNode) (rl : List (ℕ × ℕ × ℕ)) (len : ℕ) (q : ℕ × ℕ),
      rs.foldl (recStepD n R pb L blocks bits) (d, rl, len, q) =
        (((rs.zip (lensFrom len rs)).foldl (recStepE n R pb L blocks bits) (d, rl, q)).1,
          ((rs.zip (lensFrom len rs)).foldl (recStepE n R pb L blocks bits) (d, rl, q)).2.1,
          rs.foldl lenStep len,
          ((rs.zip (lensFrom len rs)).foldl (recStepE n R pb L blocks bits) (d, rl, q)).2.2)
  | [], d, rl, len, q => rfl
  | r :: rs, d, rl, len, q => by
      have e : recStepD n R pb L blocks bits (d, rl, len, q) r =
          ((recStepE n R pb L blocks bits (d, rl, q) (r, len)).1,
            (recStepE n R pb L blocks bits (d, rl, q) (r, len)).2.1, lenStep len r,
            (recStepE n R pb L blocks bits (d, rl, q) (r, len)).2.2) := by
        rw [← recStepD_len n R pb L blocks bits (d, rl, len, q) r]
        rfl
      rw [List.foldl_cons, e, foldl_recStepD_E n R pb L blocks bits rs]
      rfl

/-! ## The bits of the lengths -/

/-- A sum of entries at most `m` is at most the length times `m`. -/
theorem sum_le_length_mul {l : List ℕ} {m : ℕ} (h : ∀ x ∈ l, x ≤ m) : l.sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha := h a List.mem_cons_self
      have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.sum_cons, List.length_cons]
      nlinarith

/-- A number with at most `m` bits has bit size at most `m`. -/
theorem nsz_bits {k m : ℕ} (h : k.bits.length ≤ m) : natBitEncoding.size k ≤ m := by
  rw [Nat.size_eq_bits_len] at h
  rw [natBitEncoding_size_eq_natSize]
  exact h

/-- **The length gains at most twice the bits of a record, and two.** -/
theorem lenStep_size (len : ℕ) (r : CRecord ℕ) :
    natBitEncoding.size (lenStep len r) ≤ natBitEncoding.size len + (2 * crecBits.size r + 2) := by
  have hr := recBitsOKF_of_size r (le_refl _)
  generalize crecBits.size r = S at hr
  have h2 : natBitEncoding.size 2 ≤ 2 := size_le_two
  cases r with
  | iso w ρ f =>
      obtain ⟨hw, -⟩ := hr
      have := natBitEncoding_size_add_le len w
      have := nsz_bits hw
      simp only [lenStep]
      omega
  | move l s ρ f =>
      have hle : len + min l (len - s) ≤ 2 * len := by omega
      have h1 := natBitEncoding_size_mono hle
      have h3 := natBitEncoding_size_mul_le 2 len
      simp only [lenStep]
      omega
  | batch k t sl img =>
      obtain ⟨hk, hsl, -, -, -⟩ := hr
      have hks := nsz_bits hk
      cases img with
      | true =>
          have hle : len + k * min (sl.map fun x => x.2.1).sum len ≤ (k + 1) * len := by
            have : k * min (sl.map fun x => x.2.1).sum len ≤ k * len := Nat.mul_le_mul_left _ (min_le_right _ _)
            nlinarith
          have h1 := natBitEncoding_size_mono hle
          have h3 := natBitEncoding_size_mul_le (k + 1) len
          have h4 := natBitEncoding_size_succ_le k
          have e : lenStep len (.batch k t sl true) = len + k * min (sl.map fun x => x.2.1).sum len := rfl
          rw [e]
          omega
      | false =>
          have hsum : (sl.map fun x => min x.2.1 (len - x.1)).sum ≤ sl.length * len := by
            have := sum_le_length_mul (l := sl.map fun x => min x.2.1 (len - x.1)) (m := len) (fun x hx => by
              obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
              omega)
            simpa using this
          have hle : len + k * (sl.map fun x => min x.2.1 (len - x.1)).sum ≤ (k * sl.length + 1) * len := by
            have : k * (sl.map fun x => min x.2.1 (len - x.1)).sum ≤ k * (sl.length * len) :=
              Nat.mul_le_mul_left _ hsum
            nlinarith
          have h1 := natBitEncoding_size_mono hle
          have h3 := natBitEncoding_size_mul_le (k * sl.length + 1) len
          have h4 := natBitEncoding_size_succ_le (k * sl.length)
          have h5 := natBitEncoding_size_mul_le k sl.length
          have h6 := nsz_le_self sl.length
          have e : lenStep len (.batch k t sl false) = len + k * (sl.map fun x => min x.2.1 (len - x.1)).sum := rfl
          rw [e]
          omega
where
  size_le_two : natBitEncoding.size 2 ≤ 2 := nsz_lt (k := 2) (by norm_num)

/-- **The lengths before the records gain at most the bits of the records before them**, twice, and two a record. -/
theorem lensFrom_size : ∀ (rs : List (CRecord ℕ)) (len : ℕ),
    natBitEncoding.size (rs.foldl lenStep len) ≤
        natBitEncoding.size len + (rs.map fun r => 2 * crecBits.size r + 2).sum ∧
      ∀ y ∈ lensFrom len rs, natBitEncoding.size y ≤
        natBitEncoding.size len + (rs.map fun r => 2 * crecBits.size r + 2).sum
  | [], len => ⟨by simp, by simp [lensFrom]⟩
  | r :: rs, len => by
      obtain ⟨h1, h2⟩ := lensFrom_size rs (lenStep len r)
      have h0 := lenStep_size len r
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      refine ⟨by omega, fun y hy => ?_⟩
      simp only [lensFrom, List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · have := h2 y hy
        omega

/-! ## The program of the lengths -/

/-- One record of the lengths: the length after it, and the length before it written. -/
def scanStep (s : (ℕ × List ℕ) × CRecord ℕ) : ℕ × List ℕ := (lenStep s.1.1 s.2, s.1.2 ++ [s.1.1])

/-- Folding the scan step program records the lengths before every record. -/
theorem foldl_scanStep : ∀ (rs : List (CRecord ℕ)) (len : ℕ) (acc : List ℕ),
    rs.foldl (fun s r => scanStep (s, r)) (len, acc) = (rs.foldl lenStep len, acc ++ lensFrom len rs)
  | [], len, acc => by simp [lensFrom]
  | r :: rs, len, acc => by
      rw [List.foldl_cons]
      show rs.foldl (fun s r => scanStep (s, r)) (lenStep len r, acc ++ [len]) = _
      rw [foldl_scanStep rs]
      simp [lensFrom]

/-- One record of the lengths, as a program. -/
def scanClient0 : Program ((ℕ × List ℕ) × CRecord ℕ) (ℕ × List ℕ) (prodBitEncoding (prodBitEncoding NB LNB) crecBits)
    (prodBitEncoding NB LNB) :=
  let I := prodBitEncoding (prodBitEncoding NB LNB) crecBits
  let len : Program _ ℕ I NB := (projectFirst NB LNB).comp (projectFirst _ _)
  let acc : Program _ (List ℕ) I LNB := (projectSecond NB LNB).comp (projectFirst _ _)
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I cRCB :=
    crecCodeProgram.comp (projectSecond _ _)
  let r1 : Program _ (ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp code
  let r2 : Program _ (ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp r1
  let r3 : Program _ (ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp r2
  let r4 : Program _ (Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp r3
  let r5 : Program _ (Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond BB _).comp r4
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB _).comp r1
  let b : Program _ ℕ I NB := (projectFirst NB _).comp r2
  let img : Program _ Bool I BB := (projectFirst BB _).comp r5
  let sl : Program _ (List (ℕ × ℕ × Bool × ℕ)) I (listBitEncoding cSlB) := (projectSecond BB _).comp r5
  let E := prodBitEncoding cSlB I
  let x1 : Program _ ℕ E NB := (projectFirst NB _).comp (entProgram _)
  let x2 : Program _ ℕ E NB := (projectFirst NB _).comp ((projectSecond NB _).comp (entProgram _))
  let tot : Program _ ℕ I NB := naturalListSum.comp (mapWithProgram sl x2)
  let msum : Program _ ℕ I NB := naturalListSum.comp (mapWithProgram sl (minP x2 (subP (inProgram len) x1)))
  let iso : Program _ ℕ I NB := addP len a
  let mv : Program _ ℕ I NB := addP len (minP a (subP len b))
  let bimg : Program _ ℕ I NB := addP len (natMulProgram a (minP tot len))
  let bsrc : Program _ ℕ I NB := addP len (natMulProgram a msum)
  (ifProgram (eqP tag (natProgram 0)) iso (ifProgram (eqP tag (natProgram 1)) mv (ifProgram img bimg bsrc))).fanout (appP acc (singleProgram len))

/-- Running the program `scanClient0` on `s` returns `scanStep s`. -/
theorem scanClient0_run (s : (ℕ × List ℕ) × CRecord ℕ) : scanClient0.run s = scanStep s := by
  obtain ⟨⟨len, acc⟩, r⟩ := s
  cases r with
  | iso w ρ f =>
      simp [scanClient0, scanStep, lenStep, crecCode]
  | move l s ρ f =>
      simp [scanClient0, scanStep, lenStep, crecCode]
  | batch k t sl img =>
      cases img <;> simp [scanClient0, scanStep, lenStep, crecCode]

/-- One record of the lengths, its run the step. -/
def scanClient : Program ((ℕ × List ℕ) × CRecord ℕ) (ℕ × List ℕ) (prodBitEncoding (prodBitEncoding NB LNB) crecBits)
    (prodBitEncoding NB LNB) :=
  scanClient0.transport scanStep scanClient0_run

/-- The constant of the bound of the states of the lengths. -/
def scanConstant : ℕ := 100

/-- The intermediate states of the scan fold are bounded by a monomial in the input size. -/
theorem scan_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (prodBitEncoding NB LNB) crecBits scanStep
      (monomialMajorant scanConstant 2) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (prodBitEncoding NB LNB) crecBits).size (st, entries) =
      2 * (prodBitEncoding NB LNB).size st + 1 + (listBitEncoding crecBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (prodBitEncoding NB LNB) crecBits).size (st, entries) = A at hin ⊢
  obtain ⟨len, acc⟩ := st
  have run : TM2ThreadedListFold.stateAfter scanStep (len, acc) consumed =
      (consumed.foldl lenStep len, acc ++ lensFrom len consumed) := foldl_scanStep consumed len acc
  rw [run]
  have hst : (prodBitEncoding NB LNB).size (len, acc) = 2 * natBitEncoding.size len + 1 + LNB.size acc :=
    prodBitEncoding_size _ _ _
  have hfin : (prodBitEncoding NB LNB).size (consumed.foldl lenStep len, acc ++ lensFrom len consumed) =
      2 * natBitEncoding.size (consumed.foldl lenStep len) + 1 + LNB.size (acc ++ lensFrom len consumed) :=
    prodBitEncoding_size _ _ _
  -- the records consumed have at most the bits of the entries
  have hsum : (consumed.map fun r => 2 * crecBits.size r + 2).sum ≤ A := by
    have e1 := listBitEncoding_size_eq_sum crecBits entries
    have e2 : (consumed.map fun r => crecBits.size r + 1).sum ≤ (entries.map fun r => crecBits.size r + 1).sum := by
      rw [hsplit, List.map_append, List.sum_append]
      omega
    have e3 : (consumed.map fun r => 2 * crecBits.size r + 2).sum = 2 * (consumed.map fun r => crecBits.size r + 1).sum
        := by
      rw [← List.sum_map_mul_left]
      congr 1
    omega
  have hc : consumed.length ≤ A := by
    have := length_le_listBitEncodingSize crecBits entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  obtain ⟨h1, h2⟩ := lensFrom_size consumed len
  have hlen : (lensFrom len consumed).length ≤ A := by
    have : ∀ (rs : List (CRecord ℕ)) (l : ℕ), (lensFrom l rs).length = rs.length := by
      intro rs
      induction rs with
      | nil => intro l; rfl
      | cons r rs ih => intro l; simp [lensFrom, ih]
    rw [this]
    exact hc
  have hel : ∀ y ∈ lensFrom len consumed, natBitEncoding.size y ≤ 2 * A := fun y hy => by
    have := h2 y hy
    omega
  have hL : LNB.size (lensFrom len consumed) ≤ 2 * ((lensFrom len consumed).length * (2 * A + 1) + 1) :=
    listBitEncoding_size_le natBitEncoding (lensFrom len consumed) (2 * A) hel
  have happ : LNB.size (acc ++ lensFrom len consumed) + 2 = LNB.size acc + LNB.size (lensFrom len consumed) :=
    listBitEncoding_size_append natBitEncoding acc (lensFrom len consumed)
  have k1 : (lensFrom len consumed).length * (2 * A + 1) ≤ A * (2 * A + 1) := Nat.mul_le_mul hlen le_rfl
  have k2 : 2 * (A * (2 * A + 1) + 1) + 6 * A + 1 ≤ 100 * (A + 1) ^ 2 := by nlinarith
  rw [monomialMajorant_eval, scanConstant]
  omega

/-- **The lengths of the word before the records**, as a program, input `(len, records)`. -/
def lensP : Program (ℕ × List (CRecord ℕ)) (ℕ × List ℕ) (prodBitEncoding NB (listBitEncoding crecBits))
    (prodBitEncoding NB LNB) :=
  (threadedListFold (prodBitEncoding NB LNB) crecBits scanClient scanConstant 2 scan_prefixBound).comp
    (((projectFirst NB _).fanout (constant _ LNB [])).fanout (projectSecond NB _))

/-- Running the program `lensP` on `(len, rs)` returns `(rs.foldl lenStep len, lensFrom len rs)`. -/
theorem lensP_run (len : ℕ) (rs : List (CRecord ℕ)) :
    lensP.run (len, rs) = (rs.foldl lenStep len, lensFrom len rs) := by
  simp only [lensP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  show rs.foldl (fun s r => scanStep (s, r)) (len, []) = _
  rw [foldl_scanStep]
  simp

end SymPlGH.Record.Direct.OrbitKeys
