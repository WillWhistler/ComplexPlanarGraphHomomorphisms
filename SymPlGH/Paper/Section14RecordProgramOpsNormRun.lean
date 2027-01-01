module

public import SymPlGH.Paper.Section14RecordProgramOpsNormSize

/-!
# The machine of the normal form (proof of Lemma 14.23, `Trees`)

`normTreeP` computes the normal form of a tree from the program and the next fresh key (`normTreeP_run`), on every
input, in polynomial time: the states of the machine of the fold stay within the budget `10^11 (bits + 1)^5`
(`norm_budget`), by the bounds that the rules keep (`normGood`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (wordLens nodeLen word_length)

/-! ## Bits of numbers -/

theorem natSize_add_le (a b : ℕ) : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ max (Nat.size a) (Nat.size b) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ max (Nat.size a) (Nat.size b) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  rw [pow_succ]; omega

theorem natSize_le_of_le_pow {y w : ℕ} (h : y ≤ 2 ^ w) : Nat.size y ≤ w + 1 := by
  rw [Nat.size_le]; rw [pow_succ]; have := Nat.one_le_two_pow (n := w); omega

theorem natSize_le_self_nat (y : ℕ) : Nat.size y ≤ y := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

theorem lnb_size_le_bits {l : List ℕ} {Z : ℕ} (h : ∀ y ∈ l, Nat.size y ≤ Z) :
    LNB.size l ≤ 2 * (l.length * (Z + 1) + 1) :=
  listBitEncoding_size_le natBitEncoding l _ fun y hy => by rw [natBitEncoding_size_eq_natSize]; exact h y hy

theorem one_le_code_length (t : RTree) : 1 ≤ t.code.length := by cases t <;> simp [RTree.code]

theorem length_le_sum_code : ∀ l : List RTree, l.length ≤ (l.map fun t => t.code.length).sum
  | [] => le_refl _
  | t :: l => by have := one_le_code_length t; have := length_le_sum_code l; simp; omega

/-! ## The bound of the values and states -/

/-- The bound of the bits of a value or state of the fold of the normal form, from the bound `Y` of the bits of its
numbers and of its lengths. -/
def normB (Y : ℕ) : ℕ :=
  2 * (2 * (2 * (Y * (Y + 1) + 1)) + 1 + 2 * (Y * (2 * (Y * (Y + 1) + 1) + 1) + 1)) + 1 +
    2 * (Y * (2 * Y + 1 + 2 * (6 * (Y + 1) + 1) + 1) + 1) +
  (2 * (Y + 2 * (Y * (2 * 3 + 1 + (2 * Y + 1 + Y) + 1) + 1)) + 1 + Y)

section Input

variable (ws₀ : WordProgram) (k₀ M : ℕ)

/-- **A value within the bounds has at most `normB Y` bits**, when `Y` bounds the bits of its numbers, its tokens
and steps, and the bits of the lengths of strings. -/
theorem normV_size_le {n Y : ℕ} {v : NormV} (h : NormQV ws₀ k₀ M n v) (hμ : normμ v ≤ 2 * 10 * n)
    (hℓ : 20 * n ≤ Y) (hP : Nat.size (normP ws₀ k₀ M n + 10 * n + 3) ≤ Y)
    (hw : ws₀.length + 3 * n + 1 ≤ Y) (hY : 2 ≤ Y) : normVBits.size v ≤ normB Y := by
  obtain ⟨⟨T, spl⟩, steps⟩ := v
  obtain ⟨hT, hspl, hsum, hsteps⟩ := h
  dsimp only at hT hspl hsum hsteps
  simp only [normμ] at hμ
  have hℓT : T.code.length ≤ Y := by omega
  have hst : steps.length ≤ Y := by omega
  have htok : ∀ u : RTree, u.Payload (normP ws₀ k₀ M n) → u.code.length ≤ T.code.length →
      rtreeBits.size u ≤ 2 * (Y * (Y + 1) + 1) := by
    intro u hu hl
    have := lnb_size_le_bits (l := u.code) (Z := Y) fun y hy => by
      have := hu.tokens y hy
      exact (Nat.size_le_size (show y ≤ normP ws₀ k₀ M n + 10 * n + 3 by omega)).trans hP
    have h2 : u.code.length * (Y + 1) ≤ Y * (Y + 1) := Nat.mul_le_mul_right _ (by omega)
    show LNB.size u.code ≤ _
    omega
  have h1 := htok T hT le_rfl
  have hsl : spl.length ≤ Y := by have := length_le_sum_code spl; omega
  have h2 := listBitEncoding_size_le rtreeBits spl (2 * (Y * (Y + 1) + 1)) fun u hu => htok u (hspl u hu)
    ((List.le_sum_of_mem (List.mem_map_of_mem hu)).trans hsum)
  have h2' : spl.length * (2 * (Y * (Y + 1) + 1) + 1) ≤ Y * (2 * (Y * (Y + 1) + 1) + 1) :=
    Nat.mul_le_mul_right _ hsl
  have hstep : ∀ st ∈ steps, normStepBits.size st ≤ 2 * Y + 1 + 2 * (6 * (Y + 1) + 1) := by
    intro st hs
    have hf := hsteps st hs
    have hkind : st.fields.1 ≤ 2 := by cases st <;> simp [NormStep.fields]
    have hlen : st.fields.2.length ≤ 6 := by cases st <;> simp [NormStep.fields]
    have hl := lnb_size_le_bits (l := st.fields.2) (Z := Y) fun y hy => by
      rcases hf y hy with h | h
      · exact (Nat.size_le_size (show y ≤ normP ws₀ k₀ M n + 10 * n + 3 by omega)).trans hP
      · exact (natSize_le_of_le_pow h).trans (by omega)
    have hk : NB.size st.fields.1 ≤ Y := by
      rw [natBitEncoding_size_eq_natSize]
      exact (natSize_le_self_nat _).trans (by omega)
    have h6 : st.fields.2.length * (Y + 1) ≤ 6 * (Y + 1) := Nat.mul_le_mul_right _ hlen
    show (prodBitEncoding NB LNB).size st.fields ≤ _
    rw [prodBitEncoding_size]
    omega
  have h3 := listBitEncoding_size_le normStepBits steps _ hstep
  have h3' : steps.length * (2 * Y + 1 + 2 * (6 * (Y + 1) + 1) + 1) ≤
      Y * (2 * Y + 1 + 2 * (6 * (Y + 1) + 1) + 1) := Nat.mul_le_mul_right _ hst
  simp only [normVBits, prodBitEncoding_size, normB]
  omega

/-- **A state within the bounds has at most `normB Y` bits.** -/
theorem normS_size_le {n Y : ℕ} {s : NormS} (h : NormQS ws₀ k₀ M n s)
    (hP : Nat.size (normP ws₀ k₀ M n) ≤ Y) (hws : programBits.size ws₀ ≤ Y) (hn : 3 * n ≤ Y)
    (hk : Nat.size k₀ + Nat.size n + 1 ≤ Y) (hY : 3 ≤ Y) : normSBits.size s ≤ normB Y := by
  obtain ⟨ws, k⟩ := s
  obtain ⟨more, hwe, hml, hmn, hkk⟩ := h
  dsimp only at hwe hml hmn hkk
  have hnode : ∀ w ∈ more, wordNodeBits.size w ≤ 2 * 3 + 1 + (2 * Y + 1 + Y) := by
    intro w hw
    obtain ⟨ha, hb⟩ := hmn w hw
    have hc : (SymPlGH.Record.Direct.wordNodeCode w).1 ≤ 4 := by
      cases w with
      | letter a b => cases b <;> simp [SymPlGH.Record.Direct.wordNodeCode]
      | _ => simp [SymPlGH.Record.Direct.wordNodeCode]
    have e : wordNodeBits.size w = (prodBitEncoding NB (prodBitEncoding NB NB)).size
        (SymPlGH.Record.Direct.wordNodeCode w) := rfl
    rw [e, prodBitEncoding_size, prodBitEncoding_size, natBitEncoding_size_eq_natSize,
      natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize]
    have h1 : Nat.size (SymPlGH.Record.Direct.wordNodeCode w).1 ≤ 3 :=
      (Nat.size_le_size hc).trans (by decide)
    have h2 := (Nat.size_le_size ha).trans hP
    have h3 := (Nat.size_le_size hb).trans hP
    omega
  have hm := listBitEncoding_size_le wordNodeBits more _ hnode
  have hm' : more.length * (2 * 3 + 1 + (2 * Y + 1 + Y) + 1) ≤ Y * (2 * 3 + 1 + (2 * Y + 1 + Y) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have happ := listBitEncoding_size_append wordNodeBits ws₀ more
  have hkb : NB.size k ≤ Y := by
    rw [natBitEncoding_size_eq_natSize]
    have := natSize_add_le k₀ n
    have := Nat.size_le_size hkk
    omega
  have hm2 : programBits.size more ≤ 2 * (more.length * (2 * 3 + 1 + (2 * Y + 1 + Y) + 1) + 1) := hm
  have happ2 : programBits.size (ws₀ ++ more) + 2 = programBits.size ws₀ + programBits.size more := happ
  subst hwe
  have hsz : normSBits.size (ws₀ ++ more, k) = 2 * programBits.size (ws₀ ++ more) + 1 + NB.size k :=
    prodBitEncoding_size _ _ _
  rw [hsz]
  unfold normB
  omega

end Input

/-! ## The machine -/

theorem foldr_max_mem : ∀ l : List ℕ, l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l
  | [] => Or.inl rfl
  | a :: l => by
      rcases foldr_max_mem l with h | h <;> simp only [List.foldr_cons, List.mem_cons]
      · rw [h]; rcases Nat.eq_zero_or_pos a with ha | ha
        · left; simp [ha]
        · right; left; simp
      · rcases le_total a (l.foldr max 0) with ha | ha
        · right; right; rw [max_eq_right ha]; exact h
        · right; left; rw [max_eq_left ha]

theorem le_foldr_max_nat {l : List ℕ} {y : ℕ} (h : y ∈ l) : y ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

/-- The budget of the machine of the normal form. -/
def normA : ℕ := 10 ^ 20

/-- **The machine of the normal form**: the tree, the program and the next fresh key after it, the steps. -/
def normTreeP : Program (RTree × NormS) (RTree × NormS × List NormStep) (FoldAlg.foldTreeInBits normSBits)
    (prodBitEncoding rtreeBits (prodBitEncoding normSBits (listBitEncoding normStepBits))) :=
  ((projectFirst rtreeBits _).comp ((projectFirst _ (listBitEncoding normStepBits)).comp
      ((projectFirst normVBits normSBits).comp (normAlg.treeP ([], 0) normA 5)))).fanout
    (((projectSecond normVBits normSBits).comp (normAlg.treeP ([], 0) normA 5)).fanout
      ((projectSecond _ (listBitEncoding normStepBits)).comp ((projectFirst normVBits normSBits).comp
        (normAlg.treeP ([], 0) normA 5))))

theorem budget_poly (Y : ℕ) (hY : 1 ≤ Y) :
    2 * (2 * (Y * (Y + 1) + 1)) + 1 +
      (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (normB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (normB Y + 1) + 1 + normB Y)) ≤ 10 ^ 10 * Y ^ 5 := by
  have h1 : 1 ≤ Y ^ 5 := Nat.one_le_pow _ _ hY
  have h2 : Y ≤ Y ^ 5 := by simpa using Nat.pow_le_pow_right hY (show 1 ≤ 5 by omega)
  have h3 : Y ^ 2 ≤ Y ^ 5 := Nat.pow_le_pow_right hY (by omega)
  have h4 : Y ^ 3 ≤ Y ^ 5 := Nat.pow_le_pow_right hY (by omega)
  have h5 : Y ^ 4 ≤ Y ^ 5 := Nat.pow_le_pow_right hY (by omega)
  unfold normB
  ring_nf
  omega

/-- **The machine computes the normal form**, on every input. -/
theorem normTreeP_run (t : RTree) (s : NormS) : normTreeP.run (t, s) = t.norm s := by
  obtain ⟨ws₀, k₀⟩ := s
  set sz := (FoldAlg.foldTreeInBits normSBits).size (t, (ws₀, k₀)) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set Y := 100 * (sz + 1) with hY
  have hsz' : sz = 2 * LNB.size t.code + 1 + (2 * programBits.size ws₀ + 1 + NB.size k₀) := by
    simp only [hsz, FoldAlg.foldTreeInBits, normSBits, prodBitEncoding_size]; rfl
  have hL : t.code.length ≤ LNB.size t.code := length_le_listBitEncodingSize natBitEncoding t.code
  have hw : ws₀.length ≤ programBits.size ws₀ := length_le_listBitEncodingSize wordNodeBits ws₀
  have hk : Nat.size k₀ ≤ sz := by
    have := natBitEncoding_size_eq_natSize k₀
    change NB.size k₀ = _ at this
    omega
  have hm : Nat.size (t.code.foldr max 0) ≤ sz := by
    rcases foldr_max_mem t.code with h | h
    · rw [h]; simp
    · have := elementSize_le_listBitEncodingSize natBitEncoding h
      rw [natBitEncoding_size_eq_natSize] at this
      change Nat.size _ ≤ LNB.size t.code at this
      omega
  have hMs : Nat.size M ≤ sz + 1 := by
    show Nat.size (t.code.foldr max 0 + 1) ≤ sz + 1
    have := natSize_add_le (t.code.foldr max 0) 1
    have : Nat.size 1 = 1 := by decide
    omega
  have hPn : ∀ n ≤ 3 * t.code.length, Nat.size (normP ws₀ k₀ M n + 10 * n + 3) ≤ Y := by
    intro n hn
    have e : normP ws₀ k₀ M n + 10 * n + 3 = M + k₀ + (ws₀.length + 6 + 13 * n) := by unfold normP; ring
    rw [e]
    have a1 := natSize_add_le (M + k₀) (ws₀.length + 6 + 13 * n)
    have a2 := natSize_add_le M k₀
    have a3 := natSize_le_self_nat (ws₀.length + 6 + 13 * n)
    have : max (Nat.size M) (Nat.size k₀) ≤ sz + 1 := max_le hMs (by omega)
    have : max (Nat.size (M + k₀)) (Nat.size (ws₀.length + 6 + 13 * n)) ≤ 50 * sz + 50 :=
      max_le (by omega) (by omega)
    omega
  have hG := normGood ws₀ k₀ M
  have hrun := normAlg.treeP_run ([], 0) normA 5 t (ws₀, k₀) M (normB Y) hG
    ⟨[], by simp, by simp, by simp, by simp⟩ (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => normV_size_le ws₀ k₀ M hv hμ (by omega) (hPn n hn) (by omega) (by omega))
    (fun n hn s' hs' => normS_size_le ws₀ k₀ M hs'
      (le_trans (Nat.size_le_size (by omega)) (hPn n hn)) (by omega) (by omega)
      (by have := natSize_le_self_nat n; omega) (by omega))
    (by
      have hb := budget_poly Y (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length (normB Y) ≤
          2 * (2 * (Y * (Y + 1) + 1)) + 1 +
            (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (normB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (normB Y + 1) + 1 + normB Y)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ Y := by omega
        have hs : Nat.size M ≤ Y := by omega
        gcongr
      have e : 10 ^ 10 * Y ^ 5 = 10 ^ 20 * (sz + 1) ^ 5 := by rw [hY]; ring
      unfold normA
      rw [← hsz]
      omega)
  have e : normTreeP.run (t, (ws₀, k₀)) = ((normAlg.tree t (ws₀, k₀)).1.1.1, (normAlg.tree t (ws₀, k₀)).2,
      (normAlg.tree t (ws₀, k₀)).1.2) := by
    simp only [normTreeP, Program.fanout_run, Program.comp_run, Function.comp_apply, hrun]
    rfl
  rw [e, FoldAlg.tree_norm normAlg_isNorm]

end SymPlGH.Paper.Section14Record
