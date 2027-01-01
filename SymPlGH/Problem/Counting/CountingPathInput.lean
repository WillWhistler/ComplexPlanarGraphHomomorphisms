module

public import SymPlGH.Problem.Counting.CountingPathWitnesses

/-!
# The input word of the path-counting problem

See Theorem 39.5. The input word of the counting problem is a unary width `b`, a zero, and the fields
`n, j, s, l`, the sources and the targets of the `l` edge occurrences as blocks of width `b` (`inputWord`). The test
`acceptWord` reads these fields back and applies `acceptCore` to the blocks of width `c` of the witness. At the input
word of a multigraph, the number of accepted witnesses of `|x| * c` bits is the sum over assignments and paths of
parity `s` of the absolute path weights (`count_acceptWord`), and the difference of the two parities is the integer
path sum (`count_acceptWord_sub`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.CountingEvaluation

open PlanarCounting.Statement SymPlGH
open scoped BigOperators

theorem prod_eq_neg_one_pow_mul (fs : List ℤ) :
    fs.prod = (-1) ^ (fs.countP fun f => decide (f < 0)) * ((fs.map Int.natAbs).prod : ℤ) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      rw [List.prod_cons, ih, List.countP_cons, List.map_cons, List.prod_cons]
      push_cast
      by_cases hf : f < 0
      · simp only [hf, decide_true, ↓reduceIte, pow_succ]
        rw [abs_of_neg hf]; ring
      · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [abs_of_nonneg (not_lt.mp hf)]; ring

/-- **The two parities give the product.** -/
theorem parity_sub (fs : List ℤ) :
    ((if fs.countP (fun f => decide (f < 0)) % 2 = 0 then (fs.map Int.natAbs).prod else 0 : ℕ) : ℤ) -
      ((if fs.countP (fun f => decide (f < 0)) % 2 = 1 then (fs.map Int.natAbs).prod else 0 : ℕ) : ℤ) =
      fs.prod := by
  rw [prod_eq_neg_one_pow_mul]
  rcases Nat.mod_two_eq_zero_or_one (fs.countP fun f => decide (f < 0)) with h | h
  · simp only [h, ↓reduceIte]
    rw [← Nat.mod_add_div (fs.countP fun f => decide (f < 0)) 2, h, pow_add, pow_mul]
    simp
  · simp only [h, ↓reduceIte]
    rw [← Nat.mod_add_div (fs.countP fun f => decide (f < 0)) 2, h, pow_add, pow_mul]
    simp

/-- The input word: the width `b` in unary, a zero, then the values as blocks of width `b`. -/
def inputWord (b : ℕ) (vals : List ℕ) : List Bool :=
  List.replicate b true ++ false :: (vals.map (fixedBits b)).flatten

/-- The fields of an input word: the block values after the unary width. -/
def inputFields (x : List Bool) : List ℕ :=
  blockValues (x.idxOf false) (x.drop (x.idxOf false + 1))

theorem idxOf_replicate_true (b : ℕ) (rest : List Bool) :
    (List.replicate b true ++ false :: rest).idxOf false = b := by
  induction b with
  | zero => simp
  | succ b ih => simp [List.replicate_succ, ih]

theorem idxOf_inputWord (b : ℕ) (vals : List ℕ) : (inputWord b vals).idxOf false = b :=
  idxOf_replicate_true b _

theorem inputFields_inputWord (b : ℕ) (hb : 0 < b) (vals : List ℕ) (hv : ∀ v ∈ vals, v < 2 ^ b) :
    ∃ z, inputFields (inputWord b vals) = vals ++ List.replicate z 0 := by
  refine ⟨(vals.map (fixedBits b)).flatten.length - vals.length, ?_⟩
  rw [inputFields, idxOf_inputWord, inputWord]
  have e : List.drop (b + 1) (List.replicate b true ++ false :: (vals.map (fixedBits b)).flatten) =
      (vals.map (fixedBits b)).flatten := by
    simp [List.drop_append]
  rw [e]
  exact blockValues_flatten_fixedBits b hb vals hv

theorem le_length_inputWord (b : ℕ) (vals : List ℕ) : b + 1 + vals.length * b ≤ (inputWord b vals).length := by
  have h : (vals.map fun _ => b).sum ≤ (vals.map fun v => (fixedBits b v).length).sum :=
    List.sum_le_sum fun v _ => by simp [fixedBits]; omega
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at h
  simp only [inputWord, List.length_append, List.length_replicate, List.length_cons, List.length_flatten,
    List.map_map, Function.comp_def]
  omega

variable {q : ℕ} (P : Presentation q)

/-- **The witness test of the path-counting problem** at an input word and a witness word. -/
def acceptWord (c : ℕ) (x w : List Bool) : Bool :=
  let vs := inputFields x
  let l := vs.getD 3 0
  acceptCore P (vs.getD 0 0) (vs.getD 1 0) (vs.getD 2 0) l ((vs.drop 4).take l) ((vs.drop (4 + l)).take l)
    (blockValues c w)

/-- The input word of a multigraph with `n` vertices and `l` edge occurrences, coordinate `j` and parity `s`. -/
def graphWord (n l : ℕ) (src dst : Fin l → Fin n) (j s : ℕ) : List Bool :=
  inputWord (n + l + P.field.dimension + 2)
    ([n, j, s, l] ++ List.ofFn (fun t => (src t : ℕ)) ++ List.ofFn (fun t => (dst t : ℕ)))

theorem lt_two_pow_self' (m : ℕ) : m < 2 ^ m := Nat.lt_two_pow_self

theorem fields_graphWord (n l : ℕ) (src dst : Fin l → Fin n) (j : Fin P.field.dimension) (s : ℕ) (hs : s < 2) :
    let vs := inputFields (graphWord P n l src dst j s)
    vs.getD 0 0 = n ∧ vs.getD 1 0 = j ∧ vs.getD 2 0 = s ∧ vs.getD 3 0 = l ∧
      (vs.drop 4).take l = List.ofFn (fun t => (src t : ℕ)) ∧
      (vs.drop (4 + l)).take l = List.ofFn (fun t => (dst t : ℕ)) := by
  intro vs
  have hb : ∀ v ∈ ([n, (j : ℕ), s, l] ++ List.ofFn (fun t => (src t : ℕ)) ++ List.ofFn (fun t => (dst t : ℕ))),
      v < 2 ^ (n + l + P.field.dimension + 2) := by
    intro v hv
    have hlt : v < n + l + P.field.dimension + 2 := by
      simp only [List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hv
      rcases hv with ((rfl | rfl | rfl | rfl) | ⟨t, rfl⟩) | ⟨t, rfl⟩
      · omega
      · have := j.isLt; omega
      · omega
      · omega
      · have := (src t).isLt; omega
      · have := (dst t).isLt; omega
    exact lt_trans hlt (lt_two_pow_self' _)
  obtain ⟨z, hz⟩ := inputFields_inputWord _ (by omega) _ hb
  have hvs : vs = n :: (j : ℕ) :: s :: l :: (List.ofFn (fun t => (src t : ℕ)) ++
      (List.ofFn (fun t => (dst t : ℕ)) ++ List.replicate z 0)) := by
    rw [show vs = inputFields (graphWord P n l src dst j s) from rfl, graphWord, hz]
    simp
  rw [hvs]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [List.drop_succ_cons, List.drop_zero]
    exact List.take_left' (by simp)
  · rw [← List.drop_drop (i := l) (j := 4)]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [List.drop_left' (List.length_ofFn (f := fun t => (src t : ℕ)))]
    exact List.take_left' (by simp)

end SymPlGH.GHStatement.CountingEvaluation

namespace SymPlGH.GHStatement.CountingEvaluation

open PlanarCounting.Statement SymPlGH
open scoped BigOperators

variable {q : ℕ} (P : Presentation q)

/-- The width of the witness blocks: large enough for the colours, the indices and every residue. -/
def witnessWidth : ℕ :=
  q + P.field.dimension + (∑ a : Fin q, ∑ b : Fin q, ∑ i : Fin P.field.dimension, ∑ k : Fin P.field.dimension,
    (intTable P a b i k).natAbs) + (∑ i : Fin P.field.dimension, (intUnit P i).natAbs) + 1

theorem witnessWidth_pos : 0 < witnessWidth P := by
  unfold witnessWidth; omega

theorem le_two_pow_witnessWidth {m : ℕ} (h : m ≤ witnessWidth P) : m ≤ 2 ^ witnessWidth P :=
  h.trans (Nat.lt_two_pow_self).le

theorem natAbs_intTable_le (a b : Fin q) (i k : Fin P.field.dimension) :
    (intTable P a b i k).natAbs ≤ 2 ^ witnessWidth P := by
  refine le_two_pow_witnessWidth P ?_
  have h1 : (intTable P a b i k).natAbs ≤ ∑ a : Fin q, ∑ b : Fin q, ∑ i : Fin P.field.dimension,
      ∑ k : Fin P.field.dimension, (intTable P a b i k).natAbs := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun k => (intTable P a b i k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  unfold witnessWidth; omega

theorem natAbs_intUnit_le (i : Fin P.field.dimension) : (intUnit P i).natAbs ≤ 2 ^ witnessWidth P := by
  refine le_two_pow_witnessWidth P ?_
  have h1 : (intUnit P i).natAbs ≤ ∑ i : Fin P.field.dimension, (intUnit P i).natAbs :=
    Finset.single_le_sum (f := fun i => (intUnit P i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold witnessWidth; omega

theorem sum_ofFn_cast {a b : ℕ} (h : a = b) (F : List Bool → ℕ) :
    ∑ w : Fin a → Bool, F (List.ofFn w) = ∑ w : Fin b → Bool, F (List.ofFn w) := by
  subst h; rfl

/-- **The number of accepted witnesses at the input word of a multigraph.** -/
theorem count_acceptWord (n l : ℕ) (src dst : Fin l → Fin n) (j : Fin P.field.dimension) (s : ℕ) (hs : s < 2) :
    ∑ w : Fin ((graphWord P n l src dst j s).length * witnessWidth P) → Bool,
      (if acceptWord P (witnessWidth P) (graphWord P n l src dst j s) (List.ofFn w) then 1 else 0 : ℕ) =
    ∑ σ : Fin n → Fin q, ∑ p : Fin l → Fin P.field.dimension,
      if (pathFactorList P n l src dst j σ p).countP (fun f => decide (f < 0)) % 2 = s then
        ((pathFactorList P n l src dst j σ p).map Int.natAbs).prod else 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := fields_graphWord P n l src dst j s hs
  have hlen : (graphWord P n l src dst j s).length = n + l + (l + 1) +
      ((graphWord P n l src dst j s).length - (n + l + (l + 1))) := by
    have : n + l + (l + 1) ≤ (graphWord P n l src dst j s).length := by
      refine le_trans ?_ (le_length_inputWord _ _)
      simp only [List.length_append, List.length_cons, List.length_ofFn, List.length_nil]
      nlinarith
    omega
  have e := sum_ofFn_cast (congrArg (· * witnessWidth P) hlen)
    (fun w => if acceptWord P (witnessWidth P) (graphWord P n l src dst j s) w then 1 else 0)
  rw [e]
  simp only [acceptWord, h0, h1, h2, h3, h4, h5]
  exact card_acceptCore P (witnessWidth P) n l _ (witnessWidth_pos P)
    (le_two_pow_witnessWidth P (by unfold witnessWidth; omega))
    (le_two_pow_witnessWidth P (by unfold witnessWidth; omega)) (natAbs_intTable_le P) (natAbs_intUnit_le P)
    src dst j s

/-- **The two parities of witnesses give the integer path sum.** -/
theorem count_acceptWord_sub (n l : ℕ) (src dst : Fin l → Fin n) (j : Fin P.field.dimension) :
    ((∑ w : Fin ((graphWord P n l src dst j 0).length * witnessWidth P) → Bool,
      (if acceptWord P (witnessWidth P) (graphWord P n l src dst j 0) (List.ofFn w) then 1 else 0 : ℕ) : ℕ) : ℤ) -
    ((∑ w : Fin ((graphWord P n l src dst j 1).length * witnessWidth P) → Bool,
      (if acceptWord P (witnessWidth P) (graphWord P n l src dst j 1) (List.ofFn w) then 1 else 0 : ℕ) : ℕ) : ℤ) =
    ∑ σ : Fin n → Fin q, ∑ p : Fin l → Fin P.field.dimension, pathWeight P n l src dst j σ p := by
  rw [count_acceptWord P n l src dst j 0 (by norm_num), count_acceptWord P n l src dst j 1 (by norm_num)]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := parity_sub (pathFactorList P n l src dst j σ p)
  push_cast at this
  rw [this, prod_pathFactorList]

end SymPlGH.GHStatement.CountingEvaluation
