module

public import SymPlGH.Evaluation.Odd.Record.TokenPrograms

/-!
# Size bounds for the token folds

The state of the tree fold grows by at most two labels and two blocks of six tokens per
operation, each token of size linear in the word of labels (`grow_size`, `microStep_size`); every
label of the word is a label of the initial word or one read from the table (`microStep_labels`);
the state after any prefix of operations is therefore quadratic in the input
(`microStep_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured

namespace TokenTable

variable (tt : TokenTable)

private abbrev N := natBitEncoding
abbrev TokenSize.LN := listBitEncoding natBitEncoding
open TokenSize
abbrev TokenSize.LBL := prodBitEncoding boolBitEncoding natBitEncoding
abbrev TokenSize.LB := listBitEncoding LBL
abbrev TokenSize.TK := prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
abbrev LT_tokenSize := listBitEncoding TK

/-- The size of all entries of a list of numbers, and of `0`. -/
def tableSize (l : List ℕ) : ℕ := (l.map natBitEncoding.size).sum + natBitEncoding.size 0

/-- The size of a table entry is at most the table size. -/
theorem size_getD_le (l : List ℕ) (i : ℕ) : natBitEncoding.size (l[i]?.getD 0) ≤ tableSize l := by
  unfold tableSize
  cases h : l[i]? with
  | none => simp
  | some v =>
    have hv : v ∈ l := List.mem_of_getElem? h
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := natBitEncoding.size) hv)
    simp only [Option.getD_some]
    omega

/-- The size of a nested table entry is at most the size of the flattened table. -/
theorem size_getD2_le (l : List (List ℕ)) (j i : ℕ) :
    natBitEncoding.size ((l[j]?.getD [])[i]?.getD 0) ≤ tableSize l.flatten := by
  refine (size_getD_le _ i).trans ?_
  unfold tableSize
  cases h : l[j]? with
  | none => simp
  | some v =>
    have hv : v ∈ l := List.mem_of_getElem? h
    simp only [Option.getD_some]
    have hsub : v.Sublist l.flatten := List.sublist_flatten_of_mem hv
    have := (hsub.map natBitEncoding.size).sum_le_sum (fun _ _ => Nat.zero_le _)
    omega

/-- The size of a label is three plus the size of its degree. -/
theorem size_label (b : Bool × ℕ) : LBL.size b = 3 + natBitEncoding.size b.2 := by
  rw [prodBitEncoding_size, boolBitEncoding_size]

/-- The size of a list member is at most the size of the list. -/
theorem tokenCount_le_of_mem {α : Type} (e : BitEncoding α) : ∀ (l : List α) (a : α), a ∈ l →
    e.size a ≤ (listBitEncoding e).size l :=
  fun _ _ h => SymPlGH.elementSize_le_listBitEncodingSize e h

/-- The size of a token is determined by its code and its list. -/
theorem size_token (c : ℕ) (l : List ℕ) : TK.size (c, l) = 2 * natBitEncoding.size c + 1 + LN.size l :=
  prodBitEncoding_size _ _ _

/-- The token count of a concatenation, plus one, is the sum of the token counts. -/
theorem tokenCount_append {α : Type} (e : BitEncoding α) : ∀ (l l' : List α),
    listEncodingTokenCount e (l ++ l') + 1 = listEncodingTokenCount e l +
      listEncodingTokenCount e l'
  | [], l' => by simp [listEncodingTokenCount]; ring
  | a :: l, l' => by
    simp only [List.cons_append, listEncodingTokenCount]
    have := tokenCount_append e l l'
    omega

/-- The largest size of a leg number. -/
def legSize : ℕ := tableSize (tt.legs false) + tableSize (tt.legs true)

/-- The size of a leg token is at most the leg size. -/
theorem leg_size_le (b : Bool × ℕ) : natBitEncoding.size (tt.leg b) ≤ tt.legSize := by
  obtain ⟨s, c⟩ := b
  have := size_getD_le (tt.legs s) c
  unfold leg legSize
  cases s <;> dsimp only at this ⊢ <;> omega

/-- The size of the leg tokens of a list is bounded by its length times the leg size. -/
theorem size_mapLeg (l : List (Bool × ℕ)) :
    LN.size (l.map tt.leg) ≤ 2 * (l.length * (tt.legSize + 1) + 1) := by
  have := listBitEncoding_size_le natBitEncoding (l.map tt.leg) tt.legSize (by
    intro v hv
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hv
    exact tt.leg_size_le b)
  simpa using this

/-- The size of the cap leg tokens of a list is bounded by its length times the leg size. -/
theorem size_mapCapLeg (l : List (Bool × ℕ)) :
    LN.size (l.map tt.capLeg) ≤ 2 * (l.length * (tt.legSize + 1) + 1) := by
  have := listBitEncoding_size_le natBitEncoding (l.map tt.capLeg) tt.legSize (by
    intro v hv
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hv
    exact tt.leg_size_le _)
  simpa using this

/-- Codes up to four have size at most that of four. -/
theorem size_small {c : ℕ} (hc : c ≤ 4) : natBitEncoding.size c ≤ natBitEncoding.size 4 :=
  natBitEncoding_size_mono hc

/-- The size of the block of six tokens appended by one layer. -/
theorem size_block (Lw Rw : List (Bool × ℕ)) (k : ℕ) :
    LT_tokenSize.size [(1, Lw.map tt.leg), (0, [k]), (4, []), (1, Rw.map tt.leg), (4, []), (3, [])] ≤
      8 * (Lw.length + Rw.length) * (tt.legSize + 1) + 4 * natBitEncoding.size k +
        40 * natBitEncoding.size 4 + 80 := by
  have hL := tt.size_mapLeg Lw
  have hR := tt.size_mapLeg Rw
  have h1 := size_small (c := 1) (by omega)
  have h0 := size_small (c := 0) (by omega)
  have h3 := size_small (c := 3) (by omega)
  have hk : LN.size [k] = 2 * (natBitEncoding.size k + 1 + 1) := by
    rw [listBitEncoding_size]; rfl
  have he : LN.size ([] : List ℕ) = 2 := by rw [listBitEncoding_size]; rfl
  rw [listBitEncoding_size]
  simp only [listEncodingTokenCount]
  change 2 * (TK.size _ + 1 + (TK.size _ + 1 + (TK.size _ + 1 + (TK.size _ + 1 +
    (TK.size _ + 1 + (TK.size _ + 1 + 1)))))) ≤ _
  simp only [size_token, hk, he]
  have m : (Lw.length + Rw.length) * (tt.legSize + 1) =
      Lw.length * (tt.legSize + 1) + Rw.length * (tt.legSize + 1) := by ring
  nlinarith [m]

/-- **One layer grows the word by its new labels and the tokens by one block.** -/
theorem grow_size (B : List (Bool × ℕ) × List ExprToken) (p : ℕ) (ℓ : Bool × ℕ) (k : ℕ)
    (v : List (Bool × ℕ)) :
    (tt.grow B p ℓ k v).1.length ≤ B.1.length + v.length ∧
      LT_tokenSize.size (tt.grow B p ℓ k v).2 ≤ LT_tokenSize.size B.2 +
        8 * B.1.length * (tt.legSize + 1) + 4 * natBitEncoding.size k +
          40 * natBitEncoding.size 4 + 80 ∧
      ∀ b ∈ (tt.grow B p ℓ k v).1, b ∈ B.1 ∨ b ∈ v := by
  unfold grow
  split_ifs with h
  · have hp : p < B.1.length := (List.getElem?_eq_some_iff.mp h).1
    refine ⟨by simp; omega, ?_, ?_⟩
    · have hb := tt.size_block (B.1.take p) (B.1.drop (p + 1)) k
      have happ := listBitEncoding_size_append TK B.2
        [(1, (B.1.take p).map tt.leg), (0, [k]), (4, []), (1, (B.1.drop (p + 1)).map tt.leg),
          (4, []), (3, [])]
      have hlen : (B.1.take p).length + (B.1.drop (p + 1)).length ≤ B.1.length := by simp; omega
      have hm := Nat.mul_le_mul_right (tt.legSize + 1) (Nat.mul_le_mul_left 8 hlen)
      simp only at happ hb ⊢
      nlinarith
    · intro b hb
      simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · exact Or.inl (List.mem_of_mem_take hb)
      · exact Or.inr hb
      · exact Or.inl (List.mem_of_mem_drop hb)
  · exact ⟨by simp, by omega, fun b hb => Or.inl hb⟩

/-- The largest size of a coupon number read from the table. -/
def couponSize : ℕ :=
  tableSize (tt.legNodes false) + tableSize (tt.legNodes true) +
    tableSize (tt.fieldNodes false).flatten + tableSize (tt.fieldNodes true).flatten +
    tableSize (tt.field false) + tableSize (tt.field true) +
    tableSize (tt.counits false) + tableSize (tt.counits true) +
    natBitEncoding.size (tt.edgeMap false) + natBitEncoding.size (tt.edgeMap true)

/-- The size of a leg node token is at most the coupon size. -/
theorem legNode_le (s : Bool) (c : ℕ) : natBitEncoding.size (tt.legNode s c) ≤ tt.couponSize := by
  have := size_getD_le (tt.legNodes s) c
  unfold legNode couponSize
  cases s <;> omega

/-- The size of a field node token is at most the coupon size. -/
theorem fieldNode_le (s : Bool) (j c : ℕ) :
    natBitEncoding.size (tt.fieldNode s j c) ≤ tt.couponSize := by
  have := size_getD2_le (tt.fieldNodes s) j c
  unfold fieldNode couponSize
  cases s <;> omega

/-- The size of a field effect token is at most the coupon size. -/
theorem fieldEff_le (s : Bool) (j : ℕ) : natBitEncoding.size (tt.fieldEff s j) ≤ tt.couponSize := by
  have := size_getD_le (tt.field s) j
  unfold fieldEff couponSize
  cases s <;> omega

/-- The size of a counit token is at most the coupon size. -/
theorem counit_le (s : Bool) (c : ℕ) : natBitEncoding.size (tt.counit s c) ≤ tt.couponSize := by
  have := size_getD_le (tt.counits s) c
  unfold counit couponSize
  cases s <;> omega

/-- The size of an edge token is at most the coupon size. -/
theorem edge_le (s : Bool) : natBitEncoding.size (tt.edgeMap s) ≤ tt.couponSize := by
  unfold couponSize
  cases s <;> omega

/-- The largest size of the number of a degree read from the table. -/
def degreeSize : ℕ :=
  tableSize (tt.nextDegrees false) + tableSize (tt.nextDegrees true) +
    tableSize (tt.fieldRests false).flatten + tableSize (tt.fieldRests true).flatten +
    tableSize (tt.fieldDegrees false) + tableSize (tt.fieldDegrees true) +
    natBitEncoding.size (tt.legDegree false) + natBitEncoding.size (tt.legDegree true) +
    natBitEncoding.size (tt.oneDegree false) + natBitEncoding.size (tt.oneDegree true)

/-- The largest size of a label read from the table. -/
def labelSize : ℕ := 3 + tt.degreeSize

/-- The growth constant of one operation. -/
def growth : ℕ := 16 * (tt.legSize + 1) + 8 * tt.couponSize + 80 * natBitEncoding.size 4 + 160

/-- The growth constant dominates the sizes of the tokens of one step. -/
theorem growth_ge (L : ℕ) : tt.growth * (L + 2) ≥ 16 * (L + 2) * (tt.legSize + 1) +
    8 * tt.couponSize + 80 * natBitEncoding.size 4 + 160 := by
  simp only [growth]; nlinarith

/-- **One operation of the tree fold** grows the word by at most two labels and the tokens
linearly; its new labels are read from the table. -/
theorem microStep_size (S : MicroState) (op : MicroOp) :
    (tt.microStep S op).2.1.length ≤ S.2.1.length + 2 ∧ (tt.microStep S op).1 ≤ S.1 + 1 ∧
      LT_tokenSize.size (tt.microStep S op).2.2 ≤ LT_tokenSize.size S.2.2 + tt.growth * (S.2.1.length + 2) ∧
      ∀ b ∈ (tt.microStep S op).2.1, b ∈ S.2.1 ∨ LBL.size b ≤ tt.labelSize := by
  obtain ⟨p, B⟩ := S
  obtain ⟨tag, a, j⟩ := op
  have hg := tt.growth_ge B.1.length
  set s := shoreAt B.1 p with hs
  set c := degreeAt B.1 p with hc
  have lab : ∀ n, natBitEncoding.size n ≤ tt.degreeSize → LBL.size ((s, n) : Bool × ℕ) ≤ tt.labelSize ∧
      ∀ t : Bool, LBL.size ((t, n) : Bool × ℕ) ≤ tt.labelSize := by
    intro n hn
    refine ⟨?_, fun t => ?_⟩ <;> rw [size_label] <;> simp only [labelSize] <;> omega
  have hLeg : ∀ t, natBitEncoding.size (tt.legDegree t) ≤ tt.degreeSize := by
    intro t; unfold degreeSize; cases t <;> omega
  have hOne : ∀ t, natBitEncoding.size (tt.oneDegree t) ≤ tt.degreeSize := by
    intro t; unfold degreeSize; cases t <;> omega
  have hNext : ∀ t n, natBitEncoding.size (tt.nextDegree t n) ≤ tt.degreeSize := by
    intro t n; have := size_getD_le (tt.nextDegrees t) n
    unfold nextDegree degreeSize; cases t <;> omega
  have hRest : ∀ t i n, natBitEncoding.size (tt.fieldRest t i n) ≤ tt.degreeSize := by
    intro t i n; have := size_getD2_le (tt.fieldRests t) i n
    unfold fieldRest degreeSize; cases t <;> omega
  have hFC : ∀ t i, natBitEncoding.size (tt.fieldDegree t i) ≤ tt.degreeSize := by
    intro t i; have := size_getD_le (tt.fieldDegrees t) i
    unfold fieldDegree degreeSize; cases t <;> omega
  rcases tag with _ | _ | _ | _ | _ | _ | _ | tag
  · obtain ⟨g1, g2, g3⟩ := tt.grow_size B p (s, tt.canonNum c) (tt.legNode s c)
      [(s, tt.legDegree s), (s, tt.nextDegree s c)]
    have := tt.legNode_le s c
    simp only [microStep, node, ← hs, ← hc]
    refine ⟨by simpa using g1, by omega, by nlinarith, fun b hb => ?_⟩
    rcases g3 b hb with h | h
    · exact Or.inl h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inr (lab _ (hLeg s)).1
      · exact Or.inr (lab _ (hNext s c)).1
  · obtain ⟨g1, g2, g3⟩ := tt.grow_size B p (s, tt.legDegree s) (tt.edgeMap s)
      [(!s, tt.oneDegree (!s))]
    have := tt.edge_le s
    simp only [microStep, edge, ← hs]
    refine ⟨by simp at g1; omega, by omega, by nlinarith, fun b hb => ?_⟩
    rcases g3 b hb with h | h
    · exact Or.inl h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      subst h
      exact Or.inr ((lab _ (hOne (!s))).2 _)
  · simp only [microStep, ← hs]
    split_ifs
    · obtain ⟨g1, g2, g3⟩ := tt.grow_size B p (s, tt.canonNum c) (tt.fieldNode s j c)
        [(s, tt.fieldRest s j c), (s, tt.fieldDegree s j)]
      obtain ⟨g4, g5, g6⟩ := tt.grow_size (tt.grow B p (s, tt.canonNum c) (tt.fieldNode s j c)
        [(s, tt.fieldRest s j c), (s, tt.fieldDegree s j)]) (p + 1) (s, tt.fieldDegree s j)
        (tt.fieldEff s j) []
      have := tt.fieldNode_le s j c
      have := tt.fieldEff_le s j
      simp only [List.length_cons, List.length_nil] at g1 g4
      simp only [fieldStep, ← hc]
      refine ⟨by omega, by omega, ?_, fun b hb => ?_⟩
      · have hm := Nat.mul_le_mul_right (tt.legSize + 1) (Nat.mul_le_mul_left 8 g1)
        nlinarith
      · rcases g6 b hb with h | h
        · rcases g3 b h with h' | h'
          · exact Or.inl h'
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h'
            rcases h' with rfl | rfl
            · exact Or.inr (lab _ (hRest s j c)).1
            · exact Or.inr (lab _ (hFC s j)).1
        · simp at h
    · exact ⟨by simp, by simp, by simp, fun b hb => Or.inl hb⟩
  · simp only [microStep, close, ← hs, ← hc]
    split_ifs
    · obtain ⟨g1, g2, g3⟩ := tt.grow_size B p (s, tt.canonNum c) (tt.counit s c) []
      have := tt.counit_le s c
      refine ⟨by simp at g1; omega, by omega, by nlinarith, fun b hb => ?_⟩
      rcases g3 b hb with h | h
      · exact Or.inl h
      · simp at h
    · exact ⟨by omega, by omega, by omega, fun b hb => Or.inl hb⟩
  · obtain ⟨g1, g2, g3⟩ := tt.grow_size B p (s, tt.canonNum c) (tt.legNode s c)
      [(s, tt.legDegree s), (s, tt.nextDegree s c)]
    have := tt.legNode_le s c
    simp only [microStep, node, ← hs, ← hc]
    refine ⟨by simpa using g1, by omega, by nlinarith, fun b hb => ?_⟩
    rcases g3 b hb with h | h
    · exact Or.inl h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inr (lab _ (hLeg s)).1
      · exact Or.inr (lab _ (hNext s c)).1
  · obtain ⟨g1, g2, g3⟩ := tt.grow_size B p (false, tt.legDegree false) (tt.edgeMap false)
      [(true, tt.oneDegree true)]
    have := tt.edge_le false
    simp only [microStep, edge, Bool.not_false]
    refine ⟨by simp at g1; omega, by omega, by nlinarith, fun b hb => ?_⟩
    rcases g3 b hb with h | h
    · exact Or.inl h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      subst h
      exact Or.inr ((lab _ (hOne true)).2 _)
  · simp only [microStep]
    exact ⟨by omega, by omega, by omega, fun b hb => Or.inl hb⟩
  · simp only [microStep]
    exact ⟨by omega, by omega, by omega, fun b hb => Or.inl hb⟩

/-- **The tree fold after any list of operations.** -/
theorem fold_size : ∀ (ops : List MicroOp) (S : MicroState),
    (ops.foldl tt.microStep S).2.1.length ≤ S.2.1.length + 2 * ops.length ∧
      (ops.foldl tt.microStep S).1 ≤ S.1 + ops.length ∧
      LT_tokenSize.size (ops.foldl tt.microStep S).2.2 ≤ LT_tokenSize.size S.2.2 +
        ops.length * (tt.growth * (S.2.1.length + 2 * ops.length + 2)) ∧
      ∀ b ∈ (ops.foldl tt.microStep S).2.1, b ∈ S.2.1 ∨ LBL.size b ≤ tt.labelSize
  | [], S => ⟨by simp, by simp, by simp, fun b hb => Or.inl hb⟩
  | op :: ops, S => by
    obtain ⟨m1, m2, m3, m4⟩ := tt.microStep_size S op
    obtain ⟨i1, i2, i3, i4⟩ := fold_size ops (tt.microStep S op)
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by omega, by omega, ?_, fun b hb => ?_⟩
    · have h1 : ops.length * (tt.growth * ((tt.microStep S op).2.1.length + 2 * ops.length + 2)) ≤
          ops.length * (tt.growth * (S.2.1.length + 2 * (ops.length + 1) + 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      have h2 : tt.growth * (S.2.1.length + 2) ≤
          tt.growth * (S.2.1.length + 2 * (ops.length + 1) + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : (ops.length + 1) * (tt.growth * (S.2.1.length + 2 * (ops.length + 1) + 2)) =
          ops.length * (tt.growth * (S.2.1.length + 2 * (ops.length + 1) + 2)) +
            tt.growth * (S.2.1.length + 2 * (ops.length + 1) + 2) := by ring
      omega
    · rcases i4 b hb with h | h
      · exact m4 b h
      · exact Or.inr h

/-- The size of `a + k` is at most the size of `a` plus `k`. -/
theorem natSize_add_le (a : ℕ) : ∀ k : ℕ, natBitEncoding.size (a + k) ≤ natBitEncoding.size a + k
  | 0 => le_refl _
  | k + 1 => (natBitEncoding_size_succ_le (a + k)).trans (by have := natSize_add_le a k; omega)

abbrev TokenSize.BT := prodBitEncoding LB LT_tokenSize
abbrev ST_tokenSize := prodBitEncoding natBitEncoding BT
abbrev TokenSize.OP := prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

/-- The constant of the prefix bound of the tree fold. -/
def foldConstant : ℕ := 8 * tt.growth + 16 * tt.labelSize + 60

/-- **The prefix bound of the tree fold.** -/
theorem microStep_prefixBound :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound ST_tokenSize OP
      (tt.microStepProgram).run (monomialMajorant tt.foldConstant 2) := by
  intro S entries consumed remaining hsplit
  change ST_tokenSize.size (consumed.foldl tt.microStep S) ≤ _
  obtain ⟨f1, f2, f3, f4⟩ := tt.fold_size consumed S
  set n := (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding ST_tokenSize OP).size (S, entries) with hn
  have hin : n = 2 * ST_tokenSize.size S + 1 + (listBitEncoding OP).size entries := by
    rw [hn]
    exact prodBitEncoding_size _ _ _
  have hS : ST_tokenSize.size S = 2 * natBitEncoding.size S.1 + 1 +
      (2 * LB.size S.2.1 + 1 + LT_tokenSize.size S.2.2) := by
    rw [prodBitEncoding_size, prodBitEncoding_size]
  have hS' : ST_tokenSize.size (consumed.foldl tt.microStep S) =
      2 * natBitEncoding.size (consumed.foldl tt.microStep S).1 + 1 +
        (2 * LB.size (consumed.foldl tt.microStep S).2.1 + 1 +
          LT_tokenSize.size (consumed.foldl tt.microStep S).2.2) := by
    rw [prodBitEncoding_size, prodBitEncoding_size]
  have hlen : consumed.length ≤ (listBitEncoding OP).size entries := by
    have := length_le_listBitEncodingSize OP entries
    have hl : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hbs : S.2.1.length ≤ LB.size S.2.1 := length_le_listBitEncodingSize LBL S.2.1
  have hword : LB.size (consumed.foldl tt.microStep S).2.1 ≤
      2 * ((S.2.1.length + 2 * consumed.length) * (LB.size S.2.1 + tt.labelSize + 1) + 1) := by
    have := listBitEncoding_size_le LBL (consumed.foldl tt.microStep S).2.1
      (LB.size S.2.1 + tt.labelSize) (by
        intro b hb
        rcases f4 b hb with h | h
        · exact (tokenCount_le_of_mem LBL S.2.1 b h).trans (Nat.le_add_right _ _)
        · omega)
    have hm := Nat.mul_le_mul_right (LB.size S.2.1 + tt.labelSize + 1) f1
    exact this.trans (by omega)
  have hp := natSize_add_le (S.1) consumed.length
  have hp' := natBitEncoding_size_mono f2
  rw [hS']
  have hk : consumed.length ≤ n := by omega
  have hL : LB.size S.2.1 ≤ n := by omega
  have hm : consumed.length * (tt.growth * (S.2.1.length + 2 * consumed.length + 2)) ≤
      n * (tt.growth * (3 * n + 2)) :=
    Nat.mul_le_mul hk (Nat.mul_le_mul_left _ (by omega))
  have hw : (S.2.1.length + 2 * consumed.length) * (LB.size S.2.1 + tt.labelSize + 1) ≤
      (3 * n) * (n + tt.labelSize + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hQ : n ≤ (n + 1) ^ 2 := by nlinarith
  have hQ1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h1 : n * (tt.growth * (3 * n + 2)) ≤ 3 * (tt.growth * (n + 1) ^ 2) := by
    have : n * (3 * n + 2) ≤ 3 * (n + 1) ^ 2 := by nlinarith
    calc n * (tt.growth * (3 * n + 2)) = tt.growth * (n * (3 * n + 2)) := by ring
      _ ≤ tt.growth * (3 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ this
      _ = 3 * (tt.growth * (n + 1) ^ 2) := by ring
  have h2 : (3 * n) * (n + tt.labelSize + 1) ≤
      3 * (n + 1) ^ 2 + 3 * (tt.labelSize * (n + 1) ^ 2) := by
    have : n * tt.labelSize ≤ tt.labelSize * (n + 1) ^ 2 := by
      calc n * tt.labelSize = tt.labelSize * n := by ring
        _ ≤ tt.labelSize * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hQ
    have e : (3 * n) * (n + tt.labelSize + 1) = 3 * (n * n + n) + 3 * (n * tt.labelSize) := by ring
    have e2 : n * n + n ≤ (n + 1) ^ 2 := by nlinarith
    omega
  have hS1 : natBitEncoding.size S.1 ≤ n := by omega
  have hT : LT_tokenSize.size S.2.2 ≤ n := by omega
  simp only [monomialMajorant_eval, foldConstant]
  have e1 : (8 * tt.growth + 16 * tt.labelSize + 60) * (n + 1) ^ 2 =
      8 * (tt.growth * (n + 1) ^ 2) + 16 * (tt.labelSize * (n + 1) ^ 2) + 60 * (n + 1) ^ 2 := by
    ring
  rw [e1]
  omega

/-! ## The cap fold -/

/-- Removing a middle segment gives a sublist. -/
theorem take_drop_sublist {α : Type} (l : List α) (i j : ℕ) (h : i ≤ j) :
    (l.take i ++ l.drop j).Sublist l := by
  conv_rhs => rw [← List.take_append_drop i l]
  apply List.Sublist.append (List.Sublist.refl _)
  have : l.drop j = (l.drop i).drop (j - i) := by rw [List.drop_drop]; congr 1; omega
  rw [this]
  exact List.drop_sublist _ _

/-- The growth constant of one cap. -/
def capGrowth : ℕ :=
  16 * (tt.legSize + 1) + 4 * (natBitEncoding.size (tt.edgeCap false) +
    natBitEncoding.size (tt.edgeCap true)) + 40 * natBitEncoding.size 4 + 80

/-- The size of a block of five tokens is bounded by the sizes of its parts. -/
theorem size_block5 (Lw Rw : List (Bool × ℕ)) (k : ℕ) :
    LT_tokenSize.size [(1, Lw.map tt.capLeg), (0, [k]), (4, []), (1, Rw.map tt.capLeg), (4, [])] ≤
      8 * (Lw.length + Rw.length) * (tt.legSize + 1) + 4 * natBitEncoding.size k +
        40 * natBitEncoding.size 4 + 80 := by
  have hL := tt.size_mapCapLeg Lw
  have hR := tt.size_mapCapLeg Rw
  have h1 := size_small (c := 1) (by omega)
  have h0 := size_small (c := 0) (by omega)
  have hk : LN.size [k] = 2 * (natBitEncoding.size k + 1 + 1) := by
    rw [listBitEncoding_size]; rfl
  have he : LN.size ([] : List ℕ) = 2 := by rw [listBitEncoding_size]; rfl
  rw [listBitEncoding_size]
  simp only [listEncodingTokenCount]
  change 2 * (TK.size _ + 1 + (TK.size _ + 1 + (TK.size _ + 1 + (TK.size _ + 1 +
    (TK.size _ + 1 + 1))))) ≤ _
  simp only [size_token, hk, he]
  have m : (Lw.length + Rw.length) * (tt.legSize + 1) =
      Lw.length * (tt.legSize + 1) + Rw.length * (tt.legSize + 1) := by ring
  nlinarith [m]

/-- The size of the state after a cap step is bounded by the previous size plus a constant. -/
theorem capStep_size (C : CapState) (e : ℕ) :
    LN.size (tt.capMicroStep C e).1 ≤ LN.size C.1 ∧
      LB.size (tt.capMicroStep C e).2.1 ≤ LB.size C.2.1 ∧
      (tt.capMicroStep C e).2.1.length ≤ C.2.1.length ∧
      LT_tokenSize.size (tt.capMicroStep C e).2.2.1 ≤ LT_tokenSize.size C.2.2.1 +
        tt.capGrowth * (C.2.1.length + 1) ∧
      LT_tokenSize.size (tt.capMicroStep C e).2.2.2 ≤ LT_tokenSize.size C.2.2.2 + 4 * natBitEncoding.size 4 + 10 := by
  obtain ⟨es, bs, toks, cl⟩ := C
  simp only [capMicroStep]
  set i := es.idxOf e
  refine ⟨listBitEncoding_size_le_of_sublist _ (take_drop_sublist _ _ _ (by omega)),
    listBitEncoding_size_le_of_sublist _ (take_drop_sublist _ _ _ (by omega)),
    by simp; omega, ?_, ?_⟩
  · have hb := tt.size_block5 (bs.take i) (bs.drop (i + 2)) (tt.edgeCap (shoreAt bs i))
    have happ := listBitEncoding_size_append TK toks
      [(1, (bs.take i).map tt.capLeg), (0, [tt.edgeCap (shoreAt bs i)]), (4, []),
        (1, (bs.drop (i + 2)).map tt.capLeg), (4, [])]
    have hlen : (bs.take i).length + (bs.drop (i + 2)).length ≤ bs.length := by simp; omega
    have hm := Nat.mul_le_mul_right (tt.legSize + 1) (Nat.mul_le_mul_left 8 hlen)
    have hc : natBitEncoding.size (tt.edgeCap (shoreAt bs i)) ≤
        natBitEncoding.size (tt.edgeCap false) + natBitEncoding.size (tt.edgeCap true) := by
      cases shoreAt bs i <;> omega
    have hg : tt.capGrowth * (bs.length + 1) ≥ 16 * (bs.length + 1) * (tt.legSize + 1) +
        4 * (natBitEncoding.size (tt.edgeCap false) + natBitEncoding.size (tt.edgeCap true)) +
          40 * natBitEncoding.size 4 + 80 := by
      simp only [capGrowth]; nlinarith
    nlinarith
  · have happ : LT_tokenSize.size ((3, []) :: cl) + 2 = LT_tokenSize.size [((3 : ℕ), ([] : List ℕ))] + LT_tokenSize.size cl :=
      listBitEncoding_size_append TK [(3, [])] cl
    have h3 : LT_tokenSize.size [((3 : ℕ), ([] : List ℕ))] = 2 * (TK.size (3, []) + 1 + 1) := by
      rw [listBitEncoding_size]; rfl
    have h4 : TK.size ((3 : ℕ), ([] : List ℕ)) = 2 * natBitEncoding.size 3 + 1 + 2 := by
      rw [size_token]; rfl
    have h5 := size_small (c := 3) (by omega)
    omega

/-- The size of the cap fold grows at most linearly in the number of caps. -/
theorem capFold_size : ∀ (caps : List ℕ) (C : CapState),
    LN.size (caps.foldl tt.capMicroStep C).1 ≤ LN.size C.1 ∧
      LB.size (caps.foldl tt.capMicroStep C).2.1 ≤ LB.size C.2.1 ∧
      (caps.foldl tt.capMicroStep C).2.1.length ≤ C.2.1.length ∧
      LT_tokenSize.size (caps.foldl tt.capMicroStep C).2.2.1 ≤ LT_tokenSize.size C.2.2.1 +
        caps.length * (tt.capGrowth * (C.2.1.length + 1)) ∧
      LT_tokenSize.size (caps.foldl tt.capMicroStep C).2.2.2 ≤ LT_tokenSize.size C.2.2.2 +
        caps.length * (4 * natBitEncoding.size 4 + 10)
  | [], C => by simp
  | e :: caps, C => by
    obtain ⟨m1, m2, m3, m4, m5⟩ := tt.capStep_size C e
    obtain ⟨i1, i2, i3, i4, i5⟩ := capFold_size caps (tt.capMicroStep C e)
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · have h1 : caps.length * (tt.capGrowth * ((tt.capMicroStep C e).2.1.length + 1)) ≤
          caps.length * (tt.capGrowth * (C.2.1.length + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      have h3 : (caps.length + 1) * (tt.capGrowth * (C.2.1.length + 1)) =
          caps.length * (tt.capGrowth * (C.2.1.length + 1)) + tt.capGrowth * (C.2.1.length + 1) := by
        ring
      omega
    · have h3 : (caps.length + 1) * (4 * natBitEncoding.size 4 + 10) =
          caps.length * (4 * natBitEncoding.size 4 + 10) + (4 * natBitEncoding.size 4 + 10) := by
        ring
      omega

abbrev TokenSize.CS := prodBitEncoding LN (prodBitEncoding LB (prodBitEncoding LT_tokenSize LT_tokenSize))

/-- **The prefix bound of the cap fold.** -/
theorem capStep_prefixBound :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound CS natBitEncoding
      (tt.capStepProgram).run
      (monomialMajorant (4 * tt.capGrowth + 8 * natBitEncoding.size 4 + 40) 2) := by
  intro C entries consumed remaining hsplit
  change CS.size (consumed.foldl tt.capMicroStep C) ≤ _
  obtain ⟨f1, f0, f2, f3, f4⟩ := tt.capFold_size consumed C
  set n := (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding CS natBitEncoding).size
    (C, entries) with hn
  have hin : n = 2 * CS.size C + 1 + (listBitEncoding natBitEncoding).size entries := by
    rw [hn]
    exact prodBitEncoding_size _ _ _
  have hC : CS.size C = 2 * LN.size C.1 + 1 + (2 * LB.size C.2.1 + 1 +
      (2 * LT_tokenSize.size C.2.2.1 + 1 + LT_tokenSize.size C.2.2.2)) := by
    rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size]
  have hC' : CS.size (consumed.foldl tt.capMicroStep C) =
      2 * LN.size (consumed.foldl tt.capMicroStep C).1 + 1 +
        (2 * LB.size (consumed.foldl tt.capMicroStep C).2.1 + 1 +
          (2 * LT_tokenSize.size (consumed.foldl tt.capMicroStep C).2.2.1 + 1 +
            LT_tokenSize.size (consumed.foldl tt.capMicroStep C).2.2.2)) := by
    rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size]
  have hlen : consumed.length ≤ (listBitEncoding natBitEncoding).size entries := by
    have := length_le_listBitEncodingSize natBitEncoding entries
    have hl : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hbl : C.2.1.length ≤ LB.size C.2.1 := length_le_listBitEncodingSize LBL C.2.1
  rw [hC']
  have hbs : C.2.1.length ≤ n := by omega
  have hk : consumed.length ≤ n := by omega
  have hm : consumed.length * (tt.capGrowth * (C.2.1.length + 1)) ≤ n * (tt.capGrowth * (n + 1)) :=
    Nat.mul_le_mul hk (Nat.mul_le_mul_left _ (by omega))
  have hm2 : consumed.length * (4 * natBitEncoding.size 4 + 10) ≤
      n * (4 * natBitEncoding.size 4 + 10) := Nat.mul_le_mul_right _ hk
  simp only [monomialMajorant_eval]
  nlinarith

end TokenTable

end SymPlGH.Evaluation.Odd.Record
