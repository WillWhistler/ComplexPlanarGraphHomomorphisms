module

public import SymPlGH.Paper.Section14RecordProgramBits

/-!
# The bits of a record by its fields (proof of Lemma 14.23)

The encoding `recordData` of a record by its fields has at most `K t (b + 1)` bits for a fixed constant `K`, the
number `t` of tokens of the record (`Record.tokens`) and the number `b` of bits of the largest of them
(`recordData_size_le`). Each encoding of a part is bounded against the token code of the same part (`BitsFit`): a pair
by the sum, a list by its length and its members, a tree by its tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **An encoding fits a token code** with the constant `K`: for every bound `N ≥ 4` on the tokens of a value, the
code is not empty and the value has at most `K` times the tokens times `Nat.size N + 1` bits. -/
def BitsFit {α : Type} (e : BitEncoding α) (f : α → List ℕ) (K : ℕ) : Prop :=
  ∀ (N : ℕ) (a : α), 4 ≤ N → (∀ t ∈ f a, t ≤ N) → 1 ≤ (f a).length ∧ e.size a ≤ K * (f a).length * (Nat.size N + 1)

theorem BitsFit.mono {α : Type} {e : BitEncoding α} {f : α → List ℕ} {K K' : ℕ} (h : BitsFit e f K) (hK : K ≤ K') :
    BitsFit e f K' := by
  intro N a hN ht
  obtain ⟨h1, h2⟩ := h N a hN ht
  exact ⟨h1, h2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK))⟩

theorem BitsFit.comp {α β : Type} {e : BitEncoding β} {f : β → List ℕ} {K : ℕ} (h : BitsFit e f K) (g : α → β)
    (hg : Function.Injective g) : BitsFit (injBits e g hg) (f ∘ g) K :=
  fun N a hN ht => h N (g a) hN ht

theorem fits_nat : BitsFit NB natCode 1 := by
  intro N a _ ht
  refine ⟨by simp, ?_⟩
  rw [natBitEncoding_size_eq_natSize]
  have := Nat.size_le_size (ht a (by simp [natCode]))
  simp only [natCode_length]; omega

theorem fits_bool : BitsFit BB boolCode 1 := by
  intro N a _ _
  refine ⟨by simp, ?_⟩
  simp

theorem fits_opt {α : Type} {e : BitEncoding α} {f : α → List ℕ} {K : ℕ} (h : BitsFit e f K) :
    BitsFit (optionBitEncoding e) (optCode f) (K + 1) := by
  intro N o hN ht
  rcases o with _ | a
  · refine ⟨by simp [optCode], ?_⟩
    simp only [optionBitEncoding_size_none, optCode, List.length_cons, List.length_nil]
    nlinarith
  · obtain ⟨h1, h2⟩ := h N a hN fun t hmem => ht t (by simp [optCode, hmem])
    refine ⟨by simp [optCode], ?_⟩
    simp only [optionBitEncoding_size_some, optCode, List.length_cons]
    nlinarith

theorem fits_pair {α β : Type} {e₁ : BitEncoding α} {e₂ : BitEncoding β} {f₁ : α → List ℕ} {f₂ : β → List ℕ}
    {K₁ K₂ : ℕ} (h₁ : BitsFit e₁ f₁ K₁) (h₂ : BitsFit e₂ f₂ K₂) :
    BitsFit (prodBitEncoding e₁ e₂) (pairCode f₁ f₂) (2 * (K₁ + K₂) + 1) := by
  intro N p hN ht
  obtain ⟨a1, a2⟩ := h₁ N p.1 hN fun t hmem => ht t (by simp [pairCode, hmem])
  obtain ⟨b1, b2⟩ := h₂ N p.2 hN fun t hmem => ht t (by simp [pairCode, hmem])
  refine ⟨by simp only [pairCode_length]; omega, ?_⟩
  rw [prodBitEncoding_size, pairCode_length]
  have hB : 1 ≤ Nat.size N + 1 := Nat.le_add_left 1 _
  have c1 : K₁ * (f₁ p.1).length * (Nat.size N + 1) + K₂ * (f₂ p.2).length * (Nat.size N + 1) ≤
      (K₁ + K₂) * ((f₁ p.1).length + (f₂ p.2).length) * (Nat.size N + 1) := by
    have : K₁ * (f₁ p.1).length + K₂ * (f₂ p.2).length ≤ (K₁ + K₂) * ((f₁ p.1).length + (f₂ p.2).length) := by
      nlinarith
    calc _ = (K₁ * (f₁ p.1).length + K₂ * (f₂ p.2).length) * (Nat.size N + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have c3 : 1 ≤ ((f₁ p.1).length + (f₂ p.2).length) * (Nat.size N + 1) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have e : (2 * (K₁ + K₂) + 1) * ((f₁ p.1).length + (f₂ p.2).length) * (Nat.size N + 1) =
      2 * ((K₁ + K₂) * ((f₁ p.1).length + (f₂ p.2).length) * (Nat.size N + 1)) +
        ((f₁ p.1).length + (f₂ p.2).length) * (Nat.size N + 1) := by ring
  linarith

theorem fits_list {α : Type} {e : BitEncoding α} {f : α → List ℕ} {K : ℕ} (h : BitsFit e f K) :
    BitsFit (listBitEncoding e) (listCode f) (2 * K + 4) := by
  intro N l hN ht
  refine ⟨by simp [listCode], ?_⟩
  set B := Nat.size N + 1
  have hB : 1 ≤ B := Nat.le_add_left 1 _
  -- the tokens of the list
  have key : ∀ l : List α, (∀ a ∈ l, ∀ t ∈ f a, t ≤ N) →
      listEncodingTokenCount e l ≤ K * (l.flatMap f).length * B + l.length + 1 ∧ l.length ≤ (l.flatMap f).length := by
    intro l
    induction l with
    | nil => intro _; simp [listEncodingTokenCount]
    | cons a l ih =>
        intro hl
        obtain ⟨i1, i2⟩ := ih fun b hb => hl b (by simp [hb])
        obtain ⟨a1, a2⟩ := h N a hN (hl a (by simp))
        simp only [listEncodingTokenCount, List.flatMap_cons, List.length_append, List.length_cons]
        refine ⟨?_, by omega⟩
        have : K * ((f a).length + (l.flatMap f).length) * B = K * (f a).length * B + K * (l.flatMap f).length * B := by
          ring
        rw [this]
        have a2' : e.size a ≤ K * (f a).length * B := a2
        omega
  have hl : ∀ a ∈ l, ∀ t ∈ f a, t ≤ N := fun a ha t htm =>
    ht t (by simp only [listCode, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨a, ha, htm⟩)
  obtain ⟨k1, k2⟩ := key l hl
  rw [listBitEncoding_size]
  simp only [listCode, List.length_cons]
  set s := (l.flatMap f).length
  have : (2 * K + 4) * (s + 1) * B = 2 * (K * s * B) + 2 * K * B + 4 * (s * B) + 4 * B := by ring
  rw [this]
  have : s ≤ s * B := Nat.le_mul_of_pos_right _ hB
  omega

/-- A tree fits its tokens. -/
theorem fits_rtree : BitsFit rtreeBits RTree.code 4 := by
  intro N t _ ht
  have hlen : 1 ≤ t.code.length := by
    cases t with
    | equality cs => simp [RTree.code]
    | crossing _ _ _ _ => simp [RTree.code]
    | readout _ _ _ _ => simp [RTree.code]
    | corner _ => simp [RTree.code]
  refine ⟨hlen, ?_⟩
  show LNB.size t.code ≤ _
  have := listBitEncoding_size_le natBitEncoding t.code (Nat.size N) fun a ha => by
    rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le_size (ht a ha)
  change LNB.size t.code ≤ _ at this
  nlinarith

/-- A node of the program fits its tokens. -/
theorem fits_wordNode : BitsFit wordNodeBits wordNodeCode 5 := by
  intro N w hN ht
  refine ⟨by simp [wordNodeCode_length], ?_⟩
  rw [wordNodeCode_length]
  have hsz : ∀ m, m ≤ N → NB.size m ≤ Nat.size N := fun m hm => by
    rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le_size hm
  have hall : (SymPlGH.Record.Direct.wordNodeCode w).1 ≤ N ∧ (SymPlGH.Record.Direct.wordNodeCode w).2.1 ≤ N ∧
      (SymPlGH.Record.Direct.wordNodeCode w).2.2 ≤ N := by
    rcases w with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
      simp only [wordNodeCode, wordNodeFields, Function.comp_apply, pairCode, natCode, List.cons_append,
        List.nil_append, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at ht <;>
      simp only [SymPlGH.Record.Direct.wordNodeCode] <;> omega
  change (prodBitEncoding NB (prodBitEncoding NB NB)).size (SymPlGH.Record.Direct.wordNodeCode w) ≤ _
  simp only [prodBitEncoding_size]
  have := hsz _ hall.1; have := hsz _ hall.2.1; have := hsz _ hall.2.2
  omega

/-- **The fields of a record fit its tokens**, with some constant. -/
theorem exists_fits_record : ∃ K, BitsFit recordData Record.tokens K := by
  have n := fits_nat
  have b := fits_bool
  have t := fits_rtree
  have dart : BitsFit dartBits DartCode.code _ :=
    (fits_pair n (fits_pair (fits_list n) (fits_pair (fits_list n) (fits_pair (fits_list b)
      (fits_pair (fits_list b) (fits_list n)))))).comp
      DartCode.toFields DartCode.toFields_injective
  have item : BitsFit ritemBits RItem.code _ :=
    (fits_pair n (fits_pair (fits_opt b) n)).comp RItem.toFields RItem.toFields_injective
  have form : BitsFit bvformBits BVForm.code _ :=
    (fits_pair n (fits_pair (fits_opt n) (fits_pair (fits_opt n) n))).comp BVForm.toFields
      BVForm.toFields_injective
  have enode : BitsFit enodeBits ENode.code _ :=
    (fits_pair n (fits_pair (fits_list n) (fits_pair (fits_list n) (fits_pair (fits_list n) (fits_opt t))))).comp
      ENode.fields ENode.fields_injective
  have rec_ := (fits_pair dart (fits_pair (fits_list (fits_pair n t)) (fits_pair
    (fits_list (fits_pair n (fits_list (fits_pair b t)))) (fits_pair (fits_list (fits_pair (fits_list n)
      (fits_pair (fits_list (fits_list item)) n))) (fits_pair (fits_list fits_wordNode) (fits_pair (fits_list enode)
        (fits_pair (fits_list form) n))))))).comp Record.fields Record.fields_injective
  exact ⟨_, rec_⟩

/-- **The bits of a record**: at most `K t (b + 1)` for its `t` tokens, each at most `N ≥ 4`, of `b` bits. -/
theorem recordData_size_le : ∃ K, ∀ (r : Record) (N : ℕ), 4 ≤ N → (∀ t ∈ r.tokens, t ≤ N) →
    recordData.size r ≤ K * r.tokens.length * (Nat.size N + 1) := by
  obtain ⟨K, hK⟩ := exists_fits_record
  exact ⟨K, fun r N hN ht => (hK N r hN ht).2⟩

end SymPlGH.Paper.Section14Record
