module

public import SymPlGH.Paper.Section14RecordProgramSize

/-!
# The bits of a record bound its width and its numbers (proof of Lemma 14.23)

The encoding `recordData` of a record by its fields has at least as many bits as the record has tokens, less one
(`tokens_length_le_size`), and every token is below two to the power of the bits (`token_lt_two_pow_size`): each
encoding of a part is bounded below by the token code of the same part (`BitsBelow`). The width of a record is at most
its number of tokens (`width_le_tokens_length`), so at most its bits and one (`width_le_size`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **An encoding bounds a token code from above**: the code has at most the bits and one tokens, each below two to
the power of the bits. -/
def BitsBelow {α : Type} (e : BitEncoding α) (f : α → List ℕ) : Prop :=
  ∀ a : α, (f a).length ≤ e.size a + 1 ∧ ∀ t ∈ f a, t < 2 ^ e.size a

theorem BitsBelow.comp {α β : Type} {e : BitEncoding β} {f : β → List ℕ} (h : BitsBelow e f) (g : α → β)
    (hg : Function.Injective g) : BitsBelow (injBits e g hg) (f ∘ g) :=
  fun a => h (g a)

theorem lt_two_pow_of_le {t s s' : ℕ} (h : t < 2 ^ s) (hs : s ≤ s') : t < 2 ^ s' :=
  h.trans_le (Nat.pow_le_pow_right (by norm_num) hs)

theorem below_nat : BitsBelow NB natCode := by
  intro a
  refine ⟨by simp [natCode], fun t ht => ?_⟩
  simp only [natCode, List.mem_singleton] at ht
  subst ht
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.lt_size_self t

theorem below_bool : BitsBelow BB boolCode := by
  intro a
  refine ⟨by simp [boolCode], fun t ht => ?_⟩
  simp only [boolCode, List.mem_singleton] at ht
  subst ht
  rw [boolBitEncoding_size]
  cases a <;> decide

theorem below_opt {α : Type} {e : BitEncoding α} {f : α → List ℕ} (h : BitsBelow e f) :
    BitsBelow (optionBitEncoding e) (optCode f) := by
  intro o
  rcases o with _ | a
  · refine ⟨by simp [optCode], fun t ht => ?_⟩
    simp only [optCode, List.mem_singleton] at ht
    subst ht
    simp
  · obtain ⟨h1, h2⟩ := h a
    refine ⟨by simp only [optCode, List.length_cons, optionBitEncoding_size_some]; omega, fun t ht => ?_⟩
    rw [optionBitEncoding_size_some]
    simp only [optCode, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact Nat.one_lt_two_pow (by omega)
    · exact lt_two_pow_of_le (h2 t ht) (by omega)

theorem below_pair {α β : Type} {e₁ : BitEncoding α} {e₂ : BitEncoding β} {f₁ : α → List ℕ} {f₂ : β → List ℕ}
    (h₁ : BitsBelow e₁ f₁) (h₂ : BitsBelow e₂ f₂) : BitsBelow (prodBitEncoding e₁ e₂) (pairCode f₁ f₂) := by
  intro p
  obtain ⟨a1, a2⟩ := h₁ p.1
  obtain ⟨b1, b2⟩ := h₂ p.2
  rw [prodBitEncoding_size, pairCode_length]
  refine ⟨by omega, fun t ht => ?_⟩
  simp only [pairCode, List.mem_append] at ht
  rcases ht with ht | ht
  · exact lt_two_pow_of_le (a2 t ht) (by omega)
  · exact lt_two_pow_of_le (b2 t ht) (by omega)

theorem below_list {α : Type} {e : BitEncoding α} {f : α → List ℕ} (h : BitsBelow e f) :
    BitsBelow (listBitEncoding e) (listCode f) := by
  intro l
  have key : ∀ l : List α, (l.flatMap f).length + 1 ≤ listEncodingTokenCount e l ∧
      l.length + 1 ≤ listEncodingTokenCount e l ∧ ∀ a ∈ l, e.size a < listEncodingTokenCount e l := by
    intro l
    induction l with
    | nil => simp [listEncodingTokenCount]
    | cons a l ih =>
        obtain ⟨i1, i2, i3⟩ := ih
        obtain ⟨h1, -⟩ := h a
        simp only [listEncodingTokenCount, List.flatMap_cons, List.length_append, List.length_cons,
          List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, by omega, by omega, fun b hb => by have := i3 b hb; omega⟩
  obtain ⟨k1, k2, k3⟩ := key l
  rw [listBitEncoding_size]
  refine ⟨by simp only [listCode, List.length_cons]; omega, fun t ht => ?_⟩
  simp only [listCode, List.mem_cons, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨a, ha, ht⟩
  · exact lt_two_pow_of_le (Nat.lt_two_pow_self (n := l.length)) (by omega)
  · exact lt_two_pow_of_le ((h a).2 t ht) (by have := k3 a ha; omega)

theorem below_rtree : BitsBelow rtreeBits RTree.code := by
  intro t
  show t.code.length ≤ LNB.size t.code + 1 ∧ ∀ x ∈ t.code, x < 2 ^ LNB.size t.code
  have key : ∀ l : List ℕ, l.length + 1 ≤ listEncodingTokenCount natBitEncoding l ∧
      ∀ x ∈ l, natBitEncoding.size x < listEncodingTokenCount natBitEncoding l := by
    intro l
    induction l with
    | nil => simp [listEncodingTokenCount]
    | cons a l ih =>
        obtain ⟨i1, i2⟩ := ih
        simp only [listEncodingTokenCount, List.length_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, by omega, fun b hb => by have := i2 b hb; omega⟩
  obtain ⟨k1, k2⟩ := key t.code
  rw [listBitEncoding_size]
  refine ⟨by omega, fun x hx => ?_⟩
  have := k2 x hx
  rw [natBitEncoding_size_eq_natSize] at this
  exact lt_two_pow_of_le (Nat.lt_size_self x) (by omega)

theorem below_wordNode : BitsBelow wordNodeBits wordNodeCode := by
  intro w
  refine ⟨?_, ?_⟩
  · rw [wordNodeCode_length]
    change 3 ≤ (prodBitEncoding NB (prodBitEncoding NB NB)).size (SymPlGH.Record.Direct.wordNodeCode w) + 1
    simp only [prodBitEncoding_size]
    omega
  · intro t ht
    change t < 2 ^ (prodBitEncoding NB (prodBitEncoding NB NB)).size (SymPlGH.Record.Direct.wordNodeCode w)
    simp only [prodBitEncoding_size, natBitEncoding_size_eq_natSize]
    have hs : ∀ m, m < 2 ^ Nat.size m := Nat.lt_size_self
    have hsz : ∀ m, Nat.size m ≤ m := fun m => Nat.size_le.2 Nat.lt_two_pow_self
    have hp : ∀ m, 0 < m → 0 < Nat.size m := fun m hm => Nat.size_pos.2 hm
    rcases w with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
      simp only [wordNodeCode, wordNodeFields, Function.comp_apply, pairCode, natCode, List.cons_append,
        List.nil_append, List.mem_cons, List.mem_nil_iff, or_false, Bool.toNat_false, Bool.toNat_true] at ht <;>
      simp only [SymPlGH.Record.Direct.wordNodeCode]
    · rcases ht with rfl | rfl | rfl <;> simp
    · have h1 := hp 1 (by norm_num)
      rcases ht with rfl | rfl | rfl
      · exact lt_two_pow_of_le (hs 1) (by omega)
      · exact lt_two_pow_of_le (hs t) (by omega)
      · exact Nat.two_pow_pos _
    · have h1 := hp 2 (by norm_num)
      rcases ht with rfl | rfl | rfl
      · exact lt_two_pow_of_le (hs 1) (by have := hsz 1; omega)
      · exact lt_two_pow_of_le (hs t) (by omega)
      · exact lt_two_pow_of_le (hs 1) (by have := hsz 1; omega)
    · have h1 := hp 3 (by norm_num)
      rcases ht with rfl | rfl | rfl
      · exact lt_two_pow_of_le (hs 2) (by have := hsz 2; have := hsz 3; omega)
      · exact lt_two_pow_of_le (hs t) (by omega)
      · exact lt_two_pow_of_le (hs t) (by omega)
    · have h1 := hp 4 (by norm_num)
      rcases ht with rfl | rfl | rfl
      · exact lt_two_pow_of_le (hs 3) (by have := hsz 3; have := hsz 4; omega)
      · exact lt_two_pow_of_le (hs t) (by omega)
      · exact Nat.two_pow_pos _

/-- **The bits of a record bound its tokens.** -/
theorem below_record : BitsBelow recordData Record.tokens := by
  have n := below_nat
  have b := below_bool
  have t := below_rtree
  have dart : BitsBelow dartBits DartCode.code :=
    (below_pair n (below_pair (below_list n) (below_pair (below_list n) (below_pair (below_list b)
      (below_pair (below_list b) (below_list n)))))).comp DartCode.toFields DartCode.toFields_injective
  have item : BitsBelow ritemBits RItem.code :=
    (below_pair n (below_pair (below_opt b) n)).comp RItem.toFields RItem.toFields_injective
  have form : BitsBelow bvformBits BVForm.code :=
    (below_pair n (below_pair (below_opt n) (below_pair (below_opt n) n))).comp BVForm.toFields
      BVForm.toFields_injective
  have enode : BitsBelow enodeBits ENode.code :=
    (below_pair n (below_pair (below_list n) (below_pair (below_list n) (below_pair (below_list n)
      (below_opt t))))).comp ENode.fields ENode.fields_injective
  exact (below_pair dart (below_pair (below_list (below_pair n t)) (below_pair
    (below_list (below_pair n (below_list (below_pair b t)))) (below_pair (below_list (below_pair (below_list n)
      (below_pair (below_list (below_list item)) n))) (below_pair (below_list below_wordNode) (below_pair
        (below_list enode) (below_pair (below_list form) n))))))).comp Record.fields Record.fields_injective

theorem tokens_length_le_size (r : Record) : r.tokens.length ≤ recordData.size r + 1 := (below_record r).1

theorem token_lt_two_pow_size (r : Record) : ∀ t ∈ r.tokens, t < 2 ^ recordData.size r := (below_record r).2

/-! ## The width of a record and its tokens -/

theorem length_listCode {α : Type} (f : α → List ℕ) (l : List α) :
    (listCode f l).length = 1 + (l.map fun a => (f a).length).sum := by
  simp [listCode, List.length_flatMap]; omega

theorem sum_map_le_sum_map' {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have := h a (by simp)
      have := ih fun b hb => h b (by simp [hb])
      simp only [List.map_cons, List.sum_cons]; omega

theorem sum_map_add'' {α : Type} (l : List α) (f g : α → ℕ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

mutual
theorem RTree.nodes_le_code_length : ∀ t : RTree, t.nodes ≤ t.code.length
  | .equality cs => by have := RForest.nodes_le_code_length cs; simp [RTree.nodes, RTree.code]; omega
  | .crossing _ _ _ c => by have := RTree.nodes_le_code_length c; simp [RTree.nodes, RTree.code]; omega
  | .readout _ _ _ _ => by simp [RTree.nodes, RTree.code]
  | .corner _ => by simp [RTree.nodes, RTree.code]

theorem RForest.nodes_le_code_length : ∀ cs : RForest, cs.nodes ≤ cs.code.length
  | .nil => by simp [RForest.nodes, RForest.code]
  | .cons t rest => by
      have := RTree.nodes_le_code_length t
      have := RForest.nodes_le_code_length rest
      simp [RForest.nodes, RForest.code]; omega
end

theorem ENode.width_lt_code_length (e : ENode) : e.width + 1 ≤ e.code.length := by
  cases e with
  | detached t w =>
      have := RTree.nodes_le_code_length t
      simp [ENode.width, ENode.code, enodeFieldsCode, ENode.fields, pairCode, listCode, optCode, natCode]; omega
  | _ => simp [ENode.width, ENode.code, enodeFieldsCode, ENode.fields, pairCode, listCode, optCode, natCode] <;> omega

/-- **The width of a record is at most its number of tokens.** -/
theorem width_le_tokens_length (r : Record) : r.width ≤ r.tokens.length := by
  have hg := r.graph.code_length
  have hv : r.vertexTrees.length + (r.vertexTrees.map fun v => v.2.nodes).sum ≤
      (listCode (pairCode natCode RTree.code) r.vertexTrees).length := by
    rw [length_listCode]
    have := sum_map_le_sum_map' r.vertexTrees (fun v => 1 + v.2.nodes)
      (fun v => (pairCode natCode RTree.code v).length) fun v _ => by
        have := RTree.nodes_le_code_length v.2; simp [pairCode, natCode]; omega
    rw [sum_map_add''] at this
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
    omega
  have hs : r.stretches.length + r.hangingTrees + (r.stretches.map fun s => (s.2.map fun t => t.2.nodes).sum).sum ≤
      (listCode (pairCode natCode (listCode (pairCode boolCode RTree.code))) r.stretches).length := by
    rw [length_listCode]
    have := sum_map_le_sum_map' r.stretches (fun s => 1 + (s.2.length + (s.2.map fun t => t.2.nodes).sum))
      (fun s => (pairCode natCode (listCode (pairCode boolCode RTree.code)) s).length) fun s _ => by
        rw [pairCode_length, length_listCode]
        have := sum_map_le_sum_map' s.2 (fun t => 1 + t.2.nodes) (fun t => (pairCode boolCode RTree.code t).length)
          fun t _ => by have := RTree.nodes_le_code_length t.2; simp [pairCode, boolCode]; omega
        rw [sum_map_add''] at this
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
        simp only [natCode, List.length_singleton]; omega
    rw [sum_map_add'', sum_map_add''] at this
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
    simp only [Record.hangingTrees]
    omega
  have hf : r.faces.length + r.faceDarts + r.faceEntries + r.items ≤
      (listCode (pairCode (listCode natCode) (pairCode (listCode (listCode RItem.code)) natCode)) r.faces).length := by
    rw [length_listCode]
    have := sum_map_le_sum_map' r.faces (fun f => 1 + (f.1.length + (f.2.1.length + f.2.1.flatten.length)))
      (fun f => (pairCode (listCode natCode) (pairCode (listCode (listCode RItem.code)) natCode) f).length)
      fun f _ => by
        rw [pairCode_length, pairCode_length, length_listCode, length_listCode]
        have h1 : (f.1.map fun _ => 1).sum = f.1.length := by simp
        have h2 := sum_map_le_sum_map' f.2.1 (fun its => 1 + its.length) (fun its => (listCode RItem.code its).length)
          fun its _ => by
            rw [length_listCode]
            have := sum_map_le_sum_map' its (fun _ => 1) (fun i => (RItem.code i).length) fun i _ => by
              simp [RItem.code, pairCode, natCode]
            simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
            omega
        rw [sum_map_add''] at h2
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h2
        rw [List.length_flatten]
        simp only [natCode, List.length_singleton]
        omega
    rw [sum_map_add'', sum_map_add'', sum_map_add''] at this
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
    simp only [Record.faceDarts, Record.faceEntries, Record.items]
    omega
  have hp : r.programNodes ≤ (listCode wordNodeCode r.program).length := by
    rw [length_listCode]
    simp only [wordNodeCode_length, List.map_const', List.sum_replicate, smul_eq_mul, Record.programNodes]
    omega
  have he : r.exprNodes + r.exprWidth ≤ (listCode ENode.code r.exprs).length := by
    rw [length_listCode]
    have := sum_map_le_sum_map' r.exprs (fun e => 1 + e.width) (fun e => e.code.length) fun e _ => by
      have := e.width_lt_code_length; omega
    rw [sum_map_add''] at this
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
    simp only [Record.exprNodes, Record.exprWidth]
    omega
  have hb : r.forms.length ≤ (listCode BVForm.code r.forms).length := by
    rw [length_listCode]
    have := sum_map_le_sum_map' r.forms (fun _ => 1) (fun b => b.code.length) fun b _ => by
      simp [BVForm.code, pairCode, natCode]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
    omega
  simp only [Record.tokens, Record.fields, recordFieldsCode, pairCode_length, natCode_length]
  simp only [Record.width, Record.treeNodes]
  omega

/-- **The width of a record is at most its bits and one.** -/
theorem width_le_size (r : Record) : r.width ≤ 1 * (recordData.size r + 1) := by
  have := width_le_tokens_length r
  have := tokens_length_le_size r
  omega

end SymPlGH.Paper.Section14Record
