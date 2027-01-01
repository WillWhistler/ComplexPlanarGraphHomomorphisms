module

public import SymPlGH.Decision.Even.Exist.CertFrameOK
public import SymPlGH.Decision.Even.Bound.RawSize

/-!
# The numbers of the frame of an even certificate

Section 42 (with the bounded lists, all multiplicities in the decompositions are at most the dimension being
decomposed, and the passage, transport, product, vacuum and decoder tables are indexed by this very alphabet,
so every search over shapes is bounded) and Theorem 45.2.

The numbers of a frame of an even certificate (`Exist.CertFrame`) are at most `M` (`FrameSize F M`) when its counts,
the dimensions of its names and letters, the numbers of its blocks, the lengths and entries of its paths, the field
pairs of its vertex coupons and the numbers of terms of its generators are at most `M`. At a well-formed frame
(`CertFrame.FrameOK`) every index read from the frame is then at most `M`, every word of the certificate has at
most `2M + 3` letters of dimension at most `M`, so every dimension and size of a slot is at most
`wordBound M = M^(2M+3)` (`wd_le`, `szOf_le`), and the certificate has at most `slotBound M` slots
(`length_slotNames`), so every slot index is at most `slotBound M` (`pos_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Cert SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH.Decision.Branch

/-- **The numbers of a frame are at most `M`** (Section 42): the colours, the replica base and the grades, the
names and the letters with their dimensions, the currents, products and transports, the vertex coupons and their
field pairs, the blocks, the lengths and entry indices of the paths, the generators and their terms. -/
structure FrameSize (F : CertFrame) (M : ℕ) : Prop where
  one_le : 1 ≤ M
  q : F.q ≤ M
  q₀ : F.q₀ ≤ M
  N : F.N ≤ M
  nN : F.nN ≤ M
  ndim : ∀ i < F.nN, F.ndim i ≤ M
  nL : F.nL ≤ M
  ldim : ∀ x < F.nL, F.ldim x ≤ M
  nC : F.nC ≤ M
  nP : F.nP ≤ M
  nT : F.nT ≤ M
  nV : ∀ sh, F.nV sh ≤ M
  pair : ∀ sh, ∀ n < F.nV sh, (F.vn sh n).2.1 ≤ M
  bm : ∀ c ≤ F.nrem, ∀ l < F.nrem, F.bm c l ≤ M
  pathLen : ∀ k ≤ F.nN, (F.path k).length ≤ M
  pathIdx : ∀ k ≤ F.nN, ∀ a ∈ F.path k, a.2 ≤ M
  nG : F.nG ≤ M
  terms : ∀ g < F.nG, (F.gen g).2.length ≤ M

/-- The bound of the dimensions of the words and of the sizes of the slots: `M^(2M+3)`. -/
def wordBound (M : ℕ) : ℕ := M ^ (2 * M + 3)

/-- The bound of the number of slots. -/
def slotBound (M : ℕ) : ℕ := (12 * M + 2) * wordBound M + 9 * M ^ 3 + 4 * M ^ 2 + 40 * M + 20

/-! ### Lists -/

/-- If each `f a` for `a ∈ l` has length at most `m`, then `l.flatMap f` has length at most
    `l.length * m`. -/
theorem flatMap_length_le {α β : Type*} {l : List α} {f : α → List β} {m : ℕ} (h : ∀ a ∈ l, (f a).length ≤ m) :
    (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    omega

/-- A product of naturals each at most `m` is at most `m` to the length. -/
theorem prod_le_pow {l : List ℕ} {m : ℕ} (h : ∀ a ∈ l, a ≤ m) : l.prod ≤ m ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-! ### Words of a frame -/

/-- The vacuum word has at most one letter. -/
theorem length_vacWord (v : NFVac) : (vacWord v).length ≤ 1 := by
  cases v <;> simp [vacWord]

/-- The word of a normal form term has length at most two. -/
theorem length_termWord (t : NFTerm) : (termWord t).length ≤ 2 := by
  unfold termWord
  rw [List.length_append]
  have := length_vacWord t.2.1
  have := length_vacWord t.2.2
  omega

section Frame

variable (F : CertFrame)

/-- The join word of the frame has length three. -/
theorem length_jnW (sh : Bool) (j : ℕ) : (F.jnW sh j).length = 3 := rfl

/-- The vertex word of the frame has length two. -/
theorem length_vnW (sh : Bool) (n : ℕ) : (F.vnW sh n).length = 2 := rfl

/-- The edge word of the frame has length two. -/
theorem length_edgeW : F.edgeW.length = 2 := rfl

/-- The facts carried by a slot name of the frame: the dimension of a unit column is listed, and the generator of a
column or a map is one of the frame. -/
def SlotFacts : SlotName → Prop
  | .unit d _ => d ∈ F.unitDims
  | .genCol g => g < F.nG
  | .genJ g _ => g < F.nG
  | _ => True

/-- Every listed slot name of the frame satisfies the slot facts. -/
theorem slotFacts_of_mem {n : SlotName} (hn : n ∈ F.slotNames) : SlotFacts F n := by
  simp only [CertFrame.slotNames, List.mem_append] at hn
  rcases hn with ((((((((((hn | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn
  · simp only [CertFrame.namesBase, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · obtain ⟨x, -, hn⟩ := List.mem_flatMap.1 hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · obtain ⟨d, hd, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
    exact hd
  · obtain ⟨i, -, hn⟩ := List.mem_flatMap.1 hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> trivial
  · obtain ⟨sh, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨j, -, hn⟩ := List.mem_flatMap.1 hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> trivial
  · obtain ⟨sh, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨j, -, hn⟩ := List.mem_flatMap.1 hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> trivial
  · obtain ⟨p, -, hn⟩ := List.mem_flatMap.1 hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> trivial
  · obtain ⟨t, -, hn⟩ := List.mem_flatMap.1 hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> trivial
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hn
    trivial
  · obtain ⟨c, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨l, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hn
    trivial
  · obtain ⟨g, hg, hn⟩ := List.mem_flatMap.1 hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact List.mem_range.1 hg
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hn
      exact List.mem_range.1 hg
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hn
    trivial

/-- The kind of each shore role is at most one. -/
theorem pRoles_kind (sh : Bool) : F.pRoles.kind F.lay₀ sh ≤ 1 := by
  cases sh <;> simp [PRoles.kind, CertFrame.pRoles, pieceRoles, CertFrame.lay₀, EvenLayout.mk]

/-- The remainder of each letter role is at most the number of remainders. -/
theorem pRoles_rem_le (a : Letter) : F.pRoles.rem a ≤ F.nrem := by
  by_cases ha : a.1 < F.nL
  · obtain ⟨x, b⟩ := a
    rw [CertFrame.pRoles_rem F ha, pieceRem, CertFrame.nrem]
    simp only at ha
    split_ifs <;> omega
  · have e : (((List.range F.nL).map fun x => (pieceRem F.nN (x, false), pieceRem F.nN (x, true))).getD a.1
        (0, 0)) = (0, 0) := List.getD_eq_default _ _ (by simpa using ha)
    unfold PRoles.rem
    change (if a.2 then (((List.range F.nL).map fun x => (pieceRem F.nN (x, false),
      pieceRem F.nN (x, true))).getD a.1 (0, 0)).2 else (((List.range F.nL).map fun x =>
        (pieceRem F.nN (x, false), pieceRem F.nN (x, true))).getD a.1 (0, 0)).1) ≤ F.nrem
    rw [e]
    split_ifs <;> exact Nat.zero_le _

/-- The remainder of every piece letter is below the number of remainders. -/
theorem pieceRem_lt_nrem {a : Letter} (ha : a.1 < F.nL) : pieceRem F.nN a < F.nrem := by
  unfold pieceRem CertFrame.nrem
  split_ifs <;> omega

/-- The word of every decomposition entry has length at most one. -/
theorem decWord_length (x : ℕ) : ((F.decs.getD x default).2.2.1).length ≤ 1 := by
  by_cases hx : x < F.decs.length
  · rw [List.getD_eq_getElem _ _ hx]
    rcases F.mem_decs (List.getElem_mem hx) with e | e | ⟨i, -, e⟩ | ⟨sh, n, -, e⟩ <;> rw [e] <;> simp
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

end Frame

namespace FrameSize

section Counts

variable {F : CertFrame} {M : ℕ} (h : FrameSize F M)
include h

/-! ### Counts and dimensions -/

/-- The number of remainders is at most `3M`. -/
theorem nrem_le : F.nrem ≤ 3 * M := by
  unfold CertFrame.nrem; have := h.nN; have := h.nL; omega

/-- The number of decomposition entries is at most `3M + 2`. -/
theorem nDec_le : F.nDec ≤ 3 * M + 2 := by
  unfold CertFrame.nDec; have := h.nC; have := h.nV false; have := h.nV true; omega

/-- The number of tags is at most `7M + 8`. -/
theorem nTag_le : F.nTag ≤ 7 * M + 8 := by
  unfold CertFrame.nTag; have := h.nL; have := h.nDec_le; omega

/-- Every letter dimension of the frame is at most `M`. -/
theorem dimL_le (x : ℕ) : F.dimL x ≤ M := by
  unfold CertFrame.dimL
  split_ifs with hx
  · exact h.ldim x hx
  · exact Nat.zero_le _

/-- Every role dimension of the frame is at most `M`. -/
theorem roles_dim_le (x : ℕ) : F.roles.dim x ≤ M := by
  rw [CertFrame.roles_dim]; exact h.dimL_le x

/-- The dimension of a word is at most `M` to its length. -/
theorem wd_le (W : Word) : F.wd W ≤ M ^ W.length := by
  unfold CertFrame.wd dimsOf
  refine (prod_le_pow fun a ha => ?_).trans (by rw [List.length_map])
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  exact h.dimL_le _

/-- `M^k` with `k ≤ 2 M + 3` is within the word bound. -/
theorem pow_le_wordBound {k : ℕ} (hk : k ≤ 2 * M + 3) : M ^ k ≤ wordBound M :=
  Nat.pow_le_pow_right h.one_le hk

/-- `M` is at most `wordBound M`. -/
theorem le_wordBound : M ≤ wordBound M := by
  have := h.pow_le_wordBound (k := 1) (by omega)
  rwa [pow_one] at this

/-- `wordBound M` is at least one. -/
theorem one_le_wordBound : 1 ≤ wordBound M := h.one_le.trans h.le_wordBound

/-- The dimension of a word of at most `2 M + 3` letters is within the word bound. -/
theorem wd_le_wordBound {W : Word} (hW : W.length ≤ 2 * M + 3) : F.wd W ≤ wordBound M :=
  (h.wd_le W).trans (h.pow_le_wordBound hW)

/-- The role dimension of a word of at most `2 M + 3` letters is within the word bound. -/
theorem wdim_le_wordBound {W : Word} (hW : W.length ≤ 2 * M + 3) : wdim F.roles W ≤ wordBound M := by
  rw [CertFrame.wdim_roles]; exact h.wd_le_wordBound hW

/-- A product of three numbers at most `M` is within the word bound. -/
theorem le_cube {a b c : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) : a * b * c ≤ wordBound M :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (by
    have := h.pow_le_wordBound (k := 3) (by omega); rw [pow_three] at this; simpa [mul_assoc] using this)

/-- A product of two numbers at most `M` is within the word bound. -/
theorem le_square {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) : a * b ≤ wordBound M :=
  (Nat.mul_le_mul ha hb).trans (by
    have := h.pow_le_wordBound (k := 2) (by omega); rwa [pow_two] at this)

/-- Every listed letter dimension is at most `M`. -/
theorem dims_le : ∀ d ∈ F.dims, d ≤ M := by
  intro d hd
  unfold CertFrame.dims at hd
  rcases List.mem_append.1 hd with hd | hd
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
    exact h.ndim i (List.mem_range.1 hi)
  · obtain ⟨x, hx, hd⟩ := List.mem_flatMap.1 hd
    rw [List.eq_of_mem_replicate hd]
    exact h.ldim x (List.mem_range.1 hx)

/-- Every letter dimension of the frame is at most `M`. -/
theorem cdimF_le (c : ℕ) : F.cdimF c ≤ M := by
  unfold CertFrame.cdimF
  split_ifs
  · exact h.one_le
  · by_cases hc : c - 1 < F.dims.length
    · rw [List.getD_eq_getElem _ _ hc]
      exact h.dims_le _ (List.getElem_mem hc)
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _

/-- Every path word of the frame has at most `M` letters. -/
theorem length_pathWord {k : ℕ} (hk : k ≤ F.nN) : (pathWord (F.path k)).length ≤ M := by
  unfold pathWord; rw [List.length_map]; exact h.pathLen k hk

/-- There are at most `12M + 2` unit dimensions. -/
theorem unitDims_length : F.unitDims.length ≤ 12 * M + 2 := by
  unfold CertFrame.unitDims CertFrame.unitsLetters CertFrame.unitsJn CertFrame.unitsVn CertFrame.unitsGen
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h1 := flatMap_length_le (l := List.range F.nL) (m := 5)
    (f := fun x => [F.ldim x, F.ldim x * F.ldim x, F.ldim x * F.q * F.ldim x, F.ldim x * F.q, F.q * F.ldim x])
    (fun _ _ => by simp)
  have h2 := flatMap_length_le (l := [false, true]) (m := F.N)
    (f := fun sh => (List.range F.N).map fun j => F.wd (F.jnW sh (j + 1))) (fun _ _ => by simp)
  have h3 := flatMap_length_le (l := [false, true]) (m := M)
    (f := fun sh => (List.range (F.nV sh)).map fun n => F.wd (F.vnW sh n))
    (fun sh _ => by simp only [List.length_map, List.length_range]; exact h.nV sh)
  have h4 := flatMap_length_le (l := List.range F.nG) (m := 3)
    (f := fun g => [F.wd (F.genW g), F.wd (F.genOutW g), F.wd (F.genInW g)]) (fun _ _ => by simp)
  simp only [List.length_range, List.length_cons, List.length_nil] at h1 h2 h3 h4
  have := h.nL; have := h.N; have := h.nG
  omega

end Counts

section Frame

variable {F : CertFrame} {M : ℕ} {d : CycCode} (FO : F.FrameOK d) (h : FrameSize F M)
include FO h

/-! ### The entries read by index -/

/-- Every multiplicity `xs sh j` at a grade `1 ≤ j ≤ N` is at most `M`. -/
theorem xs_le {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) : F.xs sh j ≤ M :=
  (FO.xs_lt sh j h1 hj).le.trans h.nL

/-- Every multiplicity at the predecessor of a grade `1 ≤ j ≤ N` is at most `M`. -/
theorem xs_pred_le {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) : F.xs sh (predGrade F.N j) ≤ M := by
  have hN := FO.N_pos
  refine h.xs_le FO ?_ ?_ <;> unfold predGrade <;> split_ifs <;> omega

/-- The numbers of every current entry are at most `M`. -/
theorem cur_le (i : ℕ) : (F.cur i).2.1.1 ≤ M ∧ (F.cur i).2.2 ≤ M := by
  by_cases hi : i < F.nC
  · exact ⟨(FO.cur_lt i hi).le.trans h.nL, (FO.cur_dual i hi).1.le.trans h.nC⟩
  · unfold CertFrame.cur
    rw [List.getD_eq_default _ _ (by unfold CertFrame.nC at hi; omega)]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The numbers of every product entry are at most `M`. -/
theorem prod_le (p : ℕ) : (F.prod p).1 ≤ M ∧ (F.prod p).2.1 ≤ M ∧ (F.prod p).2.2 ≤ M := by
  by_cases hp : p < F.nP
  · obtain ⟨h1, h2, h3, -⟩ := FO.prod_ok p hp
    have := h.nC
    exact ⟨by omega, by omega, by omega⟩
  · unfold CertFrame.prod
    rw [List.getD_eq_default _ _ (by unfold CertFrame.nP at hp; omega)]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- The numbers of every transition entry are at most `M`. -/
theorem tr_le (t : ℕ) : (F.tr t).1.1 ≤ M ∧ (F.tr t).2.1 ≤ M ∧ (F.tr t).2.2 ≤ M := by
  by_cases ht : t < F.nT
  · obtain ⟨h1, h2, h3, -⟩ := FO.trans_ok t ht
    have := h.nC; have := h.nL
    exact ⟨by omega, by omega, by omega⟩
  · unfold CertFrame.tr
    rw [List.getD_eq_default _ _ (by unfold CertFrame.nT at ht; omega)]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- The numbers of every vertex entry are at most `M`. -/
theorem vn_le (sh : Bool) (n : ℕ) : (F.vn sh n).1 ≤ M ∧ (F.vn sh n).2.1 ≤ M ∧ (F.vn sh n).2.2.1 ≤ M := by
  by_cases hn : n < F.nV sh
  · obtain ⟨-, h2, h3, -⟩ := FO.vn_ok sh n hn
    have := h.N; have := h.nL
    exact ⟨by omega, h.pair sh n hn, by omega⟩
  · unfold CertFrame.vn
    rw [List.getD_eq_default _ _ (by unfold CertFrame.nV at hn; omega)]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

omit h in
/-- Every listed vertex entry has grade between `1` and `N`. -/
theorem vn_grade {sh : Bool} {n : ℕ} (hn : n < F.nV sh) : 1 ≤ (F.vn sh n).1 ∧ (F.vn sh n).1 ≤ F.N :=
  ⟨(FO.vn_ok sh n hn).1, (FO.vn_ok sh n hn).2.1⟩

/-- The numbers and word length of every generator entry are at most `M`. -/
theorem gen_le (g : ℕ) : (F.gen g).1.1 ≤ M ∧ (F.gen g).1.2.1.1 ≤ M ∧ (F.gen g).1.2.2 ≤ M ∧
    (F.gen g).2.length ≤ M := by
  by_cases hg : g < F.nG
  · obtain ⟨h1, h2, h3, -, -⟩ := FO.gen_ok g hg
    have hb := h.bm (F.gen g).1.1 (by unfold CertFrame.nrem; omega) (pieceRem F.nN (F.gen g).1.2.1)
      (pieceRem_lt_nrem F h2)
    have := h.nN; have := h.nL
    exact ⟨by omega, by omega, by omega, h.terms g hg⟩
  · unfold CertFrame.gen
    rw [List.getD_eq_default _ _ (by unfold CertFrame.nG at hg; omega)]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-! ### Words -/

omit h in
/-- The input code of every generator is at most the number of nodes. -/
theorem genIn_le {g : ℕ} (hg : g < F.nG) :
    F.bcode (F.gen g).1.1 (pieceRem F.nN (F.gen g).1.2.1) (F.gen g).1.2.2 ≤ F.nN := by
  obtain ⟨h1, h2, h3, -, -⟩ := FO.gen_ok g hg
  exact FO.bcode_le _ (by unfold CertFrame.nrem; omega) _ (pieceRem_lt_nrem F h2) _ h3

/-- The output word of every generator has at most `M + 1` letters. -/
theorem length_genOutW {g : ℕ} (hg : g < F.nG) : (F.genOutW g).length ≤ M + 1 := by
  unfold CertFrame.genOutW
  rw [List.length_append, List.length_singleton]
  have := h.length_pathWord (FO.gen_ok g hg).1
  omega

/-- The input word of every generator has at most `M` letters. -/
theorem length_genInW {g : ℕ} (hg : g < F.nG) : (F.genInW g).length ≤ M :=
  h.length_pathWord (genIn_le FO hg)

/-- The word of every listed generator has length at most `2M + 1`. -/
theorem length_genW {g : ℕ} (hg : g < F.nG) : (F.genW g).length ≤ 2 * M + 1 := by
  unfold CertFrame.genW bentW
  rw [List.length_append, List.length_map, List.length_reverse]
  have := h.length_genOutW FO hg
  have := h.length_genInW FO hg
  omega

/-- Every letter of the word of a listed generator has index at most `M`. -/
theorem genW_letter {g : ℕ} (hg : g < F.nG) : ∀ a ∈ F.genW g, a.1 ≤ M := by
  intro a ha
  have hL := h.nL
  unfold CertFrame.genW CertFrame.genOutW CertFrame.genInW bentW at ha
  rcases List.mem_append.1 ha with ha | ha
  · rcases List.mem_append.1 ha with ha | ha
    · exact (FO.path_lt _ (FO.gen_ok g hg).1 a ha).le.trans hL
    · rw [List.mem_singleton.1 ha]; exact (FO.gen_ok g hg).2.1.le.trans hL
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact (FO.path_lt _ (genIn_le FO hg) b (List.mem_reverse.1 hb)).le.trans hL

/-! ### The dimensions of the unit columns -/

/-- Every unit dimension is at most `wordBound M`. -/
theorem unitDims_le : ∀ e ∈ F.unitDims, e ≤ wordBound M := by
  intro e he
  unfold CertFrame.unitDims at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((((he | he | he) | he) | he) | he)
  · unfold CertFrame.unitsLetters at he
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
    have hl := h.ldim x (List.mem_range.1 hx)
    have hq := h.q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hl.trans h.le_wordBound
    · exact h.le_square hl hl
    · exact h.le_cube hl hq hl
    · exact h.le_square hl hq
    · exact h.le_square hq hl
  · rw [he]; exact h.one_le_wordBound
  · rw [he]; exact h.wd_le_wordBound (by rw [length_edgeW]; omega)
  · unfold CertFrame.unitsJn at he
    obtain ⟨sh, -, he⟩ := List.mem_flatMap.1 he
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    exact h.wd_le_wordBound (by rw [length_jnW]; omega)
  · unfold CertFrame.unitsVn at he
    obtain ⟨sh, -, he⟩ := List.mem_flatMap.1 he
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 he
    exact h.wd_le_wordBound (by rw [length_vnW]; omega)
  · unfold CertFrame.unitsGen at he
    obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
    have hg := List.mem_range.1 hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact h.wd_le_wordBound (by have := h.length_genW FO hg; omega)
    · exact h.wd_le_wordBound (by have := h.length_genOutW FO hg; omega)
    · exact h.wd_le_wordBound (by have := h.length_genInW FO hg; omega)

/-! ### The slots -/

/-- There are at most `slotBound M` slot names. -/
theorem length_slotNames : F.slotNames.length ≤ slotBound M := by
  have hW := h.unitDims_le FO
  have hU := h.unitDims_length
  have hr := h.nrem_le
  have hT := h.nTag_le
  have := h.nL; have := h.nC; have := h.N; have := h.nP; have := h.nT; have := h.nG
  have hV0 := h.nV false; have hV1 := h.nV true
  have e1 : F.namesLetters.length ≤ F.nL * 6 := by
    simp [CertFrame.namesLetters, List.length_flatMap]
  have e2 : F.namesUnits.length ≤ F.unitDims.length * wordBound M := by
    have := flatMap_length_le (l := F.unitDims) (m := wordBound M)
      (f := fun d => (List.range d).map (SlotName.unit d)) (fun d hd => by simpa using hW d hd)
    simpa [CertFrame.namesUnits] using this
  have e3 : F.namesCurs.length ≤ F.nC * 2 := by
    simp [CertFrame.namesCurs, List.length_flatMap]
  have e4 : F.namesStrs.length ≤ 2 * (F.N * 4) := by
    simp [CertFrame.namesStrs, List.length_flatMap]
    omega
  have e5 : F.namesVns.length ≤ 2 * (M * 3) := by
    have := flatMap_length_le (l := [false, true]) (m := M * 3)
      (f := fun sh => (List.range (F.nV sh)).flatMap fun n => [SlotName.vdec sh n, .vnCol sh n, .vnJ sh n])
      (fun sh _ => by
        have := flatMap_length_le (l := List.range (F.nV sh)) (m := 3)
          (f := fun n => [SlotName.vdec sh n, .vnCol sh n, .vnJ sh n]) (fun _ _ => by simp)
        simp only [List.length_range] at this
        exact this.trans (Nat.mul_le_mul_right 3 (h.nV sh)))
    simpa [CertFrame.namesVns] using this
  have e6 : F.namesProds.length ≤ F.nP * 2 := by
    simp [CertFrame.namesProds, List.length_flatMap]
  have e7 : F.namesTrans.length ≤ F.nT * 2 := by
    simp [CertFrame.namesTrans, List.length_flatMap]
  have e8 : F.namesPieces.length = F.nTag := by simp [CertFrame.namesPieces]
  have e9 : F.namesBlks.length ≤ (F.nrem + 1) * (F.nrem * M) := by
    have := flatMap_length_le (l := List.range (F.nrem + 1)) (m := F.nrem * M)
      (f := fun c => (List.range F.nrem).flatMap fun l => (List.range (F.bm c l)).map (SlotName.blk c l))
      (fun c hc => by
        have := flatMap_length_le (l := List.range F.nrem) (m := M)
          (f := fun l => (List.range (F.bm c l)).map (SlotName.blk c l)) (fun l hl => by
            simpa using h.bm c (by have := List.mem_range.1 hc; omega) l (List.mem_range.1 hl))
        simpa using this)
    simpa [CertFrame.namesBlks] using this
  have e10 : F.namesGens.length ≤ F.nG * (M + 1) := by
    have := flatMap_length_le (l := List.range F.nG) (m := M + 1)
      (f := fun g => SlotName.genCol g :: (List.range (F.gen g).2.length).map (SlotName.genJ g))
      (fun g hg => by simp [h.terms g (List.mem_range.1 hg)])
    simpa [CertFrame.namesGens] using this
  have e11 : F.namesActs.length = F.nrem + 1 := by simp [CertFrame.namesActs, CertFrame.length_dims]
  have hbase : CertFrame.namesBase.length = 7 := rfl
  have e2' : F.namesUnits.length ≤ (12 * M + 2) * wordBound M := e2.trans (Nat.mul_le_mul_right _ hU)
  have e9' : F.namesBlks.length ≤ 9 * M ^ 3 + 3 * M ^ 2 := by
    refine e9.trans ?_
    calc (F.nrem + 1) * (F.nrem * M) ≤ (3 * M + 1) * (3 * M * M) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hr)
      _ = 9 * M ^ 3 + 3 * M ^ 2 := by ring
  have e10' : F.namesGens.length ≤ M ^ 2 + M := by
    refine e10.trans ?_
    calc F.nG * (M + 1) ≤ M * (M + 1) := Nat.mul_le_mul_right _ h.nG
      _ = M ^ 2 + M := by ring
  unfold CertFrame.slotNames
  simp only [List.length_append]
  unfold slotBound
  nlinarith

/-- The position of every slot name is at most `slotBound M`. -/
theorem pos_le (n : SlotName) : F.pos n ≤ slotBound M := by
  rw [CertFrame.pos_eq]
  exact List.idxOf_le_length.trans (h.length_slotNames FO)

/-! ### The sizes of the slots -/

/-- **The sizes of the slots are at most `M^(2M+3)`.** -/
theorem szOf_le {n : SlotName} (hn : n ∈ F.slotNames) :
    (F.szOf n).1 ≤ wordBound M ∧ (F.szOf n).2 ≤ wordBound M := by
  have hW := h.le_wordBound
  have hq := h.q
  have h1 := h.one_le_wordBound
  have hdim := h.roles_dim_le
  have hok := slotFacts_of_mem F hn
  have hterm : ∀ (J : SlotName) (v : FTerm), (termWord (F.term J v)).length ≤ 2 * M + 3 := fun J v => by
    have := length_termWord (F.term J v); omega
  cases n with
  | had => exact ⟨hq.trans hW, hq.trans hW⟩
  | cross => exact ⟨h.le_square hq hq, h.le_square hq hq⟩
  | ones => exact ⟨hq.trans hW, h1⟩
  | one => exact ⟨h1, h1⟩
  | zeta => exact ⟨h1, h1⟩
  | edge => exact ⟨h.wdim_le_wordBound (by rw [length_edgeW]; omega), h1⟩
  | edgeJ => exact ⟨h.wdim_le_wordBound (by rw [length_edgeW]; omega), h.wdim_le_wordBound (hterm _ _)⟩
  | pass x _ _ => exact ⟨h.le_square (hdim x) hq, h.le_square hq (hdim x)⟩
  | unit e a => exact ⟨h.unitDims_le FO e hok, h1⟩
  | rdec i => exact ⟨hq.trans hW, h.wdim_le_wordBound (by rw [List.length_singleton]; omega)⟩
  | vdec sh n => exact ⟨hq.trans hW, h.wdim_le_wordBound (by rw [List.length_singleton]; omega)⟩
  | vec sh j =>
    refine ⟨?_, hq.trans hW⟩
    show strDim F.roles ([(F.xs sh j, false)], 0, 0) ≤ wordBound M
    rw [CertFrame.strDim_roles]
    exact h.wd_le_wordBound (by rw [List.length_singleton]; omega)
  | vecT sh j =>
    refine ⟨hq.trans hW, ?_⟩
    show strDim F.roles ([(F.xs sh j, false)], 0, 0) ≤ wordBound M
    rw [CertFrame.strDim_roles]
    exact h.wd_le_wordBound (by rw [List.length_singleton]; omega)
  | jnCol sh j => exact ⟨h.wdim_le_wordBound (by rw [length_jnW]; omega), h1⟩
  | jnJ sh j => exact ⟨h.wdim_le_wordBound (by rw [length_jnW]; omega), h.wdim_le_wordBound (hterm _ _)⟩
  | vnCol sh n => exact ⟨h.wdim_le_wordBound (by rw [length_vnW]; omega), h1⟩
  | vnJ sh n => exact ⟨h.wdim_le_wordBound (by rw [length_vnW]; omega), h.wdim_le_wordBound (hterm _ _)⟩
  | vac i => exact ⟨(hdim _).trans hW, h1⟩
  | prodR p => exact ⟨(hdim _).trans hW, h.le_square (hdim _) (hdim _)⟩
  | prodS p => exact ⟨h.le_square (hdim _) (hdim _), (hdim _).trans hW⟩
  | transB t => exact ⟨h.le_square (hdim _) (hdim _), h.le_square (hdim _) (hdim _)⟩
  | transS t => exact ⟨h.le_square (hdim _) (hdim _), h.le_square (hdim _) (hdim _)⟩
  | piece i =>
    show (tagSize F.lay F.roles (F.pRoles.tag i)).1 ≤ wordBound M ∧
      (tagSize F.lay F.roles (F.pRoles.tag i)).2 ≤ wordBound M
    have hP : F.lay.P = F.q := rfl
    generalize F.pRoles.tag i = t
    obtain ⟨f, sh, x, b⟩ := t
    have hdec : ((F.roles.decoders.getD x default).2.2.1).length ≤ 2 * M + 3 := by
      rw [CertFrame.roles_decoders]; have := decWord_length F x; omega
    rcases f with _ | _ | _ | _ | f
    · exact ⟨by simp only [tagSize, hP]; exact h.le_square hq hq, by simp only [tagSize, hP]; exact hq.trans hW⟩
    · exact ⟨by simp only [tagSize]; exact h1, by simp only [tagSize, hP]; exact hq.trans hW⟩
    · exact ⟨by simp only [tagSize, hP]; exact h.le_cube (hdim x) hq (hdim x),
        by simp only [tagSize, hP]; exact hq.trans hW⟩
    · exact ⟨by simp only [tagSize]; exact h.wdim_le_wordBound hdec, by simp only [tagSize, hP]; exact hq.trans hW⟩
    · exact ⟨by simp only [tagSize, hP]; exact hq.trans hW, by simp only [tagSize]; exact h1⟩
  | cup x _ => exact ⟨h.le_square (hdim x) (hdim x), h1⟩
  | blk c l k => exact ⟨(h.cdimF_le _).trans hW, h.le_square (h.cdimF_le _) (h.cdimF_le _)⟩
  | genCol g => exact ⟨h.wdim_le_wordBound (by have := h.length_genW FO hok; omega), h1⟩
  | genJ g t =>
    exact ⟨h.wdim_le_wordBound (by have := h.length_genW FO hok; omega), h.wdim_le_wordBound (hterm _ _)⟩
  | act c => exact ⟨(h.cdimF_le _).trans hW, (h.cdimF_le _).trans hW⟩

end Frame

end FrameSize

end SymPlGH.Decision.Even.Bound
