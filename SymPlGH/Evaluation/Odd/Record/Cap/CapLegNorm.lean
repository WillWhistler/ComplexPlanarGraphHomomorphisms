module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapAdjSrc
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalNorm

/-!
# The squared norm before a local cap as a doubled record on the legs

See Section 15. The prefix of depth `j` of a
spine is a prefix of the expression on codes (`encode_prefixWith`, `kindIdx_spinePrefix`): its codes are the first
`spineOffset + 1` codes, the last one the comp label of the next node. The doubled expression `P ; P†` of the prefix
reads its labels on the legs of the expression: its top label and the labels `1` of the new identities at the
comp label of the next node, the labels of `P` at the same positions, the labels of `P†` copied by `adjSrcN`. The
states start with `σ = π_1^*` at the root (Section 15), so the norm also reads the root label: an identity on the
empty word before `P ; P†` (`rootD`), whose label copies the root label and whose record vanishes unless that label
is `1` (`recordOf_comp_id`, `sum_rootD_eq`). The norm is the root trace times the doubled record of `rootD`
(`norms_capMLoc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-! ### The prefix of a spine on codes -/

/-- **Labels with a given prefix**: the labels of the prefix of depth `j` on the chain, the label of its final
identity at the comp label of the next node, the other labels from `ℓ`. -/
def prefixWith : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v), Expr.Labels R.Perms R.readerCount c →
    ∀ j : ℕ, Expr.Labels R.Perms R.readerCount (R.spinePrefix c j).2 → Expr.Labels R.Perms R.readerCount c
  | _, _, .comp _ rest, ℓ, j + 1, ℓP => (ℓP.1, ℓP.2.1, prefixWith rest ℓ.2.2 j ℓP.2.2)
  | _, _, .comp _ _, ℓ, 0, g => (show R.Perms from g, ℓ.2)
  | _, _, _, ℓ, _, _ => ℓ

/-- Prefixing the labels of an expression with the labels of its spine prefix gives back the
    labels. -/
theorem prefixWith_spinePrefixLabels : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ), R.prefixWith c ℓ j (R.spinePrefixLabels c ℓ j) = ℓ
  | _, _, .comp _ rest, ℓ, j + 1 => by
    change (ℓ.1, ℓ.2.1, R.prefixWith rest ℓ.2.2 j (R.spinePrefixLabels rest ℓ.2.2 j)) = ℓ
    rw [prefixWith_spinePrefixLabels rest ℓ.2.2 j]
  | _, _, .comp _ _, _, 0 => rfl
  | _, _, .coupon _, _, _ => rfl
  | _, _, .id _, _, _ => rfl
  | _, _, .read _, _, _ => rfl
  | _, _, .tensor _ _, _, _ => rfl

/-- The spine prefix of step `j` has one coupon more than the spine offset of `j`. -/
theorem arity_spinePrefix : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v) (j : ℕ), j < R.capCount c →
    Expr.arity (R.spinePrefix c j).2 = R.spineOffset c j + 1
  | _, _, .comp _ _, 0, _ => rfl
  | _, _, .comp m rest, j + 1, hj => by
    have ih := arity_spinePrefix rest j (by simpa [capCount] using hj)
    change 1 + Expr.arity m + Expr.arity (R.spinePrefix rest j).2 = 1 + Expr.arity m + R.spineOffset rest j + 1
    omega
  | _, _, .coupon _, _, hj => by simp [capCount] at hj
  | _, _, .id _, _, hj => by simp [capCount] at hj
  | _, _, .read _, _, hj => by simp [capCount] at hj
  | _, _, .tensor _ _, _, hj => by simp [capCount] at hj

/-- The kind indices of an expression begin with those of its spine prefix. -/
theorem kindIdx_spinePrefix : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v) (j : ℕ), j < R.capCount c →
    Expr.kindIdx c = Expr.kindIdx (R.spinePrefix c j).2 ++ (Expr.kindIdx c).drop (R.spineOffset c j + 1)
  | _, _, .comp _ _, 0, _ => rfl
  | _, _, .comp m rest, j + 1, hj => by
    have ih := kindIdx_spinePrefix rest j (by simpa [capCount] using hj)
    change 0 :: (Expr.kindIdx m ++ Expr.kindIdx rest) =
      (0 :: (Expr.kindIdx m ++ Expr.kindIdx (R.spinePrefix rest j).2)) ++
        (0 :: (Expr.kindIdx m ++ Expr.kindIdx rest)).drop (1 + Expr.arity m + R.spineOffset rest j + 1)
    rw [show 1 + Expr.arity m + R.spineOffset rest j + 1 = (Expr.arity m + (R.spineOffset rest j + 1)) + 1 by omega,
      List.drop_succ_cons, ← Expr.length_kindIdx m, List.drop_append]
    conv_lhs => rw [ih]
    simp
  | _, _, .coupon _, _, hj => by simp [capCount] at hj
  | _, _, .id _, _, hj => by simp [capCount] at hj
  | _, _, .read _, _, hj => by simp [capCount] at hj
  | _, _, .tensor _ _, _, hj => by simp [capCount] at hj

/-- The kind index of an expression at a spine offset is `0`. -/
theorem kindIdx_getD_spineOffset : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v) (j : ℕ),
    j < R.capCount c → (Expr.kindIdx c).getD (R.spineOffset c j) 0 = 0
  | _, _, .comp _ _, 0, _ => rfl
  | _, _, .comp m rest, j + 1, hj => by
    change (0 :: (Expr.kindIdx m ++ Expr.kindIdx rest)).getD (1 + Expr.arity m + R.spineOffset rest j) 0 = 0
    rw [← Expr.length_kindIdx m, getD_cons_append_right]
    exact kindIdx_getD_spineOffset rest j (by simpa [capCount] using hj)
  | _, _, .coupon _, _, hj => by simp [capCount] at hj
  | _, _, .id _, _, hj => by simp [capCount] at hj
  | _, _, .read _, _, hj => by simp [capCount] at hj
  | _, _, .tensor _ _, _, hj => by simp [capCount] at hj

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- The encoding of prefixed labels. -/
theorem encode_prefixWith : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ) (ℓP : Expr.Labels R.Perms R.readerCount (R.spinePrefix c j).2),
    j < R.capCount c → Expr.encode code hr c (R.prefixWith c ℓ j ℓP) =
      Expr.encode code hr (R.spinePrefix c j).2 ℓP ++ (Expr.encode code hr c ℓ).drop (R.spineOffset c j + 1)
  | _, _, .comp _ _, _, 0, _, _ => rfl
  | _, _, .comp m rest, ℓ, j + 1, ℓP, hj => by
    have ih := encode_prefixWith rest ℓ.2.2 j ℓP.2.2 (by simpa [capCount] using hj)
    change code ℓP.1 :: (Expr.encode code hr m ℓP.2.1 ++ Expr.encode code hr rest (R.prefixWith rest ℓ.2.2 j ℓP.2.2)) =
      (code ℓP.1 :: (Expr.encode code hr m ℓP.2.1 ++ Expr.encode code hr (R.spinePrefix rest j).2 ℓP.2.2)) ++
        (code ℓ.1 :: (Expr.encode code hr m ℓ.2.1 ++ Expr.encode code hr rest ℓ.2.2)).drop
          (1 + Expr.arity m + R.spineOffset rest j + 1)
    rw [show 1 + Expr.arity m + R.spineOffset rest j + 1 = (Expr.arity m + (R.spineOffset rest j + 1)) + 1 by omega,
      List.drop_succ_cons, ← Expr.length_encode code hr m ℓ.2.1, List.drop_append, ih]
    simp
  | _, _, .coupon _, _, _, _, hj => by simp [capCount] at hj
  | _, _, .id _, _, _, _, hj => by simp [capCount] at hj
  | _, _, .read _, _, _, _, hj => by simp [capCount] at hj
  | _, _, .tensor _ _, _, _, _, hj => by simp [capCount] at hj

/-- The codes of the prefix labels are the first codes. -/
theorem encode_spinePrefixLabels {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ) (hj : j < R.capCount c) :
    Expr.encode code hr c ℓ = Expr.encode code hr (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ j) ++
      (Expr.encode code hr c ℓ).drop (R.spineOffset c j + 1) := by
  conv_lhs => rw [← R.prefixWith_spinePrefixLabels c ℓ j]
  exact R.encode_prefixWith code hr c ℓ j _ hj

/-- **Labels are determined by their codes.** -/
theorem encode_inj {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    {ℓ ℓ' : Expr.Labels R.Perms R.readerCount e} (h : Expr.encode code hr e ℓ = Expr.encode code hr e ℓ') : ℓ = ℓ' := by
  have h1 := Expr.decode_encode code hr e ℓ []
  have h2 := Expr.decode_encode code hr e ℓ' []
  rw [h] at h1
  rw [h1] at h2
  exact congrArg Prod.fst (Option.some.inj h2)

variable {R}

/-- A good expression has good prefixes. -/
theorem good_spinePrefix {laws : R.Laws} (A : R.TermAdjoints laws) : ∀ {u v : List (Fin R.letters)}
    (c : Expr R.signature u v) (j : ℕ), A.Good c → A.Good (R.spinePrefix c j).2
  | _, _, .comp _ rest, j + 1, h => ⟨h.1, good_spinePrefix A rest j h.2⟩
  | _, _, .comp _ _, 0, _ => trivial
  | _, _, .coupon _, _, _ => trivial
  | _, _, .id _, _, _ => trivial
  | _, _, .read _, _, _ => trivial
  | _, _, .tensor _ _, _, _ => trivial

/-- The source condition is monotone in the code lists. -/
theorem SrcOK.mono {α : Type} {f : Bool → α → α} {o o' dflt : α} {s : ℕ → AdjSrc} {n : ℕ} {cE cE' c : List α}
    (ho : o = o') (hE : ∀ i p b, i < n → s i = .copy p b → cE.getD p dflt = cE'.getD p dflt)
    (h : SrcOK f o dflt s n cE c) : SrcOK f o' dflt s n cE' c :=
  ⟨fun i p b hi hs => by rw [h.1 i p b hi hs, hE i p b hi hs], fun i hi hs => by rw [h.2 i hi hs, ho]⟩

/-- The kind at a coupon is the entry of the kind indices. -/
theorem kindAt_eq_getD {u v : List (Fin R.letters)} (e : Expr R.signature u v) (i : Fin (Expr.arity e)) :
    Expr.kindAt e i = (Expr.kindIdx e).getD i 0 := by
  simp only [Expr.kindAt, List.get_eq_getElem, Fin.val_cast]
  exact (List.getD_eq_getElem _ _ _).symm

/-- Reading after dropping `k` entries is reading at `k + m`. -/
theorem getD_drop {α : Type} (l : List α) (k m : ℕ) (dflt : α) : (l.drop k).getD m dflt = l.getD (k + m) dflt := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-! ### The doubled prefix read on the legs -/

section Norm

variable {code hr}
variable {laws : R.Laws} {A : R.TermAdjoints laws} (S : AdjSources A code hr)

/-- The position read by a source of the adjoint: a copied position, the comp label `off` for a label `1`. -/
def adjToSrc (off : ℕ) : AdjSrc → Option (ℕ × Bool)
  | .copy p b => some (p, b)
  | .one => some (off, false)
  | .free => none

/-- The doubled prefix `P ; P†` of depth `j + 1`. -/
abbrev normD (e : Expr R.signature [] []) (j : ℕ) (hG : A.Good (R.spinePrefix e (j + 1)).2) : Expr R.signature [] [] :=
  Expr.comp (R.spinePrefix e (j + 1)).2 (adjExpr A (R.spinePrefix e (j + 1)).2 hG)

/-- **The positions of the expression read by the doubled prefix**: the top label at the comp label of the next node,
the prefix at its own positions, the adjoint by `adjSrcN`. -/
def normSrcN (e : Expr R.signature [] []) (j : ℕ) (hG : A.Good (R.spinePrefix e (j + 1)).2) (i : ℕ) :
    Option (ℕ × Bool) :=
  if i = 0 then some (R.spineOffset e (j + 1), false)
  else if i - 1 < Expr.arity (R.spinePrefix e (j + 1)).2 then some (i - 1, false)
  else adjToSrc (R.spineOffset e (j + 1)) (adjSrcN S (R.spinePrefix e (j + 1)).2 hG
    (i - 1 - Expr.arity (R.spinePrefix e (j + 1)).2))

/-- The positions read by the doubled prefix, as positions of the expression. -/
def normSrc (e : Expr R.signature [] []) (j : ℕ) (hG : A.Good (R.spinePrefix e (j + 1)).2)
    (i : Fin (Expr.arity (normD e j hG))) : Option (Fin (Expr.arity e) × Bool) :=
  (normSrcN S e j hG i.val).bind fun pb => if h : pb.1 < Expr.arity e then some (⟨pb.1, h⟩, pb.2) else none

variable {S}
variable {e : Expr R.signature [] []} {j : ℕ} (hj : j + 1 < R.capCount e) {hG : A.Good (R.spinePrefix e (j + 1)).2}

omit hr in
include hj in
/-- The spine offset of the next step is below the number of coupons. -/
theorem le_arity_of_spinePrefix : R.spineOffset e (j + 1) + 1 ≤ Expr.arity e := by
  have h := congrArg List.length (R.kindIdx_spinePrefix e (j + 1) hj)
  simp only [List.length_append, List.length_drop, Expr.length_kindIdx] at h
  rw [R.arity_spinePrefix e (j + 1) hj] at h
  omega

/-- The first source of the normal diagram is the spine offset. -/
theorem normSrcN_zero : normSrcN S e j hG 0 = some (R.spineOffset e (j + 1), false) := by
  simp [normSrcN]

/-- The normal diagram at coupon `1 + p` of the prefix copy has source `(p, false)`. -/
theorem normSrcN_prefix {p : ℕ} (hp : p < Expr.arity (R.spinePrefix e (j + 1)).2) :
    normSrcN S e j hG (1 + p) = some (p, false) := by
  simp only [normSrcN, show 1 + p ≠ 0 by omega, ↓reduceIte, show 1 + p - 1 = p by omega, hp]

/-- The sources of the normal diagram on the adjoint copy are the adjoint sources shifted by the
    spine offset. -/
theorem normSrcN_adj (i : ℕ) :
    normSrcN S e j hG (1 + Expr.arity (R.spinePrefix e (j + 1)).2 + i) =
      adjToSrc (R.spineOffset e (j + 1)) (adjSrcN S (R.spinePrefix e (j + 1)).2 hG i) := by
  simp only [normSrcN, show 1 + Expr.arity (R.spinePrefix e (j + 1)).2 + i ≠ 0 by omega, ↓reduceIte,
    show ¬ (1 + Expr.arity (R.spinePrefix e (j + 1)).2 + i - 1 < Expr.arity (R.spinePrefix e (j + 1)).2) by omega,
    show 1 + Expr.arity (R.spinePrefix e (j + 1)).2 + i - 1 - Expr.arity (R.spinePrefix e (j + 1)).2 = i by omega]

/-- The three kinds of positions of the doubled prefix. -/
theorem normD_cases {i : ℕ} (hi : i < Expr.arity (normD e j hG)) :
    i = 0 ∨ (∃ p, i = 1 + p ∧ p < Expr.arity (R.spinePrefix e (j + 1)).2) ∨
      ∃ i', i = 1 + Expr.arity (R.spinePrefix e (j + 1)).2 + i' ∧
        i' < Expr.arity (adjExpr A (R.spinePrefix e (j + 1)).2 hG) := by
  change i < 1 + Expr.arity (R.spinePrefix e (j + 1)).2 + Expr.arity (adjExpr A (R.spinePrefix e (j + 1)).2 hG) at hi
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · exact Or.inl h0
  by_cases hp : i - 1 < Expr.arity (R.spinePrefix e (j + 1)).2
  · exact Or.inr (Or.inl ⟨i - 1, by omega, hp⟩)
  · exact Or.inr (Or.inr ⟨i - 1 - Expr.arity (R.spinePrefix e (j + 1)).2, by omega, by omega⟩)

include hj in
/-- The source positions of the normal diagram are at most the spine offset of the next step. -/
theorem normSrcN_lt {i p : ℕ} {b : Bool} (hi : i < Expr.arity (normD e j hG)) (h : normSrcN S e j hG i = some (p, b)) :
    p < R.spineOffset e (j + 1) + 1 := by
  rcases normD_cases hi with rfl | ⟨p', rfl, hp'⟩ | ⟨i', rfl, hi'⟩
  · rw [normSrcN_zero] at h; cases h; omega
  · rw [normSrcN_prefix hp'] at h; cases h
    rw [R.arity_spinePrefix e (j + 1) hj] at hp'; exact hp'
  · rw [normSrcN_adj] at h
    cases hs : adjSrcN S (R.spinePrefix e (j + 1)).2 hG i' with
    | copy p' b' =>
      rw [hs] at h; cases h
      have := adjSrcN_lt S _ hG i' p b hi' hs
      rw [R.arity_spinePrefix e (j + 1) hj] at this; exact this
    | one => rw [hs] at h; cases h; omega
    | free => rw [hs] at h; cases h

/-- A source `(p, b)` of the normal diagram gives the source `(p.val, b)` of its coupon number. -/
theorem normSrc_eq {i : Fin (Expr.arity (normD e j hG))} {p : Fin (Expr.arity e)} {b : Bool}
    (h : normSrc S e j hG i = some (p, b)) : normSrcN S e j hG i.val = some (p.val, b) := by
  unfold normSrc at h
  cases hN : normSrcN S e j hG i.val with
  | none => rw [hN] at h; cases h
  | some pb =>
    rw [hN] at h
    change (if h : pb.1 < Expr.arity e then some ((⟨pb.1, h⟩ : Fin (Expr.arity e)), pb.2) else none) = _ at h
    split_ifs at h with hp
    cases h
    rfl

include hj in
/-- A source of the normal diagram from its numeric form. -/
theorem normSrc_of_eq {i : Fin (Expr.arity (normD e j hG))} {p : ℕ} {b : Bool}
    (h : normSrcN S e j hG i.val = some (p, b)) :
    normSrc S e j hG i = some (⟨p, lt_of_lt_of_le (normSrcN_lt hj i.isLt h) (R.le_arity_of_spinePrefix hj)⟩, b) := by
  unfold normSrc
  rw [h]
  change (if h : p < Expr.arity e then some ((⟨p, h⟩ : Fin (Expr.arity e)), b) else none) = _
  split_ifs with hlt
  · rfl
  · exact absurd (lt_of_lt_of_le (normSrcN_lt hj i.isLt h) (R.le_arity_of_spinePrefix hj)) hlt

omit hr in
include hj in
/-- The kind indices of an expression and its spine prefix agree on the prefix. -/
theorem getD_kindIdx_prefix {p : ℕ} (hp : p < R.spineOffset e (j + 1) + 1) :
    (Expr.kindIdx e).getD p 0 = (Expr.kindIdx (R.spinePrefix e (j + 1)).2).getD p 0 := by
  rw [R.kindIdx_spinePrefix e (j + 1) hj, List.getD_append _ _ _ _ (by
    rw [Expr.length_kindIdx, R.arity_spinePrefix e (j + 1) hj]; exact hp)]

include hj in
/-- The encodings of an expression and its spine prefix agree on the prefix. -/
theorem getD_encode_prefix (ℓ : Expr.Labels R.Perms R.readerCount e) {p : ℕ} (hp : p < R.spineOffset e (j + 1) + 1) :
    (Expr.encode code hr e ℓ).getD p (code 1) =
      (Expr.encode code hr (R.spinePrefix e (j + 1)).2 (R.spinePrefixLabels e ℓ (j + 1))).getD p (code 1) := by
  rw [R.encode_spinePrefixLabels code hr e ℓ (j + 1) hj, List.getD_append _ _ _ _ (by
    rw [Expr.length_encode, R.arity_spinePrefix e (j + 1) hj]; exact hp)]

include hj in
/-- **The kinds of the copied positions agree.** -/
theorem normSrc_kind (i : Fin (Expr.arity (normD e j hG))) (p : Fin (Expr.arity e)) (b : Bool)
    (h : normSrc S e j hG i = some (p, b)) : Expr.kindAt (normD e j hG) i = Expr.kindAt e p := by
  have hN := normSrc_eq h
  rw [kindAt_eq_getD, kindAt_eq_getD]
  change (0 :: (Expr.kindIdx (R.spinePrefix e (j + 1)).2 ++
    Expr.kindIdx (adjExpr A (R.spinePrefix e (j + 1)).2 hG))).getD i 0 = _
  rcases normD_cases i.isLt with h0 | ⟨p', h1, hp'⟩ | ⟨i', h1, hi'⟩
  · rw [h0, normSrcN_zero] at hN
    obtain ⟨hp, -⟩ := Prod.mk.inj (Option.some.inj hN)
    rw [h0, ← hp]
    exact (R.kindIdx_getD_spineOffset e (j + 1) hj).symm
  · rw [h1, normSrcN_prefix hp'] at hN
    obtain ⟨hp, -⟩ := Prod.mk.inj (Option.some.inj hN)
    rw [← hp, h1, getD_cons_append_left (by rw [Expr.length_kindIdx]; exact hp'),
      R.getD_kindIdx_prefix hj (by rw [← R.arity_spinePrefix e (j + 1) hj]; exact hp')]
  · rw [h1, normSrcN_adj] at hN
    rw [h1, ← Expr.length_kindIdx (R.spinePrefix e (j + 1)).2, getD_cons_append_right]
    cases hs : adjSrcN S (R.spinePrefix e (j + 1)).2 hG i' with
    | copy p' b' =>
      rw [hs] at hN
      obtain ⟨hp, -⟩ := Prod.mk.inj (Option.some.inj hN)
      have hlt := adjSrcN_lt S _ hG i' _ _ hi' hs
      rw [← hp, (srcOK_adjKinds S _ hG).1 i' _ _ hi' hs,
        R.getD_kindIdx_prefix hj (by rw [← R.arity_spinePrefix e (j + 1) hj]; exact hlt)]
    | one =>
      rw [hs] at hN
      obtain ⟨hp, -⟩ := Prod.mk.inj (Option.some.inj hN)
      rw [← hp, (srcOK_adjKinds S _ hG).2 i' hi' hs]
      exact (R.kindIdx_getD_spineOffset e (j + 1) hj).symm
    | free => rw [hs] at hN; cases hN

/-- **The inverted copies are slot permutations.** -/
theorem normSrc_perm (i : Fin (Expr.arity (normD e j hG))) (p : Fin (Expr.arity e))
    (h : normSrc S e j hG i = some (p, true)) : Expr.kindAt (normD e j hG) i = 0 := by
  have hN := normSrc_eq h
  rw [kindAt_eq_getD]
  change (0 :: (Expr.kindIdx (R.spinePrefix e (j + 1)).2 ++
    Expr.kindIdx (adjExpr A (R.spinePrefix e (j + 1)).2 hG))).getD i 0 = _
  rcases normD_cases i.isLt with h0 | ⟨p', h1, hp'⟩ | ⟨i', h1, hi'⟩
  · rw [h0, normSrcN_zero] at hN; simp at hN
  · rw [h1, normSrcN_prefix hp'] at hN; simp at hN
  · rw [h1, normSrcN_adj] at hN
    rw [h1, ← Expr.length_kindIdx (R.spinePrefix e (j + 1)).2, getD_cons_append_right]
    cases hs : adjSrcN S (R.spinePrefix e (j + 1)).2 hG i' with
    | copy p' b' =>
      rw [hs] at hN
      obtain ⟨-, hb⟩ := Prod.mk.inj (Option.some.inj hN)
      subst hb
      rw [(srcOK_adjKinds S _ hG).1 i' _ true hi' hs]
      exact adjSrcN_perm S _ hG i' _ hi' hs
    | one => rw [hs] at hN; simp [adjToSrc] at hN
    | free => rw [hs] at hN; cases hN

end Norm

/-- Lists of equal length with equal entries are equal. -/
theorem list_eq_of_getD {α : Type} {l l' : List α} {n : ℕ} (dflt : α) (h : l.length = n) (h' : l'.length = n)
    (H : ∀ p < n, l.getD p dflt = l'.getD p dflt) : l = l' := by
  refine List.ext_getElem (by omega) fun p h1 h2 => ?_
  have := H p (by omega)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

section NormSum

variable {code hr}
variable {laws : R.Laws} {A : R.TermAdjoints laws} {S : AdjSources A code hr}
variable {e : Expr R.signature [] []} {j : ℕ} (hj : j + 1 < R.capCount e) {hG : A.Good (R.spinePrefix e (j + 1)).2}

variable (S) in
/-- The codes of the doubled prefix are the copied codes of `ℓ`. -/
def NormLC (ℓ : Expr.Labels R.Perms R.readerCount e) (ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG)) : Prop :=
  ∀ i p b, i < Expr.arity (normD e j hG) → normSrcN S e j hG i = some (p, b) →
    (Expr.encode code hr (normD e j hG) ℓD).getD i (code 1) =
      R.maskCode code b ((Expr.encode code hr e ℓ).getD p (code 1))

/-- The label condition of the normal diagram holds exactly when the first label codes the entry of
    `e` at the spine offset, the prefix labels agree with those of `e`, and the adjoint labels
    satisfy the source condition. -/
theorem normLC_iff (ℓ : Expr.Labels R.Perms R.readerCount e) (g0 : R.Perms)
    (a : Expr.Labels R.Perms R.readerCount (R.spinePrefix e (j + 1)).2)
    (bb : Expr.Labels R.Perms R.readerCount (adjExpr A (R.spinePrefix e (j + 1)).2 hG)) :
    NormLC S (j := j) (hG := hG) ℓ (g0, a, bb) ↔
      code g0 = (Expr.encode code hr e ℓ).getD (R.spineOffset e (j + 1)) (code 1) ∧
      (∀ p < Expr.arity (R.spinePrefix e (j + 1)).2,
        (Expr.encode code hr (R.spinePrefix e (j + 1)).2 a).getD p (code 1) =
          (Expr.encode code hr e ℓ).getD p (code 1)) ∧
      SrcOK (R.maskCode code) ((Expr.encode code hr e ℓ).getD (R.spineOffset e (j + 1)) (code 1)) (code 1)
        (adjSrcN S (R.spinePrefix e (j + 1)).2 hG) (Expr.arity (adjExpr A (R.spinePrefix e (j + 1)).2 hG))
        (Expr.encode code hr e ℓ) (Expr.encode code hr (adjExpr A (R.spinePrefix e (j + 1)).2 hG) bb) := by
  have gD0 : (Expr.encode code hr (normD e j hG) (g0, a, bb)).getD 0 (code 1) = code g0 := rfl
  have gDP : ∀ p, p < Expr.arity (R.spinePrefix e (j + 1)).2 →
      (Expr.encode code hr (normD e j hG) (g0, a, bb)).getD (1 + p) (code 1) =
        (Expr.encode code hr (R.spinePrefix e (j + 1)).2 a).getD p (code 1) :=
    fun p hp => getD_cons_append_left (by rw [Expr.length_encode]; exact hp)
  have gDA : ∀ i, (Expr.encode code hr (normD e j hG) (g0, a, bb)).getD
      (1 + Expr.arity (R.spinePrefix e (j + 1)).2 + i) (code 1) =
        (Expr.encode code hr (adjExpr A (R.spinePrefix e (j + 1)).2 hG) bb).getD i (code 1) := by
    intro i
    rw [← Expr.length_encode code hr (R.spinePrefix e (j + 1)).2 a]
    exact getD_cons_append_right i
  have hlen : Expr.arity (normD e j hG) =
      1 + Expr.arity (R.spinePrefix e (j + 1)).2 + Expr.arity (adjExpr A (R.spinePrefix e (j + 1)).2 hG) := rfl
  have mf : ∀ c : Fin d, R.maskCode code false c = c := fun c => rfl
  constructor
  · intro hl
    refine ⟨?_, fun p hp => ?_, ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩⟩
    · have := hl 0 _ false (by rw [hlen]; omega) normSrcN_zero
      rwa [gD0, mf] at this
    · have := hl (1 + p) p false (by rw [hlen]; omega) (normSrcN_prefix hp)
      rwa [gDP p hp, mf] at this
    · have := hl (1 + Expr.arity (R.spinePrefix e (j + 1)).2 + i) p b (by rw [hlen]; omega)
        (by rw [normSrcN_adj, hs]; rfl)
      rwa [gDA] at this
    · have := hl (1 + Expr.arity (R.spinePrefix e (j + 1)).2 + i) _ false (by rw [hlen]; omega)
        (by rw [normSrcN_adj, hs]; rfl)
      rwa [gDA, mf] at this
  · rintro ⟨ht, hPP, hA⟩ i p b hi hN
    rcases normD_cases hi with rfl | ⟨p', rfl, hp'⟩ | ⟨i', rfl, hi'⟩
    · rw [normSrcN_zero] at hN
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hN)
      rw [gD0, mf]; exact ht
    · rw [normSrcN_prefix hp'] at hN
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hN)
      rw [gDP _ hp', mf]; exact hPP _ hp'
    · rw [normSrcN_adj] at hN
      rw [gDA]
      cases hs : adjSrcN S (R.spinePrefix e (j + 1)).2 hG i' with
      | copy p'' b'' =>
        rw [hs] at hN
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hN)
        exact hA.1 i' _ _ hi' hs
      | one =>
        rw [hs] at hN
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hN)
        rw [hA.2 i' hi' hs, mf]
      | free => rw [hs] at hN; cases hN

variable {q : ℕ} {CL : RecordCodeLegs R laws q}

include hj in
/-- The cap condition, that every source of the normal diagram reads the blocks of `t`, is
    equivalent to the label condition of the normal diagram. -/
theorem cond_iff_normLC {t : Fin (R.legArity laws CL e) → Fin q} {ℓ : Expr.Labels R.Perms R.readerCount e}
    (hℓ : R.capLabels code hr CL e j t = some ℓ) (ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG)) :
    (∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p)) ↔
      NormLC S ℓ ℓD := by
  obtain ⟨-, hblk, -⟩ := R.capLabels_spec code hr CL hℓ
  constructor
  · intro hc i p b hi hN
    have hp := lt_of_lt_of_le (normSrcN_lt hj hi hN) (R.le_arity_of_spinePrefix hj)
    have h1 := hc ⟨i, hi⟩ ⟨p, hp⟩ b (normSrc_of_eq hj hN)
    have h2 := hblk ⟨p, hp⟩ (normSrcN_lt hj hi hN)
    have h3 := CL.termBlocks_injective code e ⟨p, hp⟩ _ _ _ h1 h2
    have e1 := R.getD_encode_eq_codeTuple code hr (normD e j hG) ℓD ⟨i, hi⟩
    have e2 := R.getD_encode_eq_codeTuple code hr e ℓ ⟨p, hp⟩
    simp only at e1 e2
    rw [e1, e2, ← h3, maskCode_maskCode]
  · intro hl i p b hs
    have hN := normSrc_eq hs
    have := hl i p b i.isLt hN
    rw [R.getD_encode_eq_codeTuple code hr, R.getD_encode_eq_codeTuple code hr] at this
    rw [this, maskCode_maskCode]
    exact hblk p (normSrcN_lt hj i.isLt hN)

include hj in
/-- The label condition of the normal diagram as an image condition. -/
theorem normLC_iff_image {ℓ : Expr.Labels R.Perms R.readerCount e} (hl : R.lastLab e ℓ (j + 1) = 1)
    (ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG)) :
    NormLC S ℓ ℓD ↔ ∃ x, ℓD = ((1 : R.Perms), R.spinePrefixLabels e ℓ (j + 1),
      adjLabels A _ hG (R.spinePrefixLabels e ℓ (j + 1)) x) := by
  have hoff : (Expr.encode code hr e ℓ).getD (R.spineOffset e (j + 1)) (code 1) = code 1 := by
    rw [R.encode_getD_spineOffset code hr e ℓ (j + 1) hj, hl]
  have harP := R.arity_spinePrefix e (j + 1) hj
  have hpre : ∀ p < Expr.arity (R.spinePrefix e (j + 1)).2, (Expr.encode code hr e ℓ).getD p (code 1) =
      (Expr.encode code hr (R.spinePrefix e (j + 1)).2 (R.spinePrefixLabels e ℓ (j + 1))).getD p (code 1) :=
    fun p hp => R.getD_encode_prefix hj ℓ (by rw [← harP]; exact hp)
  obtain ⟨g0, a, bb⟩ := ℓD
  rw [normLC_iff]
  constructor
  · rintro ⟨ht, hP, hA⟩
    have hg : g0 = 1 := code.injective (ht.trans hoff)
    have ha : a = R.spinePrefixLabels e ℓ (j + 1) := R.encode_inj code hr _ (list_eq_of_getD (code 1)
      (Expr.length_encode _ _ _ _) (Expr.length_encode _ _ _ _) fun p hp => (hP p hp).trans (hpre p hp))
    subst hg ha
    have hA' := SrcOK.mono hoff (fun i p b hi hs => hpre p (adjSrcN_lt S _ hG i p b hi hs)) hA
    obtain ⟨x, rfl⟩ := exists_adjLabels_of_srcOK S _ hG _ bb hA'
    exact ⟨x, rfl⟩
  · rintro ⟨x, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hoff.symm, fun p hp => (hpre p hp).symm,
      SrcOK.mono hoff.symm (fun i p b hi hs => (hpre p (adjSrcN_lt S _ hG i p b hi hs)).symm)
        (srcOK_adjLabels S _ hG _ x)⟩

open Classical in
include hj in
/-- **At the labels read before the cap, with the last label `1`**, the copied records sum to the records of the
doubled prefix at the adjoint labels. -/
theorem sum_cond_eq_of_last {t : Fin (R.legArity laws CL e) → Fin q} {ℓ : Expr.Labels R.Perms R.readerCount e}
    (hℓ : R.capLabels code hr CL e j t = some ℓ) (hl : R.lastLab e ℓ (j + 1) = 1) :
    (∑ ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG),
      if (∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p))
      then R.recordOf laws (normD e j hG) ℓD else 0) =
      ∑ x, R.recordOf laws (normD e j hG) ((1 : R.Perms), R.spinePrefixLabels e ℓ (j + 1),
        adjLabels A _ hG (R.spinePrefixLabels e ℓ (j + 1)) x) := by
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter fun ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG) =>
      ∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p)) =
      Finset.univ.image fun x => ((1 : R.Perms), R.spinePrefixLabels e ℓ (j + 1),
        adjLabels A _ hG (R.spinePrefixLabels e ℓ (j + 1)) x) := by
    ext ℓD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [cond_iff_normLC hj hℓ, normLC_iff_image hj hl]
    exact ⟨fun ⟨x, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩
  rw [hf, Finset.sum_image]
  intro x _ y _ hxy
  exact adjLabels_injective S _ hG _ (congrArg (fun z => z.2.2) hxy)

open Classical in
include hj in
/-- With the last label not `1`, the copied records vanish (the top label is not `1`). -/
theorem sum_cond_eq_zero_of_not_last {t : Fin (R.legArity laws CL e) → Fin q} {ℓ : Expr.Labels R.Perms R.readerCount e}
    (hℓ : R.capLabels code hr CL e j t = some ℓ) (hl : R.lastLab e ℓ (j + 1) ≠ 1) :
    (∑ ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG),
      if (∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p))
      then R.recordOf laws (normD e j hG) ℓD else 0) = 0 := by
  refine Finset.sum_eq_zero fun ℓD _ => ?_
  split_ifs with hc
  · rw [cond_iff_normLC hj hℓ] at hc
    obtain ⟨g0, a, bb⟩ := ℓD
    have ht := ((normLC_iff ℓ g0 a bb).1 hc).1
    rw [R.encode_getD_spineOffset code hr e ℓ (j + 1) hj] at ht
    have hg := code.injective ht
    refine R.recordOf_eq_zero_of_not_consistent laws _ _ fun hcons => hl ?_
    rw [← hg]
    exact hcons.2
  · rfl

open Classical in
include hj in
/-- Without labels read before the cap, no labelling of the doubled prefix is read on the legs. -/
theorem sum_cond_eq_zero_of_none (hn : Nonempty (Expr.Labels R.Perms R.readerCount e))
    {t : Fin (R.legArity laws CL e) → Fin q} (hℓ : R.capLabels code hr CL e j t = none) :
    (∑ ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG),
      if (∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p))
      then R.recordOf laws (normD e j hG) ℓD else 0) = 0 := by
  refine Finset.sum_eq_zero fun ℓD _ => ?_
  split_ifs with hc
  · exfalso
    obtain ⟨g0, a, bb⟩ := ℓD
    have harP := R.arity_spinePrefix e (j + 1) hj
    set ℓ' := R.prefixWith e (Classical.choice hn) (j + 1) a with hℓ'
    have henc := R.encode_prefixWith code hr e (Classical.choice hn) (j + 1) a hj
    have hlenP : (Expr.encode code hr (R.spinePrefix e (j + 1)).2 a).length = R.spineOffset e (j + 1) + 1 := by
      rw [Expr.length_encode, harP]
    have H1 : ∀ i : Fin (Expr.arity e), i.val < R.capPre e j →
        CL.termBlocks code e i (Expr.codeTuple code hr e ℓ' i) = some (blocksOf (CL.termWidth e) t i) := by
      intro i hi
      have hi' : i.val < Expr.arity (R.spinePrefix e (j + 1)).2 := by rw [harP]; exact hi
      have hc' := hc ⟨1 + i.val, by change _ < 1 + _ + _; omega⟩ i false (normSrc_of_eq hj (normSrcN_prefix hi'))
      have e1 := R.getD_encode_eq_codeTuple code hr (normD e j hG) (g0, a, bb)
        ⟨1 + i.val, by change _ < 1 + _ + _; omega⟩
      have e2 := R.getD_encode_eq_codeTuple code hr e ℓ' i
      simp only at e1
      have e3 : (Expr.encode code hr (normD e j hG) (g0, a, bb)).getD (1 + i.val) (code 1) =
          (Expr.encode code hr (R.spinePrefix e (j + 1)).2 a).getD i.val (code 1) :=
        getD_cons_append_left (by rw [Expr.length_encode]; exact hi')
      have e4 : (Expr.encode code hr e ℓ').getD i.val (code 1) =
          (Expr.encode code hr (R.spinePrefix e (j + 1)).2 a).getD i.val (code 1) := by
        rw [henc, List.getD_append _ _ _ _ (by rw [hlenP]; exact hi)]
      rw [← e2, e4, ← e3, e1]
      exact hc'
    have H2 : ∀ i : Fin (Expr.arity e), R.capPre e j ≤ i.val →
        Expr.codeTuple code hr e ℓ' i = Expr.codeTuple code hr e (Classical.choice hn) i := by
      intro i hi
      have e2 := R.getD_encode_eq_codeTuple code hr e ℓ' i
      have e5 := R.getD_encode_eq_codeTuple code hr e (Classical.choice hn) i
      rw [← e2, ← e5, henc, List.getD_append_right _ _ _ _ (by rw [hlenP]; exact hi), hlenP, getD_drop]
      congr 1
      simp only [capPre] at hi
      omega
    obtain ⟨ℓ'', h''⟩ := R.capLabels_isSome code hr CL (t := t) (j := j) hn ℓ' H1 H2
    rw [hℓ] at h''
    cases h''
  · rfl

end NormSum

/-! ### The doubled prefix with the root read -/

section Root

variable {code hr}
variable {laws : R.Laws} {A : R.TermAdjoints laws}

/-- **The record of an identity before a closed expression**: the record of the expression when the label of the
identity is `1` and the top label is the product of the top labels, zero otherwise. -/
theorem recordOf_comp_id (N : Expr R.signature [] []) (g g' : R.Perms) (ℓN : Expr.Labels R.Perms R.readerCount N) :
    R.recordOf laws (Expr.comp (Expr.id []) N) (g, g', ℓN) =
      if R.topLabel N ℓN * g' = g ∧ (1 : R.Perms) = g' then R.recordOf laws N ℓN else 0 := by
  rw [R.recordOf_eq_weight laws, R.recordOf_eq_weight laws]
  change ∑ s, (R.termX laws (Expr.comp (Expr.id []) N) (g, g', ℓN) *ᵥ R.unitVec) (s, ()) * R.rootWeight s =
    if R.topLabel N ℓN * g' = g ∧ (1 : R.Perms) = g' then
      ∑ s, (R.termX laws N ℓN *ᵥ R.unitVec) (s, ()) * R.rootWeight s else 0
  rw [R.atUnit_term_comp laws, R.atUnit_term_id laws]
  change ∑ s, ((if R.topLabel N ℓN * g' = g then
      R.termX laws N ℓN * (if (1 : R.Perms) = g' then 1 else 0) else 0) *ᵥ R.unitVec) (s, ()) * R.rootWeight s = _
  by_cases h1 : R.topLabel N ℓN * g' = g <;> by_cases h2 : (1 : R.Perms) = g' <;> simp [h1, h2]

variable (S : AdjSources A code hr)

/-- **The doubled prefix with `σ = π_1^*` at the root**: an identity on the empty word before `P ; P†`, whose label
reads the root label of the expression. -/
abbrev rootD (e : Expr R.signature [] []) (j : ℕ) (hG : A.Good (R.spinePrefix e (j + 1)).2) :
    Expr R.signature [] [] :=
  Expr.comp (Expr.id []) (normD e j hG)

/-- **The positions of the expression read by the doubled prefix with the root**: the label of the identity at the
root label, the doubled prefix by `normSrc`, the top label free. -/
def rootSrc (e : Expr R.signature [] []) (j : ℕ) (hG : A.Good (R.spinePrefix e (j + 1)).2) (h0 : 0 < Expr.arity e)
    (i : Fin (Expr.arity (rootD e j hG))) : Option (Fin (Expr.arity e) × Bool) :=
  if i.val = 0 then none
  else if i.val = 1 then some (⟨0, h0⟩, false)
  else if h : i.val - 2 < Expr.arity (normD e j hG) then normSrc S e j hG ⟨i.val - 2, h⟩ else none

variable {S}
variable {e : Expr R.signature [] []} {j : ℕ} {hG : A.Good (R.spinePrefix e (j + 1)).2} {h0 : 0 < Expr.arity e}

/-- Coupon `1` of the root diagram has source coupon `0`, unbarred. -/
theorem rootSrc_of_one {i : Fin (Expr.arity (rootD e j hG))} (h : i.val = 1) :
    rootSrc S e j hG h0 i = some (⟨0, h0⟩, false) := by
  unfold rootSrc
  simp [h]

/-- The sources of the root diagram at coupon `2 + i'` are those of the normal diagram at `i'`. -/
theorem rootSrc_of_norm {i : Fin (Expr.arity (rootD e j hG))} {i' : ℕ} (h : i.val = 2 + i')
    (hi' : i' < Expr.arity (normD e j hG)) : rootSrc S e j hG h0 i = normSrc S e j hG ⟨i', hi'⟩ := by
  unfold rootSrc
  have e1 : i.val - 2 = i' := by omega
  simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, ↓reduceIte, e1, hi', ↓reduceDIte]

/-- The three kinds of positions of the doubled prefix with the root. -/
theorem rootD_cases (i : Fin (Expr.arity (rootD e j hG))) :
    i.val = 0 ∨ i.val = 1 ∨ ∃ i', i.val = 2 + i' ∧ i' < Expr.arity (normD e j hG) := by
  have hi : i.val < 1 + 1 + Expr.arity (normD e j hG) := i.isLt
  by_cases h0 : i.val = 0
  · exact Or.inl h0
  by_cases h1 : i.val = 1
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr ⟨i.val - 2, by omega, by omega⟩)

omit hr in
/-- Coupon `1` of the root diagram has kind `0`. -/
theorem kindAt_rootD_one {i : Fin (Expr.arity (rootD e j hG))} (h : i.val = 1) :
    Expr.kindAt (rootD e j hG) i = 0 := by
  rw [kindAt_eq_getD]
  change (0 :: (Expr.kindIdx (Expr.id (S := R.signature) []) ++ Expr.kindIdx (normD e j hG))).getD i.val 0 = 0
  rw [h]
  rfl

omit hr in
/-- The kind of the root diagram at coupon `2 + i'` is the kind of the normal diagram at `i'`. -/
theorem kindAt_rootD_norm {i : Fin (Expr.arity (rootD e j hG))} {i' : ℕ} (h : i.val = 2 + i')
    (hi' : i' < Expr.arity (normD e j hG)) :
    Expr.kindAt (rootD e j hG) i = Expr.kindAt (normD e j hG) ⟨i', hi'⟩ := by
  rw [kindAt_eq_getD, kindAt_eq_getD]
  change (0 :: (Expr.kindIdx (Expr.id (S := R.signature) []) ++ Expr.kindIdx (normD e j hG))).getD i.val 0 =
    (Expr.kindIdx (normD e j hG)).getD i' 0
  rw [h, show 2 + i' = 1 + (Expr.kindIdx (Expr.id (S := R.signature) [])).length + i' from rfl]
  exact getD_cons_append_right _

/-- The code tuple of the root diagram at coupon `1` is the code of the second label. -/
theorem codeTuple_rootD_one {i : Fin (Expr.arity (rootD e j hG))} (h : i.val = 1)
    (ℓD : Expr.Labels R.Perms R.readerCount (rootD e j hG)) :
    Expr.codeTuple code hr (rootD e j hG) ℓD i = code ℓD.2.1 := by
  rw [← R.getD_encode_eq_codeTuple code hr]
  change (code ℓD.1 :: (Expr.encode code hr (Expr.id (S := R.signature) []) ℓD.2.1 ++
    Expr.encode code hr (normD e j hG) ℓD.2.2)).getD i.val (code 1) = _
  rw [h]
  rfl

/-- The code tuples of the root diagram on the normal copy. -/
theorem codeTuple_rootD_norm {i : Fin (Expr.arity (rootD e j hG))} {i' : ℕ} (h : i.val = 2 + i')
    (hi' : i' < Expr.arity (normD e j hG)) (ℓD : Expr.Labels R.Perms R.readerCount (rootD e j hG)) :
    Expr.codeTuple code hr (rootD e j hG) ℓD i = Expr.codeTuple code hr (normD e j hG) ℓD.2.2 ⟨i', hi'⟩ := by
  rw [← R.getD_encode_eq_codeTuple code hr, ← R.getD_encode_eq_codeTuple code hr]
  change (code ℓD.1 :: (Expr.encode code hr (Expr.id (S := R.signature) []) ℓD.2.1 ++
    Expr.encode code hr (normD e j hG) ℓD.2.2)).getD i.val (code 1) =
      (Expr.encode code hr (normD e j hG) ℓD.2.2).getD i' (code 1)
  rw [h, show 2 + i' = 1 + (Expr.encode code hr (Expr.id (S := R.signature) []) ℓD.2.1).length + i' from rfl]
  exact getD_cons_append_right _

omit hr in
/-- The first coupon of a closed expression has kind `0`. -/
theorem kindAt_zero_eq (e' : Expr R.signature [] []) (h : 0 < Expr.arity e') : Expr.kindAt e' ⟨0, h⟩ = 0 := by
  rw [kindAt_eq_getD]
  exact getD_kindIdx_zero e'

/-- **The kinds of the copied positions of the doubled prefix with the root agree.** -/
theorem rootSrc_kind (hj : j + 1 < R.capCount e) (i : Fin (Expr.arity (rootD e j hG))) (p : Fin (Expr.arity e))
    (b : Bool) (h : rootSrc S e j hG h0 i = some (p, b)) : Expr.kindAt (rootD e j hG) i = Expr.kindAt e p := by
  rcases rootD_cases i with hi | hi | ⟨i', hi, hi'⟩
  · unfold rootSrc at h
    simp [hi] at h
  · rw [rootSrc_of_one hi] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    rw [kindAt_rootD_one hi, kindAt_zero_eq]
  · rw [rootSrc_of_norm hi hi'] at h
    rw [kindAt_rootD_norm hi hi']
    exact normSrc_kind hj _ p b h

/-- **The inverted copies of the doubled prefix with the root are slot permutations.** -/
theorem rootSrc_perm (i : Fin (Expr.arity (rootD e j hG))) (p : Fin (Expr.arity e))
    (h : rootSrc S e j hG h0 i = some (p, true)) : Expr.kindAt (rootD e j hG) i = 0 := by
  rcases rootD_cases i with hi | hi | ⟨i', hi, hi'⟩
  · unfold rootSrc at h
    simp [hi] at h
  · rw [rootSrc_of_one hi] at h
    simp at h
  · rw [rootSrc_of_norm hi hi'] at h
    rw [kindAt_rootD_norm hi hi']
    exact normSrc_perm _ p h

variable {q : ℕ} {CL : RecordCodeLegs R laws q}

/-- **At the labels read before a cap, the root block of the tuple is the block of the label `1`** exactly when the
root label is `1`. -/
theorem root_block_iff {e' : Expr R.signature [] []} {j' : ℕ} {t : Fin (R.legArity laws CL e') → Fin q}
    {ℓ : Expr.Labels R.Perms R.readerCount e'} (hℓ : R.capLabels code hr CL e' j' t = some ℓ)
    (h0' : 0 < Expr.arity e') :
    CL.termBlocks code e' ⟨0, h0'⟩ (code 1) = some (blocksOf (CL.termWidth e') t ⟨0, h0'⟩) ↔ R.topLabel e' ℓ = 1 := by
  obtain ⟨-, hblk, -⟩ := R.capLabels_spec code hr CL hℓ
  have hb0 := hblk ⟨0, h0'⟩ (by show 0 < R.spineOffset e' (j' + 1) + 1; omega)
  have hc0 : Expr.codeTuple code hr e' ℓ ⟨0, h0'⟩ = code (R.topLabel e' ℓ) := by
    rw [← R.getD_encode_eq_codeTuple code hr]
    exact R.getD_encode_zero code hr e' ℓ
  rw [hc0] at hb0
  constructor
  · intro h
    exact (code.injective (CL.termBlocks_injective code e' ⟨0, h0'⟩ _ _ _ h hb0)).symm
  · intro h
    rw [h] at hb0
    exact hb0

/-- **The copied codes of the doubled prefix with the root are read** exactly when the label of the identity reads
the root label and those of the doubled prefix are read. -/
theorem condR_iff (t : Fin (R.legArity laws CL e) → Fin q) (ℓD : Expr.Labels R.Perms R.readerCount (rootD e j hG)) :
    (∀ i p b, rootSrc S e j hG h0 i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (rootD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p)) ↔
      CL.termBlocks code e ⟨0, h0⟩ (code ℓD.2.1) = some (blocksOf (CL.termWidth e) t ⟨0, h0⟩) ∧
      ∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD.2.2 i)) =
          some (blocksOf (CL.termWidth e) t p) := by
  constructor
  · intro H
    refine ⟨?_, fun i p b hN => ?_⟩
    · have h1 : (⟨1, by change 1 < 1 + 1 + _; omega⟩ : Fin (Expr.arity (rootD e j hG))).val = 1 := rfl
      have := H _ _ false (rootSrc_of_one h1)
      rwa [codeTuple_rootD_one h1] at this
    · have hlt : 2 + i.val < Expr.arity (rootD e j hG) := by
        change 2 + i.val < 1 + 1 + Expr.arity (normD e j hG); omega
      have h1 : (⟨2 + i.val, hlt⟩ : Fin (Expr.arity (rootD e j hG))).val = 2 + i.val := rfl
      have := H _ p b ((rootSrc_of_norm h1 i.isLt).trans hN)
      rwa [codeTuple_rootD_norm h1 i.isLt] at this
  · rintro ⟨H0, H1⟩ i p b hR
    rcases rootD_cases i with hi | hi | ⟨i', hi, hi'⟩
    · unfold rootSrc at hR
      simp [hi] at hR
    · rw [rootSrc_of_one hi] at hR
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hR)
      rw [codeTuple_rootD_one hi]
      exact H0
    · rw [rootSrc_of_norm hi hi'] at hR
      rw [codeTuple_rootD_norm hi hi']
      exact H1 _ p b hR

open Classical in
/-- **The doubled record of the doubled prefix with the root** is the doubled record of the doubled prefix when the
root block of the tuple is the block of the label `1`, zero otherwise. -/
theorem sum_rootD_eq (t : Fin (R.legArity laws CL e) → Fin q) :
    (∑ ℓD : Expr.Labels R.Perms R.readerCount (rootD e j hG),
      if (∀ i p b, rootSrc S e j hG h0 i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (rootD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p))
      then R.recordOf laws (rootD e j hG) ℓD else 0) =
      if CL.termBlocks code e ⟨0, h0⟩ (code 1) = some (blocksOf (CL.termWidth e) t ⟨0, h0⟩) then
        ∑ ℓN : Expr.Labels R.Perms R.readerCount (normD e j hG),
          if (∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
            (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓN i)) = some (blocksOf (CL.termWidth e) t p))
          then R.recordOf laws (normD e j hG) ℓN else 0
      else 0 := by
  simp only [condR_iff]
  have hrec : ∀ (g g' : R.Perms) (ℓN : Expr.Labels R.Perms R.readerCount (normD e j hG)),
      R.recordOf laws (rootD e j hG) (g, g', ℓN) =
        if R.topLabel (normD e j hG) ℓN * g' = g ∧ (1 : R.Perms) = g' then R.recordOf laws (normD e j hG) ℓN
        else 0 :=
    fun g g' ℓN => recordOf_comp_id (normD e j hG) g g' ℓN
  by_cases hC : CL.termBlocks code e ⟨0, h0⟩ (code 1) = some (blocksOf (CL.termWidth e) t ⟨0, h0⟩)
  · simp only [hC, ↓reduceIte]
    symm
    refine Fintype.sum_of_injective
      (fun ℓN => ((R.topLabel (normD e j hG) ℓN, (1 : R.Perms), ℓN) :
        Expr.Labels R.Perms R.readerCount (rootD e j hG)))
      (fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).2) _ _ (fun ℓD hn => ?_) (fun ℓN => ?_)
    · obtain ⟨g, g', ℓN⟩ := ℓD
      rw [hrec]
      split_ifs with h1 h2
      · obtain ⟨hg, rfl⟩ := h2
        rw [mul_one] at hg
        exact absurd ⟨ℓN, by simp only [hg]⟩ hn
      · rfl
      · rfl
    · rw [hrec]
      simp only [hC, true_and, mul_one, and_self, ↓reduceIte]
  · simp only [hC, ↓reduceIte]
    refine Finset.sum_eq_zero fun ℓD _ => ?_
    obtain ⟨g, g', ℓN⟩ := ℓD
    rw [hrec]
    split_ifs with h1 h2
    · obtain ⟨-, rfl⟩ := h2
      exact absurd h1.1 hC
    · rfl
    · rfl

end Root

section NormTrace

variable {code hr}
variable {laws : R.Laws} {q : ℕ} {CL : RecordCodeLegs R laws q} (A : R.TermAdjoints laws)

/-- **The trace of the local reduced operator at labels read before the cap**: the root trace times the records of
the doubled prefix at the adjoint labels when the last label of the prefix is `1` and the root carries `1`, zero
otherwise. -/
theorem trace_capMLoc_of_labels (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w []) (hc : IsCapSystem c)
    {j : ℕ} (hj : j < R.capCount c) (hG : A.Good (R.spinePrefix (Expr.comp m c) (j + 1)).2)
    {t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q} {ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)}
    (hℓ : R.capLabels code hr CL (Expr.comp m c) j t = some ℓ) :
    (R.capMLoc code hr CL (Expr.comp m c) j t).trace =
      if R.lastLab (Expr.comp m c) ℓ (j + 1) = 1 ∧ R.topLabel (Expr.comp m c) ℓ = 1 then
        L.complexEmbedding (R.rootMat.trace * ∑ x, R.recordOf laws (normD (Expr.comp m c) j hG)
          ((1 : R.Perms), R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1),
            adjLabels A _ hG (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)) x)) else 0 := by
  have hj1 : j + 1 < R.capCount (Expr.comp m c) := by simp only [capCount]; omega
  have hiff : (Expr.encode code hr (Expr.comp m c) ℓ)[R.spineOffset (Expr.comp m c) (j + 1)]? = some (code 1) ↔
      R.lastLab (Expr.comp m c) ℓ (j + 1) = 1 := by
    rw [R.getElem?_encode_eq_some code hr _ ℓ _ (lt_of_lt_of_le (Nat.lt_succ_self _) (R.le_arity_of_spinePrefix hj1)),
      R.encode_getD_spineOffset code hr _ ℓ (j + 1) hj1]
    exact code.injective.eq_iff
  unfold capMLoc
  rw [hℓ]
  by_cases hl : R.lastLab (Expr.comp m c) ℓ (j + 1) = 1
  · by_cases h0 : R.topLabel (Expr.comp m c) ℓ = 1
    · simp only [hiff.2 hl, hl, h0, and_self, ↓reduceIte]
      rw [Matrix.trace_sum, ← R.sum_normSqL_eq_doubledAt A hRS hself m c ℓ j hj hl hG, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact R.trace_spineMK laws (R.capBoundL_le CL) hc j hj _ _ _
    · simp only [hiff.2 hl, h0, and_false, ↓reduceIte, Matrix.trace_zero]
  · simp only [hl, false_and, ↓reduceIte, mt hiff.1 hl]
    simp

/-- **The squared norm before every local cap lies in the family of the code legs with zero adjoined**
(Lemma 15.23, the norms of `capRuleL`): the trace of the local reduced operator is the root trace times the doubled
record of the prefix with the root read (`σ = π_1^*` at the root), on the legs. -/
theorem norms_capMLoc (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root) (S : AdjSources A code hr)
    {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e) (hgood : A.Good e) {j : ℕ} (hj : j < R.capSteps e) :
    ∃ f ∈ (planarFamily R laws CL).withZero.scaled.functions (R.legArity laws CL e),
      ∀ t, L.complexEmbedding (f t) = (R.capMLoc code hr CL e j t).trace := by
  classical
  obtain ⟨w, t0, c, rfl, hc, hcount⟩ := R.capCount_of_shape he
  rw [hcount] at hj
  have hj1 : j + 1 < R.capCount (Expr.comp (Bend.readAll t0) c) := by simp only [capCount]; omega
  have hG := good_spinePrefix A (Expr.comp (Bend.readAll t0) c) (j + 1) hgood
  have h0 : 0 < Expr.arity (Expr.comp (Bend.readAll t0) c) :=
    lt_of_lt_of_le (Nat.succ_pos _) (R.le_arity_of_spinePrefix hj1)
  have hzero : (∀ t, (R.capMLoc code hr CL (Expr.comp (Bend.readAll t0) c) j t).trace = 0) →
      ∃ f ∈ (planarFamily R laws CL).withZero.scaled.functions (R.legArity laws CL (Expr.comp (Bend.readAll t0) c)),
        ∀ t, L.complexEmbedding (f t) = (R.capMLoc code hr CL (Expr.comp (Bend.readAll t0) c) j t).trace :=
    fun h => ⟨0, ⟨1, one_ne_zero, 0, Or.inr rfl, (one_smul _ _).symm⟩, fun t => by
      rw [h t]; exact map_zero L.complexEmbedding⟩
  by_cases hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t0) c))
  · by_cases htr : R.rootMat.trace = 0
    · refine hzero fun t => ?_
      cases hℓ : R.capLabels code hr CL _ j t with
      | none => unfold capMLoc; rw [hℓ]; simp
      | some ℓ => rw [R.trace_capMLoc_of_labels A hRS hself _ c hc hj hG hℓ]; simp [htr]
    · obtain ⟨f, hf, hfe⟩ := exists_mem_withZero_of_doubledB code (maskedRecordsInFamily_planarFamily R laws CL code hr)
        (R.doubledRecordB_of_src code hr CL _ (rootD _ j hG) (rootSrc S _ j hG h0) (rootSrc_kind hj1) rootSrc_perm _
          htr)
      refine ⟨f, hf, fun t => ?_⟩
      rw [hfe t, sum_rootD_eq]
      cases hℓ : R.capLabels code hr CL _ j t with
      | none =>
        rw [sum_cond_eq_zero_of_none hj1 hn hℓ]
        unfold capMLoc
        rw [hℓ]
        simp
      | some ℓ =>
        rw [R.trace_capMLoc_of_labels A hRS hself _ c hc hj hG hℓ]
        have hroot := root_block_iff hℓ h0
        by_cases hl : R.lastLab _ ℓ (j + 1) = 1
        · rw [sum_cond_eq_of_last hj1 hℓ hl]
          by_cases ht1 : R.topLabel _ ℓ = 1
          · simp only [hroot.mpr ht1, hl, ht1, and_self, ↓reduceIte]
          · simp only [mt hroot.mp ht1, hl, ht1, and_false, ↓reduceIte, mul_zero, map_zero]
        · rw [sum_cond_eq_zero_of_not_last hj1 hℓ hl]
          simp [hl]
  · refine hzero fun t => ?_
    have : R.capLabels code hr CL _ j t = none := by unfold capLabels; simp [hn]
    unfold capMLoc
    rw [this]
    simp

end NormTrace

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
