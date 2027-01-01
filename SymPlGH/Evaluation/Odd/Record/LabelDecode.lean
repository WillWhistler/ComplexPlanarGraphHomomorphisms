module

public import SymPlGH.Evaluation.Odd.Record.PostfixLabels
public import SymPlGH.Evaluation.Odd.Record.KindTokens

/-!
# Which label words are codes of labels

See Section 15.

A word of the alphabet `Fin d` is read back as labels of an expression (`Expr.decode`) exactly when
it has one symbol for each label position and each symbol fits its position: a slot permutation
position takes a code of a slot permutation, the slot position of a reader on the letter `a` takes
a number below the number of slots of `a`. The positions in the order of the label word are read
from the tokens (`Expr.kindIdx`, `kindTokensProgram`); the test is `checkK`
(`decode_iff_checkK`), and a word that passes it is the code of its labels
(`eq_encode_of_checkK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

/-- A symbol fits a label position. -/
def okKind (valid : List ℕ) (rc : ℕ → ℕ) (k c : ℕ) : Bool :=
  if k = 0 then decide (c ∈ valid) else decide (c < rc (k - 1))

/-- **The test of a label word**: one symbol per position, each fitting its position. -/
def checkK (valid : List ℕ) (rc : ℕ → ℕ) (K cs : List ℕ) : Bool :=
  decide (K.length = cs.length) && (K.zip cs).all fun p => okKind valid rc p.1 p.2

/-- The label check of a nonempty list checks the first kind and code, then the rest. -/
theorem checkK_cons (valid : List ℕ) (rc : ℕ → ℕ) (k c : ℕ) (K cs : List ℕ) :
    checkK valid rc (k :: K) (c :: cs) = (okKind valid rc k c && checkK valid rc K cs) := by
  simp only [checkK, List.length_cons, List.zip_cons_cons, List.all_cons]
  cases okKind valid rc k c <;> simp

/-- The label check of concatenations of lists of matching lengths is the conjunction of the two checks. -/
theorem checkK_append (valid : List ℕ) (rc : ℕ → ℕ) (K₁ K₂ cs₁ cs₂ : List ℕ)
    (h : K₁.length = cs₁.length) :
    checkK valid rc (K₁ ++ K₂) (cs₁ ++ cs₂) = (checkK valid rc K₁ cs₁ && checkK valid rc K₂ cs₂) := by
  simp only [checkK, List.length_append, List.zip_append h, List.all_append, h]
  by_cases h2 : K₂.length = cs₂.length
  · simp [h2]
  · simp [h2]

/-- A passing label check has as many kinds as codes. -/
theorem length_eq_of_checkK {valid : List ℕ} {rc : ℕ → ℕ} {K cs : List ℕ}
    (h : checkK valid rc K cs = true) : K.length = cs.length := by
  simp only [checkK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

variable (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (valid : List ℕ) (rc : ℕ → ℕ)
  (hvalid : ∀ c : ℕ, c ∈ valid ↔ ∃ g : G, (code g).val = c) (hrc : ∀ a : Fin n, rc a.val = readers a)

include hvalid hrc in
/-- **The code of labels passes the test.** -/
theorem checkK_encode : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
    checkK valid rc ((Expr.kindIdx e).map Fin.val) ((Expr.encode code hr e ℓ).map Fin.val) = true
  | _, _, .coupon _, g => by
    simp [Expr.kindIdx, Expr.encode, checkK, okKind, hvalid]
  | _, _, .id _, g => by
    simp [Expr.kindIdx, Expr.encode, checkK, okKind, hvalid]
  | _, _, .read a, ℓ => by
    simp [Expr.kindIdx, Expr.encode, checkK, okKind, hvalid, hrc, Expr.readerLetter]
  | _, _, .comp f g, ℓ => by
    simp only [Expr.kindIdx, Expr.encode, List.map_cons, List.map_append, checkK_cons]
    rw [checkK_append valid rc _ _ _ _ (by simp [Expr.length_kindIdx, Expr.length_encode]),
      checkK_encode f ℓ.2.1, checkK_encode g ℓ.2.2]
    simp [okKind, hvalid]
  | _, _, .tensor f g, ℓ => by
    simp only [Expr.kindIdx, Expr.encode, List.map_cons, List.map_append, checkK_cons]
    rw [checkK_append valid rc _ _ _ _ (by simp [Expr.length_kindIdx, Expr.length_encode]),
      checkK_encode f ℓ.2.1, checkK_encode g ℓ.2.2]
    simp [okKind, hvalid]

include hvalid hrc in
/-- **A word that passes the test is the code of labels.** -/
theorem eq_encode_of_checkK : ∀ {u v : List (Fin n)} (e : Expr S u v) (cs : List (Fin d)),
    checkK valid rc ((Expr.kindIdx e).map Fin.val) (cs.map Fin.val) = true → ∃ ℓ : Expr.Labels G readers e,
      cs = Expr.encode code hr e ℓ
  | _, _, .coupon _, cs, h => by
    match cs, h with
    | [c], h =>
      simp only [Expr.kindIdx, List.map_cons, List.map_nil, checkK_cons, okKind, Fin.val_zero,
        ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hvalid] at h
      obtain ⟨⟨g, hg⟩, -⟩ := h
      exact ⟨g, by simp [Expr.encode, Fin.ext hg]⟩
    | [], h => simp [Expr.kindIdx, checkK] at h
    | _ :: _ :: _, h => simp [Expr.kindIdx, checkK] at h
  | _, _, .id _, cs, h => by
    match cs, h with
    | [c], h =>
      simp only [Expr.kindIdx, List.map_cons, List.map_nil, checkK_cons, okKind, Fin.val_zero,
        ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hvalid] at h
      obtain ⟨⟨g, hg⟩, -⟩ := h
      exact ⟨g, by simp [Expr.encode, Fin.ext hg]⟩
    | [], h => simp [Expr.kindIdx, checkK] at h
    | _ :: _ :: _, h => simp [Expr.kindIdx, checkK] at h
  | _, _, .read a, cs, h => by
    match cs, h with
    | [c, c'], h =>
      simp only [Expr.kindIdx, List.map_cons, List.map_nil, checkK_cons, okKind, Fin.val_zero,
        Fin.val_succ, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hvalid,
        show a.val + 1 ≠ 0 by omega, Nat.add_sub_cancel, hrc] at h
      obtain ⟨⟨g, hg⟩, hc', -⟩ := h
      exact ⟨(g, ⟨c'.val, hc'⟩), by simp [Expr.encode, Fin.ext hg, Expr.readerLetter]⟩
    | [], h => simp [Expr.kindIdx, checkK] at h
    | [_], h => simp [Expr.kindIdx, checkK] at h
    | _ :: _ :: _ :: _, h => simp [Expr.kindIdx, checkK] at h
  | _, _, .comp f g, cs, h => by
    match cs, h with
    | [], h => simp [Expr.kindIdx, checkK] at h
    | c :: cs, h =>
      have hl := length_eq_of_checkK h
      simp only [Expr.kindIdx, List.length_cons, List.length_append, List.length_map] at hl
      rw [← List.take_append_drop (((Expr.kindIdx f).map Fin.val).length) cs] at h
      simp only [Expr.kindIdx, List.map_cons, List.map_append, checkK_cons] at h
      rw [checkK_append valid rc _ _ _ _ (by simp; omega)] at h
      simp only [okKind, Fin.val_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hvalid] at h
      obtain ⟨⟨y, hy⟩, h1, h2⟩ := h
      obtain ⟨ℓf, hf⟩ := eq_encode_of_checkK f (cs.take ((Expr.kindIdx f).map Fin.val).length) (by simpa [List.map_take] using h1)
      obtain ⟨ℓg, hg⟩ := eq_encode_of_checkK g (cs.drop ((Expr.kindIdx f).map Fin.val).length) (by simpa [List.map_drop] using h2)
      refine ⟨(y, ℓf, ℓg), ?_⟩
      rw [← List.take_append_drop (((Expr.kindIdx f).map Fin.val).length) cs, hf, hg]
      simp [Expr.encode, Fin.ext hy]
  | _, _, .tensor f g, cs, h => by
    match cs, h with
    | [], h => simp [Expr.kindIdx, checkK] at h
    | c :: cs, h =>
      have hl := length_eq_of_checkK h
      simp only [Expr.kindIdx, List.length_cons, List.length_append, List.length_map] at hl
      rw [← List.take_append_drop (((Expr.kindIdx f).map Fin.val).length) cs] at h
      simp only [Expr.kindIdx, List.map_cons, List.map_append, checkK_cons] at h
      rw [checkK_append valid rc _ _ _ _ (by simp; omega)] at h
      simp only [okKind, Fin.val_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hvalid] at h
      obtain ⟨⟨y, hy⟩, h1, h2⟩ := h
      obtain ⟨ℓf, hf⟩ := eq_encode_of_checkK f (cs.take ((Expr.kindIdx f).map Fin.val).length) (by simpa [List.map_take] using h1)
      obtain ⟨ℓg, hg⟩ := eq_encode_of_checkK g (cs.drop ((Expr.kindIdx f).map Fin.val).length) (by simpa [List.map_drop] using h2)
      refine ⟨(y, ℓf, ℓg), ?_⟩
      rw [← List.take_append_drop (((Expr.kindIdx f).map Fin.val).length) cs, hf, hg]
      simp [Expr.encode, Fin.ext hy]

include hr hvalid hrc in
/-- **A label word is read back exactly when it passes the test.** -/
theorem decode_iff_checkK {u v : List (Fin n)} (e : Expr S u v) (cs : List (Fin d)) :
    (∃ ℓ : Expr.Labels G readers e, Expr.decode code e cs = some (ℓ, [])) ↔ checkK valid rc ((Expr.kindIdx e).map Fin.val) (cs.map Fin.val) = true := by
  constructor
  · rintro ⟨ℓ, h⟩
    have := Expr.eq_encode_of_decode code hr e cs ℓ [] h
    rw [List.append_nil] at this
    rw [this]
    exact checkK_encode code hr valid rc hvalid hrc e ℓ
  · intro h
    obtain ⟨ℓ, rfl⟩ := eq_encode_of_checkK code hr valid rc hvalid hrc e cs h
    exact ⟨ℓ, by simpa using Expr.decode_encode code hr e ℓ []⟩

end SymPlGH.Evaluation.Odd.Record
