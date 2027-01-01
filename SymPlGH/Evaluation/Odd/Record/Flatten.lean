module

public import SymPlGH.Evaluation.Odd.Record.Expression

/-!
# The record on tuples of one alphabet

Theorem 12.10 (a description of a table `F` on polynomially many
variables of fixed finite sorts is constructed, the sum ranging over the whole product of the label sets,
invalid assignments having value zero), Lemma 12.1 (labels of fixed finite sorts), Lemma 15.18 (the record
is specified on polynomially many labels).

The labels of an expression (`Expr.Labels`: a slot permutation on every reference edge, a slot
at every reader) are written in one alphabet `Fin d` large enough for the slot permutations and
for every reader: `Expr.encode` prints them in a fixed order, `Expr.decode` reads them back from
the front of a word. The record on tuples (`Expr.tupleRecord`) reads the labels from a tuple of
length `arity`, and is zero when the tuple is not the code of labels. Its sum over all tuples
is the sum of the record (`tupleRecord_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BigOperators

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

namespace Expr

/-- The number of labels of an expression. -/
def arity : ∀ {u v : List (Fin n)}, Expr S u v → ℕ
  | _, _, coupon _ => 1
  | _, _, id _ => 1
  | _, _, read _ => 2
  | _, _, comp f g => 1 + arity f + arity g
  | _, _, tensor f g => 1 + arity f + arity g

/-- The letter of a reader label. -/
def readerLetter (hr : ∀ a, readers a ≤ d) {a : Fin n} (i : Fin (readers a)) : Fin d :=
  Fin.castLE (hr a) i

/-- **The code of the labels** in the alphabet `Fin d`. -/
def encode (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Labels G readers e → List (Fin d)
  | _, _, coupon _, g => [code g]
  | _, _, id _, g => [code g]
  | _, _, read _, ℓ => [code ℓ.1, readerLetter hr ℓ.2]
  | _, _, comp f g, ℓ => code ℓ.1 :: (encode code hr f ℓ.2.1 ++ encode code hr g ℓ.2.2)
  | _, _, tensor f g, ℓ => code ℓ.1 :: (encode code hr f ℓ.2.1 ++ encode code hr g ℓ.2.2)

/-- Read a slot permutation from a letter. -/
def decodePerm (code : G ↪ Fin d) (c : Fin d) : Option G := by
  classical
  exact if h : ∃ y, code y = c then some h.choose else none

/-- Decoding the code of a label gives the label. -/
theorem decodePerm_code (code : G ↪ Fin d) (y : G) : decodePerm code (code y) = some y := by
  classical
  have h : ∃ y', code y' = code y := ⟨y, rfl⟩
  unfold decodePerm
  simp only [h, ↓reduceDIte]
  exact congrArg some (code.injective h.choose_spec)

/-- A code that decodes to a label is the code of that label. -/
theorem eq_of_decodePerm (code : G ↪ Fin d) {c : Fin d} {y : G} (h : decodePerm code c = some y) :
    code y = c := by
  classical
  simp only [decodePerm] at h
  split_ifs at h with hc
  cases h
  exact hc.choose_spec

/-- **Reading the labels back** from the front of a word. -/
def decode (code : G ↪ Fin d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), List (Fin d) → Option (Labels G readers e × List (Fin d))
  | _, _, coupon _, w =>
      match w with
      | [] => none
      | c :: rest => (decodePerm code c).map fun g => (g, rest)
  | _, _, id _, w =>
      match w with
      | [] => none
      | c :: rest => (decodePerm code c).map fun g => (g, rest)
  | _, _, read a, w =>
      match w with
      | c :: c' :: rest =>
          (decodePerm code c).bind fun g =>
            if h : c'.val < readers a then some ((g, ⟨c'.val, h⟩), rest) else none
      | _ => none
  | _, _, comp f g, w =>
      match w with
      | [] => none
      | c :: rest =>
          (decodePerm code c).bind fun y =>
            (decode code f rest).bind fun p =>
              (decode code g p.2).map fun q => ((y, p.1, q.1), q.2)
  | _, _, tensor f g, w =>
      match w with
      | [] => none
      | c :: rest =>
          (decodePerm code c).bind fun y =>
            (decode code f rest).bind fun p =>
              (decode code g p.2).map fun q => ((y, p.1, q.1), q.2)

/-- Decoding the encoding of labels followed by any rest gives the labels and the rest. -/
theorem decode_encode (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e) (rest : List (Fin d)),
      decode code e (encode code hr e ℓ ++ rest) = some (ℓ, rest)
  | _, _, coupon _, g, rest => by
    change (decodePerm code (code g)).map (fun g => (g, rest)) = _
    rw [decodePerm_code code (g : G)]
    rfl
  | _, _, id _, g, rest => by
    change (decodePerm code (code g)).map (fun g => (g, rest)) = _
    rw [decodePerm_code code (g : G)]
    rfl
  | _, _, read a, ℓ, rest => by
    simp only [encode, decode, readerLetter, List.cons_append, List.nil_append, decodePerm_code,
      Option.bind_some]
    split_ifs with hc
    · rfl
    · exact absurd (by exact (ℓ.2 : Fin (readers a)).isLt) hc
  | _, _, comp f g, ℓ, rest => by
    simp only [encode, List.cons_append, List.append_assoc, decode, decodePerm_code,
      Option.bind_some, decode_encode code hr f, decode_encode code hr g, Option.map_some]
  | _, _, tensor f g, ℓ, rest => by
    simp only [encode, List.cons_append, List.append_assoc, decode, decodePerm_code,
      Option.bind_some, decode_encode code hr f, decode_encode code hr g, Option.map_some]

/-- A tuple that decodes to labels and a rest is the encoding of the labels followed by the rest. -/
theorem eq_encode_of_decode (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (w : List (Fin d)) (ℓ : Labels G readers e)
      (rest : List (Fin d)), decode code e w = some (ℓ, rest) → w = encode code hr e ℓ ++ rest
  | _, _, coupon _, w, ℓ, rest, h => by
    cases w with
    | nil => exact absurd h (by simp [decode])
    | cons c rest' =>
      have h' : (decodePerm code c).map (fun g => (g, rest')) = some (ℓ, rest) := h
      obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp [encode, eq_of_decodePerm code hg]
  | _, _, id _, w, ℓ, rest, h => by
    cases w with
    | nil => exact absurd h (by simp [decode])
    | cons c rest' =>
      have h' : (decodePerm code c).map (fun g => (g, rest')) = some (ℓ, rest) := h
      obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp [encode, eq_of_decodePerm code hg]
  | _, _, read a, w, ℓ, rest, h => by
    match w, h with
    | c :: c' :: rest', h =>
      simp only [decode, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h2⟩ := h
      split_ifs at h2 with hc
      simp only [Option.some.injEq] at h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      simp [encode, readerLetter, eq_of_decodePerm code hg]
  | _, _, comp f g, w, ℓ, rest, h => by
    match w, h with
    | c :: rest', h =>
      simp only [decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, p, hp, q, hq, he⟩ := h
      cases he
      have e1 := eq_encode_of_decode code hr f rest' p.1 p.2 hp
      have e2 := eq_encode_of_decode code hr g p.2 q.1 q.2 hq
      simp [encode, eq_of_decodePerm code hy, e1, e2]
  | _, _, tensor f g, w, ℓ, rest, h => by
    match w, h with
    | c :: rest', h =>
      simp only [decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, p, hp, q, hq, he⟩ := h
      cases he
      have e1 := eq_encode_of_decode code hr f rest' p.1 p.2 hp
      have e2 := eq_encode_of_decode code hr g p.2 q.1 q.2 hq
      simp [encode, eq_of_decodePerm code hy, e1, e2]

/-- The encoding of the labels of an expression has the arity of the expression as its length. -/
theorem length_encode (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
      (encode code hr e ℓ).length = arity e
  | _, _, coupon _, _ => rfl
  | _, _, id _, _ => rfl
  | _, _, read _, _ => rfl
  | _, _, comp f g, ℓ => by
    simp [encode, arity, length_encode code hr f, length_encode code hr g]
    omega
  | _, _, tensor f g, ℓ => by
    simp [encode, arity, length_encode code hr f, length_encode code hr g]
    omega

/-- **The record on tuples**: the record at the labels coded by the tuple, zero on a tuple that
is not such a code. -/
def tupleRecord {𝕜 : Type} [Zero 𝕜] (code : G ↪ Fin d) {e : Expr S [] []}
    (F : Labels G readers e → 𝕜) (t : Fin (arity e) → Fin d) : 𝕜 :=
  match decode code e (List.ofFn t) with
  | some (ℓ, []) => F ℓ
  | _ => 0

/-- The tuple of labels. -/
def codeTuple (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (e : Expr S [] [])
    (ℓ : Labels G readers e) : Fin (arity e) → Fin d :=
  fun i => (encode code hr e ℓ).get ⟨i.val, by rw [length_encode code hr e ℓ]; exact i.isLt⟩

/-- The list of the code tuple of a closed expression is the encoding of its labels. -/
theorem ofFn_codeTuple (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (e : Expr S [] [])
    (ℓ : Labels G readers e) : List.ofFn (codeTuple code hr e ℓ) = encode code hr e ℓ := by
  apply List.ext_get
  · simp [length_encode code hr e ℓ]
  · intro i h1 h2
    simp [codeTuple]

/-- **The sum of the record on tuples** is the sum of the record (Theorem 12.10: the sum over
the whole product of the label sets, invalid tuples having value zero). -/
theorem tupleRecord_sum [Fintype G] {𝕜 : Type} [AddCommMonoid 𝕜] (code : G ↪ Fin d)
    (hr : ∀ a, readers a ≤ d) (e : Expr S [] []) (F : Labels G readers e → 𝕜) :
    ∑ t, tupleRecord code F t = ∑ ℓ, F ℓ := by
  classical
  have inj : Function.Injective (codeTuple code hr e) := by
    intro ℓ ℓ' h
    have h' := congrArg List.ofFn h
    rw [ofFn_codeTuple, ofFn_codeTuple] at h'
    have hl := decode_encode code hr e ℓ []
    rw [List.append_nil, h', ← List.append_nil (encode code hr e ℓ'), decode_encode] at hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    exact hl.1.symm
  have value : ∀ ℓ, tupleRecord code F (codeTuple code hr e ℓ) = F ℓ := by
    intro ℓ
    simp only [tupleRecord, ofFn_codeTuple]
    have := decode_encode code hr e ℓ []
    rw [List.append_nil] at this
    rw [this]
  have zero : ∀ t, t ∉ Set.range (codeTuple code hr e) → tupleRecord code F t = 0 := by
    intro t ht
    unfold tupleRecord
    split
    · rename_i ℓ hd
      exfalso
      apply ht
      refine ⟨ℓ, ?_⟩
      apply List.ofFn_injective
      rw [ofFn_codeTuple]
      have := eq_encode_of_decode code hr e (List.ofFn t) ℓ [] hd
      rw [List.append_nil] at this
      rw [this]
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (codeTuple code hr e)))
    (fun t _ ht => zero t (fun ⟨z, hz⟩ => ht (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩)))]
  rw [Finset.sum_image (fun z _ z' _ h => inj h)]
  exact Finset.sum_congr rfl fun ℓ _ => value ℓ

end Expr

end SymPlGH.Evaluation.Odd.Record
