module

public import SymPlGH.Evaluation.Odd.Record.Expression

/-!
# Tagged closed diagrams and their records on tuples

See Theorems 17.23 and 12.10: readers are placed at the half-edges and summed independently over all
reader ports, so that multilinearity and the identity resolutions recover the input and summing all tags restores
the untagged closed diagram; the result is a table on polynomially many variables of fixed finite sorts, summed
over the whole product of the label sets, invalid assignments having value zero.

A plane expression (`Odd.Record.Expr`: coupons, identities, readers on one letter, composition,
tensor product) is evaluated with a tag at every reader:

* `Tags readers e`: one tag of its letter at every reader of `e`;
* `taggedValue`: the value of `e` with every reader replaced by the matrix of its tag;
* `sum_taggedValue`: when the tags of every letter sum to the identity, summing over all
  tags gives the value of `e` (multilinearity of composition and tensor product);
* `tagCount`, `encodeTags`, `decodeTags`: the tags written as a word of the
  alphabet `Fin d`, one letter per reader, and read back;
* `tupleTagged`: a function on tags read on tuples of length `tagCount e`, zero on tuples
  that are not codes of tags; `sum_tupleTagged`: it has the same sum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.Expr (value)
open Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n} (readers : Fin n → ℕ)

/-- **The tags of an expression**: one tag of its letter at every reader. -/
def Tags : ∀ {u v : List (Fin n)}, Expr S u v → Type
  | _, _, Expr.coupon _ => Unit
  | _, _, Expr.id _ => Unit
  | _, _, Expr.read a => Fin (readers a)
  | _, _, Expr.comp f g => Tags f × Tags g
  | _, _, Expr.tensor f g => Tags f × Tags g

/-- The tags are finite. -/
@[instance_reducible]
def tagsFintype : ∀ {u v : List (Fin n)} (e : Expr S u v), Fintype (Tags readers e)
  | _, _, Expr.coupon _ => inferInstanceAs (Fintype Unit)
  | _, _, Expr.id _ => inferInstanceAs (Fintype Unit)
  | _, _, Expr.read a => inferInstanceAs (Fintype (Fin (readers a)))
  | _, _, Expr.comp f g => @instFintypeProd _ _ (tagsFintype f) (tagsFintype g)
  | _, _, Expr.tensor f g => @instFintypeProd _ _ (tagsFintype f) (tagsFintype g)

instance {u v : List (Fin n)} (e : Expr S u v) : Fintype (Tags readers e) := tagsFintype readers e

variable {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (tag : ∀ a, Fin (readers a) → Matrix (Fin (dim a)) (Fin (dim a)) 𝕜)

/-- **The value at fixed tags**: every reader replaced by the matrix of its tag. -/
def taggedValue : ∀ {u v : List (Fin n)} (e : Expr S u v), Tags readers e →
    Matrix (WordIdx dim v) (WordIdx dim u) 𝕜
  | _, _, Expr.coupon k, _ => mat k
  | _, _, Expr.id _, _ => 1
  | _, _, Expr.read a, i => tag a i ⊗ₖ (1 : Matrix Unit Unit 𝕜)
  | _, _, Expr.comp f g, ℓ => taggedValue g ℓ.2 * taggedValue f ℓ.1
  | _, _, Expr.tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ =>
      (taggedValue f ℓ.1 ⊗ₖ taggedValue g ℓ.2).submatrix (appendEquiv dim v v')
        (appendEquiv dim u u')

/-- **Summing all tags restores the value** (Lemma 17.27). -/
theorem sum_taggedValue (complete : ∀ a, ∑ i, tag a i = 1) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      ∑ ℓ : Tags readers e, taggedValue readers dim mat tag e ℓ = value dim mat e
  | _, _, Expr.coupon k => by
    change ∑ _ℓ : Unit, _ = _
    simp [taggedValue, value]
  | _, _, Expr.id w => by
    change ∑ _ℓ : Unit, _ = _
    simp [taggedValue, value]
  | _, _, Expr.read a => by
    change ∑ i : Fin (readers a), _ = _
    simp only [taggedValue, value]
    rw [← sum_kronecker', complete]
    ext x y
    simp [Matrix.one_apply, Prod.ext_iff]
  | _, _, Expr.comp f g => by
    change ∑ ℓ : Tags readers f × Tags readers g, _ = _
    simp only [taggedValue, value, Fintype.sum_prod_type]
    rw [Finset.sum_comm, ← sum_taggedValue complete f, ← sum_taggedValue complete g,
      Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_sum]
  | _, _, Expr.tensor f g => by
    change ∑ ℓ : Tags readers f × Tags readers g, _ = _
    simp only [taggedValue, value, Fintype.sum_prod_type]
    rw [← sum_taggedValue complete f, ← sum_taggedValue complete g, sum_kronecker',
      submatrix_finset_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [kronecker_sum', submatrix_finset_sum]

/-! ## Tags on tuples -/

/-- The number of readers of an expression. -/
def tagCount : ∀ {u v : List (Fin n)}, Expr S u v → ℕ
  | _, _, Expr.coupon _ => 0
  | _, _, Expr.id _ => 0
  | _, _, Expr.read _ => 1
  | _, _, Expr.comp f g => tagCount f + tagCount g
  | _, _, Expr.tensor f g => tagCount f + tagCount g

variable {readers} {d : ℕ}

/-- **The code of the tags** in the alphabet `Fin d`, one letter per reader. -/
def encodeTags (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Tags readers e → List (Fin d)
  | _, _, Expr.coupon _, _ => []
  | _, _, Expr.id _, _ => []
  | _, _, Expr.read a, i => [Fin.castLE (hr a) i]
  | _, _, Expr.comp f g, ℓ => encodeTags hr f ℓ.1 ++ encodeTags hr g ℓ.2
  | _, _, Expr.tensor f g, ℓ => encodeTags hr f ℓ.1 ++ encodeTags hr g ℓ.2

/-- **Reading the tags back** from the front of a word. -/
def decodeTags : ∀ {u v : List (Fin n)} (e : Expr S u v), List (Fin d) →
    Option (Tags readers e × List (Fin d))
  | _, _, Expr.coupon _, w => some ((), w)
  | _, _, Expr.id _, w => some ((), w)
  | _, _, Expr.read a, w =>
      match w with
      | [] => none
      | c :: rest => if h : c.val < readers a then some (⟨c.val, h⟩, rest) else none
  | _, _, Expr.comp f g, w =>
      (decodeTags f w).bind fun p => (decodeTags g p.2).map fun q => ((p.1, q.1), q.2)
  | _, _, Expr.tensor f g, w =>
      (decodeTags f w).bind fun p => (decodeTags g p.2).map fun q => ((p.1, q.1), q.2)

/-- Decoding the encoded tags of an expression recovers them and the rest. -/
theorem decodeTags_encodeTags (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Tags readers e) (rest : List (Fin d)),
      decodeTags e (encodeTags hr e ℓ ++ rest) = some (ℓ, rest)
  | _, _, Expr.coupon _, _, _ => rfl
  | _, _, Expr.id _, _, _ => rfl
  | _, _, Expr.read a, i, rest => by
    simp only [encodeTags, decodeTags, List.cons_append, List.nil_append]
    split_ifs with hc
    · rfl
    · exact absurd (by exact (i : Fin (readers a)).isLt) hc
  | _, _, Expr.comp f g, ℓ, rest => by
    simp only [encodeTags, List.append_assoc, decodeTags, decodeTags_encodeTags hr f,
      Option.bind_some, decodeTags_encodeTags hr g, Option.map_some]
    rfl
  | _, _, Expr.tensor f g, ℓ, rest => by
    simp only [encodeTags, List.append_assoc, decodeTags, decodeTags_encodeTags hr f,
      Option.bind_some, decodeTags_encodeTags hr g, Option.map_some]
    rfl

/-- A list decoding to tags is their encoding followed by the rest. -/
theorem eq_encodeTags_of_decodeTags (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (w : List (Fin d)) (ℓ : Tags readers e)
      (rest : List (Fin d)), decodeTags e w = some (ℓ, rest) → w = encodeTags hr e ℓ ++ rest
  | _, _, Expr.coupon _, w, ℓ, rest, h => by
    simp only [decodeTags, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    simp [encodeTags]
  | _, _, Expr.id _, w, ℓ, rest, h => by
    simp only [decodeTags, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    simp [encodeTags]
  | _, _, Expr.read a, w, i, rest, h => by
    match w, h with
    | c :: rest', h =>
      simp only [decodeTags] at h
      split_ifs at h with hc
      simp only [Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [encodeTags]
  | _, _, Expr.comp f g, w, ℓ, rest, h => by
    simp only [decodeTags, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, he⟩ := h
    cases he
    rw [eq_encodeTags_of_decodeTags hr f w p.1 p.2 hp,
      eq_encodeTags_of_decodeTags hr g p.2 q.1 q.2 hq]
    simp [encodeTags]
  | _, _, Expr.tensor f g, w, ℓ, rest, h => by
    simp only [decodeTags, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, he⟩ := h
    cases he
    rw [eq_encodeTags_of_decodeTags hr f w p.1 p.2 hp,
      eq_encodeTags_of_decodeTags hr g p.2 q.1 q.2 hq]
    simp [encodeTags]

/-- The encoded tags have one entry per reader. -/
theorem length_encodeTags (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Tags readers e),
      (encodeTags hr e ℓ).length = tagCount e
  | _, _, Expr.coupon _, _ => rfl
  | _, _, Expr.id _, _ => rfl
  | _, _, Expr.read _, _ => rfl
  | _, _, Expr.comp f g, ℓ => by
    simp [encodeTags, tagCount, length_encodeTags hr f, length_encodeTags hr g]
  | _, _, Expr.tensor f g, ℓ => by
    simp [encodeTags, tagCount, length_encodeTags hr f, length_encodeTags hr g]

/-- **A function on tags read on tuples**: zero on a tuple that is not the code of tags. -/
def tupleTagged {β : Type} [Zero β] {u v : List (Fin n)} (e : Expr S u v)
    (F : Tags readers e → β) (t : Fin (tagCount e) → Fin d) : β :=
  match decodeTags e (List.ofFn t) with
  | some (ℓ, []) => F ℓ
  | _ => 0

/-- The tuple of tags. -/
def tagTuple (hr : ∀ a, readers a ≤ d) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Tags readers e) : Fin (tagCount e) → Fin d :=
  fun i => (encodeTags hr e ℓ).get ⟨i.val, by rw [length_encodeTags hr e ℓ]; exact i.isLt⟩

/-- The tag tuple of an expression lists its tags. -/
theorem ofFn_tagTuple (hr : ∀ a, readers a ≤ d) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Tags readers e) : List.ofFn (tagTuple hr e ℓ) = encodeTags hr e ℓ := by
  apply List.ext_get
  · simp [length_encodeTags hr e ℓ]
  · intro i h1 h2
    simp [tagTuple]

/-- The tagged record at the tag tuple of `ℓ` is `F ℓ`. -/
theorem tupleTagged_tagTuple {β : Type} [Zero β] (hr : ∀ a, readers a ≤ d) {u v : List (Fin n)}
    (e : Expr S u v) (F : Tags readers e → β) (ℓ : Tags readers e) :
    tupleTagged e F (tagTuple hr e ℓ) = F ℓ := by
  unfold tupleTagged
  rw [ofFn_tagTuple]
  have := decodeTags_encodeTags hr e ℓ []
  rw [List.append_nil] at this
  rw [this]

/-- **The sum on tuples is the sum over tags** (Theorem 12.10). -/
theorem sum_tupleTagged {β : Type} [AddCommMonoid β] (hr : ∀ a, readers a ≤ d)
    {u v : List (Fin n)} (e : Expr S u v) (F : Tags readers e → β) :
    ∑ t : Fin (tagCount e) → Fin d, tupleTagged e F t = ∑ ℓ, F ℓ := by
  classical
  have inj : Function.Injective (tagTuple hr e) := by
    intro ℓ ℓ' h
    have h' := congrArg List.ofFn h
    rw [ofFn_tagTuple, ofFn_tagTuple] at h'
    have hl := decodeTags_encodeTags hr e ℓ []
    rw [h', decodeTags_encodeTags] at hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    exact hl.1.symm
  have zero : ∀ t, t ∉ Set.range (tagTuple hr e) → tupleTagged e F t = 0 := by
    intro t ht
    unfold tupleTagged
    split
    · rename_i ℓ hd
      exfalso
      apply ht
      refine ⟨ℓ, List.ofFn_injective ?_⟩
      rw [ofFn_tagTuple]
      have := eq_encodeTags_of_decodeTags hr e _ ℓ [] hd
      rw [List.append_nil] at this
      exact this.symm
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (tagTuple hr e)))
    (fun t _ ht => zero t (fun ⟨z, hz⟩ => ht (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩)))]
  rw [Finset.sum_image (fun z _ z' _ h => inj h)]
  exact Finset.sum_congr rfl fun ℓ _ => tupleTagged_tagTuple hr e F ℓ

end SymPlGH.Evaluation.Ordinary.TypedRecord
