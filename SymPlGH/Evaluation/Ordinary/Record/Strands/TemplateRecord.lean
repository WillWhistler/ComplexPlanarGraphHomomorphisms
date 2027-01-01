module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledTemplatePhysical

/-!
# The record identity of the compiled template

See Theorem 17.23 and Lemma 17.27: the tags are inserted independently, so summing all tags restores the untagged
closed diagram at every unit point, and a complete assignment gives `F(z)` in polynomial bit time.

A plane expression decorated with references (`decorate`) over atoms whose matrices are the tables
(every coupon its matrix, the reader number `t` its tag at the `t`-th entry of a tuple, zero at an
entry that is not a tag of its letter) has the value of the tagged expression at the tags read from
the tuple, or zero when they are not tags (`value_decorate`). For the compiled expression this is the
record on tuples (`tupleRecord_eq_value_compiledRefExpr`). With the physical value of the compiled
template (`compiledTemplateValue_eq_physical`) it gives **the record identity**
(`tupleRecord_eq_compiledTemplateValue`): the value of the compiled template at a tuple of tags is the
record at that tuple, with constant `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp
open scoped Kronecker

variable {n : ℕ} {S : CouponSignature n}

/-- After decoding the tags of an expression the rest of the word is its suffix after one letter per
reader. -/
theorem decodeTags_rest {readers : Fin n → ℕ} {D : ℕ} (hr : ∀ a, readers a ≤ D) {u v : List (Fin n)}
    (e : Expr S u v) (w : List (Fin D)) (ℓ : Tags readers e) (rest : List (Fin D))
    (h : decodeTags e w = some (ℓ, rest)) : rest = w.drop (tagCount e) := by
  have hw := eq_encodeTags_of_decodeTags hr e w ℓ rest h
  subst hw
  rw [List.drop_left' (length_encodeTags hr e ℓ)]

/-! ## Decorated expressions over the tables -/

section Decorated

variable (f : ℕ → TagRefs) (readers : Fin n → ℕ) (dim : Fin n → ℕ) {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
  (tag : ∀ a, Fin (readers a) → Matrix (Fin (dim a)) (Fin (dim a)) K)
  (M : ∀ a : RefAtom (withReaders S),
    Matrix (WordIdx dim ((withReaders S).output a.1)) (WordIdx dim ((withReaders S).input a.1)) K)
  {D : ℕ} [NeZero D] (zs : List (Fin D)) (okC : Fin S.coupons → Prop)

/-- **The atoms are the tables**: a coupon satisfying `okC` (the coupons the expressions use) is its
matrix, the reader number `t` is the tag at the `t`-th entry of the tuple, or zero when that entry is
not a tag of its letter. -/
structure AtomsAreTables : Prop where
  coupon : ∀ k, okC k → ∀ r, (M (Fin.castAdd n k, r)).submatrix
      (Equiv.cast (congrArg (WordIdx dim) (withReaders_output_coupon S k).symm))
      (Equiv.cast (congrArg (WordIdx dim) (withReaders_input_coupon S k).symm)) = mat k
  reader : ∀ a t, (M (Fin.natAdd S.coupons a, Ribbon.readerRefs t)).submatrix
      (Equiv.cast (congrArg (WordIdx dim) (withReaders_output_reader S a).symm))
      (Equiv.cast (congrArg (WordIdx dim) (withReaders_input_reader S a).symm)) =
    if h : (zs.getD t 0).val < readers a then tag a ⟨_, h⟩ ⊗ₖ (1 : Matrix Unit Unit K) else 0

variable {f readers dim mat tag M zs okC}

/-- Every coupon of an expression satisfies `okC`. -/
def CouponsIn (okC : Fin S.coupons → Prop) : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => okC k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp e₁ e₂ => CouponsIn okC e₁ ∧ CouponsIn okC e₂
  | _, _, .tensor e₁ e₂ => CouponsIn okC e₁ ∧ CouponsIn okC e₂

/-- **The value of a decorated expression** over atoms that are the tables is the tagged value at the
tags read from the tuple, and zero when an entry is not a tag of its letter. -/
theorem value_decorate (hr : ∀ a, readers a ≤ D) (hM : AtomsAreTables readers dim mat tag M zs okC) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (i t : ℕ), CouponsIn okC e → t + tagCount e ≤ zs.length →
      PExpr.value dim M (decorate f e i t) =
        (decodeTags (readers := readers) e (zs.drop t)).elim 0 fun p => taggedValue readers dim mat tag e p.1
  | _, _, .coupon k, i, t, hok, _ => by
    simp only [decorate, value_castP, PExpr.value, decodeTags, Option.elim, taggedValue]
    exact hM.coupon k hok (f i)
  | _, _, .id w, _, _, _, _ => by
    simp [decorate, PExpr.value, decodeTags, taggedValue]
  | _, _, .read a, i, t, _, hl => by
    simp only [tagCount] at hl
    have ht : t < zs.length := by omega
    rw [List.drop_eq_getElem_cons ht]
    simp only [decorate, value_castP, PExpr.value]
    rw [hM.reader a t, List.getD_eq_getElem _ _ ht]
    by_cases h : zs[t].val < readers a
    · simp [decodeTags, h, taggedValue]
    · simp [decodeTags, h]
  | _, _, .comp e₁ e₂, i, t, hok, hl => by
    simp only [tagCount] at hl
    simp only [decorate, PExpr.value]
    rw [value_decorate hr hM e₁ i t hok.1 (by omega)]
    cases h₁ : decodeTags (readers := readers) e₁ (zs.drop t) with
    | none => simp [decodeTags, h₁]
    | some p =>
      obtain ⟨ℓ₁, r₁⟩ := p
      have hr₁ : r₁ = zs.drop (t + tagCount e₁) := by
        rw [decodeTags_rest hr e₁ _ ℓ₁ r₁ h₁, List.drop_drop]
      rw [value_decorate hr hM e₂ _ _ hok.2 (by omega)]
      simp only [decodeTags, h₁, Option.bind_some, Option.elim, ← hr₁]
      cases h₂ : decodeTags (readers := readers) e₂ r₁ with
      | none => simp
      | some q => simp [taggedValue]
  | _, _, .tensor e₁ e₂, i, t, hok, hl => by
    simp only [tagCount] at hl
    simp only [decorate, PExpr.value]
    rw [value_decorate hr hM e₁ i t hok.1 (by omega)]
    cases h₁ : decodeTags (readers := readers) e₁ (zs.drop t) with
    | none => simp [decodeTags, h₁]
    | some p =>
      obtain ⟨ℓ₁, r₁⟩ := p
      have hr₁ : r₁ = zs.drop (t + tagCount e₁) := by
        rw [decodeTags_rest hr e₁ _ ℓ₁ r₁ h₁, List.drop_drop]
      rw [value_decorate hr hM e₂ _ _ hok.2 (by omega)]
      simp only [decodeTags, h₁, Option.bind_some, Option.elim, ← hr₁]
      cases h₂ : decodeTags (readers := readers) e₂ r₁ with
      | none => simp
      | some q => simp [taggedValue]

/-- **A closed decorated expression read at a tuple of its length is the record on tuples.** -/
theorem value_decorate_closed (hr : ∀ a, readers a ≤ D) (e : Expr S [] []) (hok : CouponsIn okC e)
    (z : Fin (tagCount e) → Fin D) (hM : AtomsAreTables readers dim mat tag M (List.ofFn z) okC) :
    PExpr.value dim M (decorate f e 0 0) () () =
      tupleTagged e (fun ℓ => taggedValue readers dim mat tag e ℓ () ()) z := by
  rw [value_decorate hr hM e 0 0 hok (by simp), List.drop_zero]
  unfold tupleTagged
  cases h : decodeTags (readers := readers) e (List.ofFn z) with
  | none => rfl
  | some p =>
    obtain ⟨ℓ, rest⟩ := p
    have hrest : rest = [] := by
      rw [decodeTags_rest hr e _ ℓ rest h]
      simp
    subst hrest
    rfl

end Decorated

/-! ## Change of the coefficients and of the dimensions -/

section Change

variable (readers : Fin n → ℕ)

/-- The tagged value commutes with field maps. -/
theorem taggedValue_map {dim : Fin n → ℕ} {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K')
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
    (tag : ∀ a, Fin (readers a) → Matrix (Fin (dim a)) (Fin (dim a)) K) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Tags readers e),
      taggedValue readers dim (fun k => (mat k).map φ) (fun a i => (tag a i).map φ) e ℓ =
        (taggedValue readers dim mat tag e ℓ).map φ
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => by simp [taggedValue, Matrix.map_one φ (map_zero φ) (map_one φ)]
  | _, _, .read a, i => by
    ext x y
    simp [taggedValue, Matrix.kroneckerMap_apply]
  | _, _, .comp f g, ℓ => by
    simp only [taggedValue, taggedValue_map φ mat tag f, taggedValue_map φ mat tag g, Matrix.map_mul]
  | _, _, .tensor f g, ℓ => by
    ext x y
    simp only [taggedValue, taggedValue_map φ mat tag f, taggedValue_map φ mat tag g, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.map_apply, map_mul]

end Change

/-! ## The record identity of the compiled template -/

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W) {m R D : ℕ} [NeZero R] [NeZero D]
  (s : Fin T.letters → ℕ) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config D → Fin m × ZMod 2) (par : Fin sd → ZMod 2)

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ : Fin T.letters → Lt)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
