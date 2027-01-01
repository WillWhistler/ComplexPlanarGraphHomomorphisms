module

public import SymPlGH.Evaluation.Odd.Record.Expression
public import SymPlGH.Encoding.FiniteType
public import SymPlGH.Encoding.List

/-!
# Plane expressions as words over a finite alphabet (Lemmas 14.36 and 14.37)

A plane expression over a signature with finitely many letters and coupons is written in prefix form as a word over a
finite alphabet (`PlainTok`): a coupon, a reader on a letter, an identity as its letters followed by an end mark, and a
composite or juxtaposition as its mark followed by the words of its two arms. The word determines the expression with
its source and target (`Expr.plainToks_injective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- **The letters of the words of plane expressions** over `n` letters and `c` coupons. -/
inductive PlainTok (n c : ℕ) where
  | coupon (k : Fin c)
  | idLetter (a : Fin n)
  | idEnd
  | read (a : Fin n)
  | comp
  | tensor
  deriving DecidableEq, Fintype

/-- The bit encoding of the words of plane expressions. -/
abbrev plainToksBits (n c : ℕ) : BitEncoding (List (PlainTok n c)) :=
  listBitEncoding (finiteTypeBitEncoding (PlainTok n c))

variable {n : ℕ} {S : CouponSignature n}

namespace Expr

/-- **The word of a plane expression**, in prefix form. -/
def plainToks : ∀ {u v : List (Fin n)}, Expr S u v → List (PlainTok n S.coupons)
  | _, _, coupon k => [.coupon k]
  | _, _, id w => w.map PlainTok.idLetter ++ [.idEnd]
  | _, _, read a => [.read a]
  | _, _, comp f g => .comp :: (plainToks f ++ plainToks g)
  | _, _, tensor f g => .tensor :: (plainToks f ++ plainToks g)

theorem idLetters_append_inj {c : ℕ} :
    ∀ (w w' : List (Fin n)) (r r' : List (PlainTok n c)),
      w.map PlainTok.idLetter ++ PlainTok.idEnd :: r = w'.map PlainTok.idLetter ++ PlainTok.idEnd :: r' →
        w = w' ∧ r = r'
  | [], [], r, r', h => by simpa using h
  | [], _ :: _, r, r', h => by simp at h
  | _ :: _, [], r, r', h => by simp at h
  | a :: w, a' :: w', r, r', h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq, PlainTok.idLetter.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := idLetters_append_inj w w' r r' h
      exact ⟨rfl, rfl⟩

theorem sigma_comp_eq {u v w u' v' w' : List (Fin n)} {f : Expr S u v} {g : Expr S v w} {f' : Expr S u' v'}
    {g' : Expr S v' w'} (h1 : (⟨u, v, f⟩ : Σ u v, Expr S u v) = ⟨u', v', f'⟩)
    (h2 : (⟨v, w, g⟩ : Σ u v, Expr S u v) = ⟨v', w', g'⟩) :
    (⟨u, w, comp f g⟩ : Σ u v, Expr S u v) = ⟨u', w', comp f' g'⟩ := by
  cases h1
  cases h2
  rfl

theorem sigma_tensor_eq {u v u₁ v₁ u' v' u₁' v₁' : List (Fin n)} {f : Expr S u v} {g : Expr S u₁ v₁}
    {f' : Expr S u' v'} {g' : Expr S u₁' v₁'} (h1 : (⟨u, v, f⟩ : Σ u v, Expr S u v) = ⟨u', v', f'⟩)
    (h2 : (⟨u₁, v₁, g⟩ : Σ u v, Expr S u v) = ⟨u₁', v₁', g'⟩) :
    (⟨u ++ u₁, v ++ v₁, tensor f g⟩ : Σ u v, Expr S u v) = ⟨u' ++ u₁', v' ++ v₁', tensor f' g'⟩ := by
  cases h1
  cases h2
  rfl

/-- **A word followed by a rest determines the expression and the rest.** -/
theorem plainToks_append_inj :
    ∀ {u v : List (Fin n)} (e : Expr S u v) {u' v' : List (Fin n)} (e' : Expr S u' v')
      (r r' : List (PlainTok n S.coupons)), e.plainToks ++ r = e'.plainToks ++ r' →
        (⟨u, v, e⟩ : Σ u v, Expr S u v) = ⟨u', v', e'⟩ ∧ r = r'
  | _, _, coupon k, _, _, e', r, r', h => by
      cases e' with
      | coupon k' =>
          simp only [plainToks, List.cons_append, List.nil_append, List.cons.injEq, PlainTok.coupon.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl⟩
      | id _ => rename_i w'; cases w' <;> simp [plainToks] at h
      | read _ => simp [plainToks] at h
      | comp _ _ => simp [plainToks] at h
      | tensor _ _ => simp [plainToks] at h
  | _, _, id w, _, _, e', r, r', h => by
      cases e' with
      | id _ =>
          rename_i w'
          simp only [plainToks, List.append_assoc, List.cons_append, List.nil_append] at h
          obtain ⟨rfl, rfl⟩ := idLetters_append_inj w w' r r' h
          exact ⟨rfl, rfl⟩
      | coupon _ => cases w <;> simp [plainToks] at h
      | read _ => cases w <;> simp [plainToks] at h
      | comp _ _ => cases w <;> simp [plainToks] at h
      | tensor _ _ => cases w <;> simp [plainToks] at h
  | _, _, read a, _, _, e', r, r', h => by
      cases e' with
      | read a' =>
          simp only [plainToks, List.cons_append, List.nil_append, List.cons.injEq, PlainTok.read.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl⟩
      | id _ => rename_i w'; cases w' <;> simp [plainToks] at h
      | coupon _ => simp [plainToks] at h
      | comp _ _ => simp [plainToks] at h
      | tensor _ _ => simp [plainToks] at h
  | _, _, comp f g, _, _, e', r, r', h => by
      cases e' with
      | comp f' g' =>
          simp only [plainToks, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
          obtain ⟨h1, h⟩ := plainToks_append_inj f f' _ _ h
          obtain ⟨h2, rfl⟩ := plainToks_append_inj g g' _ _ h
          exact ⟨sigma_comp_eq h1 h2, rfl⟩
      | id _ => rename_i w'; cases w' <;> simp [plainToks] at h
      | coupon _ => simp [plainToks] at h
      | read _ => simp [plainToks] at h
      | tensor _ _ => simp [plainToks] at h
  | _, _, tensor f g, _, _, e', r, r', h => by
      cases e' with
      | tensor f' g' =>
          simp only [plainToks, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
          obtain ⟨h1, h⟩ := plainToks_append_inj f f' _ _ h
          obtain ⟨h2, rfl⟩ := plainToks_append_inj g g' _ _ h
          exact ⟨sigma_tensor_eq h1 h2, rfl⟩
      | id _ => rename_i w'; cases w' <;> simp [plainToks] at h
      | coupon _ => simp [plainToks] at h
      | read _ => simp [plainToks] at h
      | comp _ _ => simp [plainToks] at h

/-- **The word of an expression determines the expression** with its source and target. -/
theorem plainToks_injective {u v u' v' : List (Fin n)} (e : Expr S u v) (e' : Expr S u' v')
    (h : e.plainToks = e'.plainToks) : (⟨u, v, e⟩ : Σ u v, Expr S u v) = ⟨u', v', e'⟩ :=
  (plainToks_append_inj e e' [] [] (by rw [List.append_nil, List.append_nil, h])).1

end Expr

end SymPlGH.Evaluation.Odd.Record
