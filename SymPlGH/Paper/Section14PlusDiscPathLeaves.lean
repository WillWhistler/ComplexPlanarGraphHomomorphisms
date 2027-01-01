module

public import SymPlGH.Paper.Section14PlusWrapPosition
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsUp

/-!
# The leaves of the parts of a compressed expression at positions

The part of a compressed expression at a position has its leaves in the interval of leaves of the expression
(`compressedBase_bound`); the parts below the two arms of a composite or a tensor product have disjoint intervals of
leaves, the first before the second (`compressedBase_arms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Composite

variable {n : ℕ} {S : CouponSignature n}

/-- **The part at a position has its leaves in the interval of the expression.** -/
theorem compressedBase_bound : ∀ (c : CExpr S) (p : List Step) (o : ℕ) (t : CExpr S), compressedSub c p = some t →
    o ≤ compressedBase c p o ∧ compressedBase c p o + leafCount t ≤ o + leafCount c
  | c, [], o, t, h => by
      simp only [compressedSub, Option.some.injEq] at h
      subst h; simp [compressedBase]
  | .comp f g, .compL :: p, o, t, h => by
      have := compressedBase_bound f p o t h
      simp only [compressedBase, leafCount]; omega
  | .comp f g, .compR :: p, o, t, h => by
      have := compressedBase_bound g p (o + leafCount f) t h
      simp only [compressedBase, leafCount]; omega
  | .tensor f g, .tens_l :: p, o, t, h => by
      have := compressedBase_bound f p o t h
      simp only [compressedBase, leafCount]; omega
  | .tensor f g, .tens_r :: p, o, t, h => by
      have := compressedBase_bound g p (o + leafCount f) t h
      simp only [compressedBase, leafCount]; omega
  | .comp _ _, .tens_l :: _, _, _, h => by simp [compressedSub] at h
  | .comp _ _, .tens_r :: _, _, _, h => by simp [compressedSub] at h
  | .tensor _ _, .compL :: _, _, _, h => by simp [compressedSub] at h
  | .tensor _ _, .compR :: _, _, _, h => by simp [compressedSub] at h
  | .occ _, _ :: _, _, _, h => by simp [compressedSub] at h
  | .read _, _ :: _, _, _, h => by simp [compressedSub] at h
  | .select _, _ :: _, _, _, h => by simp [compressedSub] at h
  | .identity _, _ :: _, _, _, h => by simp [compressedSub] at h
  | .cup _, _ :: _, _, _, h => by simp [compressedSub] at h
  | .cap _, _ :: _, _, _, h => by simp [compressedSub] at h
  | .table _ _ _, _ :: _, _, _, h => by simp [compressedSub] at h

/-- **The parts below the two arms of a composite or a tensor product**: the leaves of the part below the first arm
come before those of the part below the second. -/
theorem compressedBase_arms (c : CExpr S) (r₁ r₂ : List Step) (o : ℕ) {t₁ t₂ : CExpr S} (a b : Step)
    (hab : (a = .compL ∧ b = .compR) ∨ (a = .tens_l ∧ b = .tens_r))
    (h₁ : compressedSub c (a :: r₁) = some t₁) (h₂ : compressedSub c (b :: r₂) = some t₂) :
    compressedBase c (a :: r₁) o + leafCount t₁ ≤ compressedBase c (b :: r₂) o := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases c <;> simp [compressedSub] at h₁ h₂
  case inl.comp f g =>
    simp only [compressedBase]
    have := compressedBase_bound f r₁ o t₁ h₁
    have := compressedBase_bound g r₂ (o + leafCount f) t₂ h₂
    omega
  case inr.tensor f g =>
    simp only [compressedBase]
    have := compressedBase_bound f r₁ o t₁ h₁
    have := compressedBase_bound g r₂ (o + leafCount f) t₂ h₂
    omega

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Composite

variable {n : ℕ} {S : CouponSignature n}

/-- A position followed by more steps. -/
theorem compressedSub_append_bind : ∀ (c : CExpr S) (p q : List Step),
    compressedSub c (p ++ q) = (compressedSub c p).bind fun t => compressedSub t q
  | c, [], q => by simp [compressedSub]
  | .comp f _, .compL :: p, q => compressedSub_append_bind f p q
  | .comp _ g, .compR :: p, q => compressedSub_append_bind g p q
  | .tensor f _, .tens_l :: p, q => compressedSub_append_bind f p q
  | .tensor _ g, .tens_r :: p, q => compressedSub_append_bind g p q
  | .comp _ _, .tens_l :: _, _ => by simp [compressedSub]
  | .comp _ _, .tens_r :: _, _ => by simp [compressedSub]
  | .tensor _ _, .compL :: _, _ => by simp [compressedSub]
  | .tensor _ _, .compR :: _, _ => by simp [compressedSub]
  | .occ _, _ :: _, _ => by simp [compressedSub]
  | .read _, _ :: _, _ => by simp [compressedSub]
  | .select _, _ :: _, _ => by simp [compressedSub]
  | .identity _, _ :: _, _ => by simp [compressedSub]
  | .cup _, _ :: _, _ => by simp [compressedSub]
  | .cap _, _ :: _, _ => by simp [compressedSub]
  | .table _ _ _, _ :: _, _ => by simp [compressedSub]

/-- The first leaf of a position followed by more steps. -/
theorem compressedBase_append_of : ∀ (c : CExpr S) (p q : List Step) (o : ℕ) (t : CExpr S), compressedSub c p = some t →
    compressedBase c (p ++ q) o = compressedBase t q (compressedBase c p o)
  | c, [], q, o, t, h => by
      simp only [compressedSub, Option.some.injEq] at h
      subst h; simp [compressedBase]
  | .comp f _, .compL :: p, q, o, t, h => compressedBase_append_of f p q o t h
  | .comp f g, .compR :: p, q, o, t, h => compressedBase_append_of g p q _ t h
  | .tensor f _, .tens_l :: p, q, o, t, h => compressedBase_append_of f p q o t h
  | .tensor f g, .tens_r :: p, q, o, t, h => compressedBase_append_of g p q _ t h
  | .comp _ _, .tens_l :: _, _, _, _, h => by simp [compressedSub] at h
  | .comp _ _, .tens_r :: _, _, _, _, h => by simp [compressedSub] at h
  | .tensor _ _, .compL :: _, _, _, _, h => by simp [compressedSub] at h
  | .tensor _ _, .compR :: _, _, _, _, h => by simp [compressedSub] at h
  | .occ _, _ :: _, _, _, _, h => by simp [compressedSub] at h
  | .read _, _ :: _, _, _, _, h => by simp [compressedSub] at h
  | .select _, _ :: _, _, _, _, h => by simp [compressedSub] at h
  | .identity _, _ :: _, _, _, _, h => by simp [compressedSub] at h
  | .cup _, _ :: _, _, _, _, h => by simp [compressedSub] at h
  | .cap _, _ :: _, _, _, _, h => by simp [compressedSub] at h
  | .table _ _ _, _ :: _, _, _, _, h => by simp [compressedSub] at h

/-- **The parts below the two arms of one position**: the leaves of the part below the first arm come before those of
the part below the second. -/
theorem compressedBase_apart (c : CExpr S) (q r₁ r₂ : List Step) (o : ℕ) {t₁ t₂ : CExpr S} (a b : Step)
    (hab : (a = .compL ∧ b = .compR) ∨ (a = .tens_l ∧ b = .tens_r))
    (h₁ : compressedSub c (q ++ a :: r₁) = some t₁) (h₂ : compressedSub c (q ++ b :: r₂) = some t₂) :
    compressedBase c (q ++ a :: r₁) o + leafCount t₁ ≤ compressedBase c (q ++ b :: r₂) o := by
  rw [compressedSub_append_bind] at h₁ h₂
  cases hq : compressedSub c q with
  | none => rw [hq] at h₁; cases h₁
  | some u =>
    rw [hq] at h₁ h₂
    simp only [Option.bind_some] at h₁ h₂
    rw [compressedBase_append_of c q _ o u hq, compressedBase_append_of c q _ o u hq]
    exact compressedBase_arms u r₁ r₂ _ a b hab h₁ h₂

end SymPlGH.Paper.Section14Record
