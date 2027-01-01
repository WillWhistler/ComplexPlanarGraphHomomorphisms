module

public import SymPlGH.Paper.Section14PlusDiscTextGeometry
public import SymPlGH.Paper.Section14CompositeNodes
public import SymPlGH.Paper.Section14PlusDiscNodeDec

/-!
# Positions in a disc with seams over wraps (Lemma 14.36)

A disc `Δ'` has **seams over wraps** inserted into a disc `Δ` (`SeamRelW`) when it is built like `Δ`, except that in
places two local tensors in their ports (C1) stand before a wrap. A position of the family of `Δ` is moved to the
position of the same disc in `Δ'` by `liftPos`: past every seam before a wrap it takes the four steps into the two
local tensors. Placing cups in the front keeps the relation (`SeamRelW.insertCup`), and the positions of the discs and
of the new bend after a cup is placed are moved alike (`liftPos_insPos`, `liftPos_insNew`, `liftE_insCupsE`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type}

mutual
/-- **A disc with seams over wraps inserted into another**: the same constructions, with two local tensors in their
ports before some wraps, the first with the port of the wrap. -/
inductive SeamRelW : Disc W A → Disc W A → Prop
  | local (p : List W) (lam : Option (Term W A)) {b' b : Body W A} :
      BodyRelW b' b → SeamRelW (.local p lam b') (.local p lam b)
  | wrap (p X : List W) (chi : Term W A) {d' d : Disc W A} :
      SeamRelW d' d → SeamRelW (.wrap p X chi d') (.wrap p X chi d)
  | bend (X : List W) : SeamRelW (.bend X) (.bend X)
  | pairing {d' d : Disc W A} (L Y R : List W) (pp : A) :
      SeamRelW d' d → SeamRelW (.pairing d' L Y R pp) (.pairing d L Y R pp)
  | bendFront (p : List W) {d' d : Disc W A} (X : List W) :
      SeamRelW d' d → SeamRelW (.bendFront p d' X) (.bendFront p d X)
  | seam (p₁ : List W) (l₁ l₂ : Term W A) {d' : Disc W A} (p X : List W) (chi : Term W A) (d : Disc W A) :
      SeamRelW d' (.wrap p X chi d) →
        SeamRelW (.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d' .nil)) .nil)) (.wrap p X chi d)

/-- The discs and legs of a construction (C1) with seams over wraps inserted into those of another. -/
inductive BodyRelW : Body W A → Body W A → Prop
  | nil : BodyRelW .nil .nil
  | disc {d' d : Disc W A} {r' r : Body W A} : SeamRelW d' d → BodyRelW r' r → BodyRelW (.disc d' r') (.disc d r)
  | leg (w : List W) {r' r : Body W A} : BodyRelW r' r → BodyRelW (.leg w r') (.leg w r)
end

mutual
theorem SeamRelW.refl : ∀ d : Disc W A, SeamRelW d d
  | .local p lam b => .local p lam (BodyRelW.refl b)
  | .wrap p X chi d => .wrap p X chi (SeamRelW.refl d)
  | .bend X => .bend X
  | .pairing d L Y R pp => .pairing L Y R pp (SeamRelW.refl d)
  | .bendFront p d X => .bendFront p X (SeamRelW.refl d)

theorem BodyRelW.refl : ∀ b : Body W A, BodyRelW b b
  | .nil => .nil
  | .disc d r => .disc (SeamRelW.refl d) (BodyRelW.refl r)
  | .leg w r => .leg w (BodyRelW.refl r)
end

theorem SeamRelW.port : ∀ {d' d : Disc W A}, SeamRelW d' d → d'.port = d.port
  | _, _, .local _ _ _ => rfl
  | _, _, .wrap _ _ _ _ => rfl
  | _, _, .bend _ => rfl
  | _, _, .pairing _ _ _ _ h => by simp only [Disc.port]; exact SeamRelW.port h
  | _, _, .bendFront _ _ _ => rfl
  | _, _, .seam _ _ _ _ _ _ _ _ => rfl

variable (K : Kinds W A)

mutual
theorem SeamRelW.front {d' d : Disc W A} : SeamRelW d' d → Disc.front K d' = Disc.front K d
  | .local _ _ hb => by simp only [Disc.front]; exact BodyRelW.front hb
  | .wrap _ _ _ h => by simp only [Disc.front]; rw [SeamRelW.front h]
  | .bend _ => rfl
  | .pairing _ _ _ _ _ => rfl
  | .bendFront _ _ h => by simp only [Disc.front]; rw [SeamRelW.front h]
  | .seam _ _ _ _ _ _ _ h => by simp only [Disc.front, Body.front, List.append_nil]; exact SeamRelW.front h

theorem BodyRelW.front {b' b : Body W A} : BodyRelW b' b → Body.front K b' = Body.front K b
  | .nil => rfl
  | .disc h r => by simp only [Body.front]; rw [SeamRelW.front h, BodyRelW.front r]
  | .leg _ r => by simp only [Body.front]; rw [BodyRelW.front r]
end

theorem BodyRelW.headLeg {b' b : Body W A} : BodyRelW b' b → b'.headLeg = b.headLeg
  | .nil => rfl
  | .disc _ _ => rfl
  | .leg _ _ => rfl

theorem BodyRelW.append :
    ∀ {a' a b' b : Body W A}, BodyRelW a' a → BodyRelW b' b → BodyRelW (a'.append b') (a.append b)
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .disc hd r, hb => .disc hd (BodyRelW.append r hb)
  | _, _, _, _, .leg w r, hb => .leg w (BodyRelW.append r hb)

theorem BodyRelW.items_length : ∀ {b' b : Body W A}, BodyRelW b' b → b'.items.length = b.items.length
  | _, _, .nil => rfl
  | _, _, .disc _ r => by simp [Body.items, BodyRelW.items_length r]
  | _, _, .leg _ r => by simp [Body.items, BodyRelW.items_length r]

/-! ## The positions of the cups -/

theorem Disc.placeable_at_ends (d : Disc W A) (n : ℕ) (h : n = 0 ∨ (Disc.front K d).length ≤ n) :
    d.Placeable K n := by
  cases d <;> simp only [Disc.Placeable] <;> rcases h with h | h
  all_goals first | exact Or.inl h | exact Or.inr (Or.inl h)

theorem Disc.placeable_iff_at_ends (d : Disc W A) (n : ℕ) :
    d.Placeable K n ↔ (n = 0 ∨ (Disc.front K d).length ≤ n ∨ d.Placeable K n) :=
  ⟨fun h => Or.inr (Or.inr h), fun h => h.elim (fun h0 => Disc.placeable_at_ends K d n (Or.inl h0))
    (fun h => h.elim (fun h1 => Disc.placeable_at_ends K d n (Or.inr h1)) id)⟩

mutual
/-- **Seams over wraps keep the positions at which a cup can be placed.** -/
theorem SeamRelW.placeable_iff {d' d : Disc W A} : SeamRelW d' d → ∀ n, (d'.Placeable K n ↔ d.Placeable K n)
  | .local p lam hb, n => by
      simp only [Disc.Placeable, Disc.front]
      rw [BodyRelW.front K hb, BodyRelW.placeable_iff hb n]
  | .wrap p X chi hd, n => by
      simp only [Disc.Placeable, Disc.front]
      rw [SeamRelW.front K hd, SeamRelW.placeable_iff hd (n - X.length)]
  | .bend _, _ => Iff.rfl
  | .pairing L Y R pp hd, n => by
      simp only [Disc.Placeable, Disc.front]
      rw [SeamRelW.placeable_iff hd n, SeamRelW.placeable_iff hd (n + 2 * Y.length)]
  | .bendFront p X hd, n => by
      simp only [Disc.Placeable, Disc.front]
      rw [SeamRelW.front K hd, SeamRelW.placeable_iff hd n]
  | .seam p₁ l₁ l₂ (d' := d₀) p Y chi d hd, n => by
      rw [Disc.placeable_iff_at_ends K (.wrap p Y chi d) n, ← SeamRelW.front K hd, ← SeamRelW.placeable_iff hd n]
      simp only [Disc.Placeable, Disc.front, Body.front, Body.Placeable, List.append_nil]
      constructor
      · rintro (h | h | (⟨-, h | h | (⟨-, h⟩ | ⟨h, -⟩)⟩ | ⟨h, -⟩))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl (Nat.le_of_lt h))
        · exact Or.inr (Or.inl (Nat.le_of_lt h))
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · by_cases hl' : (Disc.front K d₀).length ≤ n
          · exact Or.inr (Or.inl hl')
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, h⟩))⟩))

theorem BodyRelW.placeable_iff {b' b : Body W A} : BodyRelW b' b → ∀ n, (b'.Placeable K n ↔ b.Placeable K n)
  | .nil, _ => Iff.rfl
  | .disc hd r, n => by
      simp only [Body.Placeable]
      rw [SeamRelW.front K hd, SeamRelW.placeable_iff hd n, BodyRelW.placeable_iff r]
  | .leg w r, n => by
      simp only [Body.Placeable]
      rw [BodyRelW.headLeg r, BodyRelW.placeable_iff r]
end

/-! ## Moving positions past the seams -/

mutual
/-- **The position in `Δ'` of the disc at the position `q` of `Δ`**, where `Δ'` has seams over wraps inserted into
`Δ`: past a seam before a wrap the four steps into its two local tensors. -/
def liftPos : Disc W A → Disc W A → List Step → List Step
  | .wrap p Y chi d, .local _ (some _) (.disc (.local _ (some _) (.disc d' .nil)) .nil), q =>
      [Step.compR, Step.tens_l, Step.compR, Step.tens_l] ++ liftPos (.wrap p Y chi d) d' q
  | .local _ none b, .local _ none b', q => liftPosB b b' q
  | .local _ (some _) b, .local _ (some _) b', Step.compR :: q => Step.compR :: liftPosB b b' q
  | .wrap _ _ _ d, .wrap _ _ _ d', Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: q =>
      [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ liftPos d d' q
  | .pairing d _ _ _ _, .pairing d' _ _ _ _, Step.compL :: q => Step.compL :: liftPos d d' q
  | .bendFront _ d _, .bendFront _ d' _, Step.compR :: Step.tens_l :: q =>
      Step.compR :: Step.tens_l :: liftPos d d' q
  | _, _, q => q

/-- The position in a construction (C1) with seams over wraps. -/
def liftPosB : Body W A → Body W A → List Step → List Step
  | .disc d _, .disc d' _, Step.tens_l :: q => Step.tens_l :: liftPos d d' q
  | .disc _ r, .disc _ r', Step.tens_r :: q => Step.tens_r :: liftPosB r r' q
  | .leg _ r, .leg _ r', Step.tens_r :: q => Step.tens_r :: liftPosB r r' q
  | _, _, q => q
end

theorem liftPos_bend (X : List W) (d' : Disc W A) (q : List Step) : liftPos (.bend X) d' q = q := by
  cases d' <;> simp [liftPos]

mutual
theorem liftPos_refl : ∀ (d : Disc W A) (q : List Step), liftPos d d q = q
  | .local p none b, q => by simp only [liftPos]; exact liftPosB_refl b q
  | .local p (some l) b, [] => by simp [liftPos]
  | .local p (some l) b, s :: q => by
      cases s <;> simp [liftPos, liftPosB_refl b q]
  | .wrap p Y chi d, q => by
      rcases q with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, q⟩⟩⟩⟩ <;>
        simp [liftPos, liftPos_refl d]
  | .bend X, q => liftPos_bend X _ q
  | .pairing d L Y R pp, q => by
      rcases q with _ | ⟨_ | _ | _ | _, q⟩ <;> simp [liftPos, liftPos_refl d]
  | .bendFront p d X, q => by
      rcases q with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, q⟩⟩ <;> simp [liftPos, liftPos_refl d]

theorem liftPosB_refl : ∀ (b : Body W A) (q : List Step), liftPosB b b q = q
  | .nil, q => by simp [liftPosB]
  | .disc d r, q => by
      rcases q with _ | ⟨_ | _ | _ | _, q⟩ <;> simp [liftPosB, liftPos_refl d, liftPosB_refl r]
  | .leg w r, q => by
      rcases q with _ | ⟨_ | _ | _ | _, q⟩ <;> simp [liftPosB, liftPosB_refl r]
end

/-! ## Placing a cup -/

theorem Disc.insertCup_at_end (d : Disc W A) (n : ℕ) (X : List W) (h0 : n ≠ 0) (h : (Disc.front K d).length ≤ n) :
    d.insertCup K n X = .local d.port none (.disc d (.disc (.bend X) .nil)) := by
  cases d <;> simp_all [Disc.insertCup, Disc.port]

theorem Disc.insPos_at_zero (d : Disc W A) (X : List W) (q : List Step) :
    d.insPos K 0 X q = [Step.tens_r, Step.tens_l] ++ q := by
  cases d <;> simp [Disc.insPos]

theorem Disc.insPos_at_end (d : Disc W A) (n : ℕ) (X : List W) (q : List Step) (h0 : n ≠ 0)
    (h : (Disc.front K d).length ≤ n) : d.insPos K n X q = Step.tens_l :: q := by
  cases d <;> simp_all [Disc.insPos]

theorem Disc.insNew_at_zero (d : Disc W A) (X : List W) : d.insNew K 0 X = [Step.tens_l] := by
  cases d <;> simp [Disc.insNew]

theorem Disc.insNew_at_end (d : Disc W A) (n : ℕ) (X : List W) (h0 : n ≠ 0)
    (h : (Disc.front K d).length ≤ n) : d.insNew K n X = [Step.tens_r, Step.tens_l] := by
  cases d <;> simp_all [Disc.insNew]

mutual
theorem SeamRelW.insertCup {d' d : Disc W A} : SeamRelW d' d → ∀ n X,
    SeamRelW (d'.insertCup K n X) (d.insertCup K n X)
  | h, n, X => by
      by_cases h0 : n = 0
      · subst h0
        rw [SymPlGH.Paper.Section14Composite.insertCup_zero', SymPlGH.Paper.Section14Composite.insertCup_zero', SeamRelW.port h]
        exact .local _ _ (.disc (.bend X) (.disc h .nil))
      by_cases h1 : (Disc.front K d).length ≤ n
      · rw [Disc.insertCup_at_end K d' n X h0 (by rw [SeamRelW.front K h]; exact h1),
          Disc.insertCup_at_end K d n X h0 h1, SeamRelW.port h]
        exact .local _ _ (.disc h (.disc (.bend X) .nil))
      exact SeamRelW.insertCup_mid h n X h0 h1

theorem SeamRelW.insertCup_mid {d' d : Disc W A} : SeamRelW d' d → ∀ n X, n ≠ 0 →
    ¬ (Disc.front K d).length ≤ n → SeamRelW (d'.insertCup K n X) (d.insertCup K n X)
  | .local p lam hb, n, X, h0, h1 => by
      have hf := BodyRelW.front K hb
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [hf, h0, h1, ↓reduceIte]
      exact .local _ _ (BodyRelW.insertCup hb n X)
  | .wrap p Y chi hd, n, X, h0, h1 => by
      have hf := SeamRelW.front K hd
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [hf, h0, h1, ↓reduceIte]
      exact .wrap _ _ _ (SeamRelW.insertCup hd _ X)
  | .bend Y, n, X, _, _ => SeamRelW.refl _
  | .pairing L Y R pp hd, n, X, h0, h1 => by
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [h0, h1, ↓reduceIte]
      split_ifs
      · exact .pairing _ _ _ _ (SeamRelW.insertCup hd _ X)
      · exact .pairing _ _ _ _ (SeamRelW.insertCup hd _ X)
  | .bendFront q Y hd, n, X, h0, h1 => by
      have hf := SeamRelW.front K hd
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [hf, h0, h1, ↓reduceIte]
      exact .bendFront _ _ (SeamRelW.insertCup hd _ X)
  | .seam p₁ l₁ l₂ (d' := d₀) p Y chi d hd, n, X, h0, h1 => by
      have hf := SeamRelW.front K hd
      have e0 : ¬ (Disc.front K d₀).length ≤ n := by rw [hf]; exact h1
      have inner : (Disc.local p₁ (some l₂) (.disc d₀ .nil)).insertCup K n X =
          .local p₁ (some l₂) (.disc (d₀.insertCup K n X) .nil) := by
        simp only [Disc.insertCup, Disc.front, Body.front, List.append_nil, Body.insertCup]
        simp only [h0, e0, Nat.le_of_not_le e0, ↓reduceIte]
      have outer : (Disc.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d₀ .nil)) .nil)).insertCup K n X =
          .local p (some l₁) (.disc ((Disc.local p₁ (some l₂) (.disc d₀ .nil)).insertCup K n X) .nil) := by
        simp only [Disc.insertCup, Disc.front, Body.front, List.append_nil, Body.insertCup]
        simp only [h0, e0, Nat.le_of_not_le e0, ↓reduceIte]
      have hw : (Disc.wrap p Y chi d).insertCup K n X = .wrap p Y chi (d.insertCup K (n - Y.length) X) := by
        simp only [Disc.insertCup] at h1 ⊢
        simp only [h0, h1, ↓reduceIte]
      rw [outer, inner, hw]
      have := SeamRelW.insertCup hd n X
      rw [hw] at this
      exact .seam p₁ l₁ l₂ p Y chi _ this

theorem BodyRelW.insertCup {b' b : Body W A} : BodyRelW b' b → ∀ n X,
    BodyRelW (b'.insertCup K n X) (b.insertCup K n X)
  | .nil, _, X => .disc (.bend X) .nil
  | .disc hd r, n, X => by
      simp only [Body.insertCup]
      rw [SeamRelW.front K hd]
      split_ifs
      · exact .disc (SeamRelW.insertCup hd n X) r
      · exact .disc hd (BodyRelW.insertCup r _ X)
  | .leg w r, n, X => by
      simp only [Body.insertCup]
      rw [BodyRelW.headLeg r]
      split_ifs
      · exact .leg _ (.disc (.bend X) (.leg _ r))
      · exact .leg _ (BodyRelW.insertCup r _ X)
end

theorem SeamRelW.insertCups {d' d : Disc W A} (h : SeamRelW d' d) :
    ∀ (n : ℕ) (Xs : List (List W)), SeamRelW (d'.insertCups K n Xs) (d.insertCups K n Xs)
  | _, [] => h
  | n, X :: Xs => by
      simp only [Disc.insertCups]
      exact SeamRelW.insertCups (SeamRelW.insertCup K h n X) _ Xs

theorem liftPos_wrap_other {p Y : List W} {chi : Term W A} {d : Disc W A} {p' Y' : List W} {chi' : Term W A}
    {d' : Disc W A} {q : List Step}
    (hq : ∀ q', q = Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: q' → False) :
    liftPos (.wrap p Y chi d) (.wrap p' Y' chi' d') q = q := by
  rcases q with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, q⟩⟩⟩⟩ <;>
    first | exact absurd rfl (hq _) | simp [liftPos]

/-! ## The positions after a cup is placed -/

mutual
/-- **The positions of the discs after a cup is placed are moved alike.** -/
theorem liftPos_insPos {d' d : Disc W A} : SeamRelW d' d → ∀ n X q,
    liftPos (d.insertCup K n X) (d'.insertCup K n X) (d.insPos K n X q) = d'.insPos K n X (liftPos d d' q)
  | h, n, X, q => by
      by_cases h0 : n = 0
      · subst h0
        rw [SymPlGH.Paper.Section14Composite.insertCup_zero', SymPlGH.Paper.Section14Composite.insertCup_zero', Disc.insPos_at_zero, Disc.insPos_at_zero]
        simp [liftPos, liftPosB]
      by_cases h1 : (Disc.front K d).length ≤ n
      · have h1' : (Disc.front K d').length ≤ n := by rw [SeamRelW.front K h]; exact h1
        rw [Disc.insertCup_at_end K d' n X h0 h1', Disc.insertCup_at_end K d n X h0 h1,
          Disc.insPos_at_end K d n X q h0 h1, Disc.insPos_at_end K d' n X _ h0 h1']
        simp [liftPos, liftPosB]
      exact liftPos_insPos_mid h n X q h0 h1

theorem liftPos_insPos_mid {d' d : Disc W A} : SeamRelW d' d → ∀ n X q, n ≠ 0 →
    ¬ (Disc.front K d).length ≤ n →
      liftPos (d.insertCup K n X) (d'.insertCup K n X) (d.insPos K n X q) = d'.insPos K n X (liftPos d d' q)
  | .local p lam (b' := b₁) (b := b₀) hb, n, X, q, h0, h1 => by
      have hf := BodyRelW.front K hb
      simp only [Disc.front] at h1
      have h1' : ¬ (Body.front K b₁).length ≤ n := by rw [hf]; exact h1
      cases lam with
      | none =>
          simp only [Disc.insertCup, Disc.insPos, Disc.front, h0, h1, h1', ↓reduceIte, liftPos]
          exact liftPosB_insPos hb n X q
      | some l =>
          rcases q with _ | ⟨s, q⟩
          · simp [Disc.insertCup, Disc.insPos, Disc.front, h0, h1, h1', liftPos]
          · cases s <;> simp [Disc.insertCup, Disc.insPos, Disc.front, h0, h1, h1', liftPos, liftPosB_insPos hb n X q]
  | .wrap p Y chi (d' := e₁) (d := e₀) hd, n, X, q, h0, h1 => by
      have hf := SeamRelW.front K hd
      simp only [Disc.front] at h1
      have h1' : ¬ (Y ++ (Disc.front K e₁ ++ dualStr K Y)).length ≤ n := by rw [hf]; exact h1
      simp only [Disc.insertCup, Disc.insPos, Disc.front, h0, h1, h1', ↓reduceIte]
      split
      · rename_i q'
        simp only [liftPos, List.cons_append, List.nil_append, liftPos_insPos hd (n - Y.length) X q']
      · rename_i hq
        rw [liftPos_wrap_other hq, liftPos_wrap_other hq]
        split
        · exact (hq _ rfl).elim
        · rfl
  | .bend Y, n, X, q, h0, h1 => by
      simp only [Disc.front] at h1
      simp only [Disc.insertCup, Disc.insPos, Disc.front, h0, h1, ↓reduceIte, liftPos_refl]
  | .pairing L Y R pp (d' := e₁) (d := e₀) hd, n, X, q, h0, h1 => by
      simp only [Disc.front] at h1
      rcases q with _ | ⟨s, q⟩
      · simp only [Disc.insertCup, Disc.insPos, Disc.front, h0, h1, ↓reduceIte] <;> split_ifs <;> simp [liftPos]
      · cases s <;> simp only [Disc.insertCup, Disc.insPos, Disc.front, h0, h1, ↓reduceIte] <;>
          split_ifs <;> simp [liftPos, liftPos_insPos hd n X q, liftPos_insPos hd (n + 2 * Y.length) X q]
  | .bendFront p Y (d' := e₁) (d := e₀) hd, n, X, q, h0, h1 => by
      have hf := SeamRelW.front K hd
      simp only [Disc.front] at h1
      have h1' : ¬ (Disc.front K e₁ ++ dualStr K Y).length ≤ n := by rw [hf]; exact h1
      have h1a : ¬ (Disc.front K e₀).length + (dualStr K Y).length ≤ n := by simpa using h1
      have h1b : ¬ (Disc.front K e₁).length + (dualStr K Y).length ≤ n := by simpa using h1'
      rcases q with _ | ⟨s, _ | ⟨t, q⟩⟩
      · simp [Disc.insertCup, Disc.insPos, Disc.front, h0, h1a, h1b, liftPos]
      · cases s <;> simp [Disc.insertCup, Disc.insPos, Disc.front, h0, h1a, h1b, liftPos]
      · cases s <;> cases t <;> simp [Disc.insertCup, Disc.insPos, Disc.front, h0, h1a, h1b, liftPos,
          liftPos_insPos hd n X q]
  | .seam p₁ l₁ l₂ (d' := d₀) p Y chi d hd, n, X, q, h0, h1 => by
      have hf := SeamRelW.front K hd
      have e0 : ¬ (Disc.front K d₀).length ≤ n := by rw [hf]; exact h1
      have e1 : n ≤ (Disc.front K d₀).length := Nat.le_of_not_le e0
      have inner : (Disc.local p₁ (some l₂) (.disc d₀ .nil)).insertCup K n X =
          .local p₁ (some l₂) (.disc (d₀.insertCup K n X) .nil) := by
        simp only [Disc.insertCup, Disc.front, Body.front, List.append_nil, Body.insertCup]
        simp only [h0, e0, e1, ↓reduceIte]
      have outer : (Disc.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d₀ .nil)) .nil)).insertCup K n X =
          .local p (some l₁) (.disc ((Disc.local p₁ (some l₂) (.disc d₀ .nil)).insertCup K n X) .nil) := by
        simp only [Disc.insertCup, Disc.front, Body.front, List.append_nil, Body.insertCup]
        simp only [h0, e0, e1, ↓reduceIte]
      have hw : (Disc.wrap p Y chi d).insertCup K n X = .wrap p Y chi (d.insertCup K (n - Y.length) X) := by
        simp only [Disc.insertCup] at h1 ⊢
        simp only [h0, h1, ↓reduceIte]
      have ih := liftPos_insPos hd n X q
      rw [hw] at ih
      rw [outer, inner, hw]
      have hl : liftPos (Disc.wrap p Y chi (d.insertCup K (n - Y.length) X))
          (.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc (d₀.insertCup K n X) .nil)) .nil))
          ((Disc.wrap p Y chi d).insPos K n X q) =
          [Step.compR, Step.tens_l, Step.compR, Step.tens_l] ++ liftPos (Disc.wrap p Y chi (d.insertCup K (n - Y.length) X))
            (d₀.insertCup K n X) ((Disc.wrap p Y chi d).insPos K n X q) := by
        simp [liftPos]
      have hr : (Disc.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d₀ .nil)) .nil)).insPos K n X
          ([Step.compR, Step.tens_l, Step.compR, Step.tens_l] ++ liftPos (.wrap p Y chi d) d₀ q) =
          [Step.compR, Step.tens_l, Step.compR, Step.tens_l] ++ d₀.insPos K n X (liftPos (.wrap p Y chi d) d₀ q) := by
        simp [Disc.insPos, Body.insPos, Disc.front, Body.front, h0, e0, e1]
      have hq : liftPos (.wrap p Y chi d)
          (.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d₀ .nil)) .nil)) q =
          [Step.compR, Step.tens_l, Step.compR, Step.tens_l] ++ liftPos (.wrap p Y chi d) d₀ q := by
        simp [liftPos]
      rw [hl, ih, hq, hr]

theorem liftPosB_insPos {b' b : Body W A} : BodyRelW b' b → ∀ n X q,
    liftPosB (b.insertCup K n X) (b'.insertCup K n X) (Body.insPos K b n X q) =
      Body.insPos K b' n X (liftPosB b b' q)
  | .nil, n, X, q => by
      rcases q with _ | ⟨_ | _ | _ | _, q⟩ <;> simp [Body.insertCup, Body.insPos, liftPosB, liftPos_bend]
  | .disc (d' := e₁) (d := e₀) (r' := r₁) (r := r₀) hd r, n, X, q => by
      have hf := SeamRelW.front K hd
      by_cases hn : n ≤ (Disc.front K e₀).length
      · have hn' : n ≤ (Disc.front K e₁).length := by rw [hf]; exact hn
        rcases q with _ | ⟨s, q⟩
        · simp [Body.insertCup, Body.insPos, hn, hn', liftPosB]
        · cases s <;> simp [Body.insertCup, Body.insPos, hn, hn', liftPosB, liftPos_insPos hd n X q]
      · have hn' : ¬ n ≤ (Disc.front K e₁).length := by rw [hf]; exact hn
        rcases q with _ | ⟨s, q⟩
        · simp [Body.insertCup, Body.insPos, hn, hn', liftPosB]
        · cases s <;> simp [Body.insertCup, Body.insPos, hn, hn', hf, liftPosB,
            liftPosB_insPos r (n - (Disc.front K e₀).length) X q]
  | .leg w (r' := r₁) (r := r₀) r, n, X, q => by
      have hh := BodyRelW.headLeg r
      by_cases hc : n < w.length ∨ (n = w.length ∧ r₀.headLeg = true)
      · have hc' : n < w.length ∨ (n = w.length ∧ r₁.headLeg = true) := by rw [hh]; exact hc
        rcases q with _ | ⟨s, q⟩
        · simp [Body.insertCup, Body.insPos, hc, hc', liftPosB]
        · cases s <;> simp [Body.insertCup, Body.insPos, hc, hc', liftPosB]
      · have hc' : ¬ (n < w.length ∨ (n = w.length ∧ r₁.headLeg = true)) := by rw [hh]; exact hc
        rcases q with _ | ⟨s, q⟩
        · simp [Body.insertCup, Body.insPos, hc, hc', liftPosB]
        · cases s <;> simp [Body.insertCup, Body.insPos, hc, hc', liftPosB, liftPosB_insPos r (n - w.length) X q]
end

mutual
/-- **The position of the new bend after a cup is placed is moved alike.** -/
theorem liftPos_insNew {d' d : Disc W A} : SeamRelW d' d → ∀ n X,
    liftPos (d.insertCup K n X) (d'.insertCup K n X) (d.insNew K n X) = d'.insNew K n X
  | h, n, X => by
      by_cases h0 : n = 0
      · subst h0
        rw [SymPlGH.Paper.Section14Composite.insertCup_zero', SymPlGH.Paper.Section14Composite.insertCup_zero', Disc.insNew_at_zero, Disc.insNew_at_zero]
        simp [liftPos, liftPosB, liftPos_bend]
      by_cases h1 : (Disc.front K d).length ≤ n
      · have h1' : (Disc.front K d').length ≤ n := by rw [SeamRelW.front K h]; exact h1
        rw [Disc.insertCup_at_end K d' n X h0 h1', Disc.insertCup_at_end K d n X h0 h1,
          Disc.insNew_at_end K d n X h0 h1, Disc.insNew_at_end K d' n X h0 h1']
        simp [liftPos, liftPosB, liftPos_bend]
      exact liftPos_insNew_mid h n X h0 h1

theorem liftPos_insNew_mid {d' d : Disc W A} : SeamRelW d' d → ∀ n X, n ≠ 0 →
    ¬ (Disc.front K d).length ≤ n → liftPos (d.insertCup K n X) (d'.insertCup K n X) (d.insNew K n X) = d'.insNew K n X
  | .local p lam (b' := b₁) (b := b₀) hb, n, X, h0, h1 => by
      have hf := BodyRelW.front K hb
      simp only [Disc.front] at h1
      have h1' : ¬ (Body.front K b₁).length ≤ n := by rw [hf]; exact h1
      cases lam with
      | none =>
          simp only [Disc.insertCup, Disc.insNew, Disc.front, h0, h1, h1', ↓reduceIte, liftPos]
          exact liftPosB_insNew hb n X
      | some l =>
          simp only [Disc.insertCup, Disc.insNew, Disc.front, h0, h1, h1', ↓reduceIte, liftPos]
          rw [liftPosB_insNew hb n X]
  | .wrap p Y chi (d' := e₁) (d := e₀) hd, n, X, h0, h1 => by
      have hf := SeamRelW.front K hd
      simp only [Disc.front] at h1
      have h1' : ¬ (Y ++ (Disc.front K e₁ ++ dualStr K Y)).length ≤ n := by rw [hf]; exact h1
      simp only [Disc.insertCup, Disc.insNew, Disc.front, h0, h1, h1', ↓reduceIte, List.cons_append,
        List.nil_append, liftPos, liftPos_insNew hd (n - Y.length) X]
  | .bend Y, n, X, h0, h1 => by
      simp only [Disc.front] at h1
      simp only [Disc.insertCup, Disc.insNew, Disc.front, h0, h1, ↓reduceIte, liftPos_refl]
  | .pairing L Y R pp (d' := e₁) (d := e₀) hd, n, X, h0, h1 => by
      simp only [Disc.front] at h1
      simp only [Disc.insertCup, Disc.insNew, Disc.front, h0, h1, ↓reduceIte]
      split_ifs <;> simp [liftPos, liftPos_insNew hd n X, liftPos_insNew hd (n + 2 * Y.length) X]
  | .bendFront p Y (d' := e₁) (d := e₀) hd, n, X, h0, h1 => by
      have hf := SeamRelW.front K hd
      simp only [Disc.front] at h1
      have h1' : ¬ (Disc.front K e₁ ++ dualStr K Y).length ≤ n := by rw [hf]; exact h1
      simp only [Disc.insertCup, Disc.insNew, Disc.front, h0, h1, h1', ↓reduceIte, liftPos,
        liftPos_insNew hd n X]
  | .seam p₁ l₁ l₂ (d' := d₀) p Y chi d hd, n, X, h0, h1 => by
      have hf := SeamRelW.front K hd
      have e0 : ¬ (Disc.front K d₀).length ≤ n := by rw [hf]; exact h1
      have e1 : n ≤ (Disc.front K d₀).length := Nat.le_of_not_le e0
      have inner : (Disc.local p₁ (some l₂) (.disc d₀ .nil)).insertCup K n X =
          .local p₁ (some l₂) (.disc (d₀.insertCup K n X) .nil) := by
        simp only [Disc.insertCup, Disc.front, Body.front, List.append_nil, Body.insertCup]
        simp only [h0, e0, e1, ↓reduceIte]
      have outer : (Disc.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d₀ .nil)) .nil)).insertCup K n X =
          .local p (some l₁) (.disc ((Disc.local p₁ (some l₂) (.disc d₀ .nil)).insertCup K n X) .nil) := by
        simp only [Disc.insertCup, Disc.front, Body.front, List.append_nil, Body.insertCup]
        simp only [h0, e0, e1, ↓reduceIte]
      have hw : (Disc.wrap p Y chi d).insertCup K n X = .wrap p Y chi (d.insertCup K (n - Y.length) X) := by
        simp only [Disc.insertCup] at h1 ⊢
        simp only [h0, h1, ↓reduceIte]
      have ih := liftPos_insNew hd n X
      rw [hw] at ih
      rw [outer, inner, hw]
      have hl : liftPos (Disc.wrap p Y chi (d.insertCup K (n - Y.length) X))
          (.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc (d₀.insertCup K n X) .nil)) .nil))
          ((Disc.wrap p Y chi d).insNew K n X) =
          [Step.compR, Step.tens_l, Step.compR, Step.tens_l] ++ liftPos (Disc.wrap p Y chi (d.insertCup K (n - Y.length) X))
            (d₀.insertCup K n X) ((Disc.wrap p Y chi d).insNew K n X) := by
        simp [liftPos]
      have hr : (Disc.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d₀ .nil)) .nil)).insNew K n X =
          [Step.compR, Step.tens_l, Step.compR, Step.tens_l] ++ d₀.insNew K n X := by
        simp [Disc.insNew, Body.insNew, Disc.front, Body.front, h0, e0, e1]
      rw [hl, ih, hr]

theorem liftPosB_insNew {b' b : Body W A} : BodyRelW b' b → ∀ n X,
    liftPosB (b.insertCup K n X) (b'.insertCup K n X) (Body.insNew K b n X) = Body.insNew K b' n X
  | .nil, n, X => by simp [Body.insertCup, Body.insNew, liftPosB, liftPos_bend]
  | .disc (d' := e₁) (d := e₀) (r' := r₁) (r := r₀) hd r, n, X => by
      have hf := SeamRelW.front K hd
      by_cases hn : n ≤ (Disc.front K e₀).length
      · have hn' : n ≤ (Disc.front K e₁).length := by rw [hf]; exact hn
        simp [Body.insertCup, Body.insNew, hn, hn', liftPosB, liftPos_insNew hd n X]
      · have hn' : ¬ n ≤ (Disc.front K e₁).length := by rw [hf]; exact hn
        simp [Body.insertCup, Body.insNew, hn, hn', hf, liftPosB, liftPosB_insNew r (n - (Disc.front K e₀).length) X]
  | .leg w (r' := r₁) (r := r₀) r, n, X => by
      have hh := BodyRelW.headLeg r
      by_cases hc : n < w.length ∨ (n = w.length ∧ r₀.headLeg = true)
      · have hc' : n < w.length ∨ (n = w.length ∧ r₁.headLeg = true) := by rw [hh]; exact hc
        simp [Body.insertCup, Body.insNew, hc, hc', liftPosB, liftPos_bend]
      · have hc' : ¬ (n < w.length ∨ (n = w.length ∧ r₁.headLeg = true)) := by rw [hh]; exact hc
        simp [Body.insertCup, Body.insNew, hc, hc', liftPosB, liftPosB_insNew r (n - w.length) X]
end

/-- **The entries after the cups of the blocks are placed are moved alike.** -/
theorem liftE_insCupsE {κ : Type} : ∀ {d' d : Disc W A}, SeamRelW d' d → ∀ (n : ℕ) (Xs : List (List W))
    (kf : ℕ → κ) (es : List (List Step × List W × κ)),
    insCupsE K d' n Xs kf (es.map fun x => (liftPos d d' x.1, x.2)) =
      (insCupsE K d n Xs kf es).map fun x => (liftPos (d.insertCups K n Xs) (d'.insertCups K n Xs) x.1, x.2)
  | d', d, h, n, [], kf, es => by simp [insCupsE, Disc.insertCups]
  | d', d, h, n, X :: Xs, kf, es => by
      simp only [insCupsE, Disc.insertCups]
      have e : insE K d' n X (kf 0) (es.map fun x => (liftPos d d' x.1, x.2)) =
          (insE K d n X (kf 0) es).map fun x => (liftPos (d.insertCup K n X) (d'.insertCup K n X) x.1, x.2) := by
        simp only [insE, List.map_cons, List.map_map, Function.comp_def, liftPos_insNew K h n X,
          liftPos_insPos K h n X]
      rw [e]
      exact liftE_insCupsE (SeamRelW.insertCup K h n X) _ Xs _ _

end SymPlGH.Paper.Section14Composite
