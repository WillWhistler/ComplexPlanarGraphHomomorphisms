module

public import SymPlGH.Paper.Section14CompositeSeamRel
public import SymPlGH.Paper.Section14CompositeNodes

@[expose] public section

/-!
# Discs with inserted seams, with a condition on the pair of local tensors of each seam (Section 14.10, Lemma 14.43)

As `SeamRel`, with a condition `Q₂` on the two local tensors of a seam together (`SeamRel2`). A condition on the pair
that implies one on each local tensor gives `SeamRel` (`SeamRel2.toRel`), and with it the port, the front, the
conditions (C1)–(C3), the positions of the cups, the pairings and the parts. Placing cups keeps the relation
(`SeamRel2.insertCup`, `SeamRel2.insertCups`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A) (Q₂ : Term W A → Term W A → Prop)

/-- **The two local tensors of a seam** before a disc `d`, with the condition `Q₂` on the pair. -/
def SeamLayers2 (p p₁ : List W) (l₁ l₂ : Term W A) (d : Disc W A) : Prop :=
  InPort K l₁ ∧ l₁.Typed K ∧ l₁.src K = p ∧ l₁.tgt K = p₁ ∧ 0 < l₁.atoms ∧
    InPort K l₂ ∧ l₂.Typed K ∧ l₂.src K = p₁ ∧ l₂.tgt K = p ∧ 0 < l₂.atoms ∧ p = d.port ∧ Q₂ l₁ l₂

mutual
/-- **A disc with seams inserted into another**, the condition `Q₂` on the pair of local tensors of each seam, every seam
directly over a wrap (C2) of the other disc. -/
inductive SeamRel2 : Disc W A → Disc W A → Prop
  | local (p : List W) (lam : Option (Term W A)) {b' b : Body W A} :
      BodyRel2 b' b → SeamRel2 (.local p lam b') (.local p lam b)
  | wrap (p X : List W) (chi : Term W A) {d' d : Disc W A} :
      SeamRel2 d' d → SeamRel2 (.wrap p X chi d') (.wrap p X chi d)
  | bend (X : List W) : SeamRel2 (.bend X) (.bend X)
  | pairing {d' d : Disc W A} (L Y R : List W) (pp : A) :
      SeamRel2 d' d → SeamRel2 (.pairing d' L Y R pp) (.pairing d L Y R pp)
  | bendFront (p : List W) {d' d : Disc W A} (X : List W) :
      SeamRel2 d' d → SeamRel2 (.bendFront p d' X) (.bendFront p d X)
  | seam (p p₁ : List W) (l₁ l₂ : Term W A) {d' d : Disc W A} :
      SeamRel2 d' d → SeamLayers2 K Q₂ p p₁ l₁ l₂ d' → (∃ q X chi d₀, d = .wrap q X chi d₀) →
        SeamRel2 (.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d' .nil)) .nil)) d

/-- The discs and legs of a construction (C1) with seams inserted into those of another. -/
inductive BodyRel2 : Body W A → Body W A → Prop
  | nil : BodyRel2 .nil .nil
  | disc {d' d : Disc W A} {r' r : Body W A} : SeamRel2 d' d → BodyRel2 r' r → BodyRel2 (.disc d' r') (.disc d r)
  | leg (w : List W) {r' r : Body W A} : BodyRel2 r' r → BodyRel2 (.leg w r') (.leg w r)
end

variable {K Q₂}

/-! ## The relation with a condition on each local tensor -/

mutual
theorem SeamRel2.toRel {Q : Term W A → Prop} (hQ : ∀ l₁ l₂, Q₂ l₁ l₂ → Q l₁ ∧ Q l₂) {d' d : Disc W A} :
    SeamRel2 K Q₂ d' d → SeamRel K Q d' d
  | .local p lam hb => .local p lam (BodyRel2.toRel hQ hb)
  | .wrap p X chi hd => .wrap p X chi (SeamRel2.toRel hQ hd)
  | .bend X => .bend X
  | .pairing L Y R pp hd => .pairing L Y R pp (SeamRel2.toRel hQ hd)
  | .bendFront p X hd => .bendFront p X (SeamRel2.toRel hQ hd)
  | .seam p p₁ l₁ l₂ hd hl _ => .seam p p₁ l₁ l₂ (SeamRel2.toRel hQ hd)
      ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.1,
        hl.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2.2.1,
        (hQ _ _ hl.2.2.2.2.2.2.2.2.2.2.2).1, (hQ _ _ hl.2.2.2.2.2.2.2.2.2.2.2).2⟩

theorem BodyRel2.toRel {Q : Term W A → Prop} (hQ : ∀ l₁ l₂, Q₂ l₁ l₂ → Q l₁ ∧ Q l₂) {b' b : Body W A} :
    BodyRel2 K Q₂ b' b → BodyRel K Q b' b
  | .nil => .nil
  | .disc hd r => .disc (SeamRel2.toRel hQ hd) (BodyRel2.toRel hQ r)
  | .leg w r => .leg w (BodyRel2.toRel hQ r)
end

theorem SeamRel2.port {d' d : Disc W A} (h : SeamRel2 K Q₂ d' d) : d'.port = d.port :=
  SeamRel.port (Q := fun _ => True) (SeamRel2.toRel (fun _ _ _ => ⟨trivial, trivial⟩) h)

theorem SeamRel2.front {d' d : Disc W A} (h : SeamRel2 K Q₂ d' d) : Disc.front K d' = Disc.front K d :=
  SeamRel.front (Q := fun _ => True) (SeamRel2.toRel (fun _ _ _ => ⟨trivial, trivial⟩) h)

theorem BodyRel2.front {b' b : Body W A} (h : BodyRel2 K Q₂ b' b) : Body.front K b' = Body.front K b :=
  BodyRel.front (Q := fun _ => True) (BodyRel2.toRel (fun _ _ _ => ⟨trivial, trivial⟩) h)

theorem BodyRel2.headLeg {b' b : Body W A} : BodyRel2 K Q₂ b' b → b'.headLeg = b.headLeg
  | .nil => rfl
  | .disc _ _ => rfl
  | .leg _ _ => rfl

theorem SeamRel2.placeable_iff {d' d : Disc W A} (h : SeamRel2 K Q₂ d' d) (n : ℕ) :
    d'.Placeable K n ↔ d.Placeable K n :=
  SeamRel.placeable_iff (Q := fun _ => True) (SeamRel2.toRel (fun _ _ _ => ⟨trivial, trivial⟩) h) n

mutual
theorem SeamRel2.refl : ∀ d : Disc W A, SeamRel2 K Q₂ d d
  | .local p lam b => .local p lam (BodyRel2.refl b)
  | .wrap p X chi d => .wrap p X chi (SeamRel2.refl d)
  | .bend X => .bend X
  | .pairing d L Y R pp => .pairing L Y R pp (SeamRel2.refl d)
  | .bendFront p d X => .bendFront p X (SeamRel2.refl d)

theorem BodyRel2.refl : ∀ b : Body W A, BodyRel2 K Q₂ b b
  | .nil => .nil
  | .disc d r => .disc (SeamRel2.refl d) (BodyRel2.refl r)
  | .leg w r => .leg w (BodyRel2.refl r)
end

theorem BodyRel2.append :
    ∀ {a' a b' b : Body W A}, BodyRel2 K Q₂ a' a → BodyRel2 K Q₂ b' b → BodyRel2 K Q₂ (a'.append b') (a.append b)
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .disc hd r, hb => .disc hd (BodyRel2.append r hb)
  | _, _, _, _, .leg w r, hb => .leg w (BodyRel2.append r hb)

/-! ## Placing cups -/

mutual
theorem SeamRel2.insertCup {d' d : Disc W A} : SeamRel2 K Q₂ d' d → ∀ n X,
    SeamRel2 K Q₂ (d'.insertCup K n X) (d.insertCup K n X)
  | h, n, X => by
      by_cases h0 : n = 0
      · subst h0
        rw [Disc.insertCup_zero, Disc.insertCup_zero, SeamRel2.port h]
        exact .local _ _ (.disc (.bend X) (.disc h .nil))
      by_cases h1 : (Disc.front K d).length ≤ n
      · rw [Disc.insertCup_end d' n X h0 (by rw [SeamRel2.front h]; exact h1), Disc.insertCup_end d n X h0 h1,
          SeamRel2.port h]
        exact .local _ _ (.disc h (.disc (.bend X) .nil))
      exact SeamRel2.insertCup_mid h n X h0 h1

theorem SeamRel2.insertCup_mid {d' d : Disc W A} : SeamRel2 K Q₂ d' d → ∀ n X, n ≠ 0 →
    ¬ (Disc.front K d).length ≤ n → SeamRel2 K Q₂ (d'.insertCup K n X) (d.insertCup K n X)
  | .local p lam hb, n, X, h0, h1 => by
      have hf := BodyRel2.front hb
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [hf, h0, h1, ↓reduceIte]
      exact .local _ _ (BodyRel2.insertCup hb n X)
  | .wrap p Y chi hd, n, X, h0, h1 => by
      have hf := SeamRel2.front hd
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [hf, h0, h1, ↓reduceIte]
      exact .wrap _ _ _ (SeamRel2.insertCup hd _ X)
  | .bend Y, n, X, _, _ => SeamRel2.refl _
  | .pairing L Y R pp hd, n, X, h0, h1 => by
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [h0, h1, ↓reduceIte]
      split_ifs
      · exact .pairing _ _ _ _ (SeamRel2.insertCup hd _ X)
      · exact .pairing _ _ _ _ (SeamRel2.insertCup hd _ X)
  | .bendFront q Y hd, n, X, h0, h1 => by
      have hf := SeamRel2.front hd
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [hf, h0, h1, ↓reduceIte]
      exact .bendFront _ _ (SeamRel2.insertCup hd _ X)
  | .seam p p₁ l₁ l₂ (d' := d₀) hd hl hw, n, X, h0, h1 => by
      have hf := SeamRel2.front hd
      have e0 : ¬ (Disc.front K d₀).length ≤ n := by rw [hf]; exact h1
      have inner : (Disc.local p₁ (some l₂) (.disc d₀ .nil)).insertCup K n X =
          .local p₁ (some l₂) (.disc (d₀.insertCup K n X) .nil) := by
        simp only [Disc.insertCup, Disc.front, Body.front, List.append_nil, Body.insertCup]
        simp only [h0, e0, Nat.le_of_not_le e0, ↓reduceIte]
      have outer : (Disc.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d₀ .nil)) .nil)).insertCup K n X =
          .local p (some l₁) (.disc ((Disc.local p₁ (some l₂) (.disc d₀ .nil)).insertCup K n X) .nil) := by
        simp only [Disc.insertCup, Disc.front, Body.front, List.append_nil, Body.insertCup]
        simp only [h0, e0, Nat.le_of_not_le e0, ↓reduceIte]
      rw [outer, inner]
      obtain ⟨i1, t1, s1, g1, a1, i2, t2, s2, g2, a2, hp, q⟩ := hl
      obtain ⟨q', Y, chi, e₀, rfl⟩ := hw
      refine .seam p p₁ l₁ l₂ (SeamRel2.insertCup hd n X)
        ⟨i1, t1, s1, g1, a1, i2, t2, s2, g2, a2, by rw [Disc.port_insertCup]; exact hp, q⟩
        ⟨q', Y, chi, e₀.insertCup K (n - Y.length) X, ?_⟩
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [h0, h1, ↓reduceIte]

theorem BodyRel2.insertCup {b' b : Body W A} : BodyRel2 K Q₂ b' b → ∀ n X,
    BodyRel2 K Q₂ (b'.insertCup K n X) (b.insertCup K n X)
  | .nil, _, X => .disc (.bend X) .nil
  | .disc hd r, n, X => by
      simp only [Body.insertCup]
      rw [SeamRel2.front hd]
      split_ifs
      · exact .disc (SeamRel2.insertCup hd n X) r
      · exact .disc hd (BodyRel2.insertCup r _ X)
  | .leg w r, n, X => by
      simp only [Body.insertCup]
      rw [BodyRel2.headLeg r]
      split_ifs
      · exact .leg _ (.disc (.bend X) (.leg _ r))
      · exact .leg _ (BodyRel2.insertCup r _ X)
end

theorem SeamRel2.insertCups {d' d : Disc W A} (h : SeamRel2 K Q₂ d' d) :
    ∀ (n : ℕ) (Xs : List (List W)), SeamRel2 K Q₂ (d'.insertCups K n Xs) (d.insertCups K n Xs)
  | _, [] => h
  | n, X :: Xs => by
      simp only [Disc.insertCups]
      exact SeamRel2.insertCups (SeamRel2.insertCup h n X) _ Xs


end SymPlGH.Paper.Section14Composite
