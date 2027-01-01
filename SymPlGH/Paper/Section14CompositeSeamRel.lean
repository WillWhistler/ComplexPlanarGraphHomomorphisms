module

public import SymPlGH.Paper.Section14CompositeInsertBlocks
public import SymPlGH.Paper.Section14CompositeExpansion

@[expose] public section

/-!
# Discs with inserted seams (Section 14.10, Lemma 14.43)

A disc `Δ'` **has seams inserted** into a disc `Δ` (`SeamRel`) when it is built like `Δ` by the same constructions,
except that in places two local tensors in their ports (C1) are put before a disc, the first from the port of the
disc to a string `p₁`, the second from `p₁` back to the port (`SeamLayers`). The seams keep the port, the front, the
validity (C1)–(C3), the positions at which a cup can be placed, the pairings of the family, and the placing of cups in
the front.

* `SeamRel`, `BodyRel`: the relation, with a condition `Q` on the two local tensors of every seam;
* `SeamRel.port`, `SeamRel.front`, `SeamRel.valid`, `SeamRel.placeable_iff`: the port, the front, the conditions and
  the positions of the cups;
* `SeamRel.insertCup`, `SeamRel.insertCups`: placing cups in the front keeps the relation;
* `SeamRel.pairing_mem`: every pairing of the family of `Δ'` is a pairing of the family of `Δ` with the same strings and
  part;
* `SeamRel.refl`: every disc has seams inserted into itself (none).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A) (Q : Term W A → Prop)

/-- **The two local tensors of a seam** before a disc `d`: the first `l₁` from the port `p` of `d` to `p₁`, the second
`l₂` from `p₁` back to `p`, both local tensors in their ports with a part, and both with the property `Q`. -/
def SeamLayers (p p₁ : List W) (l₁ l₂ : Term W A) (d : Disc W A) : Prop :=
  InPort K l₁ ∧ l₁.Typed K ∧ l₁.src K = p ∧ l₁.tgt K = p₁ ∧ 0 < l₁.atoms ∧
    InPort K l₂ ∧ l₂.Typed K ∧ l₂.src K = p₁ ∧ l₂.tgt K = p ∧ 0 < l₂.atoms ∧ p = d.port ∧ Q l₁ ∧ Q l₂

mutual
/-- **A disc with seams inserted into another**: the same constructions, with seams before some discs. -/
inductive SeamRel : Disc W A → Disc W A → Prop
  | local (p : List W) (lam : Option (Term W A)) {b' b : Body W A} :
      BodyRel b' b → SeamRel (.local p lam b') (.local p lam b)
  | wrap (p X : List W) (chi : Term W A) {d' d : Disc W A} :
      SeamRel d' d → SeamRel (.wrap p X chi d') (.wrap p X chi d)
  | bend (X : List W) : SeamRel (.bend X) (.bend X)
  | pairing {d' d : Disc W A} (L Y R : List W) (pp : A) :
      SeamRel d' d → SeamRel (.pairing d' L Y R pp) (.pairing d L Y R pp)
  | bendFront (p : List W) {d' d : Disc W A} (X : List W) :
      SeamRel d' d → SeamRel (.bendFront p d' X) (.bendFront p d X)
  | seam (p p₁ : List W) (l₁ l₂ : Term W A) {d' d : Disc W A} :
      SeamRel d' d → SeamLayers K Q p p₁ l₁ l₂ d' →
        SeamRel (.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d' .nil)) .nil)) d

/-- The discs and legs of a construction (C1) with seams inserted into those of another. -/
inductive BodyRel : Body W A → Body W A → Prop
  | nil : BodyRel .nil .nil
  | disc {d' d : Disc W A} {r' r : Body W A} : SeamRel d' d → BodyRel r' r → BodyRel (.disc d' r') (.disc d r)
  | leg (w : List W) {r' r : Body W A} : BodyRel r' r → BodyRel (.leg w r') (.leg w r)
end

variable {K Q}

/-! ## Reflexivity -/

mutual
theorem SeamRel.refl : ∀ d : Disc W A, SeamRel K Q d d
  | .local p lam b => .local p lam (BodyRel.refl b)
  | .wrap p X chi d => .wrap p X chi (SeamRel.refl d)
  | .bend X => .bend X
  | .pairing d L Y R pp => .pairing L Y R pp (SeamRel.refl d)
  | .bendFront p d X => .bendFront p X (SeamRel.refl d)

theorem BodyRel.refl : ∀ b : Body W A, BodyRel K Q b b
  | .nil => .nil
  | .disc d r => .disc (SeamRel.refl d) (BodyRel.refl r)
  | .leg w r => .leg w (BodyRel.refl r)
end

/-! ## The port and the front -/

mutual
theorem SeamRel.port {d' d : Disc W A} : SeamRel K Q d' d → d'.port = d.port
  | .local _ _ _ => rfl
  | .wrap _ _ _ _ => rfl
  | .bend _ => rfl
  | .pairing _ _ _ _ h => by simp only [Disc.port]; exact SeamRel.port h
  | .bendFront _ _ _ => rfl
  | .seam _ _ _ _ h hl => by simp only [Disc.port]; rw [hl.2.2.2.2.2.2.2.2.2.2.1]; exact SeamRel.port h

theorem BodyRel.src {b' b : Body W A} : BodyRel K Q b' b → b'.src = b.src
  | .nil => rfl
  | .disc h r => by simp only [Body.src]; rw [SeamRel.port h, BodyRel.src r]
  | .leg _ r => by simp only [Body.src]; rw [BodyRel.src r]
end

mutual
theorem SeamRel.front {d' d : Disc W A} : SeamRel K Q d' d → Disc.front K d' = Disc.front K d
  | .local _ _ hb => by simp only [Disc.front]; exact BodyRel.front hb
  | .wrap _ _ _ h => by simp only [Disc.front]; rw [SeamRel.front h]
  | .bend _ => rfl
  | .pairing _ _ _ _ _ => rfl
  | .bendFront _ _ h => by simp only [Disc.front]; rw [SeamRel.front h]
  | .seam _ _ _ _ h _ => by simp only [Disc.front, Body.front, List.append_nil]; exact SeamRel.front h

theorem BodyRel.front {b' b : Body W A} : BodyRel K Q b' b → Body.front K b' = Body.front K b
  | .nil => rfl
  | .disc h r => by simp only [Body.front]; rw [SeamRel.front h, BodyRel.front r]
  | .leg _ r => by simp only [Body.front]; rw [BodyRel.front r]
end

theorem BodyRel.discs {b' b : Body W A} : BodyRel K Q b' b → b'.discs = b.discs
  | .nil => rfl
  | .disc _ r => by simp only [Body.discs]; rw [BodyRel.discs r]
  | .leg _ r => by simp only [Body.discs]; exact BodyRel.discs r

theorem BodyRel.noLegs {b' b : Body W A} : BodyRel K Q b' b → (b'.NoLegs ↔ b.NoLegs)
  | .nil => Iff.rfl
  | .disc _ r => by simp only [Body.NoLegs]; exact BodyRel.noLegs r
  | .leg _ _ => Iff.rfl

theorem BodyRel.headLeg {b' b : Body W A} : BodyRel K Q b' b → b'.headLeg = b.headLeg
  | .nil => rfl
  | .disc _ _ => rfl
  | .leg _ _ => rfl

/-! ## The conditions (C1)–(C3) -/

mutual
theorem SeamRel.valid {d' d : Disc W A} : SeamRel K Q d' d → d.Valid K → d'.Valid K
  | .local p none hb, h => by
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨BodyRel.valid hb h1, (BodyRel.noLegs hb).2 h2, by rw [BodyRel.src hb]; exact h3,
        by rw [BodyRel.discs hb]; exact h4⟩
  | .local p (some l) hb, h => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨BodyRel.valid hb h1, h2, h3, h4, by rw [BodyRel.src hb]; exact h5, by rw [BodyRel.discs hb]; exact h6⟩
  | .wrap p X chi hd, h => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      exact ⟨SeamRel.valid hd h1, h2, h3, h4, by rw [SeamRel.port hd]; exact h5,
        by rw [SeamRel.port hd]; exact h6, h7⟩
  | .bend _, h => h
  | .pairing L Y R pp hd, h => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨SeamRel.valid hd h1, by rw [SeamRel.front hd]; exact h2, h3, h4, h5⟩
  | .bendFront p X hd, h => by
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨SeamRel.valid hd h1, by rw [SeamRel.port hd]; exact h2, h3⟩
  | .seam p p₁ l₁ l₂ hd hl, h => by
      obtain ⟨i1, t1, s1, g1, a1, i2, t2, s2, g2, a2, hp, -, -⟩ := hl
      refine ⟨⟨⟨⟨SeamRel.valid hd h, trivial⟩, i2, t2, s2, ?_, Or.inl a2⟩, trivial⟩, i1, t1, s1, ?_, Or.inl a1⟩
      · simp only [Body.src, List.append_nil]; rw [g2, hp]
      · simp only [Body.src, Disc.port, List.append_nil]; exact g1

theorem BodyRel.valid {b' b : Body W A} : BodyRel K Q b' b → b.Valid K → b'.Valid K
  | .nil, _ => trivial
  | .disc hd r, h => ⟨SeamRel.valid hd h.1, BodyRel.valid r h.2⟩
  | .leg _ r, h => by simp only [Body.Valid] at h ⊢; exact BodyRel.valid r h
end

/-! ## The positions of the cups -/

/-- A cup can be placed at either end of the front of every disc. -/
theorem Disc.placeable_ends (d : Disc W A) (n : ℕ) (h : n = 0 ∨ (Disc.front K d).length ≤ n) : d.Placeable K n := by
  cases d <;> simp only [Disc.Placeable] <;> rcases h with h | h
  all_goals first | exact Or.inl h | exact Or.inr (Or.inl h)

/-- The positions at which a cup can be placed in a disc include its ends. -/
theorem Disc.placeable_iff_ends (d : Disc W A) (n : ℕ) :
    d.Placeable K n ↔ (n = 0 ∨ (Disc.front K d).length ≤ n ∨ d.Placeable K n) :=
  ⟨fun h => Or.inr (Or.inr h), fun h => h.elim (fun h0 => Disc.placeable_ends d n (Or.inl h0))
    (fun h => h.elim (fun h1 => Disc.placeable_ends d n (Or.inr h1)) id)⟩

mutual
theorem SeamRel.placeable_iff {d' d : Disc W A} : SeamRel K Q d' d → ∀ n, (d'.Placeable K n ↔ d.Placeable K n)
  | .local p lam hb, n => by
      simp only [Disc.Placeable, Disc.front]
      rw [BodyRel.front hb, BodyRel.placeable_iff hb n]
  | .wrap p X chi hd, n => by
      simp only [Disc.Placeable, Disc.front]
      rw [SeamRel.front hd, SeamRel.placeable_iff hd (n - X.length)]
  | .bend _, _ => Iff.rfl
  | .pairing L Y R pp hd, n => by
      simp only [Disc.Placeable, Disc.front]
      rw [SeamRel.placeable_iff hd n, SeamRel.placeable_iff hd (n + 2 * Y.length)]
  | .bendFront p X hd, n => by
      simp only [Disc.Placeable, Disc.front]
      rw [SeamRel.front hd, SeamRel.placeable_iff hd n]
  | .seam p p₁ l₁ l₂ (d' := d₀) hd hl, n => by
      rw [Disc.placeable_iff_ends d n, ← SeamRel.front hd, ← SeamRel.placeable_iff hd n]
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

theorem BodyRel.placeable_iff {b' b : Body W A} : BodyRel K Q b' b → ∀ n, (b'.Placeable K n ↔ b.Placeable K n)
  | .nil, _ => Iff.rfl
  | .disc hd r, n => by
      simp only [Body.Placeable]
      rw [SeamRel.front hd, SeamRel.placeable_iff hd n, BodyRel.placeable_iff r]
  | .leg w r, n => by
      simp only [Body.Placeable]
      rw [BodyRel.headLeg r, BodyRel.placeable_iff r]
end

/-! ## Placing cups -/

theorem Disc.insertCup_zero (d : Disc W A) (X : List W) :
    d.insertCup K 0 X = .local d.port none (.disc (.bend X) (.disc d .nil)) := by
  cases d <;> simp [Disc.insertCup, Disc.port]

theorem Disc.insertCup_end (d : Disc W A) (n : ℕ) (X : List W) (h0 : n ≠ 0) (h : (Disc.front K d).length ≤ n) :
    d.insertCup K n X = .local d.port none (.disc d (.disc (.bend X) .nil)) := by
  cases d <;> simp_all [Disc.insertCup, Disc.port]

mutual
theorem SeamRel.insertCup {d' d : Disc W A} : SeamRel K Q d' d → ∀ n X,
    SeamRel K Q (d'.insertCup K n X) (d.insertCup K n X)
  | h, n, X => by
      by_cases h0 : n = 0
      · subst h0
        rw [Disc.insertCup_zero, Disc.insertCup_zero, SeamRel.port h]
        exact .local _ _ (.disc (.bend X) (.disc h .nil))
      by_cases h1 : (Disc.front K d).length ≤ n
      · rw [Disc.insertCup_end d' n X h0 (by rw [SeamRel.front h]; exact h1), Disc.insertCup_end d n X h0 h1,
          SeamRel.port h]
        exact .local _ _ (.disc h (.disc (.bend X) .nil))
      exact SeamRel.insertCup_mid h n X h0 h1

theorem SeamRel.insertCup_mid {d' d : Disc W A} : SeamRel K Q d' d → ∀ n X, n ≠ 0 →
    ¬ (Disc.front K d).length ≤ n → SeamRel K Q (d'.insertCup K n X) (d.insertCup K n X)
  | .local p lam hb, n, X, h0, h1 => by
      have hf := BodyRel.front hb
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [hf, h0, h1, ↓reduceIte]
      exact .local _ _ (BodyRel.insertCup hb n X)
  | .wrap p Y chi hd, n, X, h0, h1 => by
      have hf := SeamRel.front hd
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [hf, h0, h1, ↓reduceIte]
      exact .wrap _ _ _ (SeamRel.insertCup hd _ X)
  | .bend Y, n, X, _, _ => SeamRel.refl _
  | .pairing L Y R pp hd, n, X, h0, h1 => by
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [h0, h1, ↓reduceIte]
      split_ifs
      · exact .pairing _ _ _ _ (SeamRel.insertCup hd _ X)
      · exact .pairing _ _ _ _ (SeamRel.insertCup hd _ X)
  | .bendFront q Y hd, n, X, h0, h1 => by
      have hf := SeamRel.front hd
      simp only [Disc.insertCup, Disc.front] at h1 ⊢
      simp only [hf, h0, h1, ↓reduceIte]
      exact .bendFront _ _ (SeamRel.insertCup hd _ X)
  | .seam p p₁ l₁ l₂ (d' := d₀) hd hl, n, X, h0, h1 => by
      have hf := SeamRel.front hd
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
      obtain ⟨i1, t1, s1, g1, a1, i2, t2, s2, g2, a2, hp, q1, q2⟩ := hl
      exact .seam p p₁ l₁ l₂ (SeamRel.insertCup hd n X)
        ⟨i1, t1, s1, g1, a1, i2, t2, s2, g2, a2, by rw [Disc.port_insertCup]; exact hp, q1, q2⟩

theorem BodyRel.insertCup {b' b : Body W A} : BodyRel K Q b' b → ∀ n X,
    BodyRel K Q (b'.insertCup K n X) (b.insertCup K n X)
  | .nil, _, X => .disc (.bend X) .nil
  | .disc hd r, n, X => by
      simp only [Body.insertCup]
      rw [SeamRel.front hd]
      split_ifs
      · exact .disc (SeamRel.insertCup hd n X) r
      · exact .disc hd (BodyRel.insertCup r _ X)
  | .leg w r, n, X => by
      simp only [Body.insertCup]
      rw [BodyRel.headLeg r]
      split_ifs
      · exact .leg _ (.disc (.bend X) (.leg _ r))
      · exact .leg _ (BodyRel.insertCup r _ X)
end

theorem SeamRel.insertCups {d' d : Disc W A} (h : SeamRel K Q d' d) :
    ∀ (n : ℕ) (Xs : List (List W)), SeamRel K Q (d'.insertCups K n Xs) (d.insertCups K n Xs)
  | _, [] => h
  | n, X :: Xs => by
      simp only [Disc.insertCups]
      exact SeamRel.insertCups (SeamRel.insertCup h n X) _ Xs

/-! ## The pairings of the family -/

/-- A member of the family of a construction (C1) with a local tensor and one disc: the construction itself, or a
member of the family of the disc. -/
theorem Disc.mem_family_local_one {p : List W} {l : Term W A} {d : Disc W A} {e : Disc W A × List Step}
    (he : e ∈ (Disc.local p (some l) (.disc d .nil) : Disc W A).family) :
    e = (.local p (some l) (.disc d .nil), []) ∨ ∃ e₀ ∈ d.family, e.1 = e₀.1 := by
  simp only [Disc.family, Body.family, List.map_nil, List.append_nil, List.map_map, List.mem_cons,
    List.mem_map] at he
  rcases he with h | ⟨e₀, he₀, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e₀, he₀, by subst h; rfl⟩

mutual
theorem SeamRel.pairing_mem {d' d : Disc W A} : SeamRel K Q d' d →
    ∀ e' ∈ d'.family, ∀ (a' : Disc W A) (L Y R : List W) (pp : A), e'.1 = .pairing a' L Y R pp →
      ∃ e ∈ d.family, ∃ a : Disc W A, e.1 = .pairing a L Y R pp ∧ SeamRel K Q a' a
  | .local p none hb, e', he, a', L, Y, R, pp, hx => by
      simp only [Disc.family, List.mem_cons] at he
      rcases he with rfl | he
      · cases hx
      · obtain ⟨e, he, a, h1, h2⟩ := BodyRel.pairing_mem hb e' he a' L Y R pp hx
        exact ⟨e, List.mem_cons_of_mem _ he, a, h1, h2⟩
  | .local p (some l) hb, e', he, a', L, Y, R, pp, hx => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · cases hx
      · obtain ⟨e, he, a, h1, h2⟩ := BodyRel.pairing_mem hb e₀ he₀ a' L Y R pp hx
        exact ⟨(e.1, Step.compR :: e.2), by simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩, a, h1, h2⟩
  | .wrap p X chi hd, e', he, a', L, Y, R, pp, hx => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · cases hx
      · obtain ⟨e, he, a, h1, h2⟩ := SeamRel.pairing_mem hd e₀ he₀ a' L Y R pp hx
        exact ⟨(e.1, [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ e.2),
          by simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩, a, h1, h2⟩
  | .bend X, e', he, a', L, Y, R, pp, hx => by
      simp only [Disc.family, List.mem_singleton] at he
      subst he; cases hx
  | .pairing L₀ Y₀ R₀ pp₀ (d' := d₀') (d := d₀) hd, e', he, a', L, Y, R, pp, hx => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · simp only [Disc.pairing.injEq] at hx
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
        exact ⟨(.pairing d₀ L₀ Y₀ R₀ pp₀, []), List.mem_cons_self, d₀, rfl, hd⟩
      · obtain ⟨e, he, a, h1, h2⟩ := SeamRel.pairing_mem hd e₀ he₀ a' L Y R pp hx
        exact ⟨(e.1, Step.compL :: e.2), by simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩, a, h1, h2⟩
  | .bendFront q X hd, e', he, a', L, Y, R, pp, hx => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · cases hx
      · obtain ⟨e, he, a, h1, h2⟩ := SeamRel.pairing_mem hd e₀ he₀ a' L Y R pp hx
        exact ⟨(e.1, Step.compR :: Step.tens_l :: e.2),
          by simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩, a, h1, h2⟩
  | .seam p p₁ l₁ l₂ hd hl, e', he, a', L, Y, R, pp, hx => by
      rcases Disc.mem_family_local_one he with rfl | ⟨e₀, he₀, h₀⟩
      · cases hx
      rcases Disc.mem_family_local_one he₀ with rfl | ⟨e₁, he₁, h₁⟩
      · rw [h₀] at hx; cases hx
      exact SeamRel.pairing_mem hd e₁ he₁ a' L Y R pp (by rw [← h₁, ← h₀]; exact hx)

theorem BodyRel.pairing_mem {b' b : Body W A} : BodyRel K Q b' b →
    ∀ e' ∈ b'.family, ∀ (a' : Disc W A) (L Y R : List W) (pp : A), e'.1 = .pairing a' L Y R pp →
      ∃ e ∈ b.family, ∃ a : Disc W A, e.1 = .pairing a L Y R pp ∧ SeamRel K Q a' a
  | .nil, e', he, _, _, _, _, _, _ => by simp [Body.family] at he
  | .disc hd r, e', he, a', L, Y, R, pp, hx => by
      simp only [Body.family, List.mem_append, List.mem_map] at he
      rcases he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
      · obtain ⟨e, he, a, h1, h2⟩ := SeamRel.pairing_mem hd e₀ he₀ a' L Y R pp hx
        exact ⟨(e.1, Step.tens_l :: e.2), by simp only [Body.family, List.mem_append, List.mem_map]; exact Or.inl ⟨e, he, rfl⟩, a, h1, h2⟩
      · obtain ⟨e, he, a, h1, h2⟩ := BodyRel.pairing_mem r e₀ he₀ a' L Y R pp hx
        exact ⟨(e.1, Step.tens_r :: e.2), by simp only [Body.family, List.mem_append, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩, a, h1, h2⟩
  | .leg w r, e', he, a', L, Y, R, pp, hx => by
      simp only [Body.family, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      obtain ⟨e, he, a, h1, h2⟩ := BodyRel.pairing_mem r e₀ he₀ a' L Y R pp hx
      exact ⟨(e.1, Step.tens_r :: e.2), by simp only [Body.family, List.mem_map]; exact ⟨e, he, rfl⟩, a, h1, h2⟩
end

/-! ## The parts and identities of the term -/

/-- **The parts and identities of a composite have given properties.** -/
def TermGood (pa : A → Prop) (pi : List W → Prop) (t : Term W A) : Prop :=
  (∀ a ∈ t.parts, pa a) ∧ ∀ w ∈ t.idents, pi w

theorem termGood_comp {pa : A → Prop} {pi : List W → Prop} {f g : Term W A} :
    TermGood pa pi (.comp f g) ↔ TermGood pa pi f ∧ TermGood pa pi g := by
  simp only [TermGood, Term.parts, Term.idents, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun a ha => h1 a (Or.inl ha), fun w hw => h2 w (Or.inl hw)⟩,
      ⟨fun a ha => h1 a (Or.inr ha), fun w hw => h2 w (Or.inr hw)⟩⟩
  · rintro ⟨⟨f1, f2⟩, ⟨g1, g2⟩⟩
    exact ⟨fun a ha => ha.elim (f1 a) (g1 a), fun w hw => hw.elim (f2 w) (g2 w)⟩

theorem termGood_tensor {pa : A → Prop} {pi : List W → Prop} {f g : Term W A} :
    TermGood pa pi (.tensor f g) ↔ TermGood pa pi f ∧ TermGood pa pi g := by
  simp only [TermGood, Term.parts, Term.idents, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun a ha => h1 a (Or.inl ha), fun w hw => h2 w (Or.inl hw)⟩,
      ⟨fun a ha => h1 a (Or.inr ha), fun w hw => h2 w (Or.inr hw)⟩⟩
  · rintro ⟨⟨f1, f2⟩, ⟨g1, g2⟩⟩
    exact ⟨fun a ha => ha.elim (f1 a) (g1 a), fun w hw => hw.elim (f2 w) (g2 w)⟩

theorem termGood_ident {pa : A → Prop} {pi : List W → Prop} {w : List W} :
    TermGood pa pi (.ident w) ↔ pi w := by
  simp [TermGood, Term.parts, Term.idents]

theorem termGood_atom {pa : A → Prop} {pi : List W → Prop} {a : A} :
    TermGood pa pi (.atom a) ↔ pa a := by
  simp [TermGood, Term.parts, Term.idents]

variable {pa : A → Prop} {pi : List W → Prop}

mutual
/-- **The parts and identities of the term of a disc with seams inserted** have the properties of those of the disc,
when those of the local tensors of the seams have them and the empty string has the property of the identities. -/
theorem SeamRel.termGood {d' d : Disc W A} : SeamRel K Q d' d → (∀ l, Q l → TermGood pa pi l) → pi [] →
    TermGood pa pi (d.term K) → TermGood pa pi (d'.term K)
  | .local p none hb, hq, h0, h => by
      simp only [Disc.term] at h ⊢; exact BodyRel.termGood hb hq h0 h
  | .local p (some l) hb, hq, h0, h => by
      simp only [Disc.term, termGood_comp] at h ⊢; exact ⟨h.1, BodyRel.termGood hb hq h0 h.2⟩
  | .wrap p X chi hd, hq, h0, h => by
      simp only [Disc.term, termGood_comp, termGood_tensor] at h ⊢
      exact ⟨h.1, ⟨h.2.1.1, h.2.1.2⟩, ⟨h.2.2.1, SeamRel.termGood hd hq h0 h.2.2.2.1, h.2.2.2.2⟩⟩
  | .bend _, _, _, h => h
  | .pairing L Y R pp hd, hq, h0, h => by
      simp only [Disc.term, termGood_comp] at h ⊢; exact ⟨SeamRel.termGood hd hq h0 h.1, h.2⟩
  | .bendFront p X hd, hq, h0, h => by
      simp only [Disc.term, termGood_comp, termGood_tensor] at h ⊢
      exact ⟨h.1, SeamRel.termGood hd hq h0 h.2.1, h.2.2⟩
  | .seam p p₁ l₁ l₂ hd hl, hq, h0, h => by
      simp only [Disc.term, Body.term, termGood_comp, termGood_tensor, termGood_ident]
      exact ⟨hq _ hl.2.2.2.2.2.2.2.2.2.2.2.1, ⟨hq _ hl.2.2.2.2.2.2.2.2.2.2.2.2, SeamRel.termGood hd hq h0 h, h0⟩, h0⟩

theorem BodyRel.termGood {b' b : Body W A} : BodyRel K Q b' b → (∀ l, Q l → TermGood pa pi l) → pi [] →
    TermGood pa pi (b.term K) → TermGood pa pi (b'.term K)
  | .nil, _, _, h => h
  | .disc hd r, hq, h0, h => by
      simp only [Body.term, termGood_tensor] at h ⊢
      exact ⟨SeamRel.termGood hd hq h0 h.1, BodyRel.termGood r hq h0 h.2⟩
  | .leg w r, hq, h0, h => by
      simp only [Body.term, termGood_tensor] at h ⊢
      exact ⟨h.1, BodyRel.termGood r hq h0 h.2⟩
end

end SymPlGH.Paper.Section14Composite
