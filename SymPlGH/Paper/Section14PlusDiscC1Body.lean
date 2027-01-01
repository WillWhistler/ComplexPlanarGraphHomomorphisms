module

public import SymPlGH.Paper.Section14PlusDiscRotSidesEntries
public import SymPlGH.Paper.Section14PlusDiscRotateEntries
public import SymPlGH.Paper.Section14PlusDetachedLetterEs

/-!
# The construction entries of a node whose parts are a disc alone (Section 14.10, Lemma 14.47)

With the entries of the maps of rotated forms, the rotations, the closings and the detached trees read at their own,
the letter entries of the construction (C1) of a node whose parts are a disc alone are its disc entries in the first
place of the construction (`Record.letterEs'_body_c1`). The construction of a node is never empty
(`Record.partsAt'_body_ne_nil`), so a juxtaposition of two nodes is never a disc alone.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

theorem Body.append_ne_nil {a : Body Letter (Piece P)} (ha : a ≠ .nil) (b : Body Letter (Piece P)) :
    a.append b ≠ .nil := by
  cases a with
  | nil => exact absurd rfl ha
  | disc _ _ => simp [Body.append]
  | leg _ _ => simp [Body.append]

/-- **The construction (C1) of a node is never empty.** -/
theorem Record.partsAt'_body_ne_nil : ∀ i (b : Body Letter (Piece P)),
    (Record.partsAt' Cat leg cands K r i).body = some b → b ≠ .nil := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro b hb
  by_cases hi : i < r.exprs.length
  swap
  · rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)] at hb; cases hb
  rw [partsAt'_eq_env Cat leg cands K r i hi] at hb
  have henv : ∀ a b', (Record.envParts' Cat leg cands K r i a).body = some b' → b' ≠ .nil := by
    intro a b' h
    unfold Record.envParts' at h
    split_ifs at h with ha
    exact ih a ha b' h
  generalize r.exprs[i] = E at hb
  cases E with
  | rotMap tR tL j k =>
      rw [nodePartsWith_rotMap] at hb
      split at hb
      all_goals simp only [discParts, Option.some.injEq, reduceCtorEq] at hb
      subst hb; simp
  | _ =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hb
      have hc : ∀ na nm : NodeParts P, ∀ b', (compParts Cat r.program na nm).body = some b' → b' ≠ .nil := by
        intro na nm b' h
        unfold compParts at h
        split at h
        all_goals (try split_ifs at h)
        all_goals first
          | (simp only [discParts, Option.some.injEq] at h; subst h; simp)
          | cases h
      simp only [nodeParts] at hb
      first
        | exact henv _ _ hb
        | (simp only [Option.some.injEq] at hb; subst hb; simp)
        | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
           obtain ⟨ba, hba, bb, -, rfl⟩ := hb; exact Body.append_ne_nil (henv _ _ hba) _)
        | exact hc _ _ _ hb
        | (unfold regroupParts at hb
           split at hb
           · split_ifs at hb
             · simp only [discParts, Option.some.injEq] at hb; subst hb; simp
             · exact hc _ _ _ hb
           · exact hc _ _ _ hb)
        | (split at hb
           · first
               | (simp only [localParts, discParts, Option.some.injEq] at hb; subst hb; simp)
               | (simp only [Option.map_eq_some_iff] at hb; obtain ⟨_, _, rfl⟩ := hb; simp)
               | (split at hb
                  · simp only [discParts, Option.some.injEq] at hb; subst hb; simp
                  · cases hb)
           · cases hb)
        | cases hb

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The construction entries of a node whose parts are a disc alone are its disc entries** in the first place of the
construction, with the entries of the maps of rotated forms, the rotations, the closings and the detached trees read at
their own. -/
theorem Record.letterEs'_body_c1 : ∀ (i o : ℕ) (Δ : Disc Letter (Piece P)),
    Record.partsAt' Cat leg cands K r i = discParts Δ →
    (Record.letterEs' Cat K r leg cands (Record.rotExtLetterEs Cat K r leg cands (rotSidesEntries Cat r.program)
        (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r leg cands))
        i o).2.1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands (Record.rotExtLetterEs Cat K r leg cands
        (rotSidesEntries Cat r.program) (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r)
        (Record.detachedLetterEs Cat K r leg cands)) i o).1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o Δ hP
  by_cases hi : i < r.exprs.length
  swap
  · rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)] at hP
    simp [discParts] at hP
  have hgi : r.exprs[i]? = some r.exprs[i] := List.getElem?_eq_getElem hi
  have hpe := partsAt'_eq_env Cat leg cands K r i hi
  rw [hpe] at hP
  have henv : ∀ a b', (Record.envParts' Cat leg cands K r i a).body = some b' → b' ≠ .nil := by
    intro a b' h
    unfold Record.envParts' at h
    split_ifs at h with ha
    exact Record.partsAt'_body_ne_nil Cat K r leg cands a b' h
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  cases heq : r.exprs[i] with
  | fixed t s g =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
      simp only [nodeParts] at hP
      split at hP <;> simp [localParts, discParts] at hP
  | fixedMap t s g =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
      simp only [nodeParts] at hP
      split at hP <;> simp [localParts, discParts] at hP
  | cup p =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
      simp [nodeParts, discParts] at hP
  | ident p =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
      simp [nodeParts, discParts] at hP
  | transport p w inv =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
      simp [nodeParts, discParts] at hP
  | juxt a b =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
      have hb := congrArg NodeParts.body hP
      simp only [nodeParts, discParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
      obtain ⟨ba, hba, bb, hbb, he⟩ := hb
      have h1 := henv _ _ hba
      have h2 := henv _ _ hbb
      cases ba with
      | nil => exact absurd rfl h1
      | leg _ _ => simp [Body.append] at he
      | disc d r' =>
          simp only [Body.append, Body.disc.injEq] at he
          cases r' with
          | nil => exact absurd (by simpa [Body.append] using he.2) h2
          | disc _ _ => simp [Body.append] at he
          | leg _ _ => simp [Body.append] at he
  | mtensor a b =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
      have hb := congrArg NodeParts.body hP
      simp only [nodeParts, discParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
      obtain ⟨ba, hba, bb, hbb, he⟩ := hb
      have h1 := henv _ _ hba
      have h2 := henv _ _ hbb
      cases ba with
      | nil => exact absurd rfl h1
      | leg _ _ => simp [Body.append] at he
      | disc d r' =>
          simp only [Body.append, Body.disc.injEq] at he
          cases r' with
          | nil => exact absurd (by simpa [Body.append] using he.2) h2
          | disc _ _ => simp [Body.append] at he
          | leg _ _ => simp [Body.append] at he
  | placeCup p a n => rfl
  | bend a k => dsimp only; split <;> rfl
  | apply m a => rfl
  | mcomp a b => rfl
  | scalar c a =>
      rw [heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
      simp only [nodeParts] at hP
      by_cases ha : a < i
      · simp only [Record.envParts', ha, ite_true] at hP
        simp only [ha, dite_true]
        exact ih a ha _ Δ hP
      · simp [Record.envParts', ha, discParts] at hP
  | rotate a k =>
      simp only [heq, Record.rotExtLetterEs, Record.rotateLetterEs, hgi]
      split <;> rfl
  | close a n p =>
      simp only [heq, Record.rotExtLetterEs, Record.closeLetterEs, hgi]
      split <;> rfl
  | detached t w =>
      simp only [heq, Record.rotExtLetterEs, Record.detachedLetterEs, hgi]
      repeat' split
      all_goals rfl
  | rotMap tR tL j k =>
      simp only [heq, Record.rotExtLetterEs, Record.rotMapLetterEs, hgi, hi, dite_true]
      repeat' split
      all_goals rfl

end SymPlGH.Paper.Section14Composite
