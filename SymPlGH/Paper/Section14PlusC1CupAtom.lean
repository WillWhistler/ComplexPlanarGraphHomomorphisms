module

public import SymPlGH.Paper.Section14PlusC1CupLam
public import SymPlGH.Paper.Section14DiscLinkedBalance
public import SymPlGH.Paper.Section14PlusDiscPathLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsUp

/-!
# A part of a composite at a path, with its first leaf (Lemma 14.36)

`AtomOff t s a o`: the composite `t` has the part `a` at the path `s`, and the written-out part stands from the leaf
`o` of the written-out `t`. Such parts are those of `atomsAt` (`AtomOff.mem_atomsAt`, `AtomOff.of_mem_atomsAt`), the
first leaf of the path is `o` (`AtomOff.base`), and two parts at different paths cover disjoint leaves
(`AtomOff.apart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A part of a composite at a path, with the first leaf of its written-out part.** -/
inductive AtomOff : Term Letter (Piece P) → List Step → Piece P → ℕ → Prop
  | atom {a : Piece P} : AtomOff (.atom a) [] a 0
  | compL {f g : Term Letter (Piece P)} {s : List Step} {a : Piece P} {o : ℕ} :
      AtomOff f s a o → AtomOff (.comp f g) (Step.compL :: s) a o
  | compR {f g : Term Letter (Piece P)} {s : List Step} {a : Piece P} {o : ℕ} :
      AtomOff g s a o → AtomOff (.comp f g) (Step.compR :: s) a (leafCount (flatten Cat ws f) + o)
  | tensL {f g : Term Letter (Piece P)} {s : List Step} {a : Piece P} {o : ℕ} :
      AtomOff f s a o → AtomOff (.tensor f g) (Step.tens_l :: s) a o
  | tensR {f g : Term Letter (Piece P)} {s : List Step} {a : Piece P} {o : ℕ} :
      AtomOff g s a o → AtomOff (.tensor f g) (Step.tens_r :: s) a (leafCount (flatten Cat ws f) + o)

variable {Cat ws}

theorem AtomOff.sub {t : Term Letter (Piece P)} {s : List Step} {a : Piece P} {o : ℕ}
    (h : AtomOff Cat ws t s a o) : t.sub s = some (.atom a) := by
  induction h with
  | atom => rfl
  | compL _ ih => exact ih
  | compR _ ih => exact ih
  | tensL _ ih => exact ih
  | tensR _ ih => exact ih

theorem AtomOff.mem_atomsAt {t : Term Letter (Piece P)} {s : List Step} {a : Piece P} {o : ℕ}
    (h : AtomOff Cat ws t s a o) (base : ℕ) : (a, base + o) ∈ atomsAt Cat ws t base := by
  induction h generalizing base with
  | atom => simp [atomsAt]
  | compL _ ih => exact List.mem_append_left _ (ih base)
  | @compR f g s a o _ ih =>
      have := ih (base + leafCount (flatten Cat ws f))
      rw [← Nat.add_assoc]
      exact List.mem_append_right _ this
  | tensL _ ih => exact List.mem_append_left _ (ih base)
  | @tensR f g s a o _ ih =>
      have := ih (base + leafCount (flatten Cat ws f))
      rw [← Nat.add_assoc]
      exact List.mem_append_right _ this

theorem AtomOff.of_mem_atomsAt : ∀ {t : Term Letter (Piece P)} {base : ℕ} {a : Piece P} {o : ℕ},
    (a, o) ∈ atomsAt Cat ws t base → base ≤ o ∧ ∃ s, AtomOff Cat ws t s a (o - base)
  | .atom b, base, a, o, h => by
      simp only [atomsAt, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨le_rfl, [], by simpa using AtomOff.atom⟩
  | .ident _, _, _, _, h => by simp [atomsAt] at h
  | .comp f g, base, a, o, h => by
      simp only [atomsAt, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨h1, s, hs⟩ := AtomOff.of_mem_atomsAt h
        exact ⟨h1, _, .compL hs⟩
      · obtain ⟨h1, s, hs⟩ := AtomOff.of_mem_atomsAt h
        refine ⟨by omega, Step.compR :: s, ?_⟩
        have e : o - base = leafCount (flatten Cat ws f) + (o - (base + leafCount (flatten Cat ws f))) := by omega
        rw [e]; exact .compR hs
  | .tensor f g, base, a, o, h => by
      simp only [atomsAt, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨h1, s, hs⟩ := AtomOff.of_mem_atomsAt h
        exact ⟨h1, _, .tensL hs⟩
      · obtain ⟨h1, s, hs⟩ := AtomOff.of_mem_atomsAt h
        refine ⟨by omega, Step.tens_r :: s, ?_⟩
        have e : o - base = leafCount (flatten Cat ws f) + (o - (base + leafCount (flatten Cat ws f))) := by omega
        rw [e]; exact .tensR hs

/-- **The first leaf of the path of a part** of a written-out composite. -/
theorem AtomOff.base {t : Term Letter (Piece P)} {s : List Step} {a : Piece P} {o : ℕ}
    (h : AtomOff Cat ws t s a o) (b : ℕ) : compressedBase (flatten Cat ws t) s b = b + o := by
  induction h generalizing b with
  | atom => simp [compressedBase]
  | compL _ ih => exact ih b
  | @compR f g s a o _ ih =>
      simp only [flatten, compressedBase]; rw [ih]; omega
  | tensL _ ih => exact ih b
  | @tensR f g s a o _ ih =>
      simp only [flatten, compressedBase]; rw [ih]; omega

/-- The written-out part stands inside the written-out composite. -/
theorem AtomOff.le {t : Term Letter (Piece P)} {s : List Step} {a : Piece P} {o : ℕ}
    (h : AtomOff Cat ws t s a o) : o + leafCount a.expr ≤ leafCount (flatten Cat ws t) := by
  induction h with
  | atom => simp [flatten]
  | compL _ ih => simp only [flatten, leafCount]; omega
  | compR _ ih => simp only [flatten, leafCount]; omega
  | tensL _ ih => simp only [flatten, leafCount]; omega
  | tensR _ ih => simp only [flatten, leafCount]; omega

/-- **Two parts at different paths cover disjoint leaves.** -/
theorem AtomOff.apart : ∀ {t : Term Letter (Piece P)} {s₁ s₂ : List Step} {a₁ a₂ : Piece P} {o₁ o₂ : ℕ},
    AtomOff Cat ws t s₁ a₁ o₁ → AtomOff Cat ws t s₂ a₂ o₂ → s₁ ≠ s₂ →
      o₁ + leafCount a₁.expr ≤ o₂ ∨ o₂ + leafCount a₂.expr ≤ o₁
  | _, _, _, _, _, _, _, .atom, .atom, hne => absurd rfl hne
  | _, _, _, _, _, _, _, .compL h₁, .compL h₂, hne => AtomOff.apart h₁ h₂ (fun e => hne (by rw [e]))
  | _, _, _, _, _, _, _, .compR h₁, .compR h₂, hne => by
      have := AtomOff.apart h₁ h₂ (fun e => hne (by rw [e])); omega
  | _, _, _, _, _, _, _, .compL h₁, .compR _, _ => Or.inl (by have := h₁.le; omega)
  | _, _, _, _, _, _, _, .compR _, .compL h₂, _ => Or.inr (by have := h₂.le; omega)
  | _, _, _, _, _, _, _, .tensL h₁, .tensL h₂, hne => AtomOff.apart h₁ h₂ (fun e => hne (by rw [e]))
  | _, _, _, _, _, _, _, .tensR h₁, .tensR h₂, hne => by
      have := AtomOff.apart h₁ h₂ (fun e => hne (by rw [e])); omega
  | _, _, _, _, _, _, _, .tensL h₁, .tensR _, _ => Or.inl (by have := h₁.le; omega)
  | _, _, _, _, _, _, _, .tensR _, .tensL h₂, _ => Or.inr (by have := h₂.le; omega)

/-- **Two parts with the same first leaf are one.** -/
theorem AtomOff.eq_of_off {t : Term Letter (Piece P)} {s₁ s₂ : List Step} {a₁ a₂ : Piece P} {o : ℕ}
    (h₁ : AtomOff Cat ws t s₁ a₁ o) (h₂ : AtomOff Cat ws t s₂ a₂ o) : s₁ = s₂ ∧ a₁ = a₂ := by
  by_cases hs : s₁ = s₂
  · subst hs
    have := h₁.sub.symm.trans h₂.sub
    simp only [Option.some.injEq, Term.atom.injEq] at this
    exact ⟨rfl, this⟩
  · have := AtomOff.apart h₁ h₂ hs
    have p1 := leafCount_pos a₁.expr
    have p2 := leafCount_pos a₂.expr
    omega

end SymPlGH.Paper.Section14Composite
