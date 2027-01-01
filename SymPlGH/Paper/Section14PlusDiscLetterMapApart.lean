module

public import SymPlGH.Paper.Section14PlusDiscLetterMapCover
public import SymPlGH.Paper.Section14PlusDiscPathLeaves

/-!
# Entries covering an interval of leaves, pairwise apart (Section 14.10, Lemma 14.47)

A list of entries of the letter map is **apart in an interval** of leaves of `D⁺` (`InvL`) when any two of its entries
cover no common letter and every letter an entry covers has its leaf in the interval. Lists apart in disjoint intervals
inside an interval are apart in it together (`InvL.append`); moving the positions of the entries keeps a list apart
(`InvL.map`); a wider interval keeps it apart (`InvL.mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable (extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop)

/-- **A list of entries apart in the interval `[lo, lo + len)` of leaves of `D⁺`.** -/
def InvL (L : List LetterEntry) (lo len : ℕ) : Prop :=
  L.Pairwise (CoverApart extCov) ∧ ∀ e ∈ L, ∀ x, entryCovers extCov e x → lo ≤ x.1 ∧ x.1 < lo + len

variable {extCov}

theorem InvL.nil (lo len : ℕ) : InvL extCov [] lo len := ⟨List.Pairwise.nil, fun _ h => by cases h⟩

/-- A wider interval keeps a list apart. -/
theorem InvL.mono {L : List LetterEntry} {lo len lo' len' : ℕ} (h : InvL extCov L lo len) (h₁ : lo' ≤ lo)
    (h₂ : lo + len ≤ lo' + len') : InvL extCov L lo' len' :=
  ⟨h.1, fun e he x hx => by have := h.2 e he x hx; omega⟩

/-- **Two lists apart in disjoint intervals are apart together.** -/
theorem InvL.append {L₁ L₂ : List LetterEntry} {lo₁ n₁ lo₂ n₂ : ℕ} (h₁ : InvL extCov L₁ lo₁ n₁)
    (h₂ : InvL extCov L₂ lo₂ n₂) (hsep : lo₁ + n₁ ≤ lo₂ ∨ lo₂ + n₂ ≤ lo₁) {lo len : ℕ}
    (hin₁ : lo ≤ lo₁ ∧ lo₁ + n₁ ≤ lo + len) (hin₂ : lo ≤ lo₂ ∧ lo₂ + n₂ ≤ lo + len) :
    InvL extCov (L₁ ++ L₂) lo len := by
  refine ⟨List.pairwise_append.mpr ⟨h₁.1, h₂.1, fun a ha b hb x hx => ?_⟩, fun e he x hx => ?_⟩
  · have := h₁.2 a ha x hx.1
    have := h₂.2 b hb x hx.2
    omega
  · rcases List.mem_append.mp he with he | he
    · have := h₁.2 e he x hx; omega
    · have := h₂.2 e he x hx; omega

/-- **Moving the positions of the entries keeps a list apart.** -/
theorem InvL.map {L : List LetterEntry} {lo len : ℕ} (h : InvL extCov L lo len)
    (f : LetterEntry → LetterEntry) (hf : ∀ e, (f e).2.2.2 = e.2.2.2) : InvL extCov (L.map f) lo len := by
  refine ⟨List.pairwise_map.mpr (h.1.imp fun {a b} hab x hx =>
    hab x ⟨(entryCovers_congr extCov (hf a) x).mp hx.1, (entryCovers_congr extCov (hf b) x).mp hx.2⟩),
    fun e he x hx => ?_⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact h.2 e' he' x ((entryCovers_congr extCov (hf e') x).mp hx)

theorem InvL.prefL {L : List LetterEntry} {lo len : ℕ} (h : InvL extCov L lo len) (pre : List Step) :
    InvL extCov (prefL pre L) lo len := h.map _ fun _ => rfl

theorem InvL.innerL {L : List LetterEntry} {lo len : ℕ} (h : InvL extCov L lo len) (pre : List Step) :
    InvL extCov (innerL pre L) lo len := h.map _ fun _ => rfl

/-- **An entry in front of a list apart in a disjoint interval.** -/
theorem InvL.cons {e : LetterEntry} {L : List LetterEntry} {lo₁ n₁ lo₂ n₂ : ℕ}
    (he : ∀ x, entryCovers extCov e x → lo₁ ≤ x.1 ∧ x.1 < lo₁ + n₁) (h₂ : InvL extCov L lo₂ n₂)
    (hsep : lo₁ + n₁ ≤ lo₂ ∨ lo₂ + n₂ ≤ lo₁) {lo len : ℕ}
    (hin₁ : lo ≤ lo₁ ∧ lo₁ + n₁ ≤ lo + len) (hin₂ : lo ≤ lo₂ ∧ lo₂ + n₂ ≤ lo + len) :
    InvL extCov (e :: L) lo len := by
  have h₁ : InvL extCov [e] lo₁ n₁ :=
    ⟨List.pairwise_singleton _ _, fun e' he' x hx => by rw [List.mem_singleton.mp he'] at hx; exact he x hx⟩
  exact InvL.append h₁ h₂ hsep hin₁ hin₂

/-- The covered letters of a local tensor lie in its leaf interval. -/
theorem covers_loc {pos q : List Step} {w : Word} {oT n : ℕ} {x : ℕ × ℕ}
    (h : entryCovers extCov (pos, w, (q, oT, LetterPart.loc n)) x) : oT ≤ x.1 ∧ x.1 < oT + n := h

/-- The covered letters of a cup block lie at its leaf. -/
theorem covers_cup {pos q : List Step} {w : Word} {oT len st : ℕ} {x : ℕ × ℕ}
    (h : entryCovers extCov (pos, w, (q, oT, LetterPart.cup len st)) x) : oT ≤ x.1 ∧ x.1 < oT + 1 := by
  simp only [entryCovers] at h
  omega

/-- The leaf numbers of identities of ports lie below their number. -/
theorem identsLetter_lt {ls : List ℕ} {rel t g : ℕ} (h : identsLetter ls rel t = some g) : rel < ls.length := by
  unfold identsLetter at h
  split_ifs at h with h1
  exact h1.1

/-- The covered letters of identities of ports lie in the interval of their number of ports. -/
theorem covers_idents {pos q : List Step} {w : Word} {oT lo : ℕ} {hi : Option ℕ} {ls : List ℕ} {x : ℕ × ℕ}
    (h : entryCovers extCov (pos, w, (q, oT, LetterPart.idents ls lo hi)) x) :
    oT ≤ x.1 ∧ x.1 < oT + ls.length := by
  simp only [entryCovers] at h
  obtain ⟨h1, g, hg, -⟩ := h
  have := identsLetter_lt hg; omega

theorem covers_front {pos q : List Step} {w : Word} {oT off lo : ℕ} {hi : Option ℕ} {ls : List ℕ} {x : ℕ × ℕ}
    (h : entryCovers extCov (pos, w, (q, oT, LetterPart.front ls off lo hi)) x) :
    oT ≤ x.1 ∧ x.1 < oT + ls.length := by
  simp only [entryCovers] at h
  obtain ⟨h1, g, hg, -⟩ := h
  have := identsLetter_lt hg; omega

theorem covers_back {pos q : List Step} {w : Word} {oT st : ℕ} {ls : List ℕ} {x : ℕ × ℕ}
    (h : entryCovers extCov (pos, w, (q, oT, LetterPart.back ls st)) x) :
    oT ≤ x.1 ∧ x.1 < oT + ls.length := by
  simp only [entryCovers] at h
  obtain ⟨h1, h2⟩ := h
  cases hg : identsLetter ls (x.1 - oT) x.2 with
  | none => rw [hg] at h2; cases h2
  | some g => have := identsLetter_lt hg; omega

end SymPlGH.Paper.Section14Composite
