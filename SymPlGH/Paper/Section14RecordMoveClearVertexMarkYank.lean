module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsChain

/-!
# Two ghosts with the cups around them (proof of Theorem 14.10, `Clearing`)

Two ghosts side by side, each a stack of strips over an empty COPY vertex whose cup joins its second sides to its
first sides reversed, with the cups of the gaps around them: summing over the sides of the two ghosts leaves a
function that reads the outer sides of the first ghost reading the leaving side `b` of the last cup instead
(`yank_first`), or one that reads the outer sides of the second ghost reading the entering side `a` of the first cup
instead (`yank_last`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **Two ghosts first**: the first ghost `(x₁, y₁)`, the cup joining `y₁` to the first sides `x₂` of the second ghost
reversed, the second ghost `(x₂, y₂)`, and the cup joining `y₂` to `b`: summing over the sides of the ghosts, a
function that reads `x₁` but no other side of the ghosts reads `b` reversed instead of `x₁`. -/
theorem yank_first (rng : ℕ → ℕ) {x₁ y₁ x₂ y₂ b : List ℕ} (G : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hnd : (x₁ ++ y₁ ++ (x₂ ++ y₂)).Nodup) (hb : ∀ n ∈ b, n ∉ x₁ ++ y₁ ++ (x₂ ++ y₂))
    (l₁ : x₁.length = b.length) (l₂ : y₁.length = b.length) (l₃ : x₂.length = b.length) (l₄ : y₂.length = b.length)
    (hr₁ : x₁.reverse.map rng = y₁.map rng) (hr₂ : x₂.reverse.map rng = y₂.map rng)
    (hr₃ : y₁.reverse.map rng = x₂.map rng)
    (hrb : ∀ j (h : j < x₁.length), ℓ (b.reverse[j]'(by simp; omega)) < rng x₁[j])
    (hG : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ y₁ ++ (x₂ ++ y₂) → ℓ₁ n = ℓ₂ n) → G ℓ₁ = G ℓ₂) :
    sumVars rng (x₁ ++ y₁ ++ (x₂ ++ y₂)) (fun ℓ₁ => joinVal y₁ x₁.reverse ℓ₁ * joinVal y₂ x₂.reverse ℓ₁ *
      (joinVal y₁ x₂.reverse ℓ₁ * joinVal y₂ b ℓ₁) * G ℓ₁) ℓ = G (ℓ ∘ renameLegs x₁ b.reverse) := by
  have hn₁ := (List.nodup_append.mp hnd).1
  have hn₂ := (List.nodup_append.mp hnd).2.1
  have hd₁₂ : ∀ n ∈ x₁ ++ y₁, n ∉ x₂ ++ y₂ := fun n h₁ h₂ => (List.nodup_append.mp hnd).2.2 n h₁ n h₂ rfl
  rw [sumVars_append]
  have inner : ∀ ℓ₁, Visits rng (x₁ ++ y₁) ℓ ℓ₁ →
      sumVars rng (x₂ ++ y₂) (fun ℓ₂ => joinVal y₁ x₁.reverse ℓ₂ * joinVal y₂ x₂.reverse ℓ₂ *
        (joinVal y₁ x₂.reverse ℓ₂ * joinVal y₂ b ℓ₂) * G ℓ₂) ℓ₁ =
        joinVal y₁ b ℓ₁ * (joinVal y₁ x₁.reverse ℓ₁ * G ℓ₁) := by
    intro ℓ₁ hv
    have e : ∀ ℓ₂, joinVal y₁ x₁.reverse ℓ₂ * joinVal y₂ x₂.reverse ℓ₂ * (joinVal y₁ x₂.reverse ℓ₂ * joinVal y₂ b ℓ₂) *
        G ℓ₂ = joinVal y₁ x₂.reverse ℓ₂ * joinVal y₂ x₂.reverse ℓ₂ * joinVal y₂ b ℓ₂ *
          (joinVal y₁ x₁.reverse ℓ₂ * G ℓ₂) := fun ℓ₂ => by ring
    rw [sumVars_congr rng _ _ _ ℓ₁ e]
    refine sumVars_merge_cups rng _ ℓ₁ hn₂ (fun n hn h => hd₁₂ n (List.mem_append_right _ hn) h)
      (fun n hn h => hb n hn (List.mem_append_right _ h)) (by omega) (by omega) (fun j h => ?_) hr₂ (fun ℓ₃ h₃ => ?_)
    · have hj : j < y₁.reverse.length := by simp; omega
      have h₁ := hv.1 _ (List.mem_append_right _ (List.mem_reverse.mp (List.getElem_mem hj)))
      have h₂ : (y₁.reverse.map rng)[j]'(by simpa using hj) = (x₂.map rng)[j]'(by simpa using h) := by
        simp only [hr₃]
      simp only [List.getElem_map] at h₂
      rw [← h₂]; exact h₁
    · congr 1
      · unfold joinVal
        rw [List.map_congr_left fun n hn => h₃ n fun h' => hd₁₂ n (List.mem_append_right _ hn) h',
          List.map_congr_left fun n hn => h₃ n fun h' => hd₁₂ n (List.mem_append_left _ (List.mem_reverse.mp hn)) h']
      · exact hG _ _ fun n hn => h₃ n fun h' => hn (List.mem_append_right _ h')
  rw [sumVars_congr_on rng _ _ _ ℓ inner]
  have e₂ : ∀ ℓ₁, joinVal y₁ b ℓ₁ * (joinVal y₁ x₁.reverse ℓ₁ * G ℓ₁) =
      joinVal y₁ x₁.reverse ℓ₁ * joinVal y₁ b.reverse.reverse ℓ₁ * G ℓ₁ := fun ℓ₁ => by
    rw [List.reverse_reverse]; ring
  rw [sumVars_congr rng _ _ _ ℓ e₂]
  exact sumVars_ghost_first rng G ℓ hn₁ (fun n hn h => hb n (List.mem_reverse.mp hn) (List.mem_append_left _ h))
    (by simp; omega) (by simp; omega) hrb hr₁ fun ℓ₁ ℓ₂ h => hG _ _ fun n hn => h n fun h' => hn (List.mem_append_left _ h')

/-- **Two ghosts last**: the cup joining `a` to the first sides `x₁` of the first ghost reversed, the first ghost
`(x₁, y₁)`, the cup joining `y₁` to the first sides `x₂` of the second ghost reversed, and the second ghost
`(x₂, y₂)`: summing over the sides of the ghosts, a function that reads `y₂` but no other side of the ghosts reads
`a` instead of `y₂`. -/
theorem yank_last (rng : ℕ → ℕ) {a x₁ y₁ x₂ y₂ : List ℕ} (G : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hnd : (x₁ ++ y₁ ++ (x₂ ++ y₂)).Nodup) (ha : ∀ n ∈ a, n ∉ x₁ ++ y₁ ++ (x₂ ++ y₂))
    (l₁ : x₁.length = a.length) (l₂ : y₁.length = a.length) (l₃ : x₂.length = a.length) (l₄ : y₂.length = a.length)
    (hr₁ : x₁.reverse.map rng = y₁.map rng) (hr₂ : x₂.reverse.map rng = y₂.map rng)
    (hra : ∀ j (h : j < x₁.length), ℓ (a.reverse[j]'(by simp; omega)) < rng x₁[j])
    (hra₂ : ∀ j (h : j < x₂.length), ℓ (a.reverse[j]'(by simp; omega)) < rng x₂[j])
    (hG : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ x₁ ++ y₁ ++ x₂ → ℓ₁ n = ℓ₂ n) → G ℓ₁ = G ℓ₂) :
    sumVars rng (x₁ ++ y₁ ++ (x₂ ++ y₂)) (fun ℓ₁ => joinVal y₁ x₁.reverse ℓ₁ * joinVal y₂ x₂.reverse ℓ₁ *
      (joinVal a x₁.reverse ℓ₁ * joinVal y₁ x₂.reverse ℓ₁) * G ℓ₁) ℓ = G (ℓ ∘ renameLegs y₂ a) := by
  have hn₁ := (List.nodup_append.mp hnd).1
  have hn₂ := (List.nodup_append.mp hnd).2.1
  have hd₁₂ : ∀ n ∈ x₁ ++ y₁, n ∉ x₂ ++ y₂ := fun n h₁ h₂ => (List.nodup_append.mp hnd).2.2 n h₁ n h₂ rfl
  have hperm : (x₁ ++ y₁ ++ (x₂ ++ y₂)).Perm (x₂ ++ y₂ ++ (x₁ ++ y₁)) := List.perm_append_comm
  rw [sumVars_perm rng hperm hnd, sumVars_append]
  have inner : ∀ ℓ₁, Visits rng (x₂ ++ y₂) ℓ ℓ₁ →
      sumVars rng (x₁ ++ y₁) (fun ℓ₂ => joinVal y₁ x₁.reverse ℓ₂ * joinVal y₂ x₂.reverse ℓ₂ *
        (joinVal a x₁.reverse ℓ₂ * joinVal y₁ x₂.reverse ℓ₂) * G ℓ₂) ℓ₁ =
        joinVal a x₂.reverse ℓ₁ * (joinVal y₂ x₂.reverse ℓ₁ * G ℓ₁) := by
    intro ℓ₁ hv
    have e : ∀ ℓ₂, joinVal y₁ x₁.reverse ℓ₂ * joinVal y₂ x₂.reverse ℓ₂ * (joinVal a x₁.reverse ℓ₂ *
        joinVal y₁ x₂.reverse ℓ₂) * G ℓ₂ = joinVal a x₁.reverse ℓ₂ * joinVal y₁ x₁.reverse ℓ₂ *
          joinVal y₁ x₂.reverse ℓ₂ * (joinVal y₂ x₂.reverse ℓ₂ * G ℓ₂) := fun ℓ₂ => by ring
    rw [sumVars_congr rng _ _ _ ℓ₁ e]
    have hax : ∀ n ∈ a, ℓ₁ n = ℓ n := fun n hn => hv.2 n fun h => ha n hn (List.mem_append_right _ h)
    refine sumVars_merge_cups rng _ ℓ₁ hn₁ (fun n hn h => ha n hn (List.mem_append_left _ h))
      (fun n hn h => hd₁₂ n h (List.mem_append_left _ (List.mem_reverse.mp hn))) (by omega) (by omega)
      (fun j h => ?_) hr₁ (fun ℓ₃ h₃ => ?_)
    · rw [hax _ (List.mem_reverse.mp (List.getElem_mem _))]; exact hra j h
    · congr 1
      · unfold joinVal
        rw [List.map_congr_left fun n hn => h₃ n fun h' => hd₁₂ n h' (List.mem_append_right _ hn),
          List.map_congr_left fun n hn => h₃ n fun h' => hd₁₂ n h' (List.mem_append_left _ (List.mem_reverse.mp hn))]
      · exact hG _ _ fun n hn => h₃ n fun h' => hn (List.mem_append_left _ h')
  rw [sumVars_congr_on rng _ _ _ ℓ inner]
  have e₂ : ∀ ℓ₁, joinVal a x₂.reverse ℓ₁ * (joinVal y₂ x₂.reverse ℓ₁ * G ℓ₁) =
      joinVal a x₂.reverse ℓ₁ * joinVal y₂ x₂.reverse ℓ₁ * G ℓ₁ := fun ℓ₁ => by ring
  rw [sumVars_congr rng _ _ _ ℓ e₂]
  exact sumVars_ghost_last rng G ℓ hn₂ (fun n hn h => ha n hn (List.mem_append_right _ h)) (by omega) (by omega)
    hra₂ hr₂ fun ℓ₁ ℓ₂ h => hG _ _ fun n hn => h n fun h' => hn (List.mem_append_right _ h')

end SymPlGH.Decision.Even.Open
