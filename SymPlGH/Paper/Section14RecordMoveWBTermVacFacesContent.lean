module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesMatch

/-!
# The unshaded bigon on records: the contents of the faces after the vacuum step, read by names (Theorem 14.10)

The three kinds of faces after the vacuum step, their region maps read by the names of their legs (`vacMapN`)
against the contents of the record: a face that is not touched (`vac_hC_same`), the disk with the emitted vector
(`vac_hC_disk`), and the face beyond with `β_N` at the leg `a₂` (`vac_hC_beyond`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem vac_valid_append {dim : ℕ → ℕ} : ∀ {A B : Word} {a b : List ℕ}, Valid dim A a → Valid dim B b →
    Valid dim (A ++ B) (a ++ b)
  | [], _, [], _, .nil, hb => hb
  | _ :: _, _, _ :: _, _, .cons h₁ h₂, hb => .cons h₁ (vac_valid_append h₂ hb)

variable {dim : ℕ → ℕ} {ltr : ℕ → Letter} {M : Letter} {a₁ a₂ : ℕ} {Φ : List ℕ → ℕ → ℂ} {vac : Letter → ℕ → ℂ}
  {R : List ℕ → ℂ} {O O' N N' : List ℕ} {t : ℕ}

/-- **A face that is not touched**: the map read by names is the old map, which is the old content. -/
theorem vac_hC_same (h₁ : a₁ ∉ O') (h₂ : a₂ ∉ O') (hsub : ∀ n ∈ O, n ∈ O') (hO : O = N.rotate t)
    {C C' : List ℕ → ℂ} (hold : ∀ l, Valid dim (N.map ltr) l → R (l.rotate t) = C l) (hN : N' = N)
    (hC : ∀ l, C' l = C l) :
    ∀ ℓ : ℕ → ℕ, Valid dim (N'.map ltr) (N'.map ℓ) → vacMapN M a₁ a₂ Φ vac O O' R (O'.map ℓ) = C' (N'.map ℓ) := by
  intro ℓ hv
  subst hN
  rw [vacMapN_same h₁ h₂ hsub, content_names_old hO hold ℓ hv, hC]

/-- **The disk**: the map read by names is `Φ` on the old legs and the leg `a₁`, which is the emitted vector. -/
theorem vac_hC_disk (h₁ : a₁ ∈ O') (hsub : ∀ n ∈ O, n ∈ O') (hON : O = N) (hN : N' = N ++ [a₁])
    {C' : List ℕ → ℂ} {V : List ℕ → ℕ → ℂ} (hΦ : ∀ L a, L.length = N.length → Φ L a = V L a)
    (hC : ∀ o x, o.length = N.length → C' (o ++ [x]) = V o x) :
    ∀ ℓ : ℕ → ℕ, Valid dim (N'.map ltr) (N'.map ℓ) → vacMapN M a₁ a₂ Φ vac O O' R (O'.map ℓ) = C' (N'.map ℓ) := by
  intro ℓ _
  rw [vacMapN_disk h₁ hsub, hN, List.map_append, List.map_singleton, hC _ _ (by simp), hON, hΦ _ _ (by simp)]

/-- **The face beyond**: the map read by names is the old map times `ω_M` at `a₂`, which is the old content with
`β_N` at `a₂`. -/
theorem vac_hC_beyond (h₁ : a₁ ∉ O') (h₂ : a₂ ∈ O') (hsub : ∀ n ∈ O, n ∈ O') (hO : O = N.rotate t)
    {N₁ N₂ : List ℕ} (hN : N = N₁ ++ N₂) (hN' : N' = N₁ ++ a₂ :: N₂) {C C' : List ℕ → ℂ} {β : ℕ → ℂ}
    (hold : ∀ l, Valid dim (N.map ltr) l → R (l.rotate t) = C l)
    (hC : ∀ L₁ L₂ x, L₁.length = N₁.length → L₂.length = N₂.length → C' (L₁ ++ x :: L₂) = C (L₁ ++ L₂) * β x)
    (hβ : ∀ x, x < dim (ltr a₂).1 → β x = vac M x) :
    ∀ ℓ : ℕ → ℕ, Valid dim (N'.map ltr) (N'.map ℓ) → vacMapN M a₁ a₂ Φ vac O O' R (O'.map ℓ) = C' (N'.map ℓ) := by
  intro ℓ hv
  have hv' : Valid dim (N.map ltr) (N.map ℓ) := by
    rw [hN', List.map_append, List.map_append, List.map_cons, List.map_cons] at hv
    rw [hN, List.map_append, List.map_append]
    have h₁ := hv.take_append
    have h₂ := hv.drop_append
    simp only [List.length_map, List.take_left', List.drop_left'] at h₁ h₂
    obtain ⟨a, l, e, -, hl⟩ := valid_cons_split h₂
    simp only [List.cons.injEq] at e
    exact vac_valid_append h₁ (by rw [e.2]; exact hl)
  have hx : ℓ a₂ < dim (ltr a₂).1 := by
    rw [hN', List.map_append, List.map_append, List.map_cons, List.map_cons] at hv
    have h₂ := hv.drop_append
    simp only [List.length_map, List.drop_left'] at h₂
    obtain ⟨a, l, e, ha, -⟩ := valid_cons_split h₂
    simp only [List.cons.injEq] at e; rw [e.1]; exact ha
  rw [vacMapN_beyond h₁ h₂ hsub, content_names_old hO hold ℓ hv', hN', List.map_append, List.map_cons,
    hC _ _ _ (by simp) (by simp), hN, List.map_append, hβ _ hx]

end SymPlGH.Paper.Section14Record
