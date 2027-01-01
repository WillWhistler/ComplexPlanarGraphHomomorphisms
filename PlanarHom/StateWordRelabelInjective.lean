module

public import PlanarHom.StateWordRelabel

/-!
# Injectivity of a strictly ranked state-word relabeling

The existing strict lexicographic order equivalence implies that equal
relabeled valid words were equal before relabeling.
-/

@[expose] public section

namespace PlanarHom.StateWordRelabel

variable {S : Type}

theorem relabel_injective_on_valid
    (bound : S → ℕ) (code : S → ℕ → ℕ) (step : S → ℕ → S)
    (hcode : ∀ s i j, i < j → j < bound s → code s i < code s j)
    (s : S) {xs ys : List ℕ}
    (hx : Valid bound step s xs) (hy : Valid bound step s ys)
    (heq : relabel code step s xs = relabel code step s ys) :
    xs = ys := by
  rcases lt_trichotomy xs ys with hlt | heq' | hgt
  · have h := (relabel_lt_iff bound code step hcode s xs ys hx hy).2 hlt
    rw [heq] at h
    exact False.elim (lt_irrefl _ h)
  · exact heq'
  · have h := (relabel_lt_iff bound code step hcode s ys xs hy hx).2 hgt
    rw [heq] at h
    exact False.elim (lt_irrefl _ h)

/-- A strict local relabeling also reflects prefixes of valid path words. -/
theorem relabel_prefix_iff
    (bound : S → ℕ) (code : S → ℕ → ℕ) (step : S → ℕ → S)
    (hcode : ∀ s i j, i < j → j < bound s → code s i < code s j)
    (s : S) {xs ys : List ℕ}
    (hx : Valid bound step s xs) (hy : Valid bound step s ys) :
    (relabel code step s xs).IsPrefix (relabel code step s ys) ↔
      xs.IsPrefix ys := by
  constructor
  · intro hp
    induction xs generalizing s ys with
    | nil => exact List.nil_prefix
    | cons x xs ih =>
      cases ys with
      | nil =>
          have hlen := hp.length_le
          simp [relabel] at hlen
      | cons y ys =>
          obtain ⟨hx0, hxs⟩ := hx
          obtain ⟨hy0, hys⟩ := hy
          obtain ⟨tail, hp'⟩ := hp
          have hcons : code s x :: (relabel code step (step s x) xs ++ tail) =
              code s y :: relabel code step (step s y) ys := by
            simpa only [relabel, List.cons_append] using hp'
          have hxy : x = y := by
            have hcode_eq : code s x = code s y := (List.cons.inj hcons).1
            rcases lt_trichotomy x y with hlt | heq | hgt
            · exact False.elim ((Nat.ne_of_lt (hcode s x y hlt hy0)) hcode_eq)
            · exact heq
            · exact False.elim ((Nat.ne_of_gt (hcode s y x hgt hx0)) hcode_eq)
          subst y
          have htail : (relabel code step (step s x) xs).IsPrefix
              (relabel code step (step s x) ys) :=
            ⟨tail, (List.cons.inj hcons).2⟩
          obtain ⟨suffix, hsuffix⟩ := ih (step s x) hxs hys htail
          exact ⟨suffix, by simp only [List.cons_append, hsuffix]⟩
  · rintro ⟨tail, rfl⟩
    rw [relabel_append]
    exact List.prefix_append _ _

end PlanarHom.StateWordRelabel
