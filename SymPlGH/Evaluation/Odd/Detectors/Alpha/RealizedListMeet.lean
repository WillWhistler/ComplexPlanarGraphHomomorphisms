module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedProjMeet

/-!
# Ranges and meets of the words of lists of factors (Section 15)

See Section 15.

For a realized alphabet, three families of words `F`, `F'`, `G` indexed by `α`, and the words `W l`, `W' l`, `U l` of a
list `l` of indices, the right-nested products of the factors:

* `rangeIn_list`, `projMeet_list`: **factorwise inclusions of ranges and meets give those of the products**;
* `rangeIn_factor_self`, `projMeet_factor_keep`, `rangeIn_factor_unitary`, `projMeet_factor_swap`: the factors of the
  two kinds, a word kept beside a word with a unitary realization (`w ⊆ w`, `P_w = P_w P_u`) and a word replaced by one
  with a unitary realization (`w ⊆ u`, `P_w = P_u P_w`);
* `meet_of_choice`: **the products of factors of the two kinds, chosen factor by factor**;
* `rword_list`, `rangeIn_congr`, `projMeet_congr`: the realization words of products, and the relations moved along
  equalities of the larger word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace Realized

variable {act : ActualClass d} {D : ChainData d act} {L : Type} (A : Realized D L)

/-- The realization of the empty word is unitary. -/
theorem rincl_unit_unitary : d.adjoint (A.rincl (𝟙_ (FreeMonoidalCategory L))) ≫ A.rincl (𝟙_ _) = 𝟙 _ := by
  change d.adjoint (𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
  rw [d.adjoint_id, Category.comp_id]

/-- **Factorwise inclusions of ranges give the inclusion for the products of a list of factors.** -/
theorem rangeIn_list {α : Type*} (F F' : α → FreeMonoidalCategory L) (W W' : List α → FreeMonoidalCategory L)
    (h0 : W [] = 𝟙_ _) (h0' : W' [] = 𝟙_ _) (hc : ∀ a l, W (a :: l) = F a ⊗ W l)
    (hc' : ∀ a l, W' (a :: l) = F' a ⊗ W' l) (l : List α) (hl : ∀ a ∈ l, ∃ h, A.RangeIn (F a) (F' a) h) :
    ∃ h, A.RangeIn (W l) (W' l) h := by
  induction l with
  | nil =>
    rw [h0, h0']
    exact ⟨rfl, A.rangeIn_refl _⟩
  | cons a l ih =>
    obtain ⟨_, r₁⟩ := hl a (List.mem_cons_self ..)
    obtain ⟨_, r₂⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    rw [hc, hc']
    exact ⟨_, A.rangeIn_tensor r₁ r₂⟩

/-- **Factorwise meets give the meet for the products of a list of factors.** -/
theorem projMeet_list {α : Type*} (F F' G : α → FreeMonoidalCategory L) (W W' U : List α → FreeMonoidalCategory L)
    (h0 : W [] = 𝟙_ _) (h0' : W' [] = 𝟙_ _) (h0u : U [] = 𝟙_ _) (hc : ∀ a l, W (a :: l) = F a ⊗ W l)
    (hc' : ∀ a l, W' (a :: l) = F' a ⊗ W' l) (hcu : ∀ a l, U (a :: l) = G a ⊗ U l) (l : List α)
    (hl : ∀ a ∈ l, ∃ h h', A.ProjMeet (F a) (F' a) (G a) h h') :
    ∃ h h', A.ProjMeet (W l) (W' l) (U l) h h' := by
  induction l with
  | nil =>
    rw [h0, h0', h0u]
    exact ⟨rfl, rfl, A.projMeet_left _ _ rfl (A.rincl_unit_unitary)⟩
  | cons a l ih =>
    obtain ⟨_, _, m₁⟩ := hl a (List.mem_cons_self ..)
    obtain ⟨_, _, m₂⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    rw [hc, hc', hcu]
    exact ⟨_, _, A.projMeet_tensor m₁ m₂⟩

/-- A word kept: it lies in its own range. -/
theorem rangeIn_factor_self (w : FreeMonoidalCategory L) : ∃ h, A.RangeIn w w h := ⟨rfl, A.rangeIn_refl w⟩

/-- A word kept beside a word `u` with the same realization word and a unitary realization: `P_w = P_w P_u`. -/
theorem projMeet_factor_keep (w u : FreeMonoidalCategory L) (h : A.rword w = A.rword u)
    (hu : d.adjoint (A.rincl u) ≫ A.rincl u = 𝟙 _) : ∃ h₁ h₂, A.ProjMeet w w u h₁ h₂ :=
  ⟨rfl, h, A.projMeet_left w u h hu⟩

/-- A word replaced by a word `u` with the same realization word and a unitary realization: it lies in its range. -/
theorem rangeIn_factor_unitary (w u : FreeMonoidalCategory L) (h : A.rword w = A.rword u)
    (hu : d.adjoint (A.rincl u) ≫ A.rincl u = 𝟙 _) : ∃ h₁, A.RangeIn w u h₁ :=
  ⟨h, A.rangeIn_of_unitary w u h hu⟩

/-- A word replaced by a word `u` with the same realization word and a unitary realization: `P_w = P_u P_w`. -/
theorem projMeet_factor_swap (w u : FreeMonoidalCategory L) (h : A.rword w = A.rword u)
    (hu : d.adjoint (A.rincl u) ≫ A.rincl u = 𝟙 _) : ∃ h₁ h₂, A.ProjMeet w u w h₁ h₂ :=
  ⟨h, rfl, A.projMeet_right w u h hu⟩

/-- **The products of factors of the two kinds, chosen factor by factor**: for each index either the factor `F a` is
kept in `W'` and replaced in `U` by `T a`, or replaced in `W'` by `T a` and kept in `U`, where `T a` has the
realization word of `F a` and a unitary realization. Then `W l ⊆ W' l` and `P_(W l) = P_(W' l) P_(U l)`. -/
theorem meet_of_choice {α : Type*} (F F' G T : α → FreeMonoidalCategory L) (W W' U : List α → FreeMonoidalCategory L)
    (h0 : W [] = 𝟙_ _) (h0' : W' [] = 𝟙_ _) (h0u : U [] = 𝟙_ _) (hc : ∀ a l, W (a :: l) = F a ⊗ W l)
    (hc' : ∀ a l, W' (a :: l) = F' a ⊗ W' l) (hcu : ∀ a l, U (a :: l) = G a ⊗ U l)
    (hT : ∀ a, A.rword (F a) = A.rword (T a)) (hTu : ∀ a, d.adjoint (A.rincl (T a)) ≫ A.rincl (T a) = 𝟙 _)
    (hch : ∀ a, (F' a = F a ∧ G a = T a) ∨ (F' a = T a ∧ G a = F a)) (l : List α) :
    (∃ h, A.RangeIn (W l) (W' l) h) ∧ ∃ h h', A.ProjMeet (W l) (W' l) (U l) h h' := by
  refine ⟨A.rangeIn_list F F' W W' h0 h0' hc hc' l fun a _ => ?_,
    A.projMeet_list F F' G W W' U h0 h0' h0u hc hc' hcu l fun a _ => ?_⟩
  · rcases hch a with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]
      exact A.rangeIn_factor_self (F a)
    · rw [e]
      exact A.rangeIn_factor_unitary (F a) (T a) (hT a) (hTu a)
  · rcases hch a with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, e']
      exact A.projMeet_factor_keep (F a) (T a) (hT a) (hTu a)
    · rw [e, e']
      exact A.projMeet_factor_swap (F a) (T a) (hT a) (hTu a)

/-- **Factorwise equal realization words give equal realization words of the products.** -/
theorem rword_list {α : Type*} (F G : α → FreeMonoidalCategory L) (W U : List α → FreeMonoidalCategory L)
    (h0 : W [] = 𝟙_ _) (h0u : U [] = 𝟙_ _) (hc : ∀ a l, W (a :: l) = F a ⊗ W l)
    (hcu : ∀ a l, U (a :: l) = G a ⊗ U l) (hFG : ∀ a, A.rword (F a) = A.rword (G a)) (l : List α) :
    A.rword (W l) = A.rword (U l) := by
  induction l with
  | nil =>
    rw [h0, h0u]
  | cons a l ih =>
    rw [hc, hcu]
    exact congrArg₂ (· ++ ·) (hFG a) ih

/-- The inclusion of ranges along an equality of the larger word. -/
theorem rangeIn_congr {w w₁ w₂ : FreeMonoidalCategory L} (e : w₁ = w₂) (r : ∃ h, A.RangeIn w w₁ h) :
    ∃ h, A.RangeIn w w₂ h := by
  subst e
  exact r

/-- The meet along an equality of the larger word. -/
theorem projMeet_congr {w w₁ w₂ u : FreeMonoidalCategory L} (e : w₁ = w₂)
    (m : ∃ h h', A.ProjMeet w w₁ u h h') : ∃ h h', A.ProjMeet w w₂ u h h' := by
  subst e
  exact m

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
