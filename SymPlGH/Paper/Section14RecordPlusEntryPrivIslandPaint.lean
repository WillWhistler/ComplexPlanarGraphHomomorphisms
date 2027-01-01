module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSpliceMain
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripEnd
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandWalk

/-!
# Colourings of a site along the flow (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

A colour is a set of pairs of a letter and a bijection of the positions; it is pushed along a move `a` by
`C v g ↦ C v (g * a)`. The private colour of a letter of the second filling is the set of pairs `(v, g)` such that a
chain with share steps from the letter to `v` has the move `g` (`privColour`); a chain from `x` to `y` with move `a`
pushes the colour of `x` to that of `y` (`privColour_chain`).

A colouring of a subterm read at a right lift (`PaintIn`) pushes the colour of the letter of the target of the first
arm of a composite along the moves of the letter of the source of the second arm, and keeps the colour along the
passages of its tables, its readers and its single selections. A colouring of a subterm at a position of an expression
pushes the colour along every step of the flow joining two letters of the subterm (`paint_step`), hence along every
chain of letters inside it (`paint_chain`). When the colours of the boundary letters of a site are the private colours
of the corresponding letters moved by the sites, every chain of the first filling inside the site between two boundary
letters is a chain with share steps of the second filling between the corresponding letters with the same move up to
the moves by the sites (`hseg_of_colour`), and from a letter inside the site whose colour is the private colour of a
corresponding start (`hsegS_of_colour`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## Colours -/

/-- **A colour**: a set of pairs of a letter and a bijection of the positions. -/
abbrev SiteColour : Type := ℕ × ℕ → Equiv.Perm ℕ → Prop

/-- **A colour pushed along a move** `a`. -/
def SiteColour.push (a : Equiv.Perm ℕ) (C : SiteColour) : SiteColour := fun v g => C v (g * a)

/-- **The empty colour.** -/
def SiteColour.bot : SiteColour := fun _ _ => False

theorem SiteColour.push_push (a b : Equiv.Perm ℕ) (C : SiteColour) :
    SiteColour.push a (SiteColour.push b C) = SiteColour.push (a * b) C := by
  funext v g
  simp only [SiteColour.push, mul_assoc]

theorem SiteColour.push_one (C : SiteColour) : SiteColour.push 1 C = C := by
  funext v g
  simp [SiteColour.push]

theorem SiteColour.push_bot (a : Equiv.Perm ℕ) : SiteColour.push a SiteColour.bot = SiteColour.bot := rfl

theorem SiteColour.push_inv_push (a : Equiv.Perm ℕ) (C : SiteColour) : SiteColour.push a⁻¹ (SiteColour.push a C) = C := by
  rw [SiteColour.push_push, inv_mul_cancel, SiteColour.push_one]

theorem SiteColour.push_push_inv (a : Equiv.Perm ℕ) (C : SiteColour) : SiteColour.push a (SiteColour.push a⁻¹ C) = C := by
  rw [SiteColour.push_push, mul_inv_cancel, SiteColour.push_one]

theorem SiteColour.eq_push_inv {a : Equiv.Perm ℕ} {C D : SiteColour} (h : D = SiteColour.push a C) :
    C = SiteColour.push a⁻¹ D := by
  rw [h, SiteColour.push_inv_push]

/-! ## The private colour -/

section Private

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (sm : Fin R₀.letters → Bool) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d))

/-- **The private colour of a letter**: the pairs `(v, g)` such that a chain with share steps from the letter to `v`
has the move `g`. -/
def privColour (x : ℕ × ℕ) : SiteColour := fun v g =>
  ∃ t, LetterChainS sm X ws letterCup passes tabTurns c x t v ∧
    chainTransportS T code act inProgram outP X ws ρ c y t = g

theorem chainTransportS_revSteps :
    ∀ s : List (Option FlowStep × Bool), chainTransportS T code act inProgram outP X ws ρ c y (revStepsS s) =
      (chainTransportS T code act inProgram outP X ws ρ c y s)⁻¹
  | [] => by simp [revStepsS, chainTransportS]
  | (st, b) :: rest => by
      have hrev : revStepsS ((st, b) :: rest) = revStepsS rest ++ [(st, !b)] := by simp [revStepsS]
      rw [hrev, chainTransportS_append, chainTransportS_revSteps rest]
      rcases st with _ | st
      · simp [chainTransportS]
      · cases b <;> simp [chainTransportS, stepPerm]

variable {T code act inProgram outP sm X ws letterCup passes tabTurns ρ c y}

/-- **A chain pushes the private colour** of its first letter to that of its last letter along its move. -/
theorem privColour_chain {x z : ℕ × ℕ} {t : List (Option FlowStep × Bool)}
    (ht : LetterChainS sm X ws letterCup passes tabTurns c x t z) :
    privColour T code act inProgram outP sm X ws letterCup passes tabTurns ρ c y z =
      SiteColour.push (chainTransportS T code act inProgram outP X ws ρ c y t)
        (privColour T code act inProgram outP sm X ws letterCup passes tabTurns ρ c y x) := by
  funext v g
  apply propext
  constructor
  · rintro ⟨t₂, h₂, rfl⟩
    exact ⟨t ++ t₂, letterChainS_append sm X ws letterCup passes tabTurns c _ _ _ _ _ ht h₂,
      chainTransportS_append T code act inProgram outP X ws ρ c y t t₂⟩
  · rintro ⟨t₂, h₂, he⟩
    refine ⟨revStepsS t ++ t₂, letterChainS_append sm X ws letterCup passes tabTurns c _ _ _ _ _
      (letterChainS_rev (X := X) (ws := ws) (sm := sm) (letterCup := letterCup) (tabTurns := tabTurns) t x z ht) h₂, ?_⟩
    rw [chainTransportS_append, chainTransportS_revSteps, he, mul_assoc, mul_inv_cancel, mul_one]

theorem privColour_self (x : ℕ × ℕ) :
    privColour T code act inProgram outP sm X ws letterCup passes tabTurns ρ c y x x 1 :=
  ⟨[], rfl, rfl⟩

end Private

/-! ## Colourings of a subterm -/

section Paint

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (y : List (Fin d)) (F : ℕ × ℕ → SiteColour)

/-- **A colouring of a subterm read at the right lift `ρ`** with first variable `vb` and first leaf `o`: along the
band of a composite the colour of the letter of the target of the first arm is pushed by the moves of the letter of
the source of the second arm; the passages of a table, a reader and a single selection keep the colour. -/
def PaintIn : H → CExpr R₀.signature → ℕ → ℕ → Prop
  | ρ, .comp f g, vb, o =>
      (∀ (k : ℕ) (x z : ℕ × ℕ), ((runTgt ws f o)[k]?).map Prod.fst = some x →
        ((runSrc ws g (o + leafCount f))[k]?).map Prod.fst = some z →
        F z = SiteColour.push (movesPerm (srcMoves T code act inProgram outP X ws ρ g (vb + nVars f) y k)) (F x)) ∧
      PaintIn ρ f vb o ∧ PaintIn ρ g (vb + nVars f) (o + leafCount f)
  | ρ, .tensor f g, vb, o => PaintIn (permLift (outP g) ρ) f vb o ∧ PaintIn ρ g (vb + nVars f) (o + leafCount f)
  | _, .table l s t, _, o => ∀ j, j < (portWordAt ws t).length → passes l s t j →
      F (o, (portWordAt ws s).length + j) = F (o, tableCont ws s (portWordAt ws s).length j)
  | _, .read _, _, o => F (o, 0) = F (o, 1)
  | _, .select ls, _, o => ls.length = 1 → F (o, 0) = F (o, 1)
  | _, .occ _, _, _ => True
  | _, .identity _, _, _ => True
  | _, .cup _, _, _ => True
  | _, .cap _, _, _ => True

/-- **A colouring of a subterm with the colours `S` entering its source and `Tg` at its target**: the colour of the
letter `j` of the target is `Tg j`, that of the letter `j` of the source is `S j` pushed by the moves of the letter
down to its leaf. -/
def Paint (ρ : H) (e : CExpr R₀.signature) (vb o : ℕ) (S Tg : ℕ → SiteColour) : Prop :=
  (∀ (j : ℕ) (x : ℕ × ℕ), ((runTgt ws e o)[j]?).map Prod.fst = some x → F x = Tg j) ∧
  (∀ (j : ℕ) (x : ℕ × ℕ), ((runSrc ws e o)[j]?).map Prod.fst = some x →
    F x = SiteColour.push (movesPerm (srcMoves T code act inProgram outP X ws ρ e vb y j)) (S j)) ∧
  PaintIn T code act inProgram outP X ws passes y F ρ e vb o

variable {T code act inProgram outP X ws passes y F}

theorem getD_cons_succ {α : Type} (a : α) (l : List α) (i : ℕ) (b : α) : (a :: l).getD (i + 1) b = l.getD i b := by
  simp [List.getD_eq_getElem?_getD]

/-- **A colouring pushes the colour along every band of the subterm**, with the moves of the band. -/
theorem paintIn_band : ∀ (ρ : H) (c : CExpr R₀.signature) (vb o : ℕ),
    PaintIn T code act inProgram outP X ws passes y F ρ c vb o →
    ∀ (i k : ℕ) (Tl Sr : List (ℕ × ℕ)) (x z : ℕ × ℕ), (compPairs ws c o)[i]? = some (Tl, Sr) → Tl[k]? = some x →
      Sr[k]? = some z →
      F z = SiteColour.push (movesPerm (((compMoves T code act inProgram outP X ws ρ c vb y).getD i fun _ => []) k)) (F x)
  | ρ, .comp f g, vb, o, h, i, k, Tl, Sr, x, z, hi, hT, hS => by
      obtain ⟨hh, hf, hg⟩ := h
      cases i with
      | zero =>
          simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          simp only [compMoves, List.getD_cons_zero]
          rw [List.getElem?_map] at hT hS
          exact hh k x z hT hS
      | succ i =>
          simp only [compPairs, List.getElem?_cons_succ] at hi
          simp only [compMoves, getD_cons_succ]
          have hlf := length_compMoves T code act inProgram outP X ws ρ f vb y o
          by_cases hil : i < (compPairs ws f o).length
          · rw [List.getElem?_append_left hil] at hi
            have hlt : i < (compMoves T code act inProgram outP X ws ρ f vb y).length := by omega
            have ih := paintIn_band ρ f vb o hf i k Tl Sr x z hi hT hS
            simp only [List.getD_eq_getElem?_getD] at ih ⊢
            rw [List.getElem?_append_left hlt]
            exact ih
          · rw [List.getElem?_append_right (by omega)] at hi
            have hlt : (compMoves T code act inProgram outP X ws ρ f vb y).length ≤ i := by omega
            have ih := paintIn_band ρ g _ _ hg _ k Tl Sr x z hi hT hS
            simp only [List.getD_eq_getElem?_getD] at ih ⊢
            rw [List.getElem?_append_right hlt, hlf]
            exact ih
  | ρ, .tensor f g, vb, o, h, i, k, Tl, Sr, x, z, hi, hT, hS => by
      obtain ⟨hf, hg⟩ := h
      simp only [compPairs] at hi
      simp only [compMoves]
      have hlf := length_compMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y o
      by_cases hil : i < (compPairs ws f o).length
      · rw [List.getElem?_append_left hil] at hi
        have hlt : i < (compMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y).length := by omega
        have ih := paintIn_band _ f vb o hf i k Tl Sr x z hi hT hS
        simp only [List.getD_eq_getElem?_getD] at ih ⊢
        rw [List.getElem?_append_left hlt]
        exact ih
      · rw [List.getElem?_append_right (by omega)] at hi
        have hlt : (compMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y).length ≤ i := by omega
        have ih := paintIn_band ρ g _ _ hg _ k Tl Sr x z hi hT hS
        simp only [List.getD_eq_getElem?_getD] at ih ⊢
        rw [List.getElem?_append_right hlt, hlf]
        exact ih
  | _, .occ _, _, _, _, _, _, _, _, _, _, hi, _, _ | _, .read _, _, _, _, _, _, _, _, _, _, hi, _, _
  | _, .select _, _, _, _, _, _, _, _, _, _, hi, _, _ | _, .table _ _ _, _, _, _, _, _, _, _, _, _, hi, _, _
  | _, .identity _, _, _, _, _, _, _, _, _, _, hi, _, _ | _, .cup _, _, _, _, _, _, _, _, _, _, hi, _, _
  | _, .cap _, _, _, _, _, _, _, _, _, _, hi, _, _ => by simp [compPairs] at hi

/-- **A colouring keeps the colour along the passages of the tables of the subterm.** -/
theorem paintIn_table : ∀ (ρ : H) (c : CExpr R₀.signature) (vb o : ℕ),
    PaintIn T code act inProgram outP X ws passes y F ρ c vb o →
    ∀ (p l : ℕ) (s t : ℕ × Bool) (j : ℕ), (p, CExpr.table l s t) ∈ leavesFrom c o → j < (portWordAt ws t).length →
      passes l s t j → F (p, (portWordAt ws s).length + j) = F (p, tableCont ws s (portWordAt ws s).length j)
  | ρ, .comp f g, vb, o, h, p, l, s, t, j, hm, hj, hp => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · exact paintIn_table ρ f vb o h.2.1 p l s t j hm hj hp
      · exact paintIn_table ρ g _ _ h.2.2 p l s t j hm hj hp
  | ρ, .tensor f g, vb, o, h, p, l, s, t, j, hm, hj, hp => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · exact paintIn_table _ f vb o h.1 p l s t j hm hj hp
      · exact paintIn_table ρ g _ _ h.2 p l s t j hm hj hp
  | _, .table l' s' t', _, o, h, p, l, s, t, j, hm, hj, hp => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      exact h j hj hp
  | _, .occ _, _, _, _, _, _, _, _, _, hm, _, _ | _, .read _, _, _, _, _, _, _, _, _, hm, _, _
  | _, .select _, _, _, _, _, _, _, _, _, hm, _, _ | _, .identity _, _, _, _, _, _, _, _, _, hm, _, _
  | _, .cup _, _, _, _, _, _, _, _, _, hm, _, _ | _, .cap _, _, _, _, _, _, _, _, _, hm, _, _ => by
      simp [leavesFrom] at hm

/-- **A colouring keeps the colour along the readers and the single selections of the subterm.** -/
theorem paintIn_read : ∀ (ρ : H) (c : CExpr R₀.signature) (vb o : ℕ),
    PaintIn T code act inProgram outP X ws passes y F ρ c vb o →
    ∀ (p : ℕ) (a : Fin R₀.letters), ((p, CExpr.read a) ∈ leavesFrom c o ∨ (p, CExpr.select [a]) ∈ leavesFrom c o) →
      F (p, 0) = F (p, 1)
  | ρ, .comp f g, vb, o, h, p, a, hm => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with (hm | hm) | (hm | hm)
      · exact paintIn_read ρ f vb o h.2.1 p a (Or.inl hm)
      · exact paintIn_read ρ g _ _ h.2.2 p a (Or.inl hm)
      · exact paintIn_read ρ f vb o h.2.1 p a (Or.inr hm)
      · exact paintIn_read ρ g _ _ h.2.2 p a (Or.inr hm)
  | ρ, .tensor f g, vb, o, h, p, a, hm => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with (hm | hm) | (hm | hm)
      · exact paintIn_read _ f vb o h.1 p a (Or.inl hm)
      · exact paintIn_read ρ g _ _ h.2 p a (Or.inl hm)
      · exact paintIn_read _ f vb o h.1 p a (Or.inr hm)
      · exact paintIn_read ρ g _ _ h.2 p a (Or.inr hm)
  | _, .read b, _, o, h, p, a, hm => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, -⟩ | ⟨-, h2⟩
      · exact h
      · cases h2
  | _, .select ls, _, o, h, p, a, hm => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨-, h2⟩ | ⟨rfl, h2⟩
      · cases h2
      · cases h2
        exact h rfl
  | _, .occ _, _, _, _, _, _, hm | _, .table _ _ _, _, _, _, _, _, hm | _, .identity _, _, _, _, _, _, hm
  | _, .cup _, _, _, _, _, _, hm | _, .cap _, _, _, _, _, _, hm => by
      simp [leavesFrom] at hm

end Paint

/-! ## Localization -/

section Local

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws : WordProgram}

/-- **A band of an expression with both ends in a subterm is a band of the subterm**, at its block of composites. -/
theorem compPairs_local {c e : CExpr R₀.signature} {oE iE vbE : ℕ} (h : PosAt c e oE iE vbE) :
    ∀ (i k k' : ℕ) (Tl Sr : List (ℕ × ℕ)) (x z : ℕ × ℕ), (compPairs ws c 0)[i]? = some (Tl, Sr) →
      Tl[k]? = some x → Sr[k']? = some z → oE ≤ x.1 → x.1 < oE + leafCount e → oE ≤ z.1 →
      z.1 < oE + leafCount e → ∃ j, i = iE + j ∧ (compPairs ws e oE)[j]? = some (Tl, Sr) := by
  induction h with
  | refl => exact fun i _ _ _ _ _ _ hi _ _ _ _ _ _ => ⟨i, by omega, by simpa using hi⟩
  | @compL f g o i vb _ ih =>
      intro i' k k' Tl Sr x z hi hT hS h1 h2 h3 h4
      obtain ⟨j, rfl, hj⟩ := ih i' k k' Tl Sr x z hi hT hS h1 (by simp only [leafCount]; omega) h3
        (by simp only [leafCount]; omega)
      cases j with
      | zero =>
          simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨-, rfl⟩ := hj
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hS)
          have := runSrc_range ws g _ w hw
          omega
      | succ j =>
          simp only [compPairs, List.getElem?_cons_succ] at hj
          by_cases hjl : j < (compPairs ws f o).length
          · rw [List.getElem?_append_left hjl] at hj
            exact ⟨j, by omega, hj⟩
          · rw [List.getElem?_append_right (by omega)] at hj
            have := compPairs_range g _ _ (List.mem_of_getElem? hj) x
              (List.mem_append_left _ (List.mem_of_getElem? hT))
            omega
  | @compR f g o i vb _ ih =>
      intro i' k k' Tl Sr x z hi hT hS h1 h2 h3 h4
      obtain ⟨j, rfl, hj⟩ := ih i' k k' Tl Sr x z hi hT hS (by omega) (by simp only [leafCount]; omega) (by omega)
        (by simp only [leafCount]; omega)
      cases j with
      | zero =>
          simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, -⟩ := hj
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hT)
          have := runTgt_range ws f _ w hw
          omega
      | succ j =>
          simp only [compPairs, List.getElem?_cons_succ] at hj
          by_cases hjl : j < (compPairs ws f o).length
          · rw [List.getElem?_append_left hjl] at hj
            have := compPairs_range f _ _ (List.mem_of_getElem? hj) x
              (List.mem_append_left _ (List.mem_of_getElem? hT))
            omega
          · rw [List.getElem?_append_right (by omega)] at hj
            rw [length_compPairs] at hjl hj
            exact ⟨j - nComp f, by omega, hj⟩
  | @tens_l f g o i vb _ ih =>
      intro i' k k' Tl Sr x z hi hT hS h1 h2 h3 h4
      obtain ⟨j, rfl, hj⟩ := ih i' k k' Tl Sr x z hi hT hS h1 (by simp only [leafCount]; omega) h3
        (by simp only [leafCount]; omega)
      simp only [compPairs] at hj
      by_cases hjl : j < (compPairs ws f o).length
      · rw [List.getElem?_append_left hjl] at hj
        exact ⟨j, rfl, hj⟩
      · rw [List.getElem?_append_right (by omega)] at hj
        have := compPairs_range g _ _ (List.mem_of_getElem? hj) x
          (List.mem_append_left _ (List.mem_of_getElem? hT))
        omega
  | @tens_r f g o i vb _ ih =>
      intro i' k k' Tl Sr x z hi hT hS h1 h2 h3 h4
      obtain ⟨j, rfl, hj⟩ := ih i' k k' Tl Sr x z hi hT hS (by omega) (by simp only [leafCount]; omega) (by omega)
        (by simp only [leafCount]; omega)
      simp only [compPairs] at hj
      by_cases hjl : j < (compPairs ws f o).length
      · rw [List.getElem?_append_left hjl] at hj
        have := compPairs_range f _ _ (List.mem_of_getElem? hj) x
          (List.mem_append_left _ (List.mem_of_getElem? hT))
        omega
      · rw [List.getElem?_append_right (by omega)] at hj
        rw [length_compPairs] at hjl hj
        exact ⟨j - nComp f, by omega, hj⟩

/-- **A leaf of an expression in the range of a subterm is a leaf of the subterm.** -/
theorem leavesFrom_local {c e : CExpr R₀.signature} {oE iE vbE : ℕ} (h : PosAt c e oE iE vbE) :
    ∀ (p : ℕ) (dl : CExpr R₀.signature), (p, dl) ∈ leavesFrom c 0 → oE ≤ p → p < oE + leafCount e → (p, dl) ∈ leavesFrom e oE := by
  induction h with
  | refl => exact fun p dl hm _ _ => hm
  | @compL f g o i vb _ ih =>
      intro p dl hm h1 h2
      have := ih p dl hm h1 (by simp only [leafCount]; omega)
      simp only [leavesFrom, List.mem_append] at this
      rcases this with h | h
      · exact h
      · have := leavesFrom_fst_bounds g _ h
        simp only at this
        omega
  | @compR f g o i vb _ ih =>
      intro p dl hm h1 h2
      have := ih p dl hm (by omega) (by simp only [leafCount]; omega)
      simp only [leavesFrom, List.mem_append] at this
      rcases this with h | h
      · have := leavesFrom_fst_bounds f _ h
        simp only at this
        omega
      · exact h
  | @tens_l f g o i vb _ ih =>
      intro p dl hm h1 h2
      have := ih p dl hm h1 (by simp only [leafCount]; omega)
      simp only [leavesFrom, List.mem_append] at this
      rcases this with h | h
      · exact h
      · have := leavesFrom_fst_bounds g _ h
        simp only at this
        omega
  | @tens_r f g o i vb _ ih =>
      intro p dl hm h1 h2
      have := ih p dl hm (by omega) (by simp only [leafCount]; omega)
      simp only [leavesFrom, List.mem_append] at this
      rcases this with h | h
      · have := leavesFrom_fst_bounds f _ h
        simp only at this
        omega
      · exact h

end Local

/-! ## Colours along the chains of the flow -/

section Steps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {y : List (Fin d)} {F : ℕ × ℕ → SiteColour}

/-- **A colouring of a subterm at a position pushes the colour along every step of the flow** of the expression
joining two letters of the subterm. -/
theorem paint_step {ρ₀ : H} {c e : CExpr R₀.signature} {oE iE vbE : ℕ} {ρE : H}
    (hp : PosAtL outP ρ₀ c e oE iE vbE ρE) (hP : PaintIn T code act inProgram outP X ws passes y F ρE e vbE oE)
    {st : FlowStep} {x z : ℕ × ℕ} (hs : StepJoins ws passes c st x z) (hx : oE ≤ x.1 ∧ x.1 < oE + leafCount e)
    (hz : oE ≤ z.1 ∧ z.1 < oE + leafCount e) :
    F z = SiteColour.push (movesPerm (stepMoves T code act inProgram outP X ws ρ₀ c y st)) (F x) := by
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs
      obtain ⟨j, rfl, hj⟩ := compPairs_local hp.posAt i k k Tl Sr x z hi hT hS hx.1 hx.2 hz.1 hz.2
      have hjl : j < (compMoves T code act inProgram outP X ws ρE e vbE y).length := by
        rw [length_compMoves T code act inProgram outP X ws ρE e vbE y oE]
        exact (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨m, hm⟩ : ∃ m, (compMoves T code act inProgram outP X ws ρE e vbE y)[j]? = some m :=
        ⟨_, List.getElem?_eq_getElem hjl⟩
      have hb := bandMoves_posAtL hp y hm k
      have := paintIn_band ρE e vbE oE hP j k Tl Sr x z hj hT hS
      rw [List.getD_eq_getElem?_getD, hm, Option.getD_some] at this
      simp only [stepMoves, hb]
      exact this
  | cross o j =>
      obtain ⟨l, s, t, hm, hj, hpa, rfl, rfl⟩ := hs
      have hl := leavesFrom_local hp.posAt o _ hm hx.1 hx.2
      simp only [stepMoves, movesPerm, SiteColour.push_one]
      exact paintIn_table ρE e vbE oE hP o l s t j hl hj hpa
  | read o =>
      obtain ⟨⟨a, ha⟩, rfl, rfl⟩ := hs
      simp only [stepMoves, movesPerm, SiteColour.push_one]
      rcases ha with ha | ha
      · exact paintIn_read ρE e vbE oE hP o a (Or.inl (leavesFrom_local hp.posAt o _ ha hx.1 hx.2))
      · exact paintIn_read ρE e vbE oE hP o a
          (Or.inr (leavesFrom_local hp.posAt o _ (freeSelects_mem_leaves c 0 ha) hx.1 hx.2))

/-- **A colouring of a subterm at a position pushes the colour along every chain of letters inside the subterm**, by
the move of the chain. -/
theorem paint_chain {ρ₀ : H} {c e : CExpr R₀.signature} {oE iE vbE : ℕ} {ρE : H}
    (hp : PosAtL outP ρ₀ c e oE iE vbE ρE) (hP : PaintIn T code act inProgram outP X ws passes y F ρE e vbE oE) :
    ∀ (s : List (FlowStep × Bool)) (u v : ℕ × ℕ), (oE ≤ u.1 ∧ u.1 < oE + leafCount e) →
      LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) c u s v →
      F v = SiteColour.push (chainTransport T code act inProgram outP X ws ρ₀ c y s) (F u)
  | [], u, v, _, h => by
      have e : u = v := h
      subst e
      simp [chainTransport, SiteColour.push_one]
  | (st, true) :: rest, u, v, hu, h => by
      obtain ⟨z, hz, hs, hr⟩ := h
      rw [paint_chain hp hP rest z v hz hr, paint_step hp hP hs hu hz, SiteColour.push_push]
      simp only [chainTransport, stepPerm, ↓reduceIte]
  | (st, false) :: rest, u, v, hu, h => by
      obtain ⟨z, hz, hs, hr⟩ := h
      rw [paint_chain hp hP rest z v hz hr, SiteColour.eq_push_inv (paint_step hp hP hs hz hu), SiteColour.push_push]
      simp only [chainTransport, stepPerm, Bool.false_eq_true, ↓reduceIte]

end Steps

/-! ## Chains inside a site from the colours of its boundary -/

section Seg

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {sm : Fin R₀.letters → Bool}
  {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {y y' : List (Fin d)} {ρ : H}
  {c c' e e' : CExpr R₀.signature} {oE oE' iE vbE : ℕ} {ρE : H}

/-- **Chains inside a site between two boundary letters from a colouring** (Lemma 14.47): when a colouring of
the site at its position gives every boundary letter the private colour of the corresponding letter of the second
site moved by the two sites (`Hp`, `Hq`), every chain of letters inside the site between two boundary letters is a
chain with share steps of the second filling between the corresponding letters, with the same move up to the moves by
the sites. -/
theorem hseg_of_colour (F : ℕ × ℕ → SiteColour) (Hp Hq : Bool → ℕ → Equiv.Perm ℕ)
    (hp : PosAtL (outPC T X ws) ρ c e oE iE vbE ρE)
    (hP : PaintIn T code act (inPC T X ws) (outPC T X ws) X ws passes y F ρE e vbE oE)
    (hbnd : ∀ (b : Bool) (j : ℕ) (x x' : ℕ × ℕ), holeBnd ws e oE b j = some x → holeBnd ws' e' oE' b j = some x' →
      F x = SiteColour.push (Hp b j * (Hq b j)⁻¹)
        (privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' ρ c' y' x')) :
    ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      holeBnd ws e oE bu ju = some u → holeBnd ws e oE bv jv = some v →
      holeBnd ws' e' oE' bu ju = some u' → holeBnd ws' e' oE' bv jv = some v' →
      LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) c u s v →
      ∃ s', LetterChainS sm X' ws' letterCup' passes' tabTurns' c' u' s' v' ∧
        (Hq bv jv)⁻¹ * chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ c' y' s' * Hq bu ju =
          (Hp bv jv)⁻¹ * chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ c y s * Hp bu ju := by
  intro bu bv ju jv u v u' v' s hu hv hu' hv' hs
  have hc := paint_chain hp hP s u v (holeBnd_range hu) hs
  rw [hbnd bv jv v v' hv hv', hbnd bu ju u u' hu hu', SiteColour.push_push] at hc
  have h0 : privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' ρ c' y' v'
      v' ((Hq bv jv * (Hp bv jv)⁻¹) * (Hp bv jv * (Hq bv jv)⁻¹)) := by
    rw [show (Hq bv jv * (Hp bv jv)⁻¹) * (Hp bv jv * (Hq bv jv)⁻¹) = 1 by group]
    exact privColour_self v'
  have h1 := congrFun (congrFun hc v') (Hq bv jv * (Hp bv jv)⁻¹)
  simp only [SiteColour.push] at h1
  obtain ⟨t, ht, he⟩ := h1.mp h0
  refine ⟨t, ht, ?_⟩
  rw [he]
  group

/-- **Chains inside a site from a letter of the site to a boundary letter from a colouring** (Lemma 14.47):
when moreover every letter of the site has the empty colour or the private colour of a corresponding start, every
chain of letters inside the site from a letter to a boundary letter is a chain with share steps of the second filling
from a corresponding start to the corresponding letter, with the same move up to the move by the sites at the end. -/
theorem hsegS_of_colour (F : ℕ × ℕ → SiteColour) (Hp Hq : Bool → ℕ → Equiv.Perm ℕ) (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hp : PosAtL (outPC T X ws) ρ c e oE iE vbE ρE)
    (hP : PaintIn T code act (inPC T X ws) (outPC T X ws) X ws passes y F ρE e vbE oE)
    (hbnd : ∀ (b : Bool) (j : ℕ) (x x' : ℕ × ℕ), holeBnd ws e oE b j = some x → holeBnd ws' e' oE' b j = some x' →
      F x = SiteColour.push (Hp b j * (Hq b j)⁻¹)
        (privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' ρ c' y' x'))
    (hrep : ∀ u : ℕ × ℕ, oE ≤ u.1 → u.1 < oE + leafCount e → F u = SiteColour.bot ∨ ∃ u', StartCorr u u' ∧
      F u = privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' ρ c' y' u') :
    ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd ws e oE bv jv = some v → holeBnd ws' e' oE' bv jv = some v' →
      LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) c u s v →
      ∃ u' s', StartCorr u u' ∧ LetterChainS sm X' ws' letterCup' passes' tabTurns' c' u' s' v' ∧
        (Hq bv jv)⁻¹ * chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ c' y' s' =
          (Hp bv jv)⁻¹ * chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ c y s := by
  intro u bv jv v v' s h1 h2 hv hv' hs
  have hc := paint_chain hp hP s u v ⟨h1, h2⟩ hs
  rw [hbnd bv jv v v' hv hv'] at hc
  have h0 : privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' ρ c' y' v'
      v' ((Hq bv jv * (Hp bv jv)⁻¹) * (Hp bv jv * (Hq bv jv)⁻¹)) := by
    rw [show (Hq bv jv * (Hp bv jv)⁻¹) * (Hp bv jv * (Hq bv jv)⁻¹) = 1 by group]
    exact privColour_self v'
  have h1' := congrFun (congrFun hc v') (Hq bv jv * (Hp bv jv)⁻¹)
  simp only [SiteColour.push] at h1'
  have hF := h1'.mp h0
  rcases hrep u h1 h2 with hb | ⟨u', hsc, hF'⟩
  · rw [hb] at hF
    exact hF.elim
  · rw [hF'] at hF
    obtain ⟨t, ht, he⟩ := hF
    refine ⟨u', t, hsc, ht, ?_⟩
    rw [he]
    group

end Seg

end SymPlGH.Paper.Section14Record
