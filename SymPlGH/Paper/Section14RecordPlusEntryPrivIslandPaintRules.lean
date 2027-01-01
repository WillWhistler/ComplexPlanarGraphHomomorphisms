module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaint

/-!
# The rules of the colourings of a subterm (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

A subterm can be coloured with the colours `S` entering its source and `Tg` at its target, every colour of one of its
letters satisfying a property `Good` of the letter (`PaintOK`), when: a composite has an intermediate vector of
colours colouring both arms; a tensor product colours its first arm with the colours of its source pushed by the
moves of the first arm (`armMove`) at the right lift past the second arm, its second arm with the rest; an identity
has equal colours at its two ends; a cup has the colours `U ++ reverse U` at its target, a cap `reverse U ++ U` at
its source; an occurrence takes any colours; a reader and a single selection pass their colour; a table passes the
colours of the letters it passes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Rules

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (y : List (Fin d)) (Good : ℕ × ℕ → SiteColour → Prop)

/-- **A subterm can be coloured** with the colours `S` entering its source and `Tg` at its target, every colour of
one of its letters good at the letter. -/
def PaintOK (ρ : H) (e : CExpr R₀.signature) (vb o : ℕ) (S Tg : ℕ → SiteColour) : Prop :=
  ∃ F : ℕ × ℕ → SiteColour, Paint T code act inProgram outP X ws passes y F ρ e vb o S Tg ∧
    ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount e → Good x (F x)

variable {T code act inProgram outP X ws passes y Good}

/-! ### Two colourings agreeing on the letters of a subterm -/

theorem paintIn_congr {F F' : ℕ × ℕ → SiteColour} : ∀ (ρ : H) (c : CExpr R₀.signature) (vb o : ℕ),
    (∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount c → F x = F' x) →
    PaintIn T code act inProgram outP X ws passes y F ρ c vb o → PaintIn T code act inProgram outP X ws passes y F' ρ c vb o
  | ρ, .comp f g, vb, o, hF, h => by
      obtain ⟨hh, hf, hg⟩ := h
      refine ⟨fun k x z hx hz => ?_, paintIn_congr ρ f vb o (fun x h1 h2 => hF x h1 (by simp only [leafCount]; omega))
        hf, paintIn_congr ρ g _ _ (fun x h1 h2 => hF x (by omega) (by simp only [leafCount]; omega)) hg⟩
      obtain ⟨wx, hwx, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨wz, hwz, rfl⟩ := Option.map_eq_some_iff.mp hz
      have h1 := runTgt_range ws f o wx (List.mem_of_getElem? hwx)
      have h2 := runSrc_range ws g _ wz (List.mem_of_getElem? hwz)
      rw [← hF _ h1.1 (by simp only [leafCount]; omega), ← hF _ (by omega) (by simp only [leafCount]; omega)]
      exact hh k _ _ (by rw [hwx]; rfl) (by rw [hwz]; rfl)
  | ρ, .tensor f g, vb, o, hF, h =>
      ⟨paintIn_congr _ f vb o (fun x h1 h2 => hF x h1 (by simp only [leafCount]; omega)) h.1,
        paintIn_congr ρ g _ _ (fun x h1 h2 => hF x (by omega) (by simp only [leafCount]; omega)) h.2⟩
  | _, .table l s t, _, o, hF, h => fun j hj hp => by
      rw [← hF _ (le_refl _) (by simp [leafCount]), ← hF _ (le_refl _) (by simp [leafCount])]
      exact h j hj hp
  | _, .read _, _, o, hF, h => by
      show F' (o, 0) = F' (o, 1)
      rw [← hF _ (le_refl _) (by simp [leafCount]), ← hF _ (le_refl _) (by simp [leafCount])]
      exact h
  | _, .select _, _, o, hF, h => fun hl => by
      rw [← hF _ (le_refl _) (by simp [leafCount]), ← hF _ (le_refl _) (by simp [leafCount])]
      exact h hl
  | _, .occ _, _, _, _, _ => trivial
  | _, .identity _, _, _, _, _ => trivial
  | _, .cup _, _, _, _, _ => trivial
  | _, .cap _, _, _, _, _ => trivial

theorem paint_congr {F F' : ℕ × ℕ → SiteColour} {ρ : H} {c : CExpr R₀.signature} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (hF : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount c → F x = F' x)
    (h : Paint T code act inProgram outP X ws passes y F ρ c vb o S Tg) :
    Paint T code act inProgram outP X ws passes y F' ρ c vb o S Tg := by
  obtain ⟨ht, hs, hi⟩ := h
  refine ⟨fun j x hx => ?_, fun j x hx => ?_, paintIn_congr ρ c vb o hF hi⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
    have := runTgt_range ws c o w (List.mem_of_getElem? hw)
    rw [← hF _ this.1 this.2]
    exact ht j _ (by rw [hw]; rfl)
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
    have := runSrc_range ws c o w (List.mem_of_getElem? hw)
    rw [← hF _ this.1 this.2]
    exact hs j _ (by rw [hw]; rfl)

/-! ### Composites and tensor products -/

/-- **A composite is coloured through an intermediate vector of colours.** -/
theorem paintOK_comp {ρ : H} {f g : CExpr R₀.signature} {vb o : ℕ} {S W Tg : ℕ → SiteColour}
    (hf : PaintOK T code act inProgram outP X ws passes y Good ρ f vb o S W)
    (hg : PaintOK T code act inProgram outP X ws passes y Good ρ g (vb + nVars f) (o + leafCount f) W Tg) :
    PaintOK T code act inProgram outP X ws passes y Good ρ (.comp f g) vb o S Tg := by
  obtain ⟨F₁, ⟨t₁, s₁, i₁⟩, g₁⟩ := hf
  obtain ⟨F₂, ⟨t₂, s₂, i₂⟩, g₂⟩ := hg
  classical
  let F : ℕ × ℕ → SiteColour := fun x => if x.1 < o + leafCount f then F₁ x else F₂ x
  have e₁ : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount f → F₁ x = F x := fun x _ h => by simp [F, h]
  have e₂ : ∀ x : ℕ × ℕ, o + leafCount f ≤ x.1 → x.1 < o + leafCount f + leafCount g → F₂ x = F x :=
    fun x h _ => by simp [F, show ¬ x.1 < o + leafCount f by omega]
  have i₁' := paintIn_congr ρ f vb o e₁ i₁
  have i₂' := paintIn_congr ρ g _ _ e₂ i₂
  refine ⟨F, ⟨fun j x hx => ?_, fun j x hx => ?_, fun k x z hx hz => ?_, i₁', i₂'⟩, fun x h1 h2 => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
    have := runTgt_range ws g _ w (List.mem_of_getElem? hw)
    rw [← e₂ _ this.1 this.2]
    exact t₂ j _ hx
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
    have := runSrc_range ws f o w (List.mem_of_getElem? hw)
    rw [← e₁ _ this.1 this.2]
    exact s₁ j _ hx
  · obtain ⟨wx, hwx, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨wz, hwz, rfl⟩ := Option.map_eq_some_iff.mp hz
    have hx1 := runTgt_range ws f o wx (List.mem_of_getElem? hwx)
    have hz1 := runSrc_range ws g _ wz (List.mem_of_getElem? hwz)
    rw [← e₁ _ hx1.1 hx1.2, ← e₂ _ hz1.1 hz1.2, t₁ k _ hx, s₂ k _ hz]
  · simp only [leafCount] at h2
    by_cases h : x.1 < o + leafCount f
    · rw [← e₁ x h1 h]; exact g₁ x h1 h
    · rw [← e₂ x (by omega) (by omega)]; exact g₂ x (by omega) (by omega)

/-- **A tensor product is coloured by its arms**: the first arm with the colours of its source pushed by the move of
the arm past the second arm, at the right lift past the second arm. -/
theorem paintOK_tensor {ρ : H} {f g : CExpr R₀.signature} {vb o : ℕ} {S Tg Sf Tf Sg Tg' : ℕ → SiteColour}
    (hf : PaintOK T code act inProgram outP X ws passes y Good (permLift (outP g) ρ) f vb o Sf Tf)
    (hg : PaintOK T code act inProgram outP X ws passes y Good ρ g (vb + nVars f) (o + leafCount f) Sg Tg')
    (hT1 : ∀ j < (runTgt ws f o).length, Tg j = Tf j) (hT2 : ∀ j, Tg ((runTgt ws f o).length + j) = Tg' j)
    (hS1 : ∀ j < inLen ws f, Sf j = SiteColour.push (armMove T code act inProgram outP X ws f g ρ y vb j) (S j))
    (hS2 : ∀ j, Sg j = S (inLen ws f + j)) :
    PaintOK T code act inProgram outP X ws passes y Good ρ (.tensor f g) vb o S Tg := by
  obtain ⟨F₁, ⟨t₁, s₁, i₁⟩, g₁⟩ := hf
  obtain ⟨F₂, ⟨t₂, s₂, i₂⟩, g₂⟩ := hg
  classical
  let F : ℕ × ℕ → SiteColour := fun x => if x.1 < o + leafCount f then F₁ x else F₂ x
  have e₁ : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount f → F₁ x = F x := fun x _ h => by simp [F, h]
  have e₂ : ∀ x : ℕ × ℕ, o + leafCount f ≤ x.1 → x.1 < o + leafCount f + leafCount g → F₂ x = F x :=
    fun x h _ => by simp [F, show ¬ x.1 < o + leafCount f by omega]
  have i₁' := paintIn_congr _ f vb o e₁ i₁
  have i₂' := paintIn_congr ρ g _ _ e₂ i₂
  refine ⟨F, ⟨fun j x hx => ?_, fun j x hx => ?_, i₁', i₂'⟩, fun x h1 h2 => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp only [runTgt] at hw
    by_cases hj : j < (runTgt ws f o).length
    · rw [List.getElem?_append_left hj] at hw
      have := runTgt_range ws f o w (List.mem_of_getElem? hw)
      rw [← e₁ _ this.1 this.2, hT1 j hj]
      exact t₁ j _ (by rw [hw]; rfl)
    · rw [List.getElem?_append_right (by omega)] at hw
      have := runTgt_range ws g _ w (List.mem_of_getElem? hw)
      rw [← e₂ _ this.1 this.2, show j = (runTgt ws f o).length + (j - (runTgt ws f o).length) by omega, hT2]
      exact t₂ _ _ (by rw [hw]; rfl)
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp only [runSrc] at hw
    have hl := length_runSrc (R := R₀) ws f o
    by_cases hj : j < inLen ws f
    · rw [List.getElem?_append_left (by omega)] at hw
      have := runSrc_range ws f o w (List.mem_of_getElem? hw)
      rw [← e₁ _ this.1 this.2, s₁ j _ (by rw [hw]; rfl), hS1 j hj, SiteColour.push_push,
        movesPerm_srcMoves_tensor T code act inProgram outP X ws ρ f g vb y j hj]
    · rw [List.getElem?_append_right (by omega), hl] at hw
      have := runSrc_range ws g _ w (List.mem_of_getElem? hw)
      rw [← e₂ _ this.1 this.2, s₂ _ _ (by rw [hw]; rfl), hS2,
        show inLen ws f + (j - inLen ws f) = j by omega]
      simp only [srcMoves, hj, ↓reduceIte]
  · simp only [leafCount] at h2
    by_cases h : x.1 < o + leafCount f
    · rw [← e₁ x h1 h]; exact g₁ x h1 h
    · rw [← e₂ x (by omega) (by omega)]; exact g₂ x (by omega) (by omega)

/-! ### Leaves -/

theorem paintLetters_fst (o m : ℕ) (b : Bool) (j : ℕ) :
    ((lettersAt o m b)[j]?).map Prod.fst = if j < m then some (o, j) else none := by
  simp only [lettersAt, List.getElem?_map, List.getElem?_range]
  split <;> simp_all

theorem paintRange_fst (o m n : ℕ) (j : ℕ) :
    (((List.range n).map fun i => ((o, m + i), false))[j]?).map Prod.fst = if j < n then some (o, m + j) else none := by
  simp only [List.getElem?_map, List.getElem?_range]
  split <;> simp_all

/-- **A leaf whose letters are numbered by their places is coloured** by any colours of its source letters `(o, j)`,
`j < m`, and of its target letters `(o, m + j)`, `j < n`, satisfying its own passages. -/
theorem paintOK_leaf {ρ : H} {e : CExpr R₀.signature} {vb o m n : ℕ} {S Tg : ℕ → SiteColour}
    (hsrc : ∀ j, ((runSrc ws e o)[j]?).map Prod.fst = if j < m then some (o, j) else none)
    (htgt : ∀ j, ((runTgt ws e o)[j]?).map Prod.fst = if j < n then some (o, m + j) else none)
    (hmv : ∀ j, srcMoves T code act inProgram outP X ws ρ e vb y j = []) (hlc : leafCount e = 1)
    (hin : ∀ F : ℕ × ℕ → SiteColour, (∀ j < m, F (o, j) = S j) → (∀ j < n, F (o, m + j) = Tg j) →
      PaintIn T code act inProgram outP X ws passes y F ρ e vb o)
    (hgood : ∀ j < m, Good (o, j) (S j)) (hgood' : ∀ j < n, Good (o, m + j) (Tg j))
    (hbot : ∀ x, Good x SiteColour.bot) :
    PaintOK T code act inProgram outP X ws passes y Good ρ e vb o S Tg := by
  classical
  let F : ℕ × ℕ → SiteColour := fun x =>
    if x.2 < m then S x.2 else if x.2 < m + n then Tg (x.2 - m) else SiteColour.bot
  have fS : ∀ j < m, F (o, j) = S j := fun j hj => by simp [F, hj]
  have fT : ∀ j < n, F (o, m + j) = Tg j := fun j hj => by
    simp [F, show ¬ m + j < m by omega, show m + j < m + n by omega]
  refine ⟨F, ⟨fun j x hx => ?_, fun j x hx => ?_, hin F fS fT⟩, fun x h1 h2 => ?_⟩
  · rw [htgt] at hx
    split at hx
    · cases hx; exact fT j (by assumption)
    · cases hx
  · rw [hsrc] at hx
    split at hx
    · cases hx; rw [hmv, movesPerm, SiteColour.push_one]; exact fS j (by assumption)
    · cases hx
  · rw [hlc] at h2
    obtain ⟨x1, x2⟩ := x
    obtain rfl : x1 = o := by simp only at h1 h2; omega
    by_cases a : x2 < m
    · simp only [F, a, ↓reduceIte]; exact hgood x2 a
    · by_cases b : x2 < m + n
      · simp only [F, a, b, ↓reduceIte]
        have := hgood' (x2 - m) (by omega)
        rwa [show m + (x2 - m) = x2 by omega] at this
      · simp only [F, a, b, ↓reduceIte]; exact hbot _

/-- **An occurrence takes any colours.** -/
theorem paintOK_occ {ρ : H} {k : Fin R₀.signature.coupons} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (hgood : ∀ j < (R₀.signature.input k).length, Good (o, j) (S j))
    (hgood' : ∀ j < (R₀.signature.output k).length, Good (o, (R₀.signature.input k).length + j) (Tg j))
    (hbot : ∀ x, Good x SiteColour.bot) :
    PaintOK T code act inProgram outP X ws passes y Good ρ (.occ k) vb o S Tg :=
  paintOK_leaf (fun j => by simp only [runSrc]; exact paintLetters_fst _ _ _ j)
    (fun j => by simp only [runTgt]; exact paintRange_fst _ _ _ j) (fun j => rfl) rfl (fun _ _ _ => trivial)
    hgood hgood' hbot

/-- **A table passes the colours of the letters it passes.** -/
theorem paintOK_table {ρ : H} {l : ℕ} {s t : ℕ × Bool} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (hpass : ∀ j < (portWordAt ws t).length, passes l s t j →
      tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        Tg j = S (tableCont ws s (portWordAt ws s).length j))
    (hgood : ∀ j < (portWordAt ws s).length, Good (o, j) (S j))
    (hgood' : ∀ j < (portWordAt ws t).length, Good (o, (portWordAt ws s).length + j) (Tg j))
    (hbot : ∀ x, Good x SiteColour.bot) :
    PaintOK T code act inProgram outP X ws passes y Good ρ (.table l s t) vb o S Tg :=
  paintOK_leaf (fun j => by simp only [runSrc]; exact paintLetters_fst _ _ _ j)
    (fun j => by simp only [runTgt]; exact paintRange_fst _ _ _ j) (fun j => rfl) rfl
    (fun F fS fT j hj hp => by
      obtain ⟨h1, h2⟩ := hpass j hj hp
      rw [fT j hj, fS _ h1, h2])
    hgood hgood' hbot

/-- **A reader passes its colour.** -/
theorem paintOK_read {ρ : H} {a : Fin R₀.letters} {vb o : ℕ} {S Tg : ℕ → SiteColour} (hST : Tg 0 = S 0)
    (hgood : Good (o, 0) (S 0)) (hgood' : Good (o, 1) (Tg 0)) (hbot : ∀ x, Good x SiteColour.bot) :
    PaintOK T code act inProgram outP X ws passes y Good ρ (.read a) vb o S Tg :=
  paintOK_leaf (m := 1) (n := 1) (fun j => by simp only [runSrc]; exact paintLetters_fst _ _ _ j)
    (fun j => by cases j <;> simp [runTgt]) (fun j => rfl) rfl
    (fun F fS fT => by
      show F (o, 0) = F (o, 1)
      rw [fS 0 (by omega), ← hST, ← fT 0 (by omega)])
    (fun j hj => by obtain rfl : j = 0 := by omega
                    exact hgood)
    (fun j hj => by obtain rfl : j = 0 := by omega
                    exact hgood') hbot

/-- **A selection takes any colours, a single selection passes its colour.** -/
theorem paintOK_select {ρ : H} {ls : List (Fin R₀.letters)} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (hST : ls.length = 1 → Tg 0 = S 0)
    (hgood : ∀ j < ls.length, Good (o, j) (S j)) (hgood' : ∀ j < ls.length, Good (o, ls.length + j) (Tg j))
    (hbot : ∀ x, Good x SiteColour.bot) :
    PaintOK T code act inProgram outP X ws passes y Good ρ (.select ls) vb o S Tg :=
  paintOK_leaf (fun j => by simp only [runSrc]; exact paintLetters_fst _ _ _ j)
    (fun j => by simp only [runTgt]; exact paintRange_fst _ _ _ j) (fun j => rfl) rfl
    (fun F fS fT hl => by
      have := fT 0 (by omega)
      rw [hl] at this
      rw [fS 0 (by omega), this, hST hl])
    hgood hgood' hbot

/-- **An identity has equal colours at its two ends.** -/
theorem paintOK_identity {ρ : H} {w : ℕ × Bool} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (hST : ∀ j < (portWordAt ws w).length, Tg j = S j) (hgood : ∀ j < (portWordAt ws w).length, Good (o, j) (S j))
    (hbot : ∀ x, Good x SiteColour.bot) :
    PaintOK T code act inProgram outP X ws passes y Good ρ (.identity w) vb o S Tg := by
  classical
  let F : ℕ × ℕ → SiteColour := fun x => if x.2 < (portWordAt ws w).length then S x.2 else SiteColour.bot
  refine ⟨F, ⟨fun j x hx => ?_, fun j x hx => ?_, trivial⟩, fun x h1 h2 => ?_⟩
  · simp only [runTgt] at hx
    rw [paintLetters_fst] at hx
    split at hx
    · cases hx; simp only [F]; rw [if_pos (by assumption), hST j (by assumption)]
    · cases hx
  · simp only [runSrc] at hx
    rw [paintLetters_fst] at hx
    split at hx
    · cases hx; simp only [F, srcMoves, movesPerm, SiteColour.push_one]; rw [if_pos (by assumption)]
    · cases hx
  · simp only [F]
    split
    · rename_i h
      simp only [leafCount] at h2
      obtain ⟨x1, x2⟩ := x
      obtain rfl : x1 = o := by simp only at h1 h2; omega
      exact hgood _ h
    · exact hbot _

theorem paintLetters_length (o m : ℕ) (b : Bool) : (lettersAt o m b).length = m := by simp [lettersAt]

theorem paintLettersRev_fst (o m : ℕ) (b : Bool) (i : ℕ) :
    (((lettersAt o m b).reverse)[i]?).map Prod.fst = if i < m then some (o, m - 1 - i) else none := by
  by_cases h : i < m
  · rw [List.getElem?_reverse (by rw [paintLetters_length]; exact h), paintLetters_fst, paintLetters_length,
      if_pos (by omega), if_pos h]
  · rw [if_neg h, List.getElem?_eq_none (by rw [List.length_reverse, paintLetters_length]; omega)]
    rfl

theorem paintAppend_fst {l₁ l₂ : List ((ℕ × ℕ) × Bool)} {m : ℕ} (hl : l₁.length = m) (j : ℕ) :
    ((l₁ ++ l₂)[j]?).map Prod.fst = if j < m then (l₁[j]?).map Prod.fst else (l₂[j - m]?).map Prod.fst := by
  split
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), hl]

/-- **A cup has the colours `U ++ reverse U` at its target.** -/
theorem paintOK_cup {ρ : H} {w : ℕ × Bool} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (hT : ∀ i < (portWordAt ws w).length, Tg ((portWordAt ws w).length + i) = Tg ((portWordAt ws w).length - 1 - i))
    (hgood : ∀ j < (portWordAt ws w).length, Good (o, j) (Tg j)) (hbot : ∀ x, Good x SiteColour.bot) :
    PaintOK T code act inProgram outP X ws passes y Good ρ (.cup w) vb o S Tg := by
  classical
  let F : ℕ × ℕ → SiteColour := fun x => if x.2 < (portWordAt ws w).length then Tg x.2 else SiteColour.bot
  refine ⟨F, ⟨fun j x hx => ?_, fun j x hx => ?_, trivial⟩, fun x h1 h2 => ?_⟩
  · simp only [runTgt] at hx
    rw [paintAppend_fst (paintLetters_length _ _ _)] at hx
    split at hx
    · rw [paintLetters_fst, if_pos (by assumption)] at hx
      cases hx; simp only [F]; rw [if_pos (by assumption)]
    · rw [paintLettersRev_fst] at hx
      split at hx
      · cases hx
        simp only [F]
        rw [if_pos (by omega)]
        have := hT (j - (portWordAt ws w).length) (by assumption)
        rw [show (portWordAt ws w).length + (j - (portWordAt ws w).length) = j by omega] at this
        exact this.symm
      · cases hx
  · simp [runSrc] at hx
  · simp only [F]
    split
    · rename_i h
      simp only [leafCount] at h2
      obtain ⟨x1, x2⟩ := x
      obtain rfl : x1 = o := by simp only at h1 h2; omega
      exact hgood _ h
    · exact hbot _

/-- **A cap has the colours `reverse U ++ U` entering its source.** -/
theorem paintOK_cap {ρ : H} {w : ℕ × Bool} {vb o : ℕ} {S Tg : ℕ → SiteColour}
    (hS : ∀ i < (portWordAt ws w).length, S i = S ((portWordAt ws w).length + ((portWordAt ws w).length - 1 - i)))
    (hgood : ∀ j < (portWordAt ws w).length, Good (o, j) (S ((portWordAt ws w).length + j)))
    (hbot : ∀ x, Good x SiteColour.bot) :
    PaintOK T code act inProgram outP X ws passes y Good ρ (.cap w) vb o S Tg := by
  classical
  let F : ℕ × ℕ → SiteColour := fun x =>
    if x.2 < (portWordAt ws w).length then S ((portWordAt ws w).length + x.2) else SiteColour.bot
  refine ⟨F, ⟨fun j x hx => ?_, fun j x hx => ?_, trivial⟩, fun x h1 h2 => ?_⟩
  · simp [runTgt] at hx
  · simp only [runSrc] at hx
    simp only [srcMoves, movesPerm, SiteColour.push_one]
    rw [paintAppend_fst (by rw [List.length_reverse, paintLetters_length])] at hx
    split at hx
    · rw [paintLettersRev_fst, if_pos (by assumption)] at hx
      cases hx; simp only [F]; rw [if_pos (by omega)]
      exact (hS j (by assumption)).symm
    · rw [paintLetters_fst] at hx
      split at hx
      · cases hx; simp only [F]; rw [if_pos (by assumption)]
        congr 1; omega
      · cases hx
  · simp only [F]
    split
    · rename_i h
      simp only [leafCount] at h2
      obtain ⟨x1, x2⟩ := x
      obtain rfl : x1 = o := by simp only at h1 h2; omega
      exact hgood _ h
    · exact hbot _

end Rules

end SymPlGH.Paper.Section14Record
