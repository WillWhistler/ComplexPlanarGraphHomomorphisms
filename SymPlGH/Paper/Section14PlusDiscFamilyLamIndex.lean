module

public import SymPlGH.Paper.Section14PlusDiscFamilyTakeTree

/-!
# The discs of the family in the order of their tokens (Lemma 14.36)

The family of a disc lists a disc before the discs inside it, in the order of their first tokens in the prefix tokens
of the disc; the first tokens of discs are exactly the tokens with a tag at most `5`. So the tokens from the disc
number `t` of the family on start with the tokens of that disc (`nds_disc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct

variable {P : PlusData}

/-- Whether a token is the first token of a disc. -/
def isDiscTok (t : DTok P) : Bool := decide (t.1 ≤ 5)

/-- **The tokens from the first token of the disc number `t` on.** -/
def nds : List (DTok P) → ℕ → List (DTok P)
  | [], _ => []
  | x :: xs, t => if isDiscTok x then (if t = 0 then x :: xs else nds xs (t - 1)) else nds xs t

theorem nds_append : ∀ (xs ys : List (DTok P)) (t : ℕ),
    nds (xs ++ ys) t = if t < xs.countP isDiscTok then nds xs t ++ ys else nds ys (t - xs.countP isDiscTok)
  | [], ys, t => by simp [nds]
  | x :: xs, ys, t => by
      by_cases hx : isDiscTok x = true
      · cases t with
        | zero => simp [nds, hx]
        | succ t =>
            simp only [List.cons_append, nds, hx, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel,
              List.countP_cons]
            rw [nds_append xs ys t]
            by_cases h2 : t < xs.countP isDiscTok
            · rw [if_pos h2, if_pos (by omega)]
            · rw [if_neg h2, if_neg (by omega)]
              congr 1; omega
      · simp only [List.cons_append, nds, hx, Bool.false_eq_true, ↓reduceIte, List.countP_cons, Nat.add_zero]
        exact nds_append xs ys t

variable (Cat : PlusCatalogue P) (ws : WordProgram)

theorem countP_term : ∀ l : STerm P, (Term.stoks l).countP isDiscTok = 0
  | .atom _ => by simp [Term.stoks, isDiscTok]
  | .ident _ => by simp [Term.stoks, isDiscTok]
  | .comp f g => by simp [Term.stoks, isDiscTok, List.countP_append, countP_term f, countP_term g]
  | .tensor f g => by simp [Term.stoks, isDiscTok, List.countP_append, countP_term f, countP_term g]

mutual
theorem countP_disc : ∀ d : SDisc P, (Disc.stoks Cat ws d).countP isDiscTok = d.family.length
  | .local p none b => by
      simp [Disc.stoks, Disc.family, isDiscTok, countP_body b]
  | .local p (some l) b => by
      simp [Disc.stoks, Disc.family, isDiscTok, List.countP_append, countP_term l, countP_body b]
  | .wrap p X chi d => by
      simp [Disc.stoks, Disc.family, isDiscTok, List.countP_append, countP_term chi, countP_disc d]
  | .bend X => by simp [Disc.stoks, Disc.family, isDiscTok]
  | .pairing d L Y R pp => by simp [Disc.stoks, Disc.family, isDiscTok, countP_disc d]
  | .bendFront q d X => by simp [Disc.stoks, Disc.family, isDiscTok, countP_disc d]

theorem countP_body : ∀ b : SBody P, (Body.stoks Cat ws b).countP isDiscTok = b.family.length
  | .nil => by simp [Body.stoks, Body.family, isDiscTok]
  | .disc d r => by
      simp [Body.stoks, Body.family, isDiscTok, List.countP_append, countP_disc d, countP_body r]
  | .leg w r => by simp [Body.stoks, Body.family, isDiscTok, countP_body r]
end

theorem getElem?_map_fst_shift {α : Type} (l : List (α × List Step)) (f : List Step → List Step) (t : ℕ) :
    ((l.map fun e => (e.1, f e.2)).map Prod.fst)[t]? = (l.map Prod.fst)[t]? := by
  simp [List.map_map, Function.comp_def]

mutual
/-- **The tokens from the disc number `t` of the family on start with the tokens of that disc.** -/
theorem nds_disc : ∀ (d : SDisc P) (rest : List (DTok P)) (t : ℕ) (δ : SDisc P),
    (d.family.map Prod.fst)[t]? = some δ → ∃ rest', nds (Disc.stoks Cat ws d ++ rest) t = Disc.stoks Cat ws δ ++ rest'
  | .local p none b, rest, t, δ, h => by
      cases t with
      | zero =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h; exact ⟨rest, by simp [Disc.stoks, nds, isDiscTok]⟩
      | succ t =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_succ] at h
          obtain ⟨r', hr⟩ := nds_body b rest t δ h
          exact ⟨r', by simp [Disc.stoks, nds, isDiscTok, hr]⟩
  | .local p (some l) b, rest, t, δ, h => by
      cases t with
      | zero =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h; exact ⟨rest, by simp [Disc.stoks, nds, isDiscTok]⟩
      | succ t =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_succ, getElem?_map_fst_shift] at h
          obtain ⟨r', hr⟩ := nds_body b rest t δ h
          refine ⟨r', ?_⟩
          simp only [Disc.stoks, List.cons_append, nds, isDiscTok, decide_eq_true_eq, show (1 : ℕ) ≤ 5 by omega,
            decide_true, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, List.append_assoc]
          rw [nds_append, countP_term]
          simpa using hr
  | .wrap p X chi d, rest, t, δ, h => by
      cases t with
      | zero =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h; exact ⟨rest, by simp [Disc.stoks, nds, isDiscTok]⟩
      | succ t =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_succ, getElem?_map_fst_shift] at h
          obtain ⟨r', hr⟩ := nds_disc d rest t δ h
          refine ⟨r', ?_⟩
          simp only [Disc.stoks, List.cons_append, nds, isDiscTok, decide_eq_true_eq, show (2 : ℕ) ≤ 5 by omega,
            decide_true, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, List.append_assoc]
          rw [nds_append, countP_term]
          simpa using hr
  | .bend X, rest, t, δ, h => by
      cases t with
      | zero =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h; exact ⟨rest, by simp [Disc.stoks, nds, isDiscTok]⟩
      | succ t => simp [Disc.family] at h
  | .pairing d L Y R pp, rest, t, δ, h => by
      cases t with
      | zero =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h; exact ⟨rest, by simp [Disc.stoks, nds, isDiscTok]⟩
      | succ t =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_succ, getElem?_map_fst_shift] at h
          obtain ⟨r', hr⟩ := nds_disc d rest t δ h
          exact ⟨r', by simp [Disc.stoks, nds, isDiscTok, hr]⟩
  | .bendFront q d X, rest, t, δ, h => by
      cases t with
      | zero =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h; exact ⟨rest, by simp [Disc.stoks, nds, isDiscTok]⟩
      | succ t =>
          simp only [Disc.family, List.map_cons, List.getElem?_cons_succ] at h
          rw [getElem?_map_fst_shift _ (fun s => Step.compR :: Step.tens_l :: s)] at h
          obtain ⟨r', hr⟩ := nds_disc d rest t δ h
          exact ⟨r', by simp [Disc.stoks, nds, isDiscTok, hr]⟩

theorem nds_body : ∀ (b : SBody P) (rest : List (DTok P)) (t : ℕ) (δ : SDisc P),
    (b.family.map Prod.fst)[t]? = some δ → ∃ rest', nds (Body.stoks Cat ws b ++ rest) t = Disc.stoks Cat ws δ ++ rest'
  | .nil, rest, t, δ, h => by simp [Body.family] at h
  | .disc d r, rest, t, δ, h => by
      simp only [Body.family, List.map_append, getElem?_map_fst_shift, List.getElem?_append] at h
      simp only [Body.stoks, List.cons_append, nds, isDiscTok, decide_eq_true_eq, show ¬ (7 : ℕ) ≤ 5 by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
      rw [nds_append, countP_disc]
      have hl2 : ((d.family.map fun e => (e.1, Step.tens_l :: e.2)).map Prod.fst).length = d.family.length := by simp
      rw [hl2] at h
      by_cases h1 : t < d.family.length
      · rw [if_pos h1]
        simp only [h1, ↓reduceIte] at h
        obtain ⟨r', hr⟩ := nds_disc d [] t δ h
        refine ⟨r' ++ (Body.stoks Cat ws r ++ rest), ?_⟩
        rw [List.append_nil] at hr
        rw [hr]; simp
      · rw [if_neg h1]
        simp only [h1, ↓reduceIte] at h
        exact nds_body r rest (t - d.family.length) δ h
  | .leg w r, rest, t, δ, h => by
      simp only [Body.family, getElem?_map_fst_shift] at h
      obtain ⟨r', hr⟩ := nds_body r rest t δ h
      exact ⟨r', by simp [Body.stoks, nds, isDiscTok, hr]⟩
end

end SymPlGH.Paper.Section14Record
