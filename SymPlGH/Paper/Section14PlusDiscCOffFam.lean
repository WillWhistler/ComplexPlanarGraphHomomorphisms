module

public import SymPlGH.Paper.Section14PlusDiscCOffFold
public import SymPlGH.Paper.Section14PlusDiscFamilyTokens

/-!
# The tokens of the discs of the family at their positions (proof of Lemma 14.36)

The tokens of a symbolic disc, read right to left on a stack, leave the discs of its family at their positions, each
by its first token (`coFamStep`, `coFam_disc`): the first token of a disc carries its construction, its strings and its
part. Every stack of the fold has at most as many entries and frames as tokens read, positions of at most four steps
per token, and tokens of the input, so the fold is a program (`coFamP`, `coFamP_run`); the token at a position is read
off it (`coTokAtP`).

* `coFamStep`, `famToks`, `coFam_disc`: **the fold leaves the discs of the family at their positions**;
* `Disc.family_sub_term`: the part of the term at the position of a disc of the family is its term;
* `family_rel`: the families of a symbolic disc and of the disc it spells are related at the same positions;
* `coFamP`, `coTokAtP`: the fold and the token at a position, as programs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct (WordProgram)

/-! ## The fold -/

section Fold

variable {P : PlusData}

/-- The entries of a frame moved to a part at the steps `ps`. -/
def famPre (ps : List Step) (l : List (List Step × DTok P)) : List (List Step × DTok P) :=
  l.map fun e => (ps ++ e.1, e.2)

/-- **One token on the stack of the discs of the family.** -/
def coFamStep (s : List (List (List Step × DTok P))) (t : DTok P) : List (List (List Step × DTok P)) :=
  let F := s.headD []
  let G := s.tail.headD []
  if t.1 = 0 then (([], t) :: F) :: s.tail
  else if t.1 = 1 then (([], t) :: famPre [.compR] G) :: s.tail.tail
  else if t.1 = 2 then (([], t) :: famPre [.compR, .compR, .tens_r, .tens_l] G) :: s.tail.tail
  else if t.1 = 3 then [([], t)] :: s
  else if t.1 = 4 then (([], t) :: famPre [.compL] F) :: s.tail
  else if t.1 = 5 then (([], t) :: famPre [.compR, .tens_l] F) :: s.tail
  else if t.1 = 6 then [] :: s
  else if t.1 = 7 then (famPre [.tens_l] F ++ famPre [.tens_r] G) :: s.tail.tail
  else if t.1 = 8 then famPre [.tens_r] F :: s.tail
  else if t.1 = 9 ∨ t.1 = 10 then [] :: s
  else if t.1 = 11 ∨ t.1 = 12 then [] :: s.tail.tail
  else s

/-- A token with no data. -/
def dtokNil : DTok P := (0, [], none, [], 0)

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The discs of the family at their positions, each by its first token.** -/
def famToks (l : List (SDisc P × List Step)) : List (List Step × DTok P) :=
  l.map fun e => (e.2, (Disc.stoks Cat ws e.1).headD dtokNil)

theorem famToks_map_pre (ps : List Step) (l : List (SDisc P × List Step)) :
    famToks Cat ws (l.map fun e => (e.1, ps ++ e.2)) = famPre ps (famToks Cat ws l) := by
  simp [famToks, famPre, Function.comp_def]

private theorem famFold_cons (a : DTok P) (ts : List (DTok P)) (s : List (List (List Step × DTok P))) :
    (a :: ts).reverse.foldl coFamStep s = coFamStep (ts.reverse.foldl coFamStep s) a := by
  rw [List.reverse_cons, List.foldl_append]; rfl

private theorem famFold_append (ts us : List (DTok P)) (s : List (List (List Step × DTok P))) :
    (ts ++ us).reverse.foldl coFamStep s = ts.reverse.foldl coFamStep (us.reverse.foldl coFamStep s) := by
  rw [List.reverse_append, List.foldl_append]

/-- A composite has no discs: its tokens leave one empty frame. -/
theorem coFam_term : ∀ (l : STerm P) (s : List (List (List Step × DTok P))),
    (Term.stoks l).reverse.foldl coFamStep s = [] :: s
  | .atom _, s => by simp [Term.stoks, coFamStep]
  | .ident _, s => by simp [Term.stoks, coFamStep]
  | .comp f g, s => by
      rw [Term.stoks, famFold_cons, famFold_append, coFam_term g, coFam_term f]
      simp [coFamStep]
  | .tensor f g, s => by
      rw [Term.stoks, famFold_cons, famFold_append, coFam_term g, coFam_term f]
      simp [coFamStep]

private theorem stoks_head_local_none (p : List SItem) (b : SBody P) :
    (Disc.stoks Cat ws (.local p none b)).headD dtokNil = (0, [p], none, [], sBodyFrontLen Cat ws b) := by
  rw [Disc.stoks]; rfl

mutual
/-- **The tokens of a disc leave the discs of its family at their positions.** -/
theorem coFam_disc : ∀ (d : SDisc P) (s : List (List (List Step × DTok P))),
    (Disc.stoks Cat ws d).reverse.foldl coFamStep s = famToks Cat ws d.family :: s
  | .local p none b, s => by
      rw [Disc.stoks, famFold_cons, coFam_body b s]
      simp only [Disc.family]
      simp [coFamStep, famToks, Disc.stoks]
  | .local p (some l) b, s => by
      rw [Disc.stoks, famFold_cons, famFold_append, coFam_body b s, coFam_term]
      simp only [Disc.family]
      simp only [coFamStep]
      simp [famToks, Disc.stoks, famPre]
  | .wrap p X chi d, s => by
      rw [Disc.stoks, famFold_cons, famFold_append, coFam_disc d s, coFam_term]
      simp only [Disc.family]
      simp only [coFamStep]
      simp [famToks, Disc.stoks, famPre]
  | .bend X, s => by
      rw [Disc.stoks]
      simp only [Disc.family]
      simp [coFamStep, famToks, Disc.stoks]
  | .pairing d L Y R a, s => by
      rw [Disc.stoks, famFold_cons, coFam_disc d s]
      simp only [Disc.family]
      simp only [coFamStep]
      simp [famToks, Disc.stoks, famPre]
  | .bendFront p d X, s => by
      rw [Disc.stoks, famFold_cons, coFam_disc d s]
      simp only [Disc.family]
      simp only [coFamStep]
      simp [famToks, Disc.stoks, famPre]

/-- The tokens of a construction (C1) leave the discs of its family at their positions. -/
theorem coFam_body : ∀ (b : SBody P) (s : List (List (List Step × DTok P))),
    (Body.stoks Cat ws b).reverse.foldl coFamStep s = famToks Cat ws b.family :: s
  | .nil, s => by simp [Body.stoks, coFamStep, famToks]; rfl
  | .disc d r, s => by
      rw [Body.stoks, famFold_cons, famFold_append, coFam_body r s, coFam_disc d]
      simp only [Body.family]
      simp only [coFamStep]
      simp [famToks, famPre, Function.comp_def]
  | .leg w r, s => by
      rw [Body.stoks, famFold_cons, coFam_body r s]
      simp only [Body.family]
      simp only [coFamStep]
      simp [famToks, famPre, Function.comp_def]
end

end Fold

/-! ## The families and the terms -/

section Family

variable {W A : Type} (K : Kinds W A)

private theorem coSub_nil (t : Term W A) : t.sub [] = some t := by cases t <;> rfl

mutual
/-- **The part of the term at the position of a disc of the family is its term.** -/
theorem Disc.family_sub_term : ∀ (Δ : Disc W A), ∀ e ∈ Δ.family, (Δ.term K).sub e.2 = some (e.1.term K)
  | .local p none b, e, he => by
      simp only [Disc.family] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact coSub_nil _
      · exact Body.family_sub_term b e he
  | .local p (some l) b, e, he => by
      simp only [Disc.family] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact coSub_nil _
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact Body.family_sub_term b e' he'
  | .wrap p X chi d, e, he => by
      simp only [Disc.family] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact coSub_nil _
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact Disc.family_sub_term d e' he'
  | .bend X, e, he => by
      simp only [Disc.family] at he
      rcases List.mem_singleton.mp he with rfl
      exact coSub_nil _
  | .pairing d L Y R a, e, he => by
      simp only [Disc.family] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact coSub_nil _
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact Disc.family_sub_term d e' he'
  | .bendFront p d X, e, he => by
      simp only [Disc.family] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact coSub_nil _
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact Disc.family_sub_term d e' he'

/-- The part of the term of a construction (C1) at the position of a disc of its family is its term. -/
theorem Body.family_sub_term : ∀ (b : Body W A), ∀ e ∈ b.family, (b.term K).sub e.2 = some (e.1.term K)
  | .nil, e, he => by simp [Body.family] at he
  | .disc d r, e, he => by
      simp only [Body.family] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact Disc.family_sub_term d e' he'
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact Body.family_sub_term r e' he'
  | .leg w r, e, he => by
      simp only [Body.family] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact Body.family_sub_term r e' he'
end

variable {W' A' : Type} {sp : List W → List W'} {RA RL : A → A' → Prop}

private theorem forall₂_map_pre {R : Disc W A → Disc W' A' → Prop} (ps : List Step) :
    ∀ {l : List (Disc W A × List Step)} {l' : List (Disc W' A' × List Step)},
      List.Forall₂ (fun a b => a.2 = b.2 ∧ R a.1 b.1) l l' →
      List.Forall₂ (fun a b => a.2 = b.2 ∧ R a.1 b.1) (l.map fun e => (e.1, ps ++ e.2))
        (l'.map fun e => (e.1, ps ++ e.2))
  | [], [], _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h t => List.Forall₂.cons ⟨congrArg (ps ++ ·) h.1, h.2⟩ (forall₂_map_pre ps t)

mutual
/-- **The families of related discs are related at the same positions.** -/
theorem family_rel : ∀ (d : Disc W A) (d' : Disc W' A'), DiscRel sp RA RL d d' →
    List.Forall₂ (fun a b => a.2 = b.2 ∧ DiscRel sp RA RL a.1 b.1) d.family d'.family
  | .local _ none b, .local _ none b', h => by
      simp only [Disc.family]
      exact List.Forall₂.cons ⟨rfl, h⟩ (body_family_rel b b' h.2)
  | .local _ (some _) b, .local _ (some _) b', h => by
      simp only [Disc.family]
      exact List.Forall₂.cons ⟨rfl, h⟩ (forall₂_map_pre [Step.compR] (body_family_rel b b' h.2.2))
  | .wrap _ _ _ d, .wrap _ _ _ d', h => by
      simp only [Disc.family]
      exact List.Forall₂.cons ⟨rfl, h⟩ (forall₂_map_pre _ (family_rel d d' h.2.2.2))
  | .bend _, .bend _, h => by
      simp only [Disc.family]
      exact List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil
  | .pairing d _ _ _ _, .pairing d' _ _ _ _, h => by
      simp only [Disc.family]
      exact List.Forall₂.cons ⟨rfl, h⟩ (forall₂_map_pre [Step.compL] (family_rel d d' h.1))
  | .bendFront _ d _, .bendFront _ d' _, h => by
      simp only [Disc.family]
      exact List.Forall₂.cons ⟨rfl, h⟩ (forall₂_map_pre [Step.compR, Step.tens_l] (family_rel d d' h.2.1))
  | .local _ none _, .local _ (some _) _, h => h.elim
  | .local _ (some _) _, .local _ none _, h => h.elim
  | .local _ _ _, .wrap _ _ _ _, h => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bend _, h => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .pairing _ _ _ _ _, h => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bendFront _ _ _, h => by cases ‹Option _› <;> exact h.elim
  | .wrap _ _ _ _, .local _ _ _, h => by cases h
  | .wrap _ _ _ _, .bend _, h => h.elim
  | .wrap _ _ _ _, .pairing _ _ _ _ _, h => h.elim
  | .wrap _ _ _ _, .bendFront _ _ _, h => h.elim
  | .bend _, .local _ _ _, h => by cases h
  | .bend _, .wrap _ _ _ _, h => h.elim
  | .bend _, .pairing _ _ _ _ _, h => h.elim
  | .bend _, .bendFront _ _ _, h => h.elim
  | .pairing _ _ _ _ _, .local _ _ _, h => by cases h
  | .pairing _ _ _ _ _, .wrap _ _ _ _, h => h.elim
  | .pairing _ _ _ _ _, .bend _, h => h.elim
  | .pairing _ _ _ _ _, .bendFront _ _ _, h => h.elim
  | .bendFront _ _ _, .local _ _ _, h => by cases h
  | .bendFront _ _ _, .wrap _ _ _ _, h => h.elim
  | .bendFront _ _ _, .bend _, h => h.elim
  | .bendFront _ _ _, .pairing _ _ _ _ _, h => h.elim

/-- The families of related constructions (C1) are related at the same positions. -/
theorem body_family_rel : ∀ (b : Body W A) (b' : Body W' A'), BodyRel sp RA RL b b' →
    List.Forall₂ (fun a c => a.2 = c.2 ∧ DiscRel sp RA RL a.1 c.1) b.family b'.family
  | .nil, .nil, _ => List.Forall₂.nil
  | .disc d r, .disc d' r', h => by
      simp only [Body.family]
      exact List.rel_append (forall₂_map_pre [Step.tens_l] (family_rel d d' h.1))
        (forall₂_map_pre [Step.tens_r] (body_family_rel r r' h.2))
  | .leg _ r, .leg _ r', h => by
      simp only [Body.family]
      exact forall₂_map_pre [Step.tens_r] (body_family_rel r r' h.2)
  | .nil, .disc _ _, h => h.elim
  | .nil, .leg _ _, h => h.elim
  | .disc _ _, .nil, h => h.elim
  | .disc _ _, .leg _ _, h => h.elim
  | .leg _ _, .nil, h => h.elim
  | .leg _ _, .disc _ _, h => h.elim
end

end Family

end SymPlGH.Paper.Section14Record
