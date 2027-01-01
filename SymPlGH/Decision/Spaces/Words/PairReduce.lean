module

public import SymPlGH.Decision.Spaces.Words.Passage

/-!
# The pair criterion: reduction to finitely many remainders

Lemma 43.6, the pair criterion: a product is reordered into powers, and each power is reduced by the pair
relation, moving the central letters to the right, so that at most one `P` of each kind remains, in a fixed
order. Here the central letters are moved to the left. Given unitary reorderings of the
letters `P`, isometries `(P) : P P → Z_P P` and unitary half-braidings of the
central objects, every word in the letters `P` embeds isometrically into a
word in the central objects followed by a strictly increasing word in the
letters (`exists_reduction`). The strictly increasing words form the finite
list of remainders of Lemma 43.6.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A map whose adjoint is a left inverse. -/
def IsIsometry (d : MonoidalDagger C) {X Y : C} (f : X ⟶ Y) : Prop := f ≫ d.adjoint f = 𝟙 X

/-- Isometries are closed under composition. -/
theorem IsIsometry.comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsIsometry d f)
    (hg : IsIsometry d g) : IsIsometry d (f ≫ g) := by
  unfold IsIsometry at *
  rw [d.adjoint_comp, Category.assoc, ← Category.assoc g, hg, Category.id_comp, hf]

/-- Unitaries are isometries. -/
theorem IsIsometry.of_unitary {X Y : C} {f : X ⟶ Y} (hf : IsUnitary d f) : IsIsometry d f := hf.1

/-- Isometries are closed under left whiskering. -/
theorem IsIsometry.whiskerLeft (W : C) {X Y : C} {f : X ⟶ Y} (hf : IsIsometry d f) :
    IsIsometry d (W ◁ f) := by
  unfold IsIsometry at *
  rw [d.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, hf,
    MonoidalCategory.whiskerLeft_id]

/-- Isometries are closed under right whiskering. -/
theorem IsIsometry.whiskerRight {X Y : C} {f : X ⟶ Y} (hf : IsIsometry d f) (W : C) :
    IsIsometry d (f ▷ W) := by
  unfold IsIsometry at *
  rw [d.adjoint_whiskerRight, ← MonoidalCategory.comp_whiskerRight, hf,
    MonoidalCategory.id_whiskerRight]

/-- The product of a list of objects, nested to the right. -/
@[reducible] def listObj {Ltr : Type} (F : Ltr → C) : List Ltr → C
  | [] => 𝟙_ C
  | p :: w => F p ⊗ listObj F w

variable {Ltr : Type} [LinearOrder Ltr]

/-- The data of the pair criterion: letters `P`, central objects `Z_P`, the
isometries `(P)`, unitary reorderings and unitary half-braidings. -/
structure PairData (d : MonoidalDagger C) (Pc Zc : Ltr → C) : Prop where
  J : ∀ p, ∃ j : Pc p ⊗ Pc p ⟶ Zc p ⊗ Pc p, IsIsometry d j
  swap : ∀ p q, ∃ s : Pc p ⊗ Pc q ⟶ Pc q ⊗ Pc p, IsUnitary d s
  half : ∀ z p, ∃ h : Zc z ⊗ Pc p ⟶ Pc p ⊗ Zc z, IsUnitary d h

variable {Pc Zc : Ltr → C}

/-- Move a letter `P` to the right of a central word. -/
theorem exists_moveP (hD : PairData d Pc Zc) (q : Ltr) :
    ∀ zs : List Ltr, ∃ f : Pc q ⊗ listObj Zc zs ⟶ listObj Zc zs ⊗ Pc q, IsIsometry d f
  | [] => ⟨(ρ_ _).hom ≫ (λ_ _).inv, IsIsometry.comp
      (LetterPassages.isUnitary_rightUnitor_hom _).1 (LetterPassages.isUnitary_leftUnitor_inv _).1⟩
  | z :: zs => by
    obtain ⟨f, hf⟩ := exists_moveP hD q zs
    obtain ⟨h, hh⟩ := hD.half z q
    refine ⟨(α_ _ _ _).inv ≫ d.adjoint h ▷ _ ≫ (α_ _ _ _).hom ≫ Zc z ◁ f ≫ (α_ _ _ _).inv, ?_⟩
    have hh' : IsIsometry d (d.adjoint h) := by
      unfold IsIsometry; rw [d.adjoint_adjoint]; exact hh.2
    exact ((LetterPassages.isUnitary_assoc_inv _ _ _).1 |> fun a => IsIsometry.comp a
      (IsIsometry.comp (hh'.whiskerRight _) (IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1
        (IsIsometry.comp (hf.whiskerLeft _) (LetterPassages.isUnitary_assoc_inv _ _ _).1))))

/-- Join two central words. -/
theorem exists_joinZ : ∀ (zs zs' : List Ltr) (X : C),
    ∃ f : listObj Zc zs ⊗ (listObj Zc zs' ⊗ X) ⟶ listObj Zc (zs ++ zs') ⊗ X, IsIsometry d f
  | [], zs', X => ⟨(λ_ _).hom, (LetterPassages.isUnitary_leftUnitor_hom _).1⟩
  | z :: zs, zs', X => by
    obtain ⟨f, hf⟩ := exists_joinZ zs zs' X
    exact ⟨(α_ _ _ _).hom ≫ Zc z ◁ f ≫ (α_ _ _ _).inv, IsIsometry.comp
      (LetterPassages.isUnitary_assoc_hom _ _ _).1 (IsIsometry.comp (hf.whiskerLeft _)
        (LetterPassages.isUnitary_assoc_inv _ _ _).1)⟩

/-- **Inserting a letter into an increasing word**, with the number of emitted central letters: at most
one. -/
theorem exists_insertL (hD : PairData d Pc Zc) (p : Ltr) : ∀ (S : List Ltr), S.Pairwise (· < ·) →
    ∃ (zs S' : List Ltr) (f : Pc p ⊗ listObj Pc S ⟶ listObj Zc zs ⊗ listObj Pc S'),
      IsIsometry d f ∧ S'.Pairwise (· < ·) ∧ (∀ x ∈ S', x ∈ S ∨ x = p) ∧ zs.length ≤ 1
  | [], _ => ⟨[], [p], (λ_ _).inv, (LetterPassages.isUnitary_leftUnitor_inv _).1,
      List.pairwise_singleton _ p, by simp, by simp⟩
  | q :: rest, hS => by
    rcases lt_trichotomy p q with h | rfl | h
    · refine ⟨[], p :: q :: rest, (λ_ _).inv, (LetterPassages.isUnitary_leftUnitor_inv _).1, ?_, ?_, by simp⟩
      · refine List.Pairwise.cons ?_ hS
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h
        · exact h.trans (List.rel_of_pairwise_cons hS hb)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr rfl
        · exact Or.inl hx
    · obtain ⟨j, hj⟩ := hD.J p
      refine ⟨[p], p :: rest, (α_ _ _ _).inv ≫ j ▷ _ ≫ (α_ _ _ _).hom ≫ (ρ_ _).inv ▷ _, ?_, hS,
        fun x hx => Or.inl hx, by simp⟩
      exact IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1 (IsIsometry.comp
        (hj.whiskerRight _) (IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1
          (IsIsometry.whiskerRight (show IsIsometry d (ρ_ _).inv from (LetterPassages.isUnitary_rightUnitor_inv _).1) _)))
    · obtain ⟨s, hs⟩ := hD.swap p q
      obtain ⟨zs, S', g, hg, hS', hmem, hzs⟩ := exists_insertL hD p rest (List.Pairwise.of_cons hS)
      obtain ⟨m, hm⟩ := exists_moveP hD q zs
      refine ⟨zs, q :: S', (α_ _ _ _).inv ≫ s ▷ _ ≫ (α_ _ _ _).hom ≫ Pc q ◁ g ≫ (α_ _ _ _).inv ≫
        m ▷ _ ≫ (α_ _ _ _).hom, ?_, ?_, ?_, hzs⟩
      · exact IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1 (IsIsometry.comp
          (hs.1 |> fun a => (show IsIsometry d s from a).whiskerRight _)
          (IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1 (IsIsometry.comp
            (hg.whiskerLeft _) (IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1
              (IsIsometry.comp (hm.whiskerRight _) (LetterPassages.isUnitary_assoc_hom _ _ _).1)))))
      · refine List.Pairwise.cons ?_ hS'
        intro b hb
        rcases hmem b hb with hb | rfl
        · exact List.rel_of_pairwise_cons hS hb
        · exact h
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl (List.mem_cons_self)
        · rcases hmem x hx with hx | rfl
          · exact Or.inl (List.mem_cons_of_mem _ hx)
          · exact Or.inr rfl

/-- `exists_reduction` with the number of emitted central letters: at most the length of the word
(Section 44). -/
theorem exists_reductionL (hD : PairData d Pc Zc) : ∀ w : List Ltr,
    ∃ (zs S : List Ltr) (f : listObj Pc w ⟶ listObj Zc zs ⊗ listObj Pc S),
      IsIsometry d f ∧ S.Pairwise (· < ·) ∧ zs.length ≤ w.length
  | [] => ⟨[], [], (λ_ _).inv, (LetterPassages.isUnitary_leftUnitor_inv _).1, List.Pairwise.nil, le_rfl⟩
  | p :: w => by
    obtain ⟨zs, S, f, hf, hS, hl⟩ := exists_reductionL hD w
    obtain ⟨m, hm⟩ := exists_moveP hD p zs
    obtain ⟨zs', S', g, hg, hS', -, hl'⟩ := exists_insertL hD p S hS
    obtain ⟨k, hk⟩ := exists_joinZ (Zc := Zc) (d := d) zs zs' (listObj Pc S')
    refine ⟨zs ++ zs', S', Pc p ◁ f ≫ (α_ _ _ _).inv ≫ m ▷ _ ≫ (α_ _ _ _).hom ≫
      listObj Zc zs ◁ g ≫ k, ?_, hS', by simp only [List.length_append, List.length_cons]; omega⟩
    exact IsIsometry.comp (hf.whiskerLeft _) (IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1
      (IsIsometry.comp (hm.whiskerRight _) (IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1
        (IsIsometry.comp (hg.whiskerLeft _) hk))))

/-- **The remainder hypothesis from the isometry of the pair criterion** (Lemma 43.6, the pair criterion):
every word in the letters `P` embeds isometrically into a central word
followed by a strictly increasing word in the letters. -/
theorem exists_reduction (hD : PairData d Pc Zc) (w : List Ltr) :
    ∃ (zs S : List Ltr) (f : listObj Pc w ⟶ listObj Zc zs ⊗ listObj Pc S),
      IsIsometry d f ∧ S.Pairwise (· < ·) := by
  obtain ⟨zs, S, f, hf, hS, -⟩ := exists_reductionL hD w
  exact ⟨zs, S, f, hf, hS⟩

end SymPlGH.Decision.Spaces.Words
