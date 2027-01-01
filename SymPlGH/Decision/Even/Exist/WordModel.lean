module

public import SymPlGH.Decision.Even.Exist.Word

/-!
# The listed checks of an even certificate from its word laws

Theorem 42.2 (the finite tests of Lemma 43.2 hold since every transition is native, hence block
scalar by simplicity; there are no symmetric generators needing the universal list of Lemma 43.1),
with Section 43. In the slot model of a shape with the reference `ℂ`, no symmetric letters,
no maps `b` and the coherence queries of `queriesOf`, the word laws give the listed checks
(`listedChecksAt_of_wordLaws`):

* every listed matrix is a reading of the right size (`slotsRead_of_wordLaws`);
* native maps between normal words at names or `R₀` lie in the spaces `H` by Schur's lemma
  (`mem_H_of_natR`), which gives the range tests and the context tests at the reached remainders;
* the encoding words are towers of units, and the coherence diagram listed for every pair of towers that
  the tests use spans the one-dimensional space of maps between them (`spanAt_tower`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even.Cert

/-! ### Words of generators and of encodings -/

section Words

variable {t : Shape}

/-- Without symmetric letters, a nonzero code at most the number of remainders decodes to the
    remainder letter of index `c - 1`. -/
theorem decG0_code (hn : t.nsym = 0) {c : ℕ} (hc : c ≠ 0) (hcr : c ≤ t.nrem) :
    t.decG0 c = some (.inr ⟨c - 1, by omega⟩) := by
  simp only [Shape.decG0, hc, ↓reduceIte, Shape.decG, hn, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  rw [dite_eq_left (by omega)]

/-- Without symmetric letters, the code of the remainder letter of index `c - 1` is `c`. -/
theorem gc_code (hn : t.nsym = 0) {c : ℕ} (hc : c ≠ 0) (hcr : c ≤ t.nrem) :
    t.gc (.inr ⟨c - 1, by omega⟩) = c := by
  simp only [Shape.gc, hn]; omega

/-- Without symmetric letters, the code list of the leaf of a code at most the number of remainders
    is that code. -/
theorem gl'_leafO (hn : t.nsym = 0) {c : ℕ} (hcr : c ≤ t.nrem) : t.gl' (leafO (t.decG0 c)) = [c] := by
  by_cases hc : c = 0
  · subst hc; rfl
  · rw [decG0_code hn hc hcr]
    show [t.gc (.inr ⟨c - 1, _⟩)] = [c]
    rw [gc_code hn hc hcr]

/-- **The codes of the word of a flat code list** with valid codes: the list itself, `[0]` for the empty
list. -/
theorem gl'_canonG (hn : t.nsym = 0) :
    ∀ l : List ℕ, (∀ c ∈ l, c ≤ t.nrem) → t.gl' (t.canonG l) = if l = [] then [0] else l
  | [], _ => rfl
  | [c], h => by
    simp only [Shape.canonG, List.map_cons, List.map_nil, rnest]
    rw [gl'_leafO hn (h c List.mem_cons_self)]; rfl
  | c :: d :: l, h => by
    have ih := gl'_canonG hn (d :: l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [Shape.canonG, List.map_cons, rnest] at ih ⊢
    show t.gl' (leafO (t.decG0 c)) ++ t.gl' (rnest (t.decG0 d :: List.map t.decG0 l)) = _
    rw [gl'_leafO hn (h c List.mem_cons_self), ih]
    simp

/-- The number of remainder letters of a general word. -/
def nlet {Λ κ : Type} : Word (Λ ⊕ κ) → ℕ
  | .empty => 0
  | .letter (.inl _) => 0
  | .letter (.inr _) => 1
  | .tensor U V => nlet U + nlet V

/-- The leaf of a code has one letter exactly when the code names a remainder letter. -/
theorem nlet_leafO (hn : t.nsym = 0) (c : ℕ) :
    nlet (leafO (t.decG0 c)) = if c ≠ 0 ∧ c - 1 < t.nrem then 1 else 0 := by
  by_cases hc : c = 0
  · subst hc; rfl
  · by_cases hr : c - 1 < t.nrem
    · rw [ite_eq_left ⟨hc, hr⟩, decG0_code hn hc (by omega)]; rfl
    · rw [ite_eq_right (fun h => hr h.2)]
      simp only [Shape.decG0, hc, ↓reduceIte, Shape.decG, hn, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, hr]
      rfl

/-- **The number of remainder letters of the word of a flat code list** is `lcount`. -/
theorem nlet_canonG (hn : t.nsym = 0) : ∀ l : List ℕ, nlet (t.canonG l) = lcount t.nrem l
  | [] => rfl
  | [c] => by
    simp only [Shape.canonG, List.map_cons, List.map_nil, rnest, nlet_leafO hn, lcount, List.filter]
    by_cases h : c ≠ 0 ∧ c - 1 < t.nrem
    · simp [h]
    · simp [h]
  | c :: d :: l => by
    have ih := nlet_canonG hn (d :: l)
    simp only [Shape.canonG, List.map_cons, rnest] at ih ⊢
    show nlet (leafO (t.decG0 c)) + nlet (rnest (t.decG0 d :: List.map t.decG0 l)) = _
    rw [ih, nlet_leafO hn]
    simp only [lcount, List.filter_cons]
    by_cases h : c ≠ 0 ∧ c - 1 < t.nrem
    · simp [h, Nat.add_comm]
    · simp [h]

/-- The tower `1 ⊗ (1 ⊗ … U)` of `n` units over a symmetric word. -/
def towerS {Λ : Type} : ℕ → Word Λ → Word Λ
  | 0, U => U
  | n + 1, U => .tensor .empty (towerS n U)

/-- Two towers compose to the tower of the summed height. -/
theorem towerS_add {Λ : Type} (m n : ℕ) (U : Word Λ) : towerS n (towerS m U) = towerS (m + n) U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    show Word.tensor .empty (towerS n (towerS m U)) = Word.tensor .empty (towerS (m + n) U)
    rw [ih]

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {κ Λ : Type} [IsEmpty Λ] {R : κ → C} {D : Λ → C}

/-- **The words of the encodings are towers** when every block has the empty symmetric word. -/
theorem enc_word (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)
    (hE : ∀ i l, ∀ x ∈ E.blocks i l, x.2.1 = .empty) :
    ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ), ∀ q ∈ enc P E Y i U, q.2.1 = towerS (nlet Y) U
  | .empty, i, U, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq; rfl
  | .letter (.inl a), _, _, _, _ => (IsEmpty.false a).elim
  | .letter (.inr l), i, U, q, hq => by
    simp only [enc, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    show Word.tensor x.2.1 U = _
    rw [hE i l x hx]; rfl
  | .tensor Y₁ Y₂, i, U, q, hq => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨p, hp, q', hq', rfl⟩ := hq
    show q'.2.1 = _
    rw [enc_word P E hE Y₂ p.1 p.2.1 q' hq', enc_word P E hE Y₁ i U p hp, towerS_add]
    rfl

end Words

/-! ### The towers of a shape and the coherence diagrams -/

section Towers

variable {t : Shape} {B : ℕ → FM}

/-- The numbered tower word is the symmetric tower on the empty word. -/
theorem wS_towerN (n : ℕ) : t.wS (towerN n) = towerS n .empty := by
  induction n with
  | zero => rfl
  | succ n ih => show Word.tensor (t.wS .empty) (t.wS (towerN n)) = _; rw [ih]; rfl

/-- The canonical symmetric word of the code of the tower of height `n` is the tower of height `n`. -/
theorem canonS_encW_towerN (n : ℕ) : t.canonS (encW (towerN n)) = towerS n .empty := by
  rw [Shape.canonS, decW_encW]; exact wS_towerN n

variable (M : Model t B)

/-- A value between two words is a value between equal words, through the casts. -/
theorem sigma_cast {U U' V V' : Word t.Sym} (hU : U = U') (hV : V = V') (f : real M.D U ⟶ real M.D V) :
    (⟨U, V, f⟩ : Σ U V : Word t.Sym, real M.D U ⟶ real M.D V) =
      ⟨U', V', eqToHom (congrArg (real M.D) hU.symm) ≫ f ≫ eqToHom (congrArg (real M.D) hV)⟩ := by
  subst hU hV
  simp

/-- Conjugating a map by identifications of equal words does not change its reading. -/
theorem read_cast {U U' V V' : Word t.Sym} (hU : U = U') (hV : V = V') (f : real M.D U ⟶ real M.D V) :
    M.r.read (eqToHom (congrArg (real M.D) hU.symm) ≫ f ≫ eqToHom (congrArg (real M.D) hV)) = M.r.read f := by
  subst hU hV
  simp

/-- The collapse term has a value from the tower to the empty word, read as the identity of size
    one in a trivial flat reading without symmetric letters. -/
theorem tv_collapseT : ∀ m : ℕ, ∃ f, M.tv (collapseT m) = some ⟨t.wS (towerN m), .empty, f⟩ ∧
    (TrivFlat M.r → ∀ [IsEmpty t.Sym], M.r.read f = fid 1)
  | 0 => ⟨𝟙 _, rfl, fun h _ => by
      refine (read_id' h _).trans ?_
      rw [osz_real h]⟩
  | m + 1 => by
    obtain ⟨f, hf, hr⟩ := tv_collapseT m
    refine ⟨(λ_ (real M.D (t.wS (towerN m)))).hom ≫ eqToHom rfl ≫ f, ?_, fun h _ => ?_⟩
    · simp only [collapseT, Model.tv, hf]
      rfl
    · refine (read_comp' h _ _).trans ?_
      rw [eqToHom_refl, Category.id_comp, hr h]
      erw [read_leftUnitor_hom h]
      rw [osz_real h, osz_real h, osz_real h]
      exact fmul_fid_left (boxed_fid 1)

/-- The build term has a value from the empty word to the tower, read as the identity of size one
    in a trivial flat reading without symmetric letters. -/
theorem tv_buildT : ∀ n : ℕ, ∃ f, M.tv (buildT n) = some ⟨.empty, t.wS (towerN n), f⟩ ∧
    (TrivFlat M.r → ∀ [IsEmpty t.Sym], M.r.read f = fid 1)
  | 0 => ⟨𝟙 _, rfl, fun h _ => by
      refine (read_id' h _).trans ?_
      rw [osz_real h]⟩
  | n + 1 => by
    obtain ⟨f, hf, hr⟩ := tv_buildT n
    refine ⟨f ≫ eqToHom rfl ≫ (λ_ (real M.D (t.wS (towerN n)))).inv, ?_, fun h _ => ?_⟩
    · simp only [buildT, Model.tv, hf]
      rfl
    · refine (read_comp' h _ _).trans ?_
      rw [eqToHom_refl]
      erw [Category.id_comp, read_leftUnitor_inv h]
      rw [hr h, osz_real h, osz_real h, osz_real h]
      exact fmul_fid_left (boxed_fid 1)

/-- **The coherence diagram** `tower m → 1 ⊗ tower n` has a value between the towers, reading as `1`. -/
theorem tv_cohT (m n : ℕ) : ∃ f, M.tv (cohT m n) = some ⟨towerS m .empty, towerS (n + 1) .empty, f⟩ ∧
    (TrivFlat M.r → ∀ [IsEmpty t.Sym], M.r.read f = fid 1) := by
  obtain ⟨f, hf, hr⟩ := tv_collapseT M m
  obtain ⟨g, hg, hr'⟩ := tv_buildT M (n + 1)
  have hv : M.tv (cohT m n) = some ⟨t.wS (towerN m), t.wS (towerN (n + 1)), f ≫ eqToHom rfl ≫ g⟩ := by
    simp only [cohT, Model.tv, hf, hg]
    rfl
  refine ⟨_, hv.trans (congrArg some (sigma_cast M (wS_towerN m) (wS_towerN (n + 1)) _)), fun h _ => ?_⟩
  rw [read_cast M (wS_towerN m) (wS_towerN (n + 1))]
  refine (read_comp' h _ _).trans ?_
  rw [eqToHom_refl, Category.id_comp, hr h, hr' h, osz_real h, osz_real h, osz_real h]
  exact fmul_fid_left (boxed_fid 1)

end Towers

end SymPlGH.Decision.Even.Exist
