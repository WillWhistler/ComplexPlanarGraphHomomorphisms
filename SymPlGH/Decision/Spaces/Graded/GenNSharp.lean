module

public import SymPlGH.Decision.Spaces.Graded.GenNBend
public import SymPlGH.Decision.Spaces.Pair.WordsMap
public import SymPlGH.Decision.Spaces.Words.Encode

/-!
# Bounded generating expressions from the sharp data (Section 44)

Section 43 (the word lemma: the encodings use only generators, so decoding any member
gives a generated map) and Lemma 43.8 (the generators: the swaps and passages of the symmetric letters, the
blocks of the decompositions `e_{il}`, the maps `b`, the two cups and the states). `Hfam_ogen` gives the generation;
here the generating expressions are counted.

* `GenT`: a map between objects read by words has an expression of size `n`, transported along the readings; it is
  closed under the constructions of `GenN` at the same sizes (`GenT.comp`, `GenT.tensor`, …);
* `sharpList`: **the generators of the sharp data as a finite list of maps between words** — the swaps, the passages of
  the symmetric letters through the remainders, the blocks of the decompositions, the maps `b` and the listed
  symmetric maps, each at its word type; `sharpGens` the family it lists;
* `passLetter_genT`: the cabled passage of a symmetric word through a letter has an expression of size at most
  `16 (leaves U)`;
* `enc_genT`: every block of the encodings `enc Y i U` is a transported map between the normal words `R_i U ⊗ Y` and
  `R_k V` with an expression of size at most `encSz e Y u`, and its normal word has at most `u + (e + 1)(leaves Y)`
  leaves, for decomposition words of at most `e` leaves;
* `GenT.finset_sum`, `H_genT`: every member of a space of Lemma 43.2 is a sum of at most `N` terms
  `(b 1_V)(1_i s)` and `1_i s` (`N` the dimension of the Hom space), so it has an expression of size at most
  `N (E_s + 13) + 1` when every `s` between the symmetric words has one of size `E_s` and the zero map has one.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-! ### Expressions up to the readings of words -/

variable (d R D G) in
/-- **A map between objects read by words has an expression of size `n`**, transported along the readings. -/
def GenT (n : ℕ) {A B : C} (X Y : Word (Λ ⊕ κ)) (hA : real (gl R D) X = A) (hB : real (gl R D) Y = B)
    (f : A ⟶ B) : Prop :=
  GenN d R D G n (X := X) (Y := Y) (eqToHom hA ≫ f ≫ eqToHom hB.symm)

namespace GenT

/-- Maps generated within `n` between realized words are typed generated maps. -/
theorem of_genN {n : ℕ} {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}
    (h : GenN d R D G n f) : GenT d R D G n X Y rfl rfl f := by
  simpa [GenT] using h

/-- Typed generated maps between realized words are generated within `n`. -/
theorem to_genN {n : ℕ} {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}
    (h : GenT d R D G n X Y rfl rfl f) : GenN d R D G n f := by
  simpa [GenT] using h

/-- Typed generation is monotone in the bound. -/
theorem mono {m n : ℕ} {A B : C} {X Y : Word (Λ ⊕ κ)} {hA : real (gl R D) X = A} {hB : real (gl R D) Y = B}
    {f : A ⟶ B} (h : GenT d R D G m X Y hA hB f) (hmn : m ≤ n) : GenT d R D G n X Y hA hB f :=
  GenN.mono h hmn

/-- Typed generated maps are closed under composition. -/
theorem comp {m n : ℕ} {A B E : C} {X Y Z : Word (Λ ⊕ κ)} {hA : real (gl R D) X = A}
    {hB : real (gl R D) Y = B} {hE : real (gl R D) Z = E} {f : A ⟶ B} {g : B ⟶ E}
    (hf : GenT d R D G m X Y hA hB f) (hg : GenT d R D G n Y Z hB hE g) :
    GenT d R D G (m + n + 1) X Z hA hE (f ≫ g) := by
  subst hA hB hE
  simpa [GenT] using GenN.comp (GenT.to_genN hf) (GenT.to_genN hg)

/-- Typed generated maps are closed under tensor products. -/
theorem tensor {m n : ℕ} {A B A' B' : C} {X Y X' Y' : Word (Λ ⊕ κ)} {hA : real (gl R D) X = A}
    {hB : real (gl R D) Y = B} {hA' : real (gl R D) X' = A'} {hB' : real (gl R D) Y' = B'} {f : A ⟶ B}
    {g : A' ⟶ B'} (hf : GenT d R D G m X Y hA hB f) (hg : GenT d R D G n X' Y' hA' hB' g)
    (hT : real (gl R D) (.tensor X X') = A ⊗ A') (hT' : real (gl R D) (.tensor Y Y') = B ⊗ B') :
    GenT d R D G (m + n + 1) (.tensor X X') (.tensor Y Y') hT hT' (f ⊗ₘ g) := by
  subst hA hB hA' hB'
  simpa [GenT] using GenN.tensor (GenT.to_genN hf) (GenT.to_genN hg)

/-- Identities are typed generated maps. -/
theorem id {A : C} (X : Word (Λ ⊕ κ)) (hA : real (gl R D) X = A) : GenT d R D G 1 X X hA hA (𝟙 A) := by
  subst hA
  exact of_genN (GenN.id X)

/-- Typed generated maps are closed under left whiskering. -/
theorem whiskerLeft {n : ℕ} {A B Z : C} {X Y W : Word (Λ ⊕ κ)} {hA : real (gl R D) X = A}
    {hB : real (gl R D) Y = B} (hZ : real (gl R D) W = Z) {f : A ⟶ B} (hf : GenT d R D G n X Y hA hB f)
    (hT : real (gl R D) (.tensor W X) = Z ⊗ A) (hT' : real (gl R D) (.tensor W Y) = Z ⊗ B) :
    GenT d R D G (n + 2) (.tensor W X) (.tensor W Y) hT hT' (Z ◁ f) := by
  have e := tensor (GenT.id (d := d) (G := G) W hZ) hf hT hT'
  rw [id_tensorHom] at e
  exact e.mono (by omega)

/-- Typed generated maps are closed under right whiskering. -/
theorem whiskerRight {n : ℕ} {A B Z : C} {X Y W : Word (Λ ⊕ κ)} {hA : real (gl R D) X = A}
    {hB : real (gl R D) Y = B} (hZ : real (gl R D) W = Z) {f : A ⟶ B} (hf : GenT d R D G n X Y hA hB f)
    (hT : real (gl R D) (.tensor X W) = A ⊗ Z) (hT' : real (gl R D) (.tensor Y W) = B ⊗ Z) :
    GenT d R D G (n + 2) (.tensor X W) (.tensor Y W) hT hT' (f ▷ Z) := by
  have e := tensor hf (GenT.id (d := d) (G := G) W hZ) hT hT'
  rw [tensorHom_id] at e
  exact e.mono (by omega)

/-- Associators are typed generated maps. -/
theorem assoc {A B E : C} (X Y Z : Word (Λ ⊕ κ)) (hA : real (gl R D) X = A) (hB : real (gl R D) Y = B)
    (hE : real (gl R D) Z = E) (hT : real (gl R D) (.tensor (.tensor X Y) Z) = (A ⊗ B) ⊗ E)
    (hT' : real (gl R D) (.tensor X (.tensor Y Z)) = A ⊗ (B ⊗ E)) :
    GenT d R D G 1 (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) hT hT' (α_ A B E).hom := by
  subst hA hB hE
  exact of_genN (GenN.assoc X Y Z)

/-- Inverse associators are typed generated maps. -/
theorem assoc_inv {A B E : C} (X Y Z : Word (Λ ⊕ κ)) (hA : real (gl R D) X = A) (hB : real (gl R D) Y = B)
    (hE : real (gl R D) Z = E) (hT : real (gl R D) (.tensor X (.tensor Y Z)) = A ⊗ (B ⊗ E))
    (hT' : real (gl R D) (.tensor (.tensor X Y) Z) = (A ⊗ B) ⊗ E) :
    GenT d R D G 2 (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z) hT hT' (α_ A B E).inv := by
  subst hA hB hE
  exact of_genN (GenN.assoc_inv X Y Z)

/-- Left unitors are typed generated maps. -/
theorem leftUnitor {A : C} (X : Word (Λ ⊕ κ)) (hA : real (gl R D) X = A)
    (hT : real (gl R D) (.tensor .empty X) = 𝟙_ C ⊗ A) :
    GenT d R D G 1 (.tensor .empty X) X hT hA (λ_ A).hom := by
  subst hA
  exact of_genN (GenN.leftUnitor X)

/-- Inverse left unitors are typed generated maps. -/
theorem leftUnitor_inv {A : C} (X : Word (Λ ⊕ κ)) (hA : real (gl R D) X = A)
    (hT : real (gl R D) (.tensor .empty X) = 𝟙_ C ⊗ A) :
    GenT d R D G 2 X (.tensor .empty X) hA hT (λ_ A).inv := by
  subst hA
  exact of_genN (GenN.leftUnitor_inv X)

/-- Right unitors are typed generated maps. -/
theorem rightUnitor {A : C} (X : Word (Λ ⊕ κ)) (hA : real (gl R D) X = A)
    (hT : real (gl R D) (.tensor X .empty) = A ⊗ 𝟙_ C) :
    GenT d R D G 1 (.tensor X .empty) X hT hA (ρ_ A).hom := by
  subst hA
  exact of_genN (GenN.rightUnitor X)

/-- Inverse right unitors are typed generated maps. -/
theorem rightUnitor_inv {A : C} (X : Word (Λ ⊕ κ)) (hA : real (gl R D) X = A)
    (hT : real (gl R D) (.tensor X .empty) = A ⊗ 𝟙_ C) :
    GenT d R D G 2 X (.tensor X .empty) hA hT (ρ_ A).inv := by
  subst hA
  exact of_genN (GenN.rightUnitor_inv X)

/-- Typed generated maps are closed under adjoints. -/
theorem adjoint {n : ℕ} {A B : C} {X Y : Word (Λ ⊕ κ)} {hA : real (gl R D) X = A}
    {hB : real (gl R D) Y = B} {f : A ⟶ B} (hf : GenT d R D G n X Y hA hB f) :
    GenT d R D G (n + 1) Y X hB hA (d.adjoint f) := by
  subst hA hB
  simpa [GenT] using GenN.adjoint (GenT.to_genN hf)

/-- Typed generated maps are closed under addition. -/
theorem add {m n : ℕ} {A B : C} {X Y : Word (Λ ⊕ κ)} {hA : real (gl R D) X = A}
    {hB : real (gl R D) Y = B} {f g : A ⟶ B} (hf : GenT d R D G m X Y hA hB f)
    (hg : GenT d R D G n X Y hA hB g) : GenT d R D G (m + n + 1) X Y hA hB (f + g) := by
  subst hA hB
  simpa [GenT] using GenN.add (GenT.to_genN hf) (GenT.to_genN hg)

/-- Typed generated maps are closed under scalar multiplication. -/
theorem smul {n : ℕ} (c : ℂ) {A B : C} {X Y : Word (Λ ⊕ κ)} {hA : real (gl R D) X = A}
    {hB : real (gl R D) Y = B} {f : A ⟶ B} (hf : GenT d R D G n X Y hA hB f) :
    GenT d R D G (n + 1) X Y hA hB (c • f) := by
  subst hA hB
  simpa [GenT] using GenN.smul c (GenT.to_genN hf)

end GenT

/-! ### The generators of the sharp data as a list -/

section Sharp

variable (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D) (bs : RemainderMaps κ Λ R D)
  (sg : List (Σ U V : Word Λ, real D U ⟶ real D V))
  (lΛ : List Λ) (lκ : List κ) (lidx : ∀ i j : Option κ, List (bs.idx i j))

/-- The options over a list. -/
def optList {α : Type} (l : List α) : List (Option α) := none :: l.map some

/-- Every optional value is listed when every value is. -/
theorem mem_optList {α : Type} {l : List α} (hl : ∀ a, a ∈ l) (i : Option α) : i ∈ optList l := by
  cases i with
  | none => exact List.mem_cons_self
  | some a => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hl a))

/-- The reading of a remainder word with a letter. -/
theorem real_remLetter (i : Option κ) (l : κ) :
    real (gl R D) (.tensor (remW Λ i) (.letter (.inr l))) = rem R i ⊗ gl R D (.inr l) := by
  rw [real_tensor, real_remW]

/-- **The generators of the sharp data as a list of maps between words** (Section 43 and Lemma 43.8): the swaps of the
symmetric letters, their passages through the remainders, the blocks of the decompositions `e_{il}`, the maps `b` and
the listed symmetric maps, each transported to its word type. -/
def sharpList : List (Σ X Y : Word (Λ ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) :=
  (lΛ.flatMap fun a => lΛ.map fun b =>
      (⟨.tensor (.letter (.inl a)) (.letter (.inl b)), .tensor (.letter (.inl b)) (.letter (.inl a)), P.swap a b⟩ :
        Σ X Y : Word (Λ ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) ++
  (lΛ.flatMap fun a => lκ.map fun l =>
      (⟨.tensor (.letter (.inl a)) (.letter (.inr l)), .tensor (.letter (.inr l)) (.letter (.inl a)),
        P.remPass a l⟩ : Σ X Y : Word (Λ ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) ++
  ((optList lκ).flatMap fun i => lκ.flatMap fun l => (E.blocks i l).map fun x =>
      (⟨.tensor (remW Λ i) (.letter (.inr l)), .tensor (remW Λ x.1) (symW κ x.2.1),
        eqToHom (real_remLetter i l) ≫ x.2.2 ≫ eqToHom (real_normW R D x.1 x.2.1).symm⟩ :
        Σ X Y : Word (Λ ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) ++
  ((optList lκ).flatMap fun i => (optList lκ).flatMap fun j => (lidx i j).map fun x =>
      (⟨.tensor (remW Λ i) (symW κ (bs.word x)), remW Λ j,
        eqToHom (real_normW R D i (bs.word x)) ≫ bs.map x ≫ eqToHom (real_remW R D j).symm⟩ :
        Σ X Y : Word (Λ ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) ++
  (sg.map fun g =>
      (⟨symW κ g.1, symW κ g.2.1, eqToHom (real_symW R D g.1) ≫ g.2.2 ≫ eqToHom (real_symW R D g.2.1).symm⟩ :
        Σ X Y : Word (Λ ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))

/-- **The family of maps listed by the sharp data.** -/
def sharpGens : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y) :=
  fun X Y => {f | ⟨X, Y, f⟩ ∈ sharpList P E bs sg lΛ lκ lidx}

variable {P E bs sg lΛ lκ lidx}

/-- Every swap of two symmetric letters is a sharp generator. -/
theorem swap_mem (hΛ : ∀ a, a ∈ lΛ) (a b : Λ) :
    P.swap a b ∈ sharpGens P E bs sg lΛ lκ lidx (.tensor (.letter (.inl a)) (.letter (.inl b)))
      (.tensor (.letter (.inl b)) (.letter (.inl a))) := by
  simp only [sharpGens, sharpList, Set.mem_ofPred_eq, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_flatMap.2 ⟨a, hΛ a, List.mem_map.2 ⟨b, hΛ b, rfl⟩⟩))))

/-- Every passage of a symmetric letter through a remainder letter is a sharp generator. -/
theorem remPass_mem (hΛ : ∀ a, a ∈ lΛ) (hκ : ∀ l, l ∈ lκ) (a : Λ) (l : κ) :
    P.remPass a l ∈ sharpGens P E bs sg lΛ lκ lidx (.tensor (.letter (.inl a)) (.letter (.inr l)))
      (.tensor (.letter (.inr l)) (.letter (.inl a))) := by
  simp only [sharpGens, sharpList, Set.mem_ofPred_eq, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨a, hΛ a, List.mem_map.2 ⟨l, hκ l, rfl⟩⟩))))

/-- Every passage of a symmetric letter past a letter is a sharp generator. -/
theorem letter_mem (hΛ : ∀ a, a ∈ lΛ) (hκ : ∀ l, l ∈ lκ) (a : Λ) :
    ∀ L : Λ ⊕ κ, P.letter a L ∈ sharpGens P E bs sg lΛ lκ lidx (.tensor (.letter (.inl a)) (.letter L))
      (.tensor (.letter L) (.letter (.inl a)))
  | .inl b => swap_mem hΛ a b
  | .inr l => remPass_mem hΛ hκ a l

/-- Every block of the decompositions, conjugated by identifications, is a sharp generator. -/
theorem block_mem (hκ : ∀ l, l ∈ lκ) (i : Option κ) (l : κ) {x : Block R D (rem R i ⊗ gl R D (.inr l))}
    (hx : x ∈ E.blocks i l) :
    eqToHom (real_remLetter i l) ≫ x.2.2 ≫ eqToHom (real_normW R D x.1 x.2.1).symm ∈
      sharpGens P E bs sg lΛ lκ lidx (.tensor (remW Λ i) (.letter (.inr l))) (.tensor (remW Λ x.1) (symW κ x.2.1)) := by
  simp only [sharpGens, sharpList, Set.mem_ofPred_eq, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨i, mem_optList hκ i,
    List.mem_flatMap.2 ⟨l, hκ l, List.mem_map.2 ⟨x, hx, rfl⟩⟩⟩)))

/-- Every listed remainder map, conjugated by identifications, is a sharp generator. -/
theorem rmap_mem (hκ : ∀ l, l ∈ lκ) (hidx : ∀ i j (x : bs.idx i j), x ∈ lidx i j) {i j : Option κ}
    (x : bs.idx i j) :
    eqToHom (real_normW R D i (bs.word x)) ≫ bs.map x ≫ eqToHom (real_remW R D j).symm ∈
      sharpGens P E bs sg lΛ lκ lidx (.tensor (remW Λ i) (symW κ (bs.word x))) (remW Λ j) := by
  simp only [sharpGens, sharpList, Set.mem_ofPred_eq, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨i, mem_optList hκ i,
    List.mem_flatMap.2 ⟨j, mem_optList hκ j, List.mem_map.2 ⟨x, hidx i j x, rfl⟩⟩⟩))

/-- Every listed symmetric map, conjugated by identifications, is a sharp generator. -/
theorem sym_mem {g : Σ U V : Word Λ, real D U ⟶ real D V} (hg : g ∈ sg) :
    eqToHom (real_symW R D g.1) ≫ g.2.2 ≫ eqToHom (real_symW R D g.2.1).symm ∈
      sharpGens P E bs sg lΛ lκ lidx (symW κ g.1) (symW κ g.2.1) := by
  simp only [sharpGens, sharpList, Set.mem_ofPred_eq, List.mem_append]
  exact Or.inr (List.mem_map.2 ⟨g, hg, rfl⟩)

end Sharp

/-! ### The passages of symmetric words -/

section Passages

variable (P : LetterPassages κ Λ R D)

/-- The realized symmetric word followed by a letter is the tensor of their realizations. -/
theorem real_symLetter (U : Word Λ) (L : Λ ⊕ κ) :
    real (gl R D) (.tensor (symW κ U) (.letter L)) = real D U ⊗ gl R D L := by
  rw [real_tensor, real_symW]

/-- The realized letter followed by a symmetric word is the tensor of their realizations. -/
theorem real_letterSym (U : Word Λ) (L : Λ ⊕ κ) :
    real (gl R D) (.tensor (.letter L) (symW κ U)) = gl R D L ⊗ real D U := by
  rw [real_tensor, real_symW]

/-- **The cabled passage of a symmetric word through a letter** has an expression of size at most
`16 (leaves U) - 12` in any family containing the passages of the letters. -/
theorem passLetter_genT (L : Λ ⊕ κ)
    (hG : ∀ a, P.letter a L ∈ G (.tensor (.letter (.inl a)) (.letter L)) (.tensor (.letter L) (.letter (.inl a)))) :
    ∀ U : Word Λ, GenT d R D G (16 * wleaves U - 12) (.tensor (symW κ U) (.letter L)) (.tensor (.letter L) (symW κ U))
      (real_symLetter U L) (real_letterSym U L) (P.passLetter U L)
  | .empty => by
    have h1 := GenT.leftUnitor (d := d) (G := G) (.letter L) (A := gl R D L) rfl (real_symLetter .empty L)
    have h2 := GenT.rightUnitor_inv (d := d) (G := G) (.letter L) (A := gl R D L) rfl (real_letterSym .empty L)
    exact (GenT.comp h1 h2).mono (by simp [wleaves])
  | .letter a => by
    refine (GenT.of_genN (GenN.gen (hG a))).mono (by simp [wleaves])
  | .tensor U₁ U₂ => by
    have h₁ := passLetter_genT L hG U₁
    have h₂ := passLetter_genT L hG U₂
    have a1 := GenT.assoc (d := d) (G := G) (symW κ U₁) (symW κ U₂) (.letter L) (real_symW R D U₁)
      (real_symW R D U₂) rfl (by rw [real_tensor, real_tensor, real_symW, real_symW])
      (by rw [real_tensor, real_tensor, real_symW, real_symW])
    have w2 := GenT.whiskerLeft (d := d) (G := G) (W := symW κ U₁) (real_symW R D U₁) h₂
      (by rw [real_tensor, real_tensor, real_symW, real_symW])
      (by rw [real_tensor, real_tensor, real_symW, real_symW])
    have a2 := GenT.assoc_inv (d := d) (G := G) (symW κ U₁) (.letter L) (symW κ U₂) (real_symW R D U₁) rfl
      (real_symW R D U₂) (by rw [real_tensor, real_tensor, real_symW, real_symW])
      (by rw [real_tensor, real_tensor, real_symW, real_symW])
    have w1 := GenT.whiskerRight (d := d) (G := G) (W := symW κ U₂) (real_symW R D U₂) h₁
      (by rw [real_tensor, real_tensor, real_symW, real_symW])
      (by rw [real_tensor, real_tensor, real_symW, real_symW])
    have a3 := GenT.assoc (d := d) (G := G) (.letter L) (symW κ U₁) (symW κ U₂) rfl (real_symW R D U₁)
      (real_symW R D U₂) (by rw [real_tensor, real_tensor, real_symW, real_symW])
      (by rw [real_tensor, real_tensor, real_symW, real_symW])
    have e := GenT.comp a1 (GenT.comp w2 (GenT.comp a2 (GenT.comp w1 a3)))
    have hl1 := one_le_wleaves U₁
    have hl2 := one_le_wleaves U₂
    refine e.mono ?_
    simp only [wleaves]
    omega

end Passages

/-! ### The encodings -/

section Encodings

variable (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)

/-- The normal word `R_i U` as a general word. -/
abbrev normW (i : Option κ) (U : Word Λ) : Word (Λ ⊕ κ) := .tensor (remW Λ i) (symW κ U)

/-- The realization of the normal word tensored with `Y` is the listed tensor object. -/
theorem real_normY (i : Option κ) (U : Word Λ) (Y : Word (Λ ⊕ κ)) :
    real (gl R D) (.tensor (normW (κ := κ) i U) Y) = normal R D i U ⊗ real (gl R D) Y := by
  rw [real_tensor, real_normW]

/-- The size of the expressions of the blocks of the encodings `enc Y i U` for `U` of at most `u` leaves and the
decomposition words of at most `e` leaves. -/
def encSz (e : ℕ) : Word (Λ ⊕ κ) → ℕ → ℕ
  | .empty, _ => 1
  | .letter _, u => 16 * u + 16
  | .tensor Y₁ Y₂, u => encSz e Y₁ u + encSz e Y₂ (u + (e + 1) * wleaves Y₁) + 6

/-- **The blocks of the encodings have bounded expressions** (Section 43: every encoding uses only generators): in a
family containing the passages of the letters and the transported blocks of the decompositions, every block of
`enc Y i U` is a transported map between the normal words with an expression of size at most `encSz e Y u`, and its
normal word has at most `u + (e + 1) (leaves Y)` leaves. -/
theorem enc_genT (e : ℕ) (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ e)
    (hL : ∀ a L, P.letter a L ∈ G (.tensor (.letter (.inl a)) (.letter L)) (.tensor (.letter L) (.letter (.inl a))))
    (hB : ∀ i l, ∀ x ∈ E.blocks i l, eqToHom (real_remLetter i l) ≫ x.2.2 ≫ eqToHom (real_normW R D x.1 x.2.1).symm ∈
      G (.tensor (remW Λ i) (.letter (.inr l))) (normW x.1 x.2.1)) :
    ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ) (u : ℕ), wleaves U ≤ u → ∀ p ∈ enc P E Y i U,
      wleaves p.2.1 ≤ u + (e + 1) * wleaves Y ∧
        GenT d R D G (encSz e Y u) (.tensor (normW i U) Y) (normW p.1 p.2.1) (real_normY i U Y)
          (real_normW R D p.1 p.2.1) p.2.2
  | .empty, i, U, u, hu, p, hp => by
    simp only [enc, List.mem_singleton] at hp
    subst hp
    refine ⟨by simp only [wleaves]; omega, ?_⟩
    exact GenT.rightUnitor (normW i U) (real_normW R D i U) (real_normY i U .empty)
  | .letter (.inl a), i, U, u, hu, p, hp => by
    simp only [enc, List.mem_singleton] at hp
    subst hp
    refine ⟨by simp only [wleaves]; omega, ?_⟩
    have a1 := GenT.assoc (d := d) (G := G) (remW Λ i) (symW κ U) (.letter (.inl a)) (real_remW R D i)
      (real_symW R D U) rfl (real_normY i U (.letter (.inl a)))
      (by rw [real_tensor, real_tensor, real_remW, real_symW])
    have w := GenT.whiskerLeft (d := d) (G := G) (W := remW Λ i) (real_remW R D i)
      (passLetter_genT P (.inl a) (fun b => hL b (.inl a)) U)
      (by rw [real_tensor, real_tensor, real_remW, real_symW])
      (real_normW R D i (.tensor (.letter a) U))
    refine (GenT.comp a1 w).mono ?_
    simp only [encSz]
    omega
  | .letter (.inr l), i, U, u, hu, p, hp => by
    simp only [enc, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    refine ⟨by have := hEl i l x hx; simp only [wleaves]; omega, ?_⟩
    have a1 := GenT.assoc (d := d) (G := G) (remW Λ i) (symW κ U) (.letter (.inr l)) (real_remW R D i)
      (real_symW R D U) rfl (real_normY i U (.letter (.inr l)))
      (by rw [real_tensor, real_tensor, real_remW, real_symW])
    have w := GenT.whiskerLeft (d := d) (G := G) (W := remW Λ i) (real_remW R D i)
      (passLetter_genT P (.inr l) (fun b => hL b (.inr l)) U)
      (by rw [real_tensor, real_tensor, real_remW, real_symW])
      (by rw [real_tensor, real_tensor, real_remW, real_symW])
    have a2 := GenT.assoc_inv (d := d) (G := G) (remW Λ i) (.letter (.inr l)) (symW κ U) (real_remW R D i) rfl
      (real_symW R D U) (by rw [real_tensor, real_tensor, real_remW, real_symW])
      (by rw [real_tensor, real_tensor, real_remW, real_symW])
    have g : GenT d R D G 1 (.tensor (remW Λ i) (.letter (.inr l))) (normW x.1 x.2.1) (real_remLetter i l)
        (real_normW R D x.1 x.2.1) x.2.2 := GenN.gen (hB i l x hx)
    have w2 := GenT.whiskerRight (d := d) (G := G) (W := symW κ U) (real_symW R D U) g
      (by rw [real_tensor, real_tensor, real_remW, real_symW])
      (by rw [real_tensor, real_tensor, real_remW, real_symW, real_symW])
    have a3 := GenT.assoc (d := d) (G := G) (remW Λ x.1) (symW κ x.2.1) (symW κ U) (real_remW R D x.1)
      (real_symW R D x.2.1) (real_symW R D U)
      (by rw [real_tensor, real_tensor, real_remW, real_symW, real_symW])
      (real_normW R D x.1 (.tensor x.2.1 U))
    have hlU := one_le_wleaves U
    refine (GenT.comp a1 (GenT.comp w (GenT.comp a2 (GenT.comp w2 a3)))).mono ?_
    simp only [encSz]
    omega
  | .tensor Y₁ Y₂, i, U, u, hu, p, hp => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨p₁, hp₁, q, hq, rfl⟩ := hp
    obtain ⟨hl₁, g₁⟩ := enc_genT e hEl hL hB Y₁ i U u hu p₁ hp₁
    obtain ⟨hl₂, g₂⟩ := enc_genT e hEl hL hB Y₂ p₁.1 p₁.2.1 (u + (e + 1) * wleaves Y₁) hl₁ q hq
    refine ⟨by simp only [wleaves]; rw [Nat.mul_add]; omega, ?_⟩
    have a1 := GenT.assoc_inv (d := d) (G := G) (normW i U) Y₁ Y₂ (real_normW R D i U) rfl rfl
      (real_normY i U (.tensor Y₁ Y₂)) (by rw [real_tensor, real_normY])
    have w := GenT.whiskerRight (d := d) (G := G) (W := Y₂) rfl g₁ (by rw [real_tensor, real_normY])
      (real_normY p₁.1 p₁.2.1 Y₂)
    refine (GenT.comp a1 (GenT.comp w g₂)).mono ?_
    simp only [encSz]
    omega

end Encodings

/-! ### The spaces of Lemma 43.2 -/

section Terms

/-- **A finite linear combination of maps with bounded expressions** has a bounded expression, given an expression of
the zero map. -/
theorem GenT.finset_sum {k : ℕ} {A B : C} {X Y : Word (Λ ⊕ κ)} {hA : real (gl R D) X = A}
    {hB : real (gl R D) Y = B} (hzero : GenT d R D G 1 X Y hA hB (0 : A ⟶ B)) (s : Finset (A ⟶ B))
    (c : (A ⟶ B) → ℂ) (hs : ∀ t ∈ s, GenT d R D G k X Y hA hB t) :
    GenT d R D G (s.card * (k + 2) + 1) X Y hA hB (∑ t ∈ s, c t • t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hzero
  | insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.card_insert_of_notMem ht]
    have h1 := GenT.smul (c t) (hs t (Finset.mem_insert_self t s))
    have h2 := ih (fun t' ht' => hs t' (Finset.mem_insert_of_mem ht'))
    refine (GenT.add h1 h2).mono ?_
    rw [Nat.add_mul]
    omega

variable {𝒮 : SymmetricSpaces D d} {bs : RemainderMaps κ Λ R D}

end Terms

end SymPlGH.Decision.Spaces.Graded
