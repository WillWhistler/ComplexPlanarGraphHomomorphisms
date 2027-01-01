module

public import SymPlGH.Decision.Spaces.Graded.GenNSharp

/-!
# Bounded generating expressions of all maps of bounded length from the sharp data (Section 44)

Section 43 (the word lemma: the encodings use only generators, so decoding any member gives a generated map)
with Lemma 43.8 (for any target map between normal words with total symmetric suffix length at most `L_m` the
factorization holds, so `H` contains that entire target
space). Every map `f : X → Y` between words is `Σ_{p,q} p (p^* f q) q^*` over the blocks `p` of the encoding `E_X`
and `q` of `E_Y` (`encodings_isometry`); every middle factor lies in `H` between the encoded normal words, which is
all maps there, so it is a combination of at most `N` terms `(b 1_V)(1_i s)` and `1_i s`.

* `GenT.zero`, `GenN.list_sum`: the zero map and finite sums;
* `start_genT`, `encodings_genT`: the blocks of `E_X` have expressions of size at most `encSz e X 1 + 8`;
* `enc_length_le`: `E_X` has at most `B^{leaves X}` blocks when every decomposition has at most `B` blocks;
* `encSz_le`: `encSz e Y u ≤ (16 (u + (e + 1) leaves Y) + 22) leaves Y`;
* `H_genT_of_span`: a member of a space has an expression of size at most `N (E_s + 13) + 1` when the
  symmetric maps at the words of its terms are spanned by maps with expressions of size `E_s`;
* `genAll_of_enc`, `genAll_of_sharp`: **every map between words of at most `d₀` leaves in total has an expression
  of size at most `sharpBound B e d₀ N E_s`** in the generators of the sharp data, when `H` is all maps at the
  encoded normal words Lemma 43.8, the Hom spaces there have dimension at most `N`, and the symmetric maps at
  the words of the terms are spanned by maps with expressions of size `E_s`. The last hypothesis is the
  conclusion of Lemma 43.1 at these finitely many queries (the universal diagram lists of
  Theorem 45.2); the stability of Lemma 43.8 puts the long symmetric states into the symmetry but gives no
  bound on their expressions in the states of length at most `m`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-! ### The zero map and finite sums -/

/-- The zero map has an expression of size `1`. -/
theorem GenT.zero {A B : C} {X Y : Word (Λ ⊕ κ)} (hA : real (gl R D) X = A) (hB : real (gl R D) Y = B) :
    GenT d R D G 1 X Y hA hB (0 : A ⟶ B) := by
  subst hA hB
  simpa [GenT] using (GenN.zero : GenN d R D G 1 (0 : real (gl R D) X ⟶ real (gl R D) Y))

/-- **A finite sum of maps with expressions of size `k`** has an expression of size `length (k + 1) + 1`. -/
theorem GenN.list_sum {k : ℕ} {X Y : Word (Λ ⊕ κ)} {ι : Type*} (l : List ι)
    (f : ι → (real (gl R D) X ⟶ real (gl R D) Y)) (h : ∀ i ∈ l, GenN d R D G k (f i)) :
    GenN d R D G (l.length * (k + 1) + 1) (l.map f).sum := by
  induction l with
  | nil => simpa using (GenN.zero : GenN d R D G 1 (0 : real (gl R D) X ⟶ real (gl R D) Y))
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine (GenN.add h1 h2).mono ?_
    rw [Nat.succ_mul]
    omega

/-! ### The encodings -/

/-- The start `X → R₀ 1 X` of the encodings has an expression of size `7`. -/
theorem start_genT (X : Word (Λ ⊕ κ)) :
    GenT d R D G 7 X (.tensor (normW none .empty) X) rfl (real_normY none .empty X)
      (start (R := R) (D := D) X) := by
  have h1 := GenT.leftUnitor_inv (d := d) (G := G) X (A := real (gl R D) X) rfl
    (show real (gl R D) (.tensor .empty X) = 𝟙_ C ⊗ real (gl R D) X from rfl)
  have h2 := GenT.rightUnitor_inv (d := d) (G := G) (R := R) (D := D) (κ := κ) (Λ := Λ) .empty (A := 𝟙_ C) rfl
    (show real (gl R D) (.tensor .empty .empty) = 𝟙_ C ⊗ 𝟙_ C from rfl)
  have w := GenT.whiskerRight (d := d) (G := G) (W := X) (Z := real (gl R D) X) rfl h2
    (show real (gl R D) (.tensor .empty X) = 𝟙_ C ⊗ real (gl R D) X from rfl)
    (real_normY none .empty X)
  exact (GenT.comp h1 w).mono (by omega)

section Encodings

variable (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)

/-- **The blocks of the encoding `E_X`** have expressions of size at most `encSz e X 1 + 8`, and their normal
words have at most `1 + (e + 1) (leaves X)` leaves. -/
theorem encodings_genT (e : ℕ) (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ e)
    (hL : ∀ a L, P.letter a L ∈ G (.tensor (.letter (.inl a)) (.letter L)) (.tensor (.letter L) (.letter (.inl a))))
    (hB : ∀ i l, ∀ x ∈ E.blocks i l, eqToHom (real_remLetter i l) ≫ x.2.2 ≫ eqToHom (real_normW R D x.1 x.2.1).symm ∈
      G (.tensor (remW Λ i) (.letter (.inr l))) (normW x.1 x.2.1))
    (X : Word (Λ ⊕ κ)) :
    ∀ p ∈ encodings P E X, wleaves p.2.1 ≤ 1 + (e + 1) * wleaves X ∧
      GenT d R D G (encSz e X 1 + 8) X (normW p.1 p.2.1) rfl (real_normW R D p.1 p.2.1) p.2.2 := by
  intro p hp
  simp only [encodings, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨hl, g⟩ := enc_genT P E e hEl hL hB X none .empty 1 (by simp [wleaves]) q hq
  exact ⟨hl, (GenT.comp (start_genT X) g).mono (by omega)⟩

/-- **The number of blocks of the encodings** is at most `B^{leaves Y}` when every decomposition has at most `B`
blocks. -/
theorem enc_length_le {Bk : ℕ} (hBk : ∀ i l, (E.blocks i l).length ≤ Bk) :
    ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ), (enc P E Y i U).length ≤ (max 1 Bk) ^ wleaves Y
  | .empty, i, U => by simp [enc, wleaves]
  | .letter (.inl a), i, U => by simp [enc, wleaves]
  | .letter (.inr l), i, U => by
    simp only [enc, List.length_map, wleaves, pow_one]
    exact le_max_of_le_right (hBk i l)
  | .tensor Y₁ Y₂, i, U => by
    simp only [enc, List.length_flatMap, List.length_map, wleaves, pow_add]
    have h1 := enc_length_le hBk Y₁ i U
    have h2 : ((enc P E Y₁ i U).map fun p => (enc P E Y₂ p.1 p.2.1).length).sum ≤
        (enc P E Y₁ i U).length * (max 1 Bk) ^ wleaves Y₂ := by
      have := List.sum_le_length_nsmul ((enc P E Y₁ i U).map fun p => (enc P E Y₂ p.1 p.2.1).length)
        ((max 1 Bk) ^ wleaves Y₂) (fun x hx => by
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
          exact enc_length_le hBk Y₂ p.1 p.2.1)
      simpa using this
    exact h2.trans (Nat.mul_le_mul_right _ h1)

/-- A word has at most `(max 1 Bk)` to the number of its leaves encodings. -/
theorem encodings_length_le {Bk : ℕ} (hBk : ∀ i l, (E.blocks i l).length ≤ Bk) (X : Word (Λ ⊕ κ)) :
    (encodings P E X).length ≤ (max 1 Bk) ^ wleaves X := by
  simpa [encodings] using enc_length_le P E hBk X none .empty

end Encodings

/-- The sizes of the expressions of the encodings, bounded by the leaves. -/
theorem encSz_le (e : ℕ) :
    ∀ (Y : Word (Λ ⊕ κ)) (u : ℕ), encSz e Y u ≤ (16 * (u + (e + 1) * wleaves Y) + 22) * wleaves Y
  | .empty, u => by simp only [encSz, wleaves]; omega
  | .letter _, u => by simp only [encSz, wleaves]; omega
  | .tensor Y₁ Y₂, u => by
    have h1 := encSz_le e Y₁ u
    have h2 := encSz_le e Y₂ (u + (e + 1) * wleaves Y₁)
    have l1 := one_le_wleaves Y₁
    have l2 := one_le_wleaves Y₂
    simp only [encSz, wleaves]
    have k : 16 ≤ 16 * (e + 1) * wleaves Y₂ * wleaves Y₁ := by
      have : 1 ≤ (e + 1) * wleaves Y₂ * wleaves Y₁ := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    nlinarith

/-! ### The spaces of Lemma 43.2, from spanning symmetric maps -/

section Terms

variable {𝒮 : SymmetricSpaces D d} {bs : RemainderMaps κ Λ R D}

/-- The term `(b 1_V)(1_i s)` as a linear map of `s`. -/
def termLin {i j : Option κ} {B U V : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j) :
    (real D U ⟶ real D B ⊗ real D V) →ₗ[ℂ] (normal R D i U ⟶ normal R D j V) where
  toFun s := term b s
  map_add' s t := by simp only [term, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  map_smul' c s := by simp only [term, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]; rfl

/-- If every term at members of `T` lies in `S`, so does the term at every member of the span. -/
theorem term_mem_span_of {i j : Option κ} {B U V : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j)
    {T : Set (real D U ⟶ real D B ⊗ real D V)} {S : Submodule ℂ (normal R D i U ⟶ normal R D j V)}
    (hT : ∀ t ∈ T, term b t ∈ S) {s : real D U ⟶ real D B ⊗ real D V} (hs : s ∈ Submodule.span ℂ T) :
    term b s ∈ S :=
  (Submodule.span_le.2 (fun t ht => (Submodule.mem_comap (f := termLin b)).2 (hT t ht)) hs :)

/-- **Every member of a space has a bounded expression** (Lemma 43.2) when the symmetric maps at the words of
its terms are spanned by maps with expressions of size `E_s`: a combination of at most `N` terms
`(b 1_V)(1_i s)` and `1_i s`, `N` the dimension of the Hom space. -/
theorem H_genT_of_span [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] {Es N : ℕ} {i j : Option κ} {U V : Word Λ}
    (hN : Module.finrank ℂ (normal R D i U ⟶ normal R D j V) ≤ N)
    (hR : ∀ (x : bs.idx i j), eqToHom (real_normW R D i (bs.word x)) ≫ bs.map x ≫ eqToHom (real_remW R D j).symm ∈
      G (.tensor (remW Λ i) (symW κ (bs.word x))) (remW Λ j))
    (hsx : ∀ (x : bs.idx i j), ∀ s ∈ 𝒮.S U (.tensor (bs.word x) V), s ∈ Submodule.span ℂ
      {t | GenT d R D G Es (symW κ U) (symW κ (.tensor (bs.word x) V)) (real_symW R D U)
        (real_symW R D (.tensor (bs.word x) V)) t})
    (hs0 : i = j → ∀ s ∈ 𝒮.S U (.tensor .empty V), s ∈ Submodule.span ℂ
      {t | GenT d R D G Es (symW κ U) (symW κ (.tensor .empty V)) (real_symW R D U)
        (real_symW R D (.tensor .empty V)) t})
    {g : normal R D i U ⟶ normal R D j V} (hg : g ∈ H 𝒮 bs i U j V) :
    GenT d R D G (N * (Es + 13) + 1) (normW i U) (normW j V) (real_normW R D i U) (real_normW R D j V) g := by
  classical
  set T0 : Set (normal R D i U ⟶ normal R D j V) :=
    {t | GenT d R D G (Es + 11) (normW i U) (normW j V) (real_normW R D i U) (real_normW R D j V) t} with hT0
  -- every term of a spanning symmetric map has an expression of size `Es + 11`
  have hterm : ∀ (x : bs.idx i j) (t : real D U ⟶ real D (bs.word x) ⊗ real D V),
      GenT d R D G Es (symW κ U) (symW κ (.tensor (bs.word x) V)) (real_symW R D U)
        (real_symW R D (.tensor (bs.word x) V)) t → term (bs.map x) t ∈ T0 := by
    intro x t ht
    have w := GenT.whiskerLeft (d := d) (G := G) (W := remW Λ i) (real_remW R D i) ht
      (real_normW R D i U) (by rw [real_tensor, real_tensor, real_remW, real_symW, real_symW])
    have a := GenT.assoc_inv (d := d) (G := G) (remW Λ i) (symW κ (bs.word x)) (symW κ V) (real_remW R D i)
      (real_symW R D (bs.word x)) (real_symW R D V)
      (by rw [real_tensor, real_tensor, real_remW, real_symW, real_symW])
      (by rw [real_tensor, real_tensor, real_remW, real_symW, real_symW])
    have b : GenT d R D G 1 (.tensor (remW Λ i) (symW κ (bs.word x))) (remW Λ j) (real_normW R D i (bs.word x))
        (real_remW R D j) (bs.map x) := GenN.gen (hR x)
    have w2 := GenT.whiskerRight (d := d) (G := G) (W := symW κ V) (real_symW R D V) b
      (by rw [real_tensor, real_tensor, real_remW, real_symW, real_symW]) (real_normW R D j V)
    exact (GenT.comp w (GenT.comp a w2)).mono (by omega)
  have hterm0 : ∀ (h : i = j) (t : real D U ⟶ real D .empty ⊗ real D V),
      GenT d R D G Es (symW κ U) (symW κ (.tensor .empty V)) (real_symW R D U)
        (real_symW R D (.tensor .empty V)) t → term (h ▸ (ρ_ (rem R i)).hom) t ∈ T0 := by
    rintro rfl t ht
    show term (ρ_ (rem R i)).hom t ∈ T0
    rw [term_rho]
    have l := GenT.leftUnitor (d := d) (G := G) (symW κ V) (real_symW R D V)
      (by rw [real_tensor, real_symW])
    have w := GenT.whiskerLeft (d := d) (G := G) (W := remW Λ i) (real_remW R D i)
      (GenT.comp ht l) (real_normW R D i U) (real_normW R D i V)
    exact w.mono (by omega)
  -- the space lies in the span of `T0`
  have hle : H 𝒮 bs i U j V ≤ Submodule.span ℂ T0 := by
    refine Submodule.span_le.2 ?_
    rintro f (⟨x, s, hs, rfl⟩ | ⟨h, s, hs, rfl⟩)
    · exact term_mem_span_of (bs.map x) (fun t ht => Submodule.subset_span (hterm x t ht)) (hsx x s hs)
    · exact term_mem_span_of _ (fun t ht => Submodule.subset_span (hterm0 h t ht)) (hs0 h s hs)
  -- a linearly independent spanning subset of `T0`
  obtain ⟨T, hTS, hspan, hli⟩ := exists_linearIndependent ℂ T0
  have hfin : T.Finite := hli.setFinite
  have hcard : hfin.toFinset.card ≤ N := by
    have : Fintype T := hfin.fintype
    refine le_trans ?_ hN
    rw [Set.Finite.card_toFinset]
    exact hli.fintype_card_le_finrank
  have hg' : g ∈ Submodule.span ℂ (hfin.toFinset : Set (normal R D i U ⟶ normal R D j V)) := by
    rw [Set.Finite.coe_toFinset, hspan]
    exact hle hg
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hg'
  rw [← hc]
  refine (GenT.finset_sum (GenT.zero _ _) hfin.toFinset c fun t ht => hTS (hfin.mem_toFinset.1 ht)).mono ?_
  have := Nat.mul_le_mul_right (Es + 13) hcard
  rw [show Es + 11 + 2 = Es + 13 by omega]
  omega

end Terms

/-! ### All maps of bounded length -/

/-- The size of one summand `p (p^* f q) q^*`: `2 E_c + N (E_s + 13) + 20` with `E_c = (16 (1 + (e + 1) d₀) + 22) d₀`
bounding the expressions of the encodings. -/
def sharpSz (e d₀ N Es : ℕ) : ℕ :=
  2 * ((16 * (1 + (e + 1) * d₀) + 22) * d₀) + (N * (Es + 13) + 1) + 19

/-- **The size bound of the sharp data**: `K (K (S + 1) + 2) + 1` with `K = max(1, B)^{d₀}` bounding the blocks of
an encoding and `S = sharpSz e d₀ N E_s` the size of one summand. -/
def sharpBound (Bk e d₀ N Es : ℕ) : ℕ :=
  (max 1 Bk) ^ d₀ * ((max 1 Bk) ^ d₀ * (sharpSz e d₀ N Es + 1) + 1 + 1) + 1

/-- **Every map of bounded length has a bounded expression** (Lemmas 43.2 and 43.8) in any family containing
the passages of the letters, the transported blocks of the decompositions and the transported maps `b`, when `H` is
all maps between the encoded normal words, the Hom spaces there have dimension at most `N`, and the symmetric maps
at the words of the terms of `H` are spanned by maps with expressions of size `E_s`. The words of these terms are
bounded in their leaves, empty leaves included: the symmetric suffix of an encoding of a word of `n` leaves has at
most `1 + (e + 1) n` leaves. -/
theorem genAll_of_enc [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    {P : LetterPassages κ Λ R D} {E : Decompositions κ Λ R D} {𝒮 : SymmetricSpaces D d}
    {bs : RemainderMaps κ Λ R D} (hP : P.Unitary d) (hE : E.Isometric d) {Bk e mb d₀ N Es : ℕ}
    (hBk : ∀ i l, (E.blocks i l).length ≤ Bk)
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ e)
    (hbw : ∀ i j (x : bs.idx i j), wleaves (bs.word x) ≤ mb)
    (hL : ∀ a L, P.letter a L ∈ G (.tensor (.letter (.inl a)) (.letter L)) (.tensor (.letter L) (.letter (.inl a))))
    (hB : ∀ i l, ∀ x ∈ E.blocks i l, eqToHom (real_remLetter i l) ≫ x.2.2 ≫ eqToHom (real_normW R D x.1 x.2.1).symm ∈
      G (.tensor (remW Λ i) (.letter (.inr l))) (normW x.1 x.2.1))
    (hR : ∀ i j (x : bs.idx i j), eqToHom (real_normW R D i (bs.word x)) ≫ bs.map x ≫ eqToHom (real_remW R D j).symm ∈
      G (.tensor (remW Λ i) (symW κ (bs.word x))) (remW Λ j))
    (hH : ∀ i U j V, wlen U + wlen V ≤ 2 + (e + 1) * d₀ → H 𝒮 bs i U j V = ⊤)
    (hN : ∀ i U j V, wlen U + wlen V ≤ 2 + (e + 1) * d₀ →
      Module.finrank ℂ (normal R D i U ⟶ normal R D j V) ≤ N)
    (hsym : ∀ U W : Word Λ, wleaves U + wleaves W ≤ 3 + (e + 1) * d₀ + mb → ∀ s ∈ 𝒮.S U W,
      s ∈ Submodule.span ℂ {t | GenT d R D G Es (symW κ U) (symW κ W) (real_symW R D U) (real_symW R D W) t}) :
    GenAll d R D G (sharpBound Bk e d₀ N Es) d₀ := by
  intro X Y hXY f
  set K := (max 1 Bk) ^ d₀ with hK
  set Ec := (16 * (1 + (e + 1) * d₀) + 22) * d₀ with hEc
  have hlX := one_le_wleaves X
  have hlY := one_le_wleaves Y
  -- the encodings and their expressions
  have encX := encodings_genT (d := d) (G := G) P E e hEl hL hB X
  have encY := encodings_genT (d := d) (G := G) P E e hEl hL hB Y
  have szX : encSz e X 1 ≤ Ec := by
    refine (encSz_le e X 1).trans ?_
    rw [hEc]
    have h1 : wleaves X ≤ d₀ := by omega
    exact Nat.mul_le_mul (by nlinarith) h1
  have szY : encSz e Y 1 ≤ Ec := by
    refine (encSz_le e Y 1).trans ?_
    rw [hEc]
    have h1 : wleaves Y ≤ d₀ := by omega
    exact Nat.mul_le_mul (by nlinarith) h1
  have hB1 : 1 ≤ max 1 Bk := le_max_left _ _
  have lenX : (encodings P E X).length ≤ K :=
    (encodings_length_le P E hBk X).trans (Nat.pow_le_pow_right hB1 (by omega))
  have lenY : (encodings P E Y).length ≤ K :=
    (encodings_length_le P E hBk Y).trans (Nat.pow_le_pow_right hB1 (by omega))
  -- `f = Σ_p Σ_q p (p^* f q) q^*`
  have hX := encodings_isometry hP hE X
  have hY := encodings_isometry hP hE Y
  simp only [IsIsometryList] at hX hY
  have e₁ : f = ((encodings P E X).map fun p => ((encodings P E Y).map fun q =>
      p.2.2 ≫ (d.adjoint p.2.2 ≫ f ≫ q.2.2) ≫ d.adjoint q.2.2).sum).sum := by
    conv_lhs => rw [← Category.id_comp f, ← hX, ← Category.comp_id f, ← hY]
    rw [list_sum_comp]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [comp_list_sum, Category.assoc]
  rw [e₁]
  set Sz := sharpSz e d₀ N Es with hSz
  -- every summand has an expression of bounded size
  have hsum : ∀ p ∈ encodings P E X, ∀ q ∈ encodings P E Y,
      GenN d R D G Sz (p.2.2 ≫ (d.adjoint p.2.2 ≫ f ≫ q.2.2) ≫ d.adjoint q.2.2) := by
    intro p hp q hq
    obtain ⟨hlp, gp⟩ := encX p hp
    obtain ⟨hlq, gq⟩ := encY q hq
    have a3 : (e + 1) * wleaves X + (e + 1) * wleaves Y ≤ (e + 1) * d₀ := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hXY
    have hw : wlen p.2.1 + wlen q.2.1 ≤ 2 + (e + 1) * d₀ := by
      have a1 := wlen_le_wleaves p.2.1
      have a2 := wlen_le_wleaves q.2.1
      omega
    have hmid : d.adjoint p.2.2 ≫ f ≫ q.2.2 ∈ H 𝒮 bs p.1 p.2.1 q.1 q.2.1 := by
      rw [hH _ _ _ _ hw]; exact Submodule.mem_top
    have gm := H_genT_of_span (hN _ _ _ _ hw) (hR p.1 q.1)
      (fun x s hs => hsym _ _ (by
        have := hbw _ _ x
        simp only [wleaves]
        omega) s hs)
      (fun _ s hs => hsym _ _ (by simp only [wleaves]; omega) s hs) hmid
    have e := GenT.comp gp (GenT.comp gm (GenT.adjoint gq))
    refine (GenT.to_genN e).mono ?_
    have hS : Sz = 2 * Ec + (N * (Es + 13) + 1) + 19 := rfl
    omega
  have hin : ∀ p ∈ encodings P E X, GenN d R D G (K * (Sz + 1) + 1)
      ((encodings P E Y).map fun q => p.2.2 ≫ (d.adjoint p.2.2 ≫ f ≫ q.2.2) ≫ d.adjoint q.2.2).sum := by
    intro p hp
    refine (GenN.list_sum _ _ fun q hq => hsum p hp q hq).mono ?_
    have := Nat.mul_le_mul_right (Sz + 1) lenY
    omega
  refine (GenN.list_sum _ _ hin).mono ?_
  have := Nat.mul_le_mul_right (K * (Sz + 1) + 1 + 1) lenX
  exact (Nat.add_le_add_right this 1).trans le_rfl

/-- **`GenAll` for the generators of the sharp data** (Section 43 and Lemma 43.8): with `G` the listed generators
`sharpGens` (the swaps, the passages, the blocks of the decompositions, the maps `b` and the listed symmetric maps),
every map between words of at most `d₀` leaves in total has an expression of size at most
`sharpBound B e d₀ N E_s`. -/
theorem genAll_of_sharp [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    {P : LetterPassages κ Λ R D} {E : Decompositions κ Λ R D} {𝒮 : SymmetricSpaces D d}
    {bs : RemainderMaps κ Λ R D} {sg : List (Σ U V : Word Λ, real D U ⟶ real D V)} {lΛ : List Λ} {lκ : List κ}
    {lidx : ∀ i j : Option κ, List (bs.idx i j)} (hP : P.Unitary d) (hE : E.Isometric d)
    (hΛ : ∀ a, a ∈ lΛ) (hκ : ∀ l, l ∈ lκ) (hidx : ∀ i j (x : bs.idx i j), x ∈ lidx i j) {Bk e mb d₀ N Es : ℕ}
    (hBk : ∀ i l, (E.blocks i l).length ≤ Bk)
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ e)
    (hbw : ∀ i j (x : bs.idx i j), wleaves (bs.word x) ≤ mb)
    (hH : ∀ i U j V, wlen U + wlen V ≤ 2 + (e + 1) * d₀ → H 𝒮 bs i U j V = ⊤)
    (hN : ∀ i U j V, wlen U + wlen V ≤ 2 + (e + 1) * d₀ →
      Module.finrank ℂ (normal R D i U ⟶ normal R D j V) ≤ N)
    (hsym : ∀ U W : Word Λ, wleaves U + wleaves W ≤ 3 + (e + 1) * d₀ + mb → ∀ s ∈ 𝒮.S U W,
      s ∈ Submodule.span ℂ {t | GenT d R D (sharpGens P E bs sg lΛ lκ lidx) Es (symW κ U) (symW κ W)
        (real_symW R D U) (real_symW R D W) t}) :
    GenAll d R D (sharpGens P E bs sg lΛ lκ lidx) (sharpBound Bk e d₀ N Es) d₀ :=
  genAll_of_enc hP hE hBk hEl hbw (letter_mem hΛ hκ) (fun i l _ hx => block_mem hκ i l hx)
    (fun _ _ x => rmap_mem hκ hidx x) hH hN hsym

end SymPlGH.Decision.Spaces.Graded
