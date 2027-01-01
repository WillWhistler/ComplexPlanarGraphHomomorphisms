module

public import SymPlGH.Decision.Spaces.Graded.GenNSharpAll
public import SymPlGH.Decision.Spaces.Graded.SymHsymUnits

/-!
# Bounded expressions of all maps, counted in wires (Theorem 44.4, Step 5; Table 44.lengths)

A map between plain strings of `a` wires has an encoding with at most `n_cmp · a` exchangeable
wires, `n_cmp` the bound of the exchangeable wires of a comparison (Lemma 43.7): the
normal word of an encoding of a word `X` from a normal word `R_i U` has at most
`|U| + e |X|` letters, for comparisons into words of at most `e ≥ 1` letters (`wlen_enc_le`). So
`GenAll` needs the spaces of the sharp data only up to `e d₀` exchangeable wires
(`genAll_of_enc_wires`, `genAll_of_sharp_wires`), for maps between words of at most `d₀` leaves.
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

section Wires

variable {P : LetterPassages κ Λ R D} {E : Decompositions κ Λ R D}

/-- **The normal words of the encodings, in wires.** -/
theorem wlen_enc_le {ew : ℕ} (hEw : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ ew) (hew : 1 ≤ ew) :
    ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ), ∀ p ∈ enc P E Y i U, wlen p.2.1 ≤ wlen U + ew * wlen Y
  | .empty, i, U, p, hp => by
    simp only [enc, List.mem_singleton] at hp
    subst hp; simp [wlen]
  | .letter (.inl a), i, U, p, hp => by
    simp only [enc, List.mem_singleton] at hp
    subst hp; simp only [wlen]; omega
  | .letter (.inr l), i, U, p, hp => by
    simp only [enc, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have := hEw i l x hx
    simp only [wlen]; omega
  | .tensor Y₁ Y₂, i, U, p, hp => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨p₁, hp₁, q, hq, rfl⟩ := hp
    have h1 := wlen_enc_le hEw hew Y₁ i U p₁ hp₁
    have h2 := wlen_enc_le hEw hew Y₂ p₁.1 p₁.2.1 q hq
    simp only [wlen, Nat.mul_add] at h1 h2 ⊢
    omega

theorem wlen_encodings_le {ew : ℕ} (hEw : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ ew) (hew : 1 ≤ ew)
    (X : Word (Λ ⊕ κ)) : ∀ p ∈ encodings P E X, wlen p.2.1 ≤ ew * wlen X := by
  intro p hp
  simp only [encodings, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have := wlen_enc_le hEw hew X none .empty q hq
  simpa [wlen] using this

end Wires

/-- **Every map of bounded length has a bounded expression** (Lemma 43.7) in any family containing
the passages of the letters, the transported blocks of the decompositions and the transported maps `b`, when `H` is
all maps between the encoded normal words, the Hom spaces there have dimension at most `N`, and the symmetric maps
at the words of the terms of `H` are spanned by maps with expressions of size `E_s`. The words of these terms are
bounded in their leaves, empty leaves included: the symmetric suffix of an encoding of a word of `n` leaves has at
most `1 + (e + 1) n` leaves. -/
theorem genAll_of_enc_wires [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    {P : LetterPassages κ Λ R D} {E : Decompositions κ Λ R D} {𝒮 : SymmetricSpaces D d}
    {bs : RemainderMaps κ Λ R D} (hP : P.Unitary d) (hE : E.Isometric d) {Bk e mb d₀ N Es : ℕ}
    (hBk : ∀ i l, (E.blocks i l).length ≤ Bk)
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ e)
    {ew : ℕ} (hEw : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ ew) (hew : 1 ≤ ew)
    (hbw : ∀ i j (x : bs.idx i j), wleaves (bs.word x) ≤ mb)
    (hL : ∀ a L, P.letter a L ∈ G (.tensor (.letter (.inl a)) (.letter L)) (.tensor (.letter L) (.letter (.inl a))))
    (hB : ∀ i l, ∀ x ∈ E.blocks i l, eqToHom (real_remLetter i l) ≫ x.2.2 ≫ eqToHom (real_normW R D x.1 x.2.1).symm ∈
      G (.tensor (remW Λ i) (.letter (.inr l))) (normW x.1 x.2.1))
    (hR : ∀ i j (x : bs.idx i j), eqToHom (real_normW R D i (bs.word x)) ≫ bs.map x ≫ eqToHom (real_remW R D j).symm ∈
      G (.tensor (remW Λ i) (symW κ (bs.word x))) (remW Λ j))
    (hH : ∀ i U j V, wlen U + wlen V ≤ ew * d₀ → H 𝒮 bs i U j V = ⊤)
    (hN : ∀ i U j V, wlen U + wlen V ≤ ew * d₀ →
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
    have hw : wlen p.2.1 + wlen q.2.1 ≤ ew * d₀ := by
      have a1 := wlen_encodings_le hEw hew X p hp
      have a2 := wlen_encodings_le hEw hew Y q hq
      have b1 := wlen_le_wleaves X
      have b2 := wlen_le_wleaves Y
      have : ew * wlen X + ew * wlen Y ≤ ew * d₀ := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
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

/-- **`GenAll` for the generators of the sharp data** (Lemma 43.7): with `G` the listed generators
`sharpGens` (the swaps, the passages, the blocks of the decompositions, the maps `b` and the listed symmetric maps),
every map between words of at most `d₀` leaves in total has an expression of size at most
`sharpBound B e d₀ N E_s`. -/
theorem genAll_of_sharp_wires [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    {P : LetterPassages κ Λ R D} {E : Decompositions κ Λ R D} {𝒮 : SymmetricSpaces D d}
    {bs : RemainderMaps κ Λ R D} {sg : List (Σ U V : Word Λ, real D U ⟶ real D V)} {lΛ : List Λ} {lκ : List κ}
    {lidx : ∀ i j : Option κ, List (bs.idx i j)} (hP : P.Unitary d) (hE : E.Isometric d)
    (hΛ : ∀ a, a ∈ lΛ) (hκ : ∀ l, l ∈ lκ) (hidx : ∀ i j (x : bs.idx i j), x ∈ lidx i j) {Bk e mb d₀ N Es : ℕ}
    (hBk : ∀ i l, (E.blocks i l).length ≤ Bk)
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ e)
    {ew : ℕ} (hEw : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ ew) (hew : 1 ≤ ew)
    (hbw : ∀ i j (x : bs.idx i j), wleaves (bs.word x) ≤ mb)
    (hH : ∀ i U j V, wlen U + wlen V ≤ ew * d₀ → H 𝒮 bs i U j V = ⊤)
    (hN : ∀ i U j V, wlen U + wlen V ≤ ew * d₀ →
      Module.finrank ℂ (normal R D i U ⟶ normal R D j V) ≤ N)
    (hsym : ∀ U W : Word Λ, wleaves U + wleaves W ≤ 3 + (e + 1) * d₀ + mb → ∀ s ∈ 𝒮.S U W,
      s ∈ Submodule.span ℂ {t | GenT d R D (sharpGens P E bs sg lΛ lκ lidx) Es (symW κ U) (symW κ W)
        (real_symW R D U) (real_symW R D W) t}) :
    GenAll d R D (sharpGens P E bs sg lΛ lκ lidx) (sharpBound Bk e d₀ N Es) d₀ :=
  genAll_of_enc_wires hP hE hBk hEl hEw hew hbw (letter_mem hΛ hκ) (fun i l _ hx => block_mem hκ i l hx)
    (fun _ _ x => rmap_mem hκ hidx x) hH hN hsym


section Units

open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Compile
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Univ SymPlGH.Decision.Bounded

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K} {D : Bool → K}
  (Z : CentralLetters D dK) {r : 𝟙_ K ⟶ D false ⊗ D true} {s : 𝟙_ K ⟶ D true ⊗ D false}

/-- **Every map of bounded length has a bounded expression in the generators of the bounded sharp data at a target
whose unit need not be simple** (Lemmas 43.1 and 43.stable-gives): `genAll_sharpData` with the symmetric maps
spanned through the simple units of the unit (`hsym_stSpaces_units`) in place of one ordinary fibre. -/
theorem genAll_sharpData_units_wires (rows : ∀ X : K, dK.toComplexDagger.RowState X)
    (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y)) (hc : ConjugateCups K dK D r s)
    (hex : s ≫ Z.hb true (D false) = r) {p₀ : ℕ}
    (hK : ∀ w : Word Bool, 0 < wlen w → Module.finrank ℂ (𝟙_ K ⟶ real D w) ≤ p₀ ^ wlen w) {m : ℕ}
    {κ : Type} {R : κ → K} {bs : RemainderMaps κ Bool R D} {E : Decompositions κ Bool R D} {lκ : List κ}
    {lidx : ∀ i j : Option κ, List (bs.idx i j)} (hκ : ∀ l, l ∈ lκ) (hidx : ∀ i j (x : bs.idx i j), x ∈ lidx i j)
    (hcan : ∀ i j (x : bs.idx i j), ∃ l : List Bool, bs.word x = canonL l ∧ l.length ≤ m)
    (hA : AppendChecks (stSpaces (d := dK) fin r s m) bs (centralPassages R Z) E (listGens (stGens fin r s m)))
    {Bk e d₀ N : ℕ} (hBk : ∀ i l, (E.blocks i l).length ≤ Bk)
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ e)
    {ew : ℕ} (hEw : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ ew) (hew : 1 ≤ ew)
    (hH : ∀ i U j V, wlen U + wlen V ≤ ew * d₀ → H (stSpaces (d := dK) fin r s m) bs i U j V = ⊤)
    (hN : ∀ i U j V, wlen U + wlen V ≤ ew * d₀ →
      Module.finrank ℂ (normal R D i U ⟶ normal R D j V) ≤ N) :
    GenAll dK R D (sharpGens (centralPassages R Z) E bs (stGens fin r s m) [true, false] lκ lidx)
      (sharpBound Bk e d₀ N (symEsU p₀ m (3 + (e + 1) * d₀ + (m + 1)))) d₀ := by
  have := fin
  have hΛ : ∀ a : Bool, a ∈ [true, false] := by decide
  refine genAll_of_sharp_wires (mb := m + 1) hA.unitary hA.isometric hΛ hκ hidx hBk hEl hEw hew ?_ hH hN ?_
  · intro i j x
    obtain ⟨l, hl, hlm⟩ := hcan i j x
    rw [hl]
    exact (wleaves_canonL_le l).trans (by omega)
  · exact hsym_stSpaces_units rows fin hc hex hK m hΛ _


end Units

end SymPlGH.Decision.Spaces.Graded
