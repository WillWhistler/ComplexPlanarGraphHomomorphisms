module

public import SymPlGH.Decision.Spaces.Words.WordLemma

/-!
# Maps to the unit in the word spaces of the even branch

Section 42 (with scalar coefficients, no symmetric letters, the summands `H_i` called names, `H_0 = ℂ`, and
only the identity `b`'s, the blocks after decomposition are zero between different names) and Theorem 42.1 (for
separate regions each `b^*` uses only name zero).

When no remainder map leads from `R_i` to `R_j` and `i ≠ j`, the space `H(iU, jV)` of Lemma 43.2 is
zero (`H_eq_bot`). Hence a map `f : X → 1` encoded in `H` vanishes on every block of the encoding of
`X` whose name has no remainder map to `R₀` (`Hfam_unit_block_zero`): `p* ≫ f = 0`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- With no remainder map from `R_i` to `R_j` and `i ≠ j`, the space `H(iU, jV)` is zero. -/
theorem H_eq_bot (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D) {i j : Option κ}
    (hij : i ≠ j) (hb : IsEmpty (bs.idx i j)) (U V : Word Λ) : H 𝒮 bs i U j V = ⊥ := by
  unfold H
  rw [Submodule.span_eq_bot]
  rintro f (⟨x, _⟩ | ⟨h, _⟩)
  · exact hb.elim x
  · exact absurd h hij

/-- **Maps to the unit use only name zero** (for Theorem 42.1). A map `f : X → 1` encoded in `H` vanishes
on every block of the encoding of `X` whose name `i ≠ R₀` has no remainder map to `R₀`. -/
theorem Hfam_unit_block_zero (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D)
    (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D) (hP : P.Unitary d)
    (hE : E.Isometric d) {X : Word (Λ ⊕ κ)}
    {f : real (gl R D) X ⟶ real (gl R D) .empty} (hf : f ∈ Hfam 𝒮 bs P E X .empty)
    {p : Block R D (real (gl R D) X)} (hp : p ∈ encodings P E X) (hne : p.1 ≠ none)
    (hb : IsEmpty (bs.idx p.1 none)) : d.adjoint p.2.2 ≫ f = 0 := by
  let q₀ : Block R D (real (gl R D) (.empty : Word (Λ ⊕ κ))) :=
    ⟨none, .empty, start .empty ≫ (ρ_ _).hom⟩
  have hq₀ : q₀ ∈ encodings P E (.empty : Word (Λ ⊕ κ)) := by
    simp [encodings, enc, q₀]
  have hzero : d.adjoint p.2.2 ≫ f ≫ q₀.2.2 = 0 := by
    have := hf p hp q₀ hq₀
    rw [H_eq_bot 𝒮 bs hne hb] at this
    exact (Submodule.mem_bot ℂ).mp this
  have unit : q₀.2.2 ≫ d.adjoint q₀.2.2 = 𝟙 _ := by
    have := encodings_isometry hP hE (.empty : Word (Λ ⊕ κ))
    simpa [IsIsometryList, encodings, enc, q₀] using this
  calc d.adjoint p.2.2 ≫ f = (d.adjoint p.2.2 ≫ f ≫ q₀.2.2) ≫ d.adjoint q₀.2.2 := by
        rw [Category.assoc, Category.assoc, unit, Category.comp_id]
    _ = 0 := by rw [hzero, Limits.zero_comp]

/-- **The block test at the unit for two intervals** (Theorem 42.1: for a single region `b^*` on two
intervals is a combination of the indicated `d^*` after decomposition, by the block test at the
unit). If every generated map is encoded in `H`, then for a generated region map `g : Y₁ Y₂ → 1`
and generated maps `c₁ : W₁ → Y₁`, `c₂ : W₂ → Y₂` (columns of names), the map
`(c₁ ⊗ c₂) ≫ g : W₁ W₂ → 1` vanishes on every block of the encoding of `W₁ W₂` whose name `≠ R₀` has
no remainder map to `R₀`. -/
theorem generated_pair_block_zero (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D)
    (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D) (hP : P.Unitary d)
    (hE : E.Isometric d) {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    (hfam : ∀ {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}, Generated d G f →
      f ∈ Hfam 𝒮 bs P E X Y)
    {Y₁ Y₂ W₁ W₂ : Word (Λ ⊕ κ)}
    {g : real (gl R D) (.tensor Y₁ Y₂) ⟶ real (gl R D) .empty} (hg : Generated d G g)
    {c₁ : real (gl R D) W₁ ⟶ real (gl R D) Y₁} (h₁ : Generated d G c₁)
    {c₂ : real (gl R D) W₂ ⟶ real (gl R D) Y₂} (h₂ : Generated d G c₂)
    {p : Block R D (real (gl R D) (.tensor W₁ W₂))}
    (hp : p ∈ encodings P E (.tensor W₁ W₂)) (hne : p.1 ≠ none)
    (hb : IsEmpty (bs.idx p.1 none)) :
    d.adjoint p.2.2 ≫ ((c₁ ⊗ₘ c₂) ≫ g) = 0 := by
  have hgen : Generated d G (X := .tensor W₁ W₂) (Y := .empty)
      ((c₁ ⊗ₘ c₂) ≫ g) := .comp (.tensor h₁ h₂) hg
  exact Hfam_unit_block_zero 𝒮 bs P E hP hE (hfam hgen) hp hne hb

/-- **The block test at the unit for one interval** (Theorem 42.1: for separate regions each `b^*`
uses only name zero): for a generated `g : Y → 1` and a generated `c : W → Y`, the map `c ≫ g`
vanishes on every block of the encoding of `W` of name `≠ R₀` without remainder map to `R₀`. -/
theorem generated_single_block_zero (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D)
    (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D) (hP : P.Unitary d)
    (hE : E.Isometric d) {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    (hfam : ∀ {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}, Generated d G f →
      f ∈ Hfam 𝒮 bs P E X Y)
    {Y W : Word (Λ ⊕ κ)}
    {g : real (gl R D) Y ⟶ real (gl R D) .empty} (hg : Generated d G g)
    {c : real (gl R D) W ⟶ real (gl R D) Y} (hc : Generated d G c)
    {p : Block R D (real (gl R D) W)}
    (hp : p ∈ encodings P E W) (hne : p.1 ≠ none)
    (hb : IsEmpty (bs.idx p.1 none)) :
    d.adjoint p.2.2 ≫ (c ≫ g) = 0 :=
  Hfam_unit_block_zero 𝒮 bs P E hP hE (hfam (.comp hc hg)) hp hne hb

end SymPlGH.Decision.Even
