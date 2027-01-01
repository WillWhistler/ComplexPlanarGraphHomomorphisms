module

public import SymPlGH.Decision.Loops.Cut.Natural

/-!
# Loop letters at a simple unit (Section 44)

Section 44, loop letters: for a positive or negative grading letter `s` a path at `o` realizing the edge word
of that letter is taken. Every edge has a nonzero corner, at least one,
with the prescribed vertices. Join consecutive choices by chain paths inside their vertices, and join the two
ends to `o` in the same way. A word with `j` edges then gives length at most `j + (j + 1) k`, and Theorem 44.3
shows that the path is nonzero. Take its dual as `s̄`, using reversed paths for inverse letters. Use
any genuine cups in `C`. Their two
Grams are positive scalars on `o`. ... Then `s A s̄` for the unit and every alphabet letter `A` has chain length
at most `2 b_s + a` by the chain-length bounds, since `s` is a path (Section 44).

`LoopLetterFacts` records the facts of Theorem 44.3 and Section 44 used here: a nonzero corner for every edge
(`corner`), nonzero chain paths of length at most `k - 1` between the units of a class (`link`), and the two cups
of a fitting path of nonzero occurrences at a simple unit, with positive scalar Grams (`cups`). A based edge word
is realized by a fitting token word of nonzero occurrences of length at most `j + (j + 1)(k - 1)` (`realize`,
`loopLetter`), and its wrap of an object of chain length `a` has chain length at most `2|s| + a`
(`CutFacts.CL_wrap`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {g : LoopGraph}

namespace CutSetting

variable (S : CutSetting g d)

/-- A nonzero occurrence. -/
def NZ (t : Tok S.m S.Γ) : Prop := 𝟙 (S.obj t) ≠ 0

/-- **The two cups of a cut path at a simple unit** (Section 44: any genuine cups in `C` serve, and their two
Grams are positive scalars on `o`): cups `c : 1 → X Xᵛ` and `r : 1 → Xᵛ X`, with `Xᵛ` the dual path, the two
snakes, and Grams `c* c`, `r* r` positive multiples of the simple unit `o_a`. -/
structure PathCups (a : Fin S.m) (X : List (Tok S.m S.Γ)) where
  c : 𝟙_ (TargetRanges d) ⟶ S.path X ⊗ S.path (dualW Tok.dual X)
  r : 𝟙_ (TargetRanges d) ⟶ S.path (dualW Tok.dual X) ⊗ S.path X
  zig : S.path (dualW Tok.dual X) ◁ c ≫ (α_ _ _ _).inv ≫ (DaggerKaroubi.monoidalDagger d).adjoint r ▷ _ =
    (ρ_ _).hom ≫ (λ_ _).inv
  zag : c ▷ S.path X ≫ (α_ _ _ _).hom ≫ S.path X ◁ (DaggerKaroubi.monoidalDagger d).adjoint r =
    (λ_ _).hom ≫ (ρ_ _).inv
  μ : ℝ
  μ_pos : 0 < μ
  gram_c : c ≫ (DaggerKaroubi.monoidalDagger d).adjoint c = (μ : ℂ) • unitK d (S.o a)
  lam : ℝ
  lam_pos : 0 < lam
  gram_r : r ≫ (DaggerKaroubi.monoidalDagger d).adjoint r = (lam : ℂ) • unitK d (S.o a)

end CutSetting

/-- **The facts of Section 44 and Theorem 44.3 for loop letters.** -/
structure LoopLetterFacts (S : CutSetting g d) (k : ℕ) : Prop where
  /-- Section 44: each edge has at least one nonzero corner with the prescribed vertices (Theorem 44.3: the
  corners of `W` have full support). -/
  corner : ∀ x : g.Letter, ∃ t : Tok S.m S.Γ, S.lab t = some x ∧ S.ok t ∧ S.NZ t
  /-- Section 44: any two units in a class are connected by a nonzero chain path of length at most `k - 1`. -/
  link : ∀ a b, S.cls a = S.cls b → ∃ B : List (Tok S.m S.Γ), (∀ t ∈ B, S.lab t = none) ∧
    B.length ≤ k - 1 ∧ S.FitsFrom a b B ∧ ∀ t ∈ B, S.NZ t
  /-- Section 44: such a path is nonzero by Theorem 44.3 ... Use any genuine cups in `C`. Their two Grams are
  positive scalars on `o` (Theorem 44.3): a nonempty fitting path of nonzero occurrences from a simple unit to itself
  has the two cups with positive scalar Grams. -/
  cups : ∀ (a : Fin S.m) (X : List (Tok S.m S.Γ)), S.FitsFrom a a X → X ≠ [] → (∀ t ∈ X, S.NZ t) →
    Nonempty (S.PathCups a X)

namespace LoopLetterFacts

variable {S : CutSetting g d} {k : ℕ}

/-- **Realizing an edge word by a fitting path of nonzero occurrences** (Section 44): a corner for each edge,
linked by chain paths within their vertices and to the two ends. -/
theorem realize (L : LoopLetterFacts S k) :
    ∀ (w : List g.Letter) (a b : Fin S.m), g.Path (S.cls a) (S.cls b) w →
      ∃ X : List (Tok S.m S.Γ), S.FitsFrom a b X ∧ edgeStr S.lab X = w ∧
        X.length ≤ w.length + (w.length + 1) * (k - 1) ∧ ∀ t ∈ X, S.NZ t
  | [], a, b, h => by
    obtain ⟨B, hBc, hBl, hBf, hBn⟩ := L.link a b h
    refine ⟨B, hBf, ChainLengths.edgeStr_chain S.lab hBc, by simpa using hBl, hBn⟩
  | x :: w, a, b, ⟨hsrc, hw⟩ => by
    obtain ⟨t, ht, hok, hnz⟩ := L.corner x
    have hv := S.vertex [t] ⟨rfl, hok, rfl⟩
    rw [S.edgeStr_single ht] at hv
    obtain ⟨hs, ht'⟩ := hv
    -- the corner goes from the class of its left unit, which is the source of the edge
    have hcls : S.cls a = S.cls t.lu := by rw [← hsrc, hs]
    have hcls' : S.cls t.ru = g.tgt x := by
      have : g.Path (g.tgt x) (S.cls t.ru) [] := ht'
      exact this.symm
    obtain ⟨B, hBc, hBl, hBf, hBn⟩ := L.link a t.lu hcls
    obtain ⟨X, hXf, hXe, hXl, hXn⟩ := L.realize w t.ru b (by rw [hcls']; exact hw)
    refine ⟨B ++ t :: X, ?_, ?_, ?_, ?_⟩
    · exact (S.fits_append B (t :: X)).2 ⟨t.lu, hBf, rfl, hok, hXf⟩
    · rw [ChainLengths.edgeStr_append, ChainLengths.edgeStr_chain S.lab hBc,
        show t :: X = [t] ++ X from rfl, ChainLengths.edgeStr_append, S.edgeStr_single ht, hXe]
      rfl
    · simp only [List.length_append, List.length_cons]
      have e : (w.length + 1 + 1) * (k - 1) = (w.length + 1) * (k - 1) + (k - 1) := Nat.succ_mul _ _
      generalize (w.length + 1) * (k - 1) = T at e hXl
      omega
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact hBn y hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact hnz
        · exact hXn y hy

/-- **A loop letter** (Section 44): a nonempty based edge word at the vertex of a simple unit `o_a` is realized by a
fitting path of nonzero occurrences from `o_a` to itself, of length at most `j + (j + 1)(k - 1)`, with the two
cups of positive scalar Grams. -/
theorem loopLetter (L : LoopLetterFacts S k) (a : Fin S.m) (w : List g.Letter) (hw0 : w ≠ [])
    (hw : g.Path (S.cls a) (S.cls a) w) :
    ∃ X : List (Tok S.m S.Γ), S.FitsFrom a a X ∧ edgeStr S.lab X = w ∧
      X.length ≤ w.length + (w.length + 1) * (k - 1) ∧ Nonempty (S.PathCups a X) := by
  obtain ⟨X, hXf, hXe, hXl, hXn⟩ := L.realize w a a hw
  have hX0 : X ≠ [] := by
    rintro rfl
    exact hw0 hXe.symm
  exact ⟨X, hXf, hXe, hXl, L.cups a X hXf hX0 hXn⟩

end LoopLetterFacts

namespace CutFacts

variable {S : CutSetting g d} {k ℓ : ℕ}

/-- **The wrap of an object by a cut path** (Section 44: then `s A s̄` has chain length at most `2 b_s + a`,
since `s` is a path). -/
theorem CL_wrap (F : CutFacts S k ℓ) (sums : HasOrthSums d) (X : List (Tok S.m S.Γ)) {A : TargetRanges d}
    {a : ℕ} (hA : (F.chainLengths sums).CL A a) :
    (F.chainLengths sums).CL (S.path X ⊗ (A ⊗ S.path (dualW Tok.dual X)) : TargetRanges d)
      (2 * X.length + a) := by
  have h := ChainLengths.matching' (C := F.chainLengths sums) (X := X) (Y := X) rfl hA
  refine h.mono ?_
  change X.length + a + X.length ≤ 2 * X.length + a
  omega

end CutFacts

end SymPlGH.Decision.Loops.Cut
