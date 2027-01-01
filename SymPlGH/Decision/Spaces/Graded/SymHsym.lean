module

public import SymPlGH.Decision.Spaces.Graded.SymRead
public import SymPlGH.Decision.Bounded.QueryCover
public import SymPlGH.Decision.Bounded.ShapeNorm

/-!
# The symmetric maps of the sharp data have bounded expressions (Section 44)

Lemma 43.1 (computing the list: this search terminates uniformly in the tuples; the computed list is then
evaluated at the supplied concrete matrices. Any diagram has a compatible family of images at the actual fibres,
so its value is in the span by joint faithfulness), with Theorem 45.2 (the universal diagram lists
of Lemma 43.1 are computed first. That preliminary algorithm uses only the integer shapes), for the
symmetric maps `stSpaces fin r s m`
of the sharp data of Lemma 43.8 in a target whose symmetric words have an ordinary fibre `φ` of dimension at most `p`:

* `mem_span_lvalC`: every symmetric map between two words is a combination of the values of the token lists of the
  universal list of the universal symmetric shape at these words (the compatible family of its reading by `φ` is a
  combination of the families of the listed diagrams, by the spanning prefix property, and `φ` is faithful);
* `symEs p m L`: twice the length of the longest token list of the universal lists at the pairs of words of depth at
  most `L`, plus one;
* `hsym_stSpaces`: **every symmetric map between words of at most `L` leaves in all is a combination of maps with
  generating expressions of size at most `symEs p m L`** in the generators of the sharp data — the hypothesis `hsym`
  of `genAll_of_sharp`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Univ SymPlGH.Decision.Bounded

universe u v

/-! ### The expression bound -/

/-- The longest token list of the universal lists of `symShape p m` at the pairs of words of depth at most `L`. -/
def symTok (p m L : ℕ) : ℕ :=
  ((wordsD 2 L).flatMap fun U => (wordsD 2 L).flatMap fun V =>
    ((symShape p m).univQ (encW U) (encW V)).map List.length).foldr max 0

/-- **The expression bound of the symmetric maps** of the sharp data at words of at most `L` leaves in all. -/
def symEs (p m L : ℕ) : ℕ := 2 * symTok p m L + 1

/-- Every universal query list of the symmetric shape at words of depth at most `L` has length at
    most the token bound. -/
theorem length_le_symTok {p m L : ℕ} {U V : Word ℕ} (hU : U ∈ wordsD 2 L) (hV : V ∈ wordsD 2 L) {l : List ℕ}
    (hl : l ∈ (symShape p m).univQ (encW U) (encW V)) : l.length ≤ symTok p m L :=
  SymPlGH.Decision.Bounded.le_foldr_max
    (List.mem_flatMap.2 ⟨U, hU, List.mem_flatMap.2 ⟨V, hV, List.mem_map.2 ⟨l, hl, rfl⟩⟩⟩)

/-- Every Boolean word of depth at most `L` occurs, in coded form, in `wordsD 2 L`. -/
theorem wE_mem_wordsD : ∀ (L : ℕ) (U : Word Bool), wdepth U ≤ L → wE U ∈ wordsD 2 L
  | 0, .empty, _ => by simp [wordsD, wE]
  | L + 1, .empty, _ => by simp [wordsD, wE]
  | 0, .letter b, _ => by cases b <;> simp [wordsD, wE]
  | L + 1, .letter b, _ => by cases b <;> simp [wordsD, wE]
  | 0, .tensor U V, h => absurd h (by simp [wdepth])
  | L + 1, .tensor U V, h => by
    simp only [wdepth] at h
    simp only [wordsD, List.mem_append, List.mem_flatMap, List.mem_map, wE]
    exact Or.inr ⟨wE U, wE_mem_wordsD L U (by omega), wE V, wE_mem_wordsD L V (by omega), rfl⟩

/-- The depth of a word is less than its number of leaves. -/
theorem wdepth_lt_wleaves {α : Type} : ∀ U : Word α, wdepth U < wleaves U
  | .empty => by simp [wdepth, wleaves]
  | .letter _ => by simp [wdepth, wleaves]
  | .tensor U V => by
    have := wdepth_lt_wleaves U
    have := wdepth_lt_wleaves V
    simp only [wdepth, wleaves]
    omega

/-! ### The spans -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {D : Bool → C}
  {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ}
  (φ : SymFibre Z r s p) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (m : ℕ)

/-- The source of a listed generator of the symmetric shape is the source of its index word. -/
theorem gsrc_symShape_lt {k : ℕ} (hk : k < (symIdx p m).length) :
    gsrc (symShape p m).ugens k = (symIdxW (symIdx p m)[k]).1 := by
  have hkA : k < (symShape p m).allSym.length := by rw [symShape_allSym_length]; omega
  rw [gsrc, ugens_getD (symShape p m) hkA, symShape_gen_lt m hk, wB_decW_tB]

/-- The target of a listed generator of the symmetric shape is the target of its index word. -/
theorem gtgt_symShape_lt {k : ℕ} (hk : k < (symIdx p m).length) :
    gtgt (symShape p m).ugens k = (symIdxW (symIdx p m)[k]).2 := by
  have hkA : k < (symShape p m).allSym.length := by rw [symShape_allSym_length]; omega
  rw [gtgt, ugens_getD (symShape p m) hkA, symShape_gen_lt m hk, wB_decW_tB]

/-- The given maps of the reading are flat matrices of the sizes of their words. -/
theorem tBoxed_tabC : TBoxed (symDim φ) (symShape p m).ugens (tabC (d := d) φ fin m) := by
  intro k hk h0
  rw [symShape_ugens_length] at hk
  by_cases hk1 : k < (symIdx p m).length
  · rw [gsrc_symShape_lt m hk1, gtgt_symShape_lt m hk1]
    show Boxed _ _ (tabC φ fin m k)
    rw [tabC, dite_of hk1]
    exact boxed_matFM _
  · exfalso
    have hkA : k < (symShape p m).allSym.length := by rw [symShape_allSym_length]; omega
    rw [gkind, ugens_getD (symShape p m) hkA, ukind_symShape_ge m (not_lt.1 hk1)] at h0
    exact absurd h0 (by norm_num)

include φ in
/-- **Every symmetric map of the sharp data between two words is a combination of the values of the listed token
lists** of the universal list at these words (Lemma 43.1): its reading by the fibre is a compatible family, hence a
combination of the readings of the listed diagrams, and the fibre is faithful. -/
theorem mem_span_lvalC (hp : ∀ l ∈ boolLists m, Module.finrank ℂ (𝟙_ C ⟶ real D (canonL l)) ≤ p ^ l.length)
    (U V : Word Bool) {f : real D U ⟶ real D V} (hf : f ∈ (stSpaces (d := d) fin r s m).S U V) :
    f ∈ Submodule.span ℂ
      {g | ∃ l ∈ (symShape p m).univQ (tB U) (tB V), g = lvalC (d := d) Z r s p fin m U V l} := by
  have hok := symShape_ok p m
  have gok := gsOK_ugens hok
  have hTB := tBoxed_tabC φ fin m
  have hP := (symShape p m).prefixOK_univQ hok (tB U) (tB V)
  rw [wB_decW_tB, wB_decW_tB] at hP
  have hfam : ∀ g ∈ Submodule.span ℂ (valsC (d := d) fin Z r s p m U V),
      FCompat (fun _ : Fin 1 => symDim φ) (symShape p m).ugens (fun _ => tabC φ fin m) U V
        (fun _ => rdC φ g) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨t, ht⟩ := hg
      exact fcompat_ov gok (fun _ => symDim φ) (fun _ => tabC φ fin m) (fun _ => hTB) t (fun _ => rdC φ g)
        (fun _ => ov_rdC φ fin m t _ ht)
    | zero =>
      have e : (fun _ : Fin 1 => rdC φ (0 : real D U ⟶ real D V)) = fun _ => 0 :=
        funext fun _ => rdC_zero φ U V
      rw [e]
      exact FCompat.zero
    | add a b _ _ ia ib =>
      have e : (fun _ : Fin 1 => rdC φ (a + b)) = (fun _ => rdC φ a) + (fun _ => rdC φ b) := by
        funext i
        simp only [Pi.add_apply, ← rdCL_apply, map_add]
      rw [e]
      exact FCompat.add ia ib
    | smul c a _ ia =>
      have e : (fun _ : Fin 1 => rdC φ (c • a)) = c • (fun _ => rdC φ a) := by
        funext i
        simp only [Pi.smul_apply, ← rdCL_apply, map_smul]
      rw [e]
      exact FCompat.smul c ia
  have hcomp := hfam f (stSpaces_le_span_tvC (Z := Z) hp U V hf)
  obtain ⟨c, hc⟩ := hP 1 (le_of_eq rfl) (fun _ => symDim φ) (fun _ => symDim_le φ) (fun _ => tabC φ fin m)
    (fun _ => hTB) (fun _ => rdC φ f) (fun _ => boxed_matFM _) hcomp
  have h0 := hc 0
  simp only [pv_eqC φ fin m] at h0
  have hf' : f = ∑ l : Fin ((symShape p m).univQ (tB U) (tB V)).length,
      c l • lvalC (d := d) Z r s p fin m U V ((symShape p m).univQ (tB U) (tB V))[l] := by
    apply rdC_injective φ U V
    rw [h0, ← rdCL_apply, map_sum]
    simp only [map_smul, rdCL_apply]
  rw [hf']
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩)

end SymPlGH.Decision.Spaces.Graded
