module

public import SymPlGH.Decision.Spaces.Graded.SymSpan
public import SymPlGH.Decision.Compile.Bal.Univ.WordReadOps
public import SymPlGH.Decision.Compile.Bal.Univ.ModelRead
public import SymPlGH.Decision.Compile.Bal.ListTok

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ordinary reading of the values of expressions (Lemma 43.1)

Lemma 43.1, the joint calculation (each generator is read at the tuple entry of its specified type, with
ordinary cups, flips and adjoints) and the ordinary fibres and their sizes, in a target `C` whose symmetric words have
an ordinary fibre `φ`: the flat matrix of the value in `C` of a diagram expression (`tvC`) is its flat ordinary value
(`ov`) with the given maps read by `φ` (`ov_rdC`), and the two are well typed between the same words
(`ov_wordsC`). Hence, by the spanning prefix property of the universal lists and the faithfulness of `φ`, every
symmetric map of the sharp data between two words is a combination of the values of the listed expressions
(`mem_span_lvalC`), each with a generating expression of size at most twice its number of tokens (`genT_lvalC`).
The value of a token list is taken at any table of generators (`lvalA`; `lvalC` at the table `genC`), and it has size
`2 |l| + 1` in every family closed under the operations of the expressions in which the entries of the table have
size one (`lvalA_mem`; the spans of the maps with bounded expressions, `lvalA_mem_span`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Univ SymPlGH.Decision.Bounded OrderedCoordinateMatrix
open scoped Matrix Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {D : Bool → C}
  {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ}
  (φ : SymFibre Z r s p)

/-! ### The flat reading -/

/-- **The flat reading of a map between word readings** by the ordinary fibre. -/
def rdC {U V : Word Bool} (f : real D U ⟶ real D V) : FM := matFM (wordRead φ U V f)

/-- The flat reading as a linear map. -/
def rdCL (U V : Word Bool) : (real D U ⟶ real D V) →ₗ[ℂ] FM where
  toFun f := rdC φ f
  map_add' f g := by simp only [rdC, map_add, matFM_add]
  map_smul' c f := by simp only [rdC, map_smul, matFM_smul, RingHom.id_apply]

/-- The reading `rdCL` of a map is its reading `rdC`. -/
theorem rdCL_apply {U V : Word Bool} (f : real D U ⟶ real D V) : rdCL φ U V f = rdC φ f := rfl

/-- The reading `rdC` of maps between realized Boolean words is injective. -/
theorem rdC_injective (U V : Word Bool) : Function.Injective (rdC φ (U := U) (V := V)) :=
  fun _ _ h => wordRead_injective φ U V (matFM_injective h)

/-- The reading of zero is zero. -/
theorem rdC_zero (U V : Word Bool) : rdC φ (0 : real D U ⟶ real D V) = 0 := by
  rw [← rdCL_apply, map_zero]

/-- The ordinary reading of an identity is the generic identity. -/
theorem rdC_id (U : Word Bool) : rdC φ (𝟙 (real D U)) = gid (sz (symDim φ) U) := by
  rw [rdC, wordRead_id, matFM_one]; rfl

/-- The ordinary reading of a composite is the generic product. -/
theorem rdC_comp {U V W : Word Bool} (f : real D U ⟶ real D V) (g : real D V ⟶ real D W) :
    rdC φ (f ≫ g) = gmul (sz (symDim φ) W) (sz (symDim φ) V) (sz (symDim φ) U) (rdC φ g) (rdC φ f) := by
  rw [rdC, wordRead_comp, matFM_mul]; rfl

/-- The ordinary reading of a tensor product is the generic Kronecker product. -/
theorem rdC_tensor {U V U' V' : Word Bool} (f : real D U ⟶ real D V) (g : real D U' ⟶ real D V') :
    rdC φ (U := .tensor U U') (V := .tensor V V') (f ⊗ₘ g) =
      gkron (sz (symDim φ) V) (sz (symDim φ) U) (sz (symDim φ) V') (sz (symDim φ) U') (rdC φ f) (rdC φ g) := by
  rw [rdC, wordRead_tensor]
  exact matFM_kron _ _

/-- The ordinary reading of an adjoint is the generic adjoint. -/
theorem rdC_adjoint {U V : Word Bool} (f : real D U ⟶ real D V) :
    rdC φ (d.adjoint f) = gadj star (sz (symDim φ) V) (sz (symDim φ) U) (rdC φ f) := by
  rw [rdC, wordRead_adjoint, matFM_conjTranspose]; rfl

/-- The ordinary reading of an associator is the identity. -/
theorem rdC_assoc (U V W : Word Bool) :
    rdC φ (U := .tensor (.tensor U V) W) (V := .tensor U (.tensor V W)) (α_ (real D U) (real D V) (real D W)).hom =
      gid (sz (symDim φ) U * (sz (symDim φ) V * sz (symDim φ) W)) := by
  rw [rdC, wordRead_assoc]
  exact matFM_assoc _ _ _

/-- The ordinary reading of an inverse associator is the identity. -/
theorem rdC_assoc_inv (U V W : Word Bool) :
    rdC φ (U := .tensor U (.tensor V W)) (V := .tensor (.tensor U V) W) (α_ (real D U) (real D V) (real D W)).inv =
      gid (sz (symDim φ) U * (sz (symDim φ) V * sz (symDim φ) W)) := by
  rw [← d.adjoint_associator, rdC, wordRead_adjoint, wordRead_assoc, matFM_conjTranspose, matFM_assoc]
  simp only [wsize_tensor, Nat.mul_assoc]
  exact fadj_fid _

/-- The ordinary reading of a left unitor is the identity. -/
theorem rdC_leftUnitor (U : Word Bool) :
    rdC φ (U := .tensor .empty U) (V := U) (λ_ (real D U)).hom = gid (sz (symDim φ) U) := by
  rw [rdC, wordRead_leftUnitor]
  exact matFM_unitL _

/-- The ordinary reading of an inverse left unitor is the identity. -/
theorem rdC_leftUnitor_inv (U : Word Bool) :
    rdC φ (U := U) (V := .tensor .empty U) (λ_ (real D U)).inv = gid (sz (symDim φ) U) := by
  rw [← d.adjoint_leftUnitor, rdC, wordRead_adjoint, wordRead_leftUnitor, matFM_conjTranspose, matFM_unitL]
  simp only [wsize_tensor, wsize_empty, one_mul]
  exact fadj_fid _

/-- The ordinary reading of a right unitor is the identity. -/
theorem rdC_rightUnitor (U : Word Bool) :
    rdC φ (U := .tensor U .empty) (V := U) (ρ_ (real D U)).hom = gid (sz (symDim φ) U) := by
  rw [rdC, wordRead_rightUnitor]
  exact matFM_unitR _

/-- The ordinary reading of an inverse right unitor is the identity. -/
theorem rdC_rightUnitor_inv (U : Word Bool) :
    rdC φ (U := U) (V := .tensor U .empty) (ρ_ (real D U)).inv = gid (sz (symDim φ) U) := by
  rw [← d.adjoint_rightUnitor, rdC, wordRead_adjoint, wordRead_rightUnitor, matFM_conjTranspose, matFM_unitR]
  simp only [wsize_tensor, wsize_empty, mul_one]
  exact fadj_fid _

/-- The ordinary reading of the first cup is the generic cup. -/
theorem rdC_s : rdC φ (U := .empty) (V := .tensor (.letter true) (.letter false)) s = gcup (symDim φ) := by
  rw [rdC, wordRead_s]
  exact matFM_coev true

/-- The ordinary reading of the second cup is the generic cup. -/
theorem rdC_r : rdC φ (U := .empty) (V := .tensor (.letter false) (.letter true)) r = gcup (symDim φ) := by
  rw [rdC, wordRead_r]
  exact matFM_coev false

/-- The ordinary reading of every swap is the generic flip. -/
theorem rdC_hb (a b : Bool) :
    rdC φ (U := .tensor (.letter a) (.letter b)) (V := .tensor (.letter b) (.letter a)) (Z.hb a (D b)) =
      gflip (symDim φ) := by
  rw [rdC, wordRead_hb]
  exact matFM_flip a b

/-! ### The generators of the universal symmetric shape -/

section Gens

variable (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (m : ℕ)

/-- **The flat readings of the given maps** of the universal symmetric shape. -/
def tabC (k : ℕ) : FM :=
  if h : k < (symIdx p m).length then rdC φ (symIdxV fin r s (symIdx p m)[k]) else 0

/-- The symmetric shape has four more symmetric generators than listed indices. -/
theorem symShape_allSym_length : (symShape p m).allSym.length = (symIdx p m).length + 4 := by
  simp [Shape.allSym, Shape.swapGens, length_symShape_symGens, List.range_succ]

/-- The symmetric shape has four more universal generators than listed indices. -/
theorem symShape_ugens_length : (symShape p m).ugens.length = (symIdx p m).length + 4 := by
  rw [ugens_length, symShape_allSym_length]

/-- The `k`-th symmetric generator of the symmetric shape is the coded pair of words of the `k`-th
    index. -/
theorem symShape_gen_lt {k : ℕ} (hk : k < (symIdx p m).length) :
    (symShape p m).gen k = (tB (symIdxW (symIdx p m)[k]).1, tB (symIdxW (symIdx p m)[k]).2, 0) := by
  have hk' : k < (symShape p m).symGens.length := by rw [length_symShape_symGens]; exact hk
  rw [Shape.gen, Shape.allSym, List.getD_append _ _ _ _ hk', List.getD_eq_getElem _ _ hk']
  simp only [symShape_symGens, List.getElem_map]

/-- The generators of the symmetric shape after the listed ones are the swaps. -/
theorem symShape_gen_swap {c₁ c₂ : ℕ} (h₁ : c₁ < 2) (h₂ : c₂ < 2) :
    (symShape p m).gen ((symIdx p m).length + (2 * c₁ + c₂)) =
      (encW (.tensor (.letter c₁) (.letter c₂)), encW (.tensor (.letter c₂) (.letter c₁)),
        (symShape p m).swapIdx c₁ c₂) := by
  have h := (Shape.allSym_swap (s := symShape p m) rfl ⟨c₁, h₁⟩ ⟨c₂, h₂⟩).2
  rw [length_symShape_symGens] at h
  rw [← Nat.add_assoc]
  exact h

/-- A letter code `c < 2` decodes to the Boolean letter `decide (c = 0)`. -/
theorem wB_letter_lt {c : ℕ} (hc : c < 2) : wB (.letter c) = .letter (decide (c = 0)) := by
  interval_cases c <;> rfl

/-- The listed generators other than the first two have kind zero. -/
theorem ukind_symShape_lt {k : ℕ} (hk : k < (symIdx p m).length) (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (symShape p m).ukind k = 0 := by
  have : ¬ (symShape p m).symGens.length ≤ k := by rw [length_symShape_symGens]; omega
  simp [Shape.ukind, h0, h1, this]

/-- The generators after the listed indices have kind `5`. -/
theorem ukind_symShape_ge {k : ℕ} (hk : (symIdx p m).length ≤ k) : (symShape p m).ukind k = 5 := by
  have h2 := two_le_length_symIdx p m
  have : (symShape p m).symGens.length ≤ k := by rw [length_symShape_symGens]; exact hk
  simp [Shape.ukind, this, show k ≠ 0 by omega, show k ≠ 1 by omega]

/-- **The words and the flat reading of the generator `k`** in the ordinary reading of the universal symmetric
shape. -/
theorem ov_genC {k : ℕ} {x : Σ U V : Word Bool, real D U ⟶ real D V}
    (h : genC (d := d) fin Z r s p m k = some x) :
    ov (symDim φ) (symShape p m).ugens (otab (symDim φ) (symShape p m).ugens (tabC φ fin m)) (.gen k) =
      some (x.1, x.2.1, rdC φ x.2.2) := by
  unfold genC at h
  have hlen := symShape_ugens_length (p := p) m
  have h2 := two_le_length_symIdx p m
  by_cases hk : k < (symIdx p m).length
  · rw [dite_of hk, Option.some.injEq] at h
    subst h
    have hk' : k < (symShape p m).ugens.length := by omega
    have hkA : k < (symShape p m).allSym.length := by rw [← ugens_length]; exact hk'
    have hget := ugens_getD (symShape p m) hkA
    rw [symShape_gen_lt m hk] at hget
    have hs : gsrc (symShape p m).ugens k = (symIdxW (symIdx p m)[k]).1 := by
      rw [gsrc, hget, wB_decW_tB]
    have ht : gtgt (symShape p m).ugens k = (symIdxW (symIdx p m)[k]).2 := by
      rw [gtgt, hget, wB_decW_tB]
    have hkind : gkind (symShape p m).ugens k = (symShape p m).ukind k := by rw [gkind, hget]
    simp only [ov, ovG, ite_of hk']
    rw [hs, ht]
    refine congrArg some (Prod.ext rfl (Prod.ext rfl ?_))
    show otab (symDim φ) (symShape p m).ugens (tabC φ fin m) k = _
    rw [otab, hkind]
    by_cases h0 : k = 0
    · subst h0
      exact (rdC_s φ).symm
    by_cases h1 : k = 1
    · subst h1
      exact (rdC_r φ).symm
    rw [ukind_symShape_lt m hk h0 h1]
    show tabC φ fin m k = _
    rw [tabC, dite_of hk]
  · rw [dite_of_not hk] at h
    by_cases hk4 : k < (symIdx p m).length + 4
    · rw [ite_of hk4, Option.some.injEq] at h
      subst h
      obtain ⟨j, rfl⟩ : ∃ j, k = (symIdx p m).length + j := ⟨k - (symIdx p m).length, by omega⟩
      have hj : j < 4 := by omega
      have hj' : j = 2 * (j / 2) + j % 2 := (Nat.div_add_mod j 2).symm
      have hc₁ : j / 2 < 2 := by omega
      have hc₂ : j % 2 < 2 := Nat.mod_lt _ (by omega)
      have hk' : (symIdx p m).length + j < (symShape p m).ugens.length := by omega
      have hkA : (symIdx p m).length + j < (symShape p m).allSym.length := by rw [← ugens_length]; exact hk'
      have hget := ugens_getD (symShape p m) hkA
      have hgen := symShape_gen_swap (p := p) m hc₁ hc₂
      rw [← hj'] at hgen
      rw [hgen] at hget
      have hs : gsrc (symShape p m).ugens ((symIdx p m).length + j) =
          .tensor (.letter (decide (j / 2 = 0))) (.letter (decide (j % 2 = 0))) := by
        rw [gsrc, hget, decW_encW]
        show Word.tensor (wB (.letter (j / 2))) (wB (.letter (j % 2))) = _
        rw [wB_letter_lt hc₁, wB_letter_lt hc₂]
      have ht : gtgt (symShape p m).ugens ((symIdx p m).length + j) =
          .tensor (.letter (decide (j % 2 = 0))) (.letter (decide (j / 2 = 0))) := by
        rw [gtgt, hget, decW_encW]
        show Word.tensor (wB (.letter (j % 2))) (wB (.letter (j / 2))) = _
        rw [wB_letter_lt hc₁, wB_letter_lt hc₂]
      have hkind : gkind (symShape p m).ugens ((symIdx p m).length + j) = 5 := by
        rw [gkind, hget]
        exact ukind_symShape_ge m (Nat.le_add_right _ _)
      simp only [ov, ovG, ite_of hk']
      rw [hs, ht, Nat.add_sub_cancel_left]
      refine congrArg some (Prod.ext rfl (Prod.ext rfl ?_))
      show otab (symDim φ) (symShape p m).ugens (tabC φ fin m) ((symIdx p m).length + j) = _
      rw [otab, hkind]
      exact (rdC_hb φ _ _).symm
    · rw [ite_of_not hk4] at h
      exact absurd h (by simp)

/-- A generator index without a generator lies past the generators. -/
theorem genC_none {k : ℕ} (h : genC (d := d) fin Z r s p m k = none) : ¬ k < (symShape p m).ugens.length := by
  unfold genC at h
  rw [symShape_ugens_length]
  intro hk
  by_cases hk1 : k < (symIdx p m).length
  · rw [dite_of hk1] at h; exact absurd h (by simp)
  · rw [dite_of_not hk1, ite_of hk] at h; exact absurd h (by simp)

end Gens

/-! ### The ordinary values of the expressions -/

section Values

variable (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (m : ℕ)

/-- **The flat ordinary value of an expression is the flat reading of its value in `C`** (Lemma 43.1, the joint
calculation). -/
theorem ov_rdC : ∀ (t : UTm) (x : Σ U V : Word Bool, real D U ⟶ real D V),
    tvC (d := d) fin Z r s p m t = some x →
    ov (symDim φ) (symShape p m).ugens (otab (symDim φ) (symShape p m).ugens (tabC φ fin m)) t =
      some (x.1, x.2.1, rdC φ x.2.2)
  | .id W, x, h => by
    simp only [tvC, tvA, Option.some.injEq] at h
    subst h
    simp only [ov, ovG]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdC_id φ (wB W)).symm))
  | .comp f g, ⟨U, W, F⟩, h => by
    obtain ⟨V, a, b, hf, hg, rfl⟩ := tvC_comp_inv h
    have ea := ov_rdC f _ hf
    have eb := ov_rdC g _ hg
    simp only [ov] at ea eb ⊢
    simp only [ovG, ea, eb, ↓reduceIte]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdC_comp φ a b).symm))
  | .tensor f g, ⟨X, Y, F⟩, h => by
    obtain ⟨U, V, U', V', a, b, hf, hg, hs⟩ := tvC_tensor_inv h
    cases hs
    have ea := ov_rdC f _ hf
    have eb := ov_rdC g _ hg
    simp only [ov] at ea eb ⊢
    simp only [ovG, ea, eb]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdC_tensor φ a b).symm))
  | .adj f, ⟨X, Y, F⟩, h => by
    obtain ⟨a, hf, rfl⟩ := tvC_adj_inv h
    have ea := ov_rdC f _ hf
    simp only [ov] at ea ⊢
    simp only [ovG, ea, Option.map_some]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdC_adjoint φ a).symm))
  | .assoc U V W, x, h => by
    simp only [tvC, tvA, Option.some.injEq] at h
    subst h
    simp only [ov, ovG]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdC_assoc φ _ _ _).symm))
  | .assocI U V W, x, h => by
    simp only [tvC, tvA, Option.some.injEq] at h
    subst h
    simp only [ov, ovG]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdC_assoc_inv φ _ _ _).symm))
  | .lu U, x, h => by
    simp only [tvC, tvA, Option.some.injEq] at h
    subst h
    simp only [ov, ovG]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdC_leftUnitor φ _).symm))
  | .luI U, x, h => by
    simp only [tvC, tvA, Option.some.injEq] at h
    subst h
    simp only [ov, ovG]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdC_leftUnitor_inv φ _).symm))
  | .ru U, x, h => by
    simp only [tvC, tvA, Option.some.injEq] at h
    subst h
    simp only [ov, ovG]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdC_rightUnitor φ _).symm))
  | .ruI U, x, h => by
    simp only [tvC, tvA, Option.some.injEq] at h
    subst h
    simp only [ov, ovG]
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (rdC_rightUnitor_inv φ _).symm))
  | .gen k, x, h => ov_genC φ fin m h

/-- **An expression is well typed in `C` exactly when its ordinary value is, between the same words.** -/
theorem ov_wordsC (V : ℕ → FM) : ∀ t : UTm,
    (ov (symDim φ) (symShape p m).ugens V t).map (fun x => (x.1, x.2.1)) =
      (tvC (d := d) fin Z r s p m t).map (fun x => (x.1, x.2.1))
  | .id W => by simp [ovG, tvC, tvA]
  | .comp f g => by
    have hf := ov_wordsC V f
    have hg := ov_wordsC V g
    dsimp only [ov] at hf hg ⊢
    rw [tvC_eq_tvA] at hf hg
    simp only [ovG, tvC, tvA]
    revert hf hg
    generalize ovG star (symDim φ) (symShape p m).ugens V f = o1
    generalize ovG star (symDim φ) (symShape p m).ugens V g = o2
    generalize tvA d (genC fin Z r s p m) f = m1
    generalize tvA d (genC fin Z r s p m) g = m2
    intro hf hg
    rcases o1 with _ | ⟨U₁, V₁, F⟩ <;> rcases m1 with _ | ⟨U, V', a⟩ <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hf
    · rcases o2 with _ | _ <;> rcases m2 with _ | _ <;> rfl
    · obtain ⟨h1, h2⟩ := hf
      subst h1 h2
      rcases o2 with _ | ⟨U₂, W₂, G⟩ <;> rcases m2 with _ | ⟨U'', W, b⟩ <;>
        simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hg
      · rfl
      · obtain ⟨h3, h4⟩ := hg
        subst h3 h4
        by_cases h : V₁ = U₂
        · subst h; simp
        · simp [h]
  | .tensor f g => by
    have hf := ov_wordsC V f
    have hg := ov_wordsC V g
    dsimp only [ov] at hf hg ⊢
    rw [tvC_eq_tvA] at hf hg
    simp only [ovG, tvC, tvA]
    revert hf hg
    generalize ovG star (symDim φ) (symShape p m).ugens V f = o1
    generalize ovG star (symDim φ) (symShape p m).ugens V g = o2
    generalize tvA d (genC fin Z r s p m) f = m1
    generalize tvA d (genC fin Z r s p m) g = m2
    intro hf hg
    rcases o1 with _ | ⟨U₁, V₁, F⟩ <;> rcases m1 with _ | ⟨U, V', a⟩ <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hf
    · rcases o2 with _ | _ <;> rcases m2 with _ | _ <;> rfl
    · obtain ⟨rfl, rfl⟩ := hf
      rcases o2 with _ | ⟨U₂, W₂, G⟩ <;> rcases m2 with _ | ⟨U'', W, b⟩ <;>
        simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hg
      · rfl
      · obtain ⟨rfl, rfl⟩ := hg
        rfl
  | .adj f => by
    have hf := ov_wordsC V f
    dsimp only [ov] at hf ⊢
    rw [tvC_eq_tvA] at hf
    simp only [ovG, tvC, tvA]
    revert hf
    generalize ovG star (symDim φ) (symShape p m).ugens V f = o1
    generalize tvA d (genC fin Z r s p m) f = m1
    intro hf
    rcases o1 with _ | ⟨U₁, V₁, F⟩ <;> rcases m1 with _ | ⟨U, V', a⟩ <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hf
    · rfl
    · obtain ⟨rfl, rfl⟩ := hf; rfl
  | .assoc U V W => by simp [ovG, tvC, tvA]
  | .assocI U V W => by simp [ovG, tvC, tvA]
  | .lu U => by simp [ovG, tvC, tvA]
  | .luI U => by simp [ovG, tvC, tvA]
  | .ru U => by simp [ovG, tvC, tvA]
  | .ruI U => by simp [ovG, tvC, tvA]
  | .gen k => by
    simp only [tvC, tvA]
    rcases hg : genC (d := d) fin Z r s p m k with _ | x
    · have hk := genC_none fin m hg
      simp only [ov, ovG, ite_of_not hk, Option.map_none]
    · have h := ov_genC φ fin m hg
      simp only [ov, ovG] at h ⊢
      by_cases hk : k < (symShape p m).ugens.length
      · rw [ite_of hk] at h ⊢
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        simp [h.1, h.2.1]
      · rw [ite_of_not hk] at h
        exact absurd h (by simp)

end Values

/-! ### The number of constructors of a decoded expression -/

section Size

/-- One term step increases the total term size by at most one. -/
theorem tstep_sum_le {ws : List (Word ℕ)} {ts : List UTm} {t : ℕ} {ws' : List (Word ℕ)} {ts' : List UTm}
    (h : tstep (some (ws, ts)) t = some (ws', ts')) : (ts'.map usize).sum ≤ (ts.map usize).sum + 1 := by
  simp only [tstep] at h
  split_ifs at h
  · obtain ⟨w, -, hw⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at hw
    obtain ⟨-, rfl⟩ := hw
    omega
  · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨-, rfl⟩ := h <;> simp [usize] <;> omega

/-- Running the term steps increases the total term size by at most the number of tokens. -/
theorem foldl_tstep_sum_le : ∀ (l : List ℕ) (ws : List (Word ℕ)) (ts : List UTm) (ws' : List (Word ℕ))
    (ts' : List UTm), l.foldl tstep (some (ws, ts)) = some (ws', ts') →
      (ts'.map usize).sum ≤ (ts.map usize).sum + l.length
  | [], ws, ts, ws', ts', h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | t :: l, ws, ts, ws', ts', h => by
    rw [List.foldl_cons] at h
    rcases h1 : tstep (some (ws, ts)) t with _ | ⟨ws1, ts1⟩
    · rw [h1, TAlg.foldl_tstep_none] at h
      exact absurd h (by simp)
    · rw [h1] at h
      have a := tstep_sum_le h1
      have b := foldl_tstep_sum_le l ws1 ts1 ws' ts' h
      simp only [List.length_cons]
      omega

/-- **A decoded expression has at most as many constructors as tokens.** -/
theorem usize_le_length {l : List ℕ} {t : UTm} (h : decT l = some t) : usize t ≤ l.length := by
  unfold decT at h
  split at h
  · next ht hl =>
    simp only [Option.some.injEq] at h
    subst h
    have := foldl_tstep_sum_le l [] [] [] [_] hl
    simpa using this
  · exact absurd h (by simp)

end Size

/-! ### The listed values -/

section Listed

variable (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (m : ℕ)

variable (d) in
/-- **The value of a token list at a table**, between two words, zero when it is not a well-typed expression between
them. -/
def lvalA (γ : ℕ → Option (Σ U V : Word Bool, real D U ⟶ real D V)) (U V : Word Bool) (l : List ℕ) :
    real D U ⟶ real D V :=
  match (decT l).bind (tvA d γ) with
  | some ⟨U', V', g⟩ =>
    if h : U' = U ∧ V' = V then eqToHom (congrArg (real D) h.1.symm) ≫ g ≫ eqToHom (congrArg (real D) h.2) else 0
  | none => 0

variable (Z r s p) in
/-- **The value of a token list between two words**, zero when it is not a well-typed expression between them: the
value at the table `genC` of the generators of the universal symmetric shape. -/
def lvalC (U V : Word Bool) (l : List ℕ) : real D U ⟶ real D V := lvalA d (genC fin Z r s p m) U V l

/-- The two forms `lvalC` and `lvalA` of the list values agree. -/
theorem lvalC_eq_lvalA (U V : Word Bool) (l : List ℕ) :
    lvalC (d := d) Z r s p fin m U V l = lvalA d (genC fin Z r s p m) U V l := rfl

/-- **The value of a token list has size `2 |l| + 1`** in a family closed under the operations of the expressions,
when every entry of the table has size one. -/
theorem lvalA_mem {P : ℕ → ∀ U V : Word Bool, Set (real D U ⟶ real D V)} (hP : SizeClosed d P)
    {γ : ℕ → Option (Σ U V : Word Bool, real D U ⟶ real D V)} (hγ : ∀ k x, γ k = some x → x.2.2 ∈ P 1 x.1 x.2.1)
    (U V : Word Bool) (l : List ℕ) : lvalA d γ U V l ∈ P (2 * l.length + 1) U V := by
  unfold lvalA
  rcases hd : decT l with _ | t
  · exact hP.mono hP.zero (by omega)
  · simp only [Option.bind_some]
    rcases ht : tvA d γ t with _ | ⟨U', V', g⟩
    · exact hP.mono hP.zero (by omega)
    · by_cases hUV : U' = U ∧ V' = V
      · obtain ⟨rfl, rfl⟩ := hUV
        simp only [and_self, dite_true, eqToHom_refl, Category.id_comp, Category.comp_id]
        have hu := usize_le_length hd
        exact hP.mono (tvA_mem hP hγ t _ ht) (by omega)
      · simp only [hUV, dite_false]
        exact hP.mono hP.zero (by omega)

/-- **The value of a token list lies in the span of the maps with expressions of size `2 |l| + 1`** when every entry of
the table lies in the span of maps with expressions of size one. -/
theorem lvalA_mem_span {κ : Type} {R : κ → C} {G : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    {γ : ℕ → Option (Σ U V : Word Bool, real D U ⟶ real D V)}
    (hγ : ∀ k x, γ k = some x → x.2.2 ∈ Submodule.span ℂ (genTSet d R G 1 x.1 x.2.1)) (U V : Word Bool)
    (l : List ℕ) : lvalA d γ U V l ∈ Submodule.span ℂ (genTSet d R G (2 * l.length + 1) U V) :=
  lvalA_mem span_genTSet_sizeClosed hγ U V l

/-- **The ordinary value of a token list is the flat reading of its value in `C`.** -/
theorem pv_eqC (l : List ℕ) (U V : Word Bool) :
    pv (symDim φ) (symShape p m).ugens (otab (symDim φ) (symShape p m).ugens (tabC φ fin m)) l U V =
      rdC φ (lvalC (d := d) Z r s p fin m U V l) := by
  unfold pv lvalC lvalA
  rcases hd : decT l with _ | t
  · simp only [Option.bind_none, rdC_zero]
  · simp only [Option.bind_some]
    rcases ht : tvA d (genC fin Z r s p m) t with _ | ⟨U', V', g⟩
    · have hw := ov_wordsC φ fin m (otab (symDim φ) (symShape p m).ugens (tabC φ fin m)) t
      rw [tvC_eq_tvA, ht] at hw
      have hn : ov (symDim φ) (symShape p m).ugens (otab (symDim φ) (symShape p m).ugens (tabC φ fin m)) t = none := by
        rcases ho : ov (symDim φ) (symShape p m).ugens (otab (symDim φ) (symShape p m).ugens (tabC φ fin m)) t with
          _ | y
        · rfl
        · rw [ho] at hw; exact absurd hw (by simp)
      simp only [ov] at hn
      simp only [hn, rdC_zero]
    · have ho := ov_rdC φ fin m t _ ht
      simp only [ov] at ho
      simp only [ho]
      by_cases hUV : U' = U ∧ V' = V
      · obtain ⟨rfl, rfl⟩ := hUV
        simp
      · simp [hUV, rdC_zero]

end Listed

end SymPlGH.Decision.Spaces.Graded
