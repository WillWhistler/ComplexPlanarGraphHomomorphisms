module

public import SymPlGH.Decision.Spaces.Graded.SymUniv
public import SymPlGH.Decision.Spaces.Graded.GenNSharpAll
public import SymPlGH.Decision.Compile.Bal.Univ.Sound

@[expose] public section

attribute [local simp] Function.swap

/-!
# The symmetric maps of the sharp data are spanned by bounded expressions (Lemma 43.1)

Lemma 43.1, computing the list and the joint calculation (the computed list is evaluated at the supplied
concrete matrices. Any diagram has a compatible family of images at the actual fibres, so its value is in the span by
joint faithfulness), for the symmetric maps `stSpaces fin r s m` of the sharp data of Lemma 43.8 in a target `C`
whose symmetric words have an ordinary fibre `φ` (Section 13), read in the universal symmetric shape
`symShape p m`.

* `tvA`: the value of a diagram expression with the generators read from a table; `tvC`, its value in `C` at the
  table `genC`: the generators of `symShape p m` read as the cups `s`, `r`, the basis states of `statesList fin m` in
  their slots (zero in the slots beyond the dimension) and the half-braidings as flips;
* `SizeClosed`, `tvA_mem`: in a family of maps indexed by a size and closed under the operations of the expressions
  with the sizes of `GenN`, the value of an expression of `u` constructors has size `2 u` when every entry of the
  table has size one; the families are the maps with a generating expression of a given size (`genTSet`,
  `genTSet_sizeClosed`) and their spans (`span_genTSet_sizeClosed`);
* `genT_tvC`: the value of an expression of `u` constructors has a generating expression of size at most `2 u` in the
  generators of the sharp data;
* `stSpaces_le_span_tvC`: the symmetric maps are combinations of values of expressions.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Compile.Bal.Univ SymPlGH.Decision.Bounded

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {D : Bool → C}
  (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (Z : CentralLetters D d)
  (r : 𝟙_ C ⟶ D false ⊗ D true) (s : 𝟙_ C ⟶ D true ⊗ D false) (p m : ℕ)

/-! ### The values of the generators -/

/-- The state in the slot `i` of the list `l`: the `i`-th basis state on `canonL l`, zero beyond the dimension. -/
def padState (l : List Bool) (i : ℕ) : 𝟙_ C ⟶ real D (canonL l) :=
  haveI := fin (𝟙_ C) (real D (canonL l))
  if h : i < Module.finrank ℂ (𝟙_ C ⟶ real D (canonL l)) then
    Module.finBasis ℂ (𝟙_ C ⟶ real D (canonL l)) ⟨i, h⟩
  else 0

/-- The value of a generator of the universal symmetric shape before the flips. -/
def symIdxV : (g : Bool ⊕ (List Bool × ℕ)) → (real D (symIdxW g).1 ⟶ real D (symIdxW g).2)
  | .inl true => s
  | .inl false => r
  | .inr (l, i) => padState fin l i

/-- The flip of two letters, the half-braiding. -/
def flipC (a b : Bool) : Σ U V : Word Bool, real D U ⟶ real D V :=
  ⟨.tensor (.letter a) (.letter b), .tensor (.letter b) (.letter a), Z.hb a (D b)⟩

/-- **The value of the generator `k` of the universal symmetric shape**: the cups, the slots of the states, then the
four flips. -/
def genC (k : ℕ) : Option (Σ U V : Word Bool, real D U ⟶ real D V) :=
  if h : k < (symIdx p m).length then
    some ⟨(symIdxW (symIdx p m)[k]).1, (symIdxW (symIdx p m)[k]).2, symIdxV fin r s (symIdx p m)[k]⟩
  else if k < (symIdx p m).length + 4 then
    some (flipC Z (decide ((k - (symIdx p m).length) / 2 = 0)) (decide ((k - (symIdx p m).length) % 2 = 0)))
  else none

variable (d) in
/-- **The value of a diagram expression with the generators read from a table**, when it is well typed. -/
def tvA (γ : ℕ → Option (Σ U V : Word Bool, real D U ⟶ real D V)) :
    UTm → Option (Σ U V : Word Bool, real D U ⟶ real D V)
  | .id W => some ⟨wB W, wB W, 𝟙 _⟩
  | .comp f g => match tvA γ f, tvA γ g with
    | some ⟨U, V, φ⟩, some ⟨V', W, ψ⟩ =>
      if h : V = V' then some ⟨U, W, φ ≫ eqToHom (congrArg (real D) h) ≫ ψ⟩ else none
    | _, _ => none
  | .tensor f g => match tvA γ f, tvA γ g with
    | some ⟨U, V, φ⟩, some ⟨U', V', ψ⟩ => some ⟨.tensor U U', .tensor V V', φ ⊗ₘ ψ⟩
    | _, _ => none
  | .adj f => (tvA γ f).map fun x => ⟨x.2.1, x.1, d.adjoint x.2.2⟩
  | .assoc U V W => some ⟨.tensor (.tensor (wB U) (wB V)) (wB W), .tensor (wB U) (.tensor (wB V) (wB W)),
      (α_ (real D (wB U)) (real D (wB V)) (real D (wB W))).hom⟩
  | .assocI U V W => some ⟨.tensor (wB U) (.tensor (wB V) (wB W)), .tensor (.tensor (wB U) (wB V)) (wB W),
      (α_ (real D (wB U)) (real D (wB V)) (real D (wB W))).inv⟩
  | .lu U => some ⟨.tensor .empty (wB U), wB U, (λ_ (real D (wB U))).hom⟩
  | .luI U => some ⟨wB U, .tensor .empty (wB U), (λ_ (real D (wB U))).inv⟩
  | .ru U => some ⟨.tensor (wB U) .empty, wB U, (ρ_ (real D (wB U))).hom⟩
  | .ruI U => some ⟨wB U, .tensor (wB U) .empty, (ρ_ (real D (wB U))).inv⟩
  | .gen k => γ k

/-- **The value in `C` of a diagram expression**, when it is well typed: the value at the table `genC` of the
generators of the universal symmetric shape. -/
def tvC : UTm → Option (Σ U V : Word Bool, real D U ⟶ real D V) := tvA d (genC fin Z r s p m)

/-- The two forms `tvC` and `tvA` of term values agree. -/
theorem tvC_eq_tvA (t : UTm) : tvC (d := d) fin Z r s p m t = tvA d (genC fin Z r s p m) t := rfl

/-- The number of constructors of a diagram expression. -/
def usize : UTm → ℕ
  | .comp f g => usize f + usize g + 1
  | .tensor f g => usize f + usize g + 1
  | .adj f => usize f + 1
  | _ => 1

/-! ### Inverting the values -/

section Inv

variable {fin Z r s p m}

/-- A composite term with a value has components with values that compose to it. -/
theorem tvA_comp_inv {γ : ℕ → Option (Σ U V : Word Bool, real D U ⟶ real D V)} {f g : UTm} {U W : Word Bool}
    {F : real D U ⟶ real D W} (h : tvA d γ (.comp f g) = some ⟨U, W, F⟩) :
    ∃ (V : Word Bool) (φ : real D U ⟶ real D V) (ψ : real D V ⟶ real D W),
      tvA d γ f = some ⟨U, V, φ⟩ ∧ tvA d γ g = some ⟨V, W, ψ⟩ ∧ F = φ ≫ ψ := by
  simp only [tvA] at h
  rcases hf : tvA d γ f with _ | ⟨U₁, V₁, φ⟩ <;> rcases hg : tvA d γ g with _ | ⟨V₂, W₂, ψ⟩ <;>
    rw [hf, hg] at h <;> simp only [reduceCtorEq] at h
  by_cases hv : V₁ = V₂
  · subst hv
    rw [dite_of rfl] at h
    simp only [Option.some.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at h2
    obtain ⟨rfl, h3⟩ := h2
    refine ⟨V₁, φ, ψ, rfl, rfl, ?_⟩
    simpa using h3.symm
  · rw [dite_of_not hv] at h; exact absurd h (by simp)

/-- A tensor term with a value has components with values whose tensor is it. -/
theorem tvA_tensor_inv {γ : ℕ → Option (Σ U V : Word Bool, real D U ⟶ real D V)} {f g : UTm} {X Y : Word Bool}
    {F : real D X ⟶ real D Y} (h : tvA d γ (.tensor f g) = some ⟨X, Y, F⟩) :
    ∃ (U V U' V' : Word Bool) (φ : real D U ⟶ real D V) (ψ : real D U' ⟶ real D V'),
      tvA d γ f = some ⟨U, V, φ⟩ ∧ tvA d γ g = some ⟨U', V', ψ⟩ ∧
        (⟨X, Y, F⟩ : Σ U V : Word Bool, real D U ⟶ real D V) = ⟨.tensor U U', .tensor V V', φ ⊗ₘ ψ⟩ := by
  simp only [tvA] at h
  rcases hf : tvA d γ f with _ | ⟨U, V, φ⟩ <;> rcases hg : tvA d γ g with _ | ⟨U', V', ψ⟩ <;>
    rw [hf, hg] at h <;> simp only [reduceCtorEq] at h
  simp only [Option.some.injEq] at h
  exact ⟨U, V, U', V', φ, ψ, rfl, rfl, h.symm⟩

/-- An adjoint term with a value has a component whose adjoint is it. -/
theorem tvA_adj_inv {γ : ℕ → Option (Σ U V : Word Bool, real D U ⟶ real D V)} {f : UTm} {X Y : Word Bool}
    {F : real D X ⟶ real D Y} (h : tvA d γ (.adj f) = some ⟨X, Y, F⟩) :
    ∃ φ : real D Y ⟶ real D X, tvA d γ f = some ⟨Y, X, φ⟩ ∧ F = d.adjoint φ := by
  simp only [tvA] at h
  rcases hf : tvA d γ f with _ | ⟨U, V, φ⟩ <;> rw [hf] at h <;> simp only [Option.map_none,
    Option.map_some, reduceCtorEq, Option.some.injEq, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h2⟩ := h
  simp only [heq_eq_eq, Sigma.mk.inj_iff] at h2
  obtain ⟨rfl, h3⟩ := h2
  exact ⟨φ, rfl, (eq_of_heq h3).symm⟩

/-- A composite term with a value has components with composable values whose composite is that
    value. -/
theorem tvC_comp_inv {f g : UTm} {U W : Word Bool} {F : real D U ⟶ real D W}
    (h : tvC (d := d) fin Z r s p m (.comp f g) = some ⟨U, W, F⟩) :
    ∃ (V : Word Bool) (φ : real D U ⟶ real D V) (ψ : real D V ⟶ real D W),
      tvC fin Z r s p m f = some ⟨U, V, φ⟩ ∧ tvC fin Z r s p m g = some ⟨V, W, ψ⟩ ∧ F = φ ≫ ψ :=
  tvA_comp_inv h

/-- A tensor term with a value has components with values whose tensor is that value. -/
theorem tvC_tensor_inv {f g : UTm} {X Y : Word Bool} {F : real D X ⟶ real D Y}
    (h : tvC (d := d) fin Z r s p m (.tensor f g) = some ⟨X, Y, F⟩) :
    ∃ (U V U' V' : Word Bool) (φ : real D U ⟶ real D V) (ψ : real D U' ⟶ real D V'),
      tvC fin Z r s p m f = some ⟨U, V, φ⟩ ∧ tvC fin Z r s p m g = some ⟨U', V', ψ⟩ ∧
        (⟨X, Y, F⟩ : Σ U V : Word Bool, real D U ⟶ real D V) = ⟨.tensor U U', .tensor V V', φ ⊗ₘ ψ⟩ :=
  tvA_tensor_inv h

/-- An adjoint term with a value has a component whose adjoint value is that value. -/
theorem tvC_adj_inv {f : UTm} {X Y : Word Bool} {F : real D X ⟶ real D Y}
    (h : tvC (d := d) fin Z r s p m (.adj f) = some ⟨X, Y, F⟩) :
    ∃ φ : real D Y ⟶ real D X, tvC fin Z r s p m f = some ⟨Y, X, φ⟩ ∧ F = d.adjoint φ :=
  tvA_adj_inv h

end Inv

/-! ### Values at a table in a family closed under the operations -/

section Closed

variable (d) in
/-- **A family of maps between the readings of symmetric words, indexed by a size and closed under the operations of
the diagram expressions** with the sizes of the constructors of `GenN`: a larger size, the identities and the
coherence maps, compositions, tensor products, adjoints and the zero map. -/
structure SizeClosed (P : ℕ → ∀ U V : Word Bool, Set (real D U ⟶ real D V)) : Prop where
  mono : ∀ {m n : ℕ} {U V : Word Bool} {f : real D U ⟶ real D V}, f ∈ P m U V → m ≤ n → f ∈ P n U V
  id : ∀ U : Word Bool, 𝟙 (real D U) ∈ P 1 U U
  comp : ∀ {m n : ℕ} {U V W : Word Bool} {f : real D U ⟶ real D V} {g : real D V ⟶ real D W},
    f ∈ P m U V → g ∈ P n V W → f ≫ g ∈ P (m + n + 1) U W
  tensor : ∀ {m n : ℕ} {U V U' V' : Word Bool} {f : real D U ⟶ real D V} {g : real D U' ⟶ real D V'},
    f ∈ P m U V → g ∈ P n U' V' → f ⊗ₘ g ∈ P (m + n + 1) (.tensor U U') (.tensor V V')
  adjoint : ∀ {n : ℕ} {U V : Word Bool} {f : real D U ⟶ real D V}, f ∈ P n U V → d.adjoint f ∈ P (n + 1) V U
  assoc : ∀ U V W : Word Bool,
    (α_ (real D U) (real D V) (real D W)).hom ∈ P 1 (.tensor (.tensor U V) W) (.tensor U (.tensor V W))
  assocI : ∀ U V W : Word Bool,
    (α_ (real D U) (real D V) (real D W)).inv ∈ P 2 (.tensor U (.tensor V W)) (.tensor (.tensor U V) W)
  lu : ∀ U : Word Bool, (λ_ (real D U)).hom ∈ P 1 (.tensor .empty U) U
  luI : ∀ U : Word Bool, (λ_ (real D U)).inv ∈ P 2 U (.tensor .empty U)
  ru : ∀ U : Word Bool, (ρ_ (real D U)).hom ∈ P 1 (.tensor U .empty) U
  ruI : ∀ U : Word Bool, (ρ_ (real D U)).inv ∈ P 2 U (.tensor U .empty)
  zero : ∀ {U V : Word Bool}, (0 : real D U ⟶ real D V) ∈ P 1 U V

variable {P : ℕ → ∀ U V : Word Bool, Set (real D U ⟶ real D V)}

/-- **The value of an expression of `u` constructors has size `2 u`** in a family closed under the operations of the
expressions, when every entry of the table has size one (Lemma 43.1: each diagram is a finite expression in the listed
maps, identities, composition, tensor and adjoint). -/
theorem tvA_mem (hP : SizeClosed d P) {γ : ℕ → Option (Σ U V : Word Bool, real D U ⟶ real D V)}
    (hγ : ∀ k x, γ k = some x → x.2.2 ∈ P 1 x.1 x.2.1) :
    ∀ (t : UTm) (x : Σ U V : Word Bool, real D U ⟶ real D V), tvA d γ t = some x →
      x.2.2 ∈ P (2 * usize t) x.1 x.2.1
  | .id W, x, h => by
    simp only [tvA, Option.some.injEq] at h
    subst h
    exact hP.mono (hP.id _) (by simp [usize])
  | .comp f g, ⟨U, W, F⟩, h => by
    obtain ⟨V, φ, ψ, hf, hg, rfl⟩ := tvA_comp_inv h
    exact hP.mono (hP.comp (tvA_mem hP hγ f _ hf) (tvA_mem hP hγ g _ hg)) (by simp only [usize]; omega)
  | .tensor f g, ⟨X, Y, F⟩, h => by
    obtain ⟨U, V, U', V', φ, ψ, hf, hg, hs⟩ := tvA_tensor_inv h
    cases hs
    exact hP.mono (hP.tensor (tvA_mem hP hγ f _ hf) (tvA_mem hP hγ g _ hg)) (by simp only [usize]; omega)
  | .adj f, ⟨X, Y, F⟩, h => by
    obtain ⟨φ, hf, rfl⟩ := tvA_adj_inv h
    exact hP.mono (hP.adjoint (tvA_mem hP hγ f _ hf)) (by simp only [usize]; omega)
  | .assoc U V W, x, h => by
    simp only [tvA, Option.some.injEq] at h
    subst h
    exact hP.mono (hP.assoc _ _ _) (by simp [usize])
  | .assocI U V W, x, h => by
    simp only [tvA, Option.some.injEq] at h
    subst h
    exact hP.mono (hP.assocI _ _ _) (by simp [usize])
  | .lu U, x, h => by
    simp only [tvA, Option.some.injEq] at h
    subst h
    exact hP.mono (hP.lu _) (by simp [usize])
  | .luI U, x, h => by
    simp only [tvA, Option.some.injEq] at h
    subst h
    exact hP.mono (hP.luI _) (by simp [usize])
  | .ru U, x, h => by
    simp only [tvA, Option.some.injEq] at h
    subst h
    exact hP.mono (hP.ru _) (by simp [usize])
  | .ruI U, x, h => by
    simp only [tvA, Option.some.injEq] at h
    subst h
    exact hP.mono (hP.ruI _) (by simp [usize])
  | .gen k, x, h => hP.mono (hγ k x h) (by simp [usize])

end Closed

/-! ### Maps with generating expressions of a given size -/

section Sets

variable {κ : Type} (R : κ → C) (G : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y))

variable (d) in
/-- The maps between the readings of two symmetric words with a generating expression of size `n` in `G`. -/
abbrev genTSet (n : ℕ) (U V : Word Bool) : Set (real D U ⟶ real D V) :=
  {t | GenT d R D G n (symW κ U) (symW κ V) (real_symW R D U) (real_symW R D V) t}

variable {R G}

/-- A map lies in `genTSet n` exactly when it is a typed generated map within `n` between the
    symmetric words. -/
theorem mem_genTSet {n : ℕ} {U V : Word Bool} {t : real D U ⟶ real D V} :
    t ∈ genTSet d R G n U V ↔ GenT d R D G n (symW κ U) (symW κ V) (real_symW R D U) (real_symW R D V) t :=
  Iff.rfl

/-- **The maps with a generating expression of a given size are closed under the operations of the expressions.** -/
theorem genTSet_sizeClosed : SizeClosed d (genTSet d R G) where
  mono hf h := mem_genTSet.2 ((mem_genTSet.1 hf).mono h)
  id U := GenT.id _ (real_symW R D U)
  comp hf hg := mem_genTSet.2 (GenT.comp (mem_genTSet.1 hf) (mem_genTSet.1 hg))
  tensor {_ _ U V U' V'} _ _ hf hg := mem_genTSet.2 (GenT.tensor (mem_genTSet.1 hf) (mem_genTSet.1 hg)
    (real_symW R D (.tensor U U')) (real_symW R D (.tensor V V')))
  adjoint hf := mem_genTSet.2 (GenT.adjoint (mem_genTSet.1 hf))
  assoc U V W := GenT.assoc _ _ _ (real_symW R D U) (real_symW R D V) (real_symW R D W)
    (real_symW R D (.tensor (.tensor U V) W)) (real_symW R D (.tensor U (.tensor V W)))
  assocI U V W := GenT.assoc_inv _ _ _ (real_symW R D U) (real_symW R D V) (real_symW R D W)
    (real_symW R D (.tensor U (.tensor V W))) (real_symW R D (.tensor (.tensor U V) W))
  lu U := GenT.leftUnitor _ (real_symW R D U) (real_symW R D (.tensor .empty U))
  luI U := GenT.leftUnitor_inv _ (real_symW R D U) (real_symW R D (.tensor .empty U))
  ru U := GenT.rightUnitor _ (real_symW R D U) (real_symW R D (.tensor U .empty))
  ruI U := GenT.rightUnitor_inv _ (real_symW R D U) (real_symW R D (.tensor U .empty))
  zero {U V} := GenT.zero (real_symW R D U) (real_symW R D V)

end Sets

/-! ### Expressions in the generators of the sharp data -/

section Expr

variable {κ : Type} {R : κ → C} (E : Decompositions κ Bool R D) (bs : RemainderMaps κ Bool R D)
  (lΛ : List Bool) (lκ : List κ) (lidx : ∀ i j : Option κ, List (bs.idx i j))

/-- The generators of the sharp data with the symmetry `stSpaces fin r s m`. -/
abbrev symSharpGens : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y) :=
  sharpGens (centralPassages R Z) E bs (stGens fin r s m) lΛ lκ lidx

variable {fin Z r s p m E bs lΛ lκ lidx}

/-- Every listed generator of the symmetry is a typed generated map in one step. -/
theorem genT_stGens {g : Σ U V : Word Bool, real D U ⟶ real D V} (hg : g ∈ stGens fin r s m) :
    GenT d R D (symSharpGens fin Z r s m E bs lΛ lκ lidx) 1 (symW κ g.1) (symW κ g.2.1) (real_symW R D g.1)
      (real_symW R D g.2.1) g.2.2 :=
  GenN.gen (sym_mem hg)

/-- Every flip of two letters is a typed generated map in one step. -/
theorem genT_flipC (hΛ : ∀ a, a ∈ lΛ) (a b : Bool) :
    GenT d R D (symSharpGens fin Z r s m E bs lΛ lκ lidx) 1 (symW κ (flipC Z a b).1) (symW κ (flipC Z a b).2.1)
      (real_symW R D (flipC Z a b).1) (real_symW R D (flipC Z a b).2.1) (flipC Z a b).2.2 := by
  have h := GenT.of_genN (d := d) (GenN.gen (d := d) (R := R) (D := D)
    (swap_mem (P := centralPassages R Z) (E := E) (bs := bs) (sg := stGens fin r s m) (lκ := lκ) (lidx := lidx)
      hΛ a b))
  exact h

end Expr

/-! ### The symmetric maps are combinations of values of expressions -/

section Span

variable {fin Z r s p m}

/-- If products of members of `S` and `T` lie in `P`, so do products of members of their spans. -/
theorem spanC_comp {X Y W : C} {S : Set (X ⟶ Y)} {T : Set (Y ⟶ W)} {P : Submodule ℂ (X ⟶ W)}
    (h : ∀ a ∈ S, ∀ b ∈ T, a ≫ b ∈ P) {f : X ⟶ Y} {g : Y ⟶ W} (hf : f ∈ Submodule.span ℂ S)
    (hg : g ∈ Submodule.span ℂ T) : f ≫ g ∈ P := by
  induction hf using Submodule.span_induction with
  | mem a ha =>
    induction hg using Submodule.span_induction with
    | mem b hb => exact h a ha b hb
    | zero => rw [Limits.comp_zero]; exact P.zero_mem
    | add b b' _ _ ib ib' => rw [Preadditive.comp_add]; exact P.add_mem ib ib'
    | smul c b _ ib => rw [Linear.comp_smul]; exact P.smul_mem c ib
  | zero => rw [Limits.zero_comp]; exact P.zero_mem
  | add a a' _ _ ia ia' => rw [Preadditive.add_comp]; exact P.add_mem ia ia'
  | smul c a _ ia => rw [Linear.smul_comp]; exact P.smul_mem c ia

/-- If tensors of members of `S` and `T` lie in `P`, so do tensors of members of their spans. -/
theorem spanC_tensor {X Y X' Y' : C} {S : Set (X ⟶ Y)} {T : Set (X' ⟶ Y')}
    {P : Submodule ℂ (X ⊗ X' ⟶ Y ⊗ Y')} (h : ∀ a ∈ S, ∀ b ∈ T, a ⊗ₘ b ∈ P) {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : f ∈ Submodule.span ℂ S) (hg : g ∈ Submodule.span ℂ T) : f ⊗ₘ g ∈ P := by
  induction hf using Submodule.span_induction with
  | mem a ha =>
    induction hg using Submodule.span_induction with
    | mem b hb => exact h a ha b hb
    | zero => rw [MonoidalPreadditive.tensor_zero]; exact P.zero_mem
    | add b b' _ _ ib ib' => rw [MonoidalPreadditive.tensor_add]; exact P.add_mem ib ib'
    | smul c b _ ib =>
      rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
        ← MonoidalCategory.tensorHom_def]
      exact P.smul_mem c ib
  | zero => rw [MonoidalPreadditive.zero_tensor]; exact P.zero_mem
  | add a a' _ _ ia ia' => rw [MonoidalPreadditive.add_tensor]; exact P.add_mem ia ia'
  | smul c a _ ia =>
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      ← MonoidalCategory.tensorHom_def]
    exact P.smul_mem c ia

/-- If adjoints of members of `S` lie in `P`, so do adjoints of members of its span. -/
theorem spanC_adjoint {X Y : C} {S : Set (X ⟶ Y)} {P : Submodule ℂ (Y ⟶ X)} (h : ∀ a ∈ S, d.adjoint a ∈ P)
    {f : X ⟶ Y} (hf : f ∈ Submodule.span ℂ S) : d.adjoint f ∈ P := by
  induction hf using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => rw [map_zero]; exact P.zero_mem
  | add a b _ _ ia ib => rw [map_add]; exact P.add_mem ia ib
  | smul c a _ ia => rw [LinearMap.map_smulₛₗ]; exact P.smul_mem _ ia

section Sizes

variable {κ : Type} {R : κ → C} {G : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- The span of the generated maps within `m` steps grows with `m`. -/
theorem span_genTSet_mono {m n : ℕ} (h : m ≤ n) (U V : Word Bool) :
    Submodule.span ℂ (genTSet d R G m U V) ≤ Submodule.span ℂ (genTSet d R G n U V) :=
  Submodule.span_mono fun _ ht => genTSet_sizeClosed.mono ht h

/-- **The spans of the maps with a generating expression of a given size are closed under the operations of the
expressions.** -/
theorem span_genTSet_sizeClosed :
    SizeClosed d fun n U V => (Submodule.span ℂ (genTSet d R G n U V) : Set (real D U ⟶ real D V)) where
  mono hf h := span_genTSet_mono h _ _ hf
  id U := Submodule.subset_span (genTSet_sizeClosed.id U)
  comp hf hg := spanC_comp (fun _ ha _ hb => Submodule.subset_span (genTSet_sizeClosed.comp ha hb)) hf hg
  tensor hf hg := spanC_tensor (fun _ ha _ hb => Submodule.subset_span (genTSet_sizeClosed.tensor ha hb)) hf hg
  adjoint hf := spanC_adjoint (fun _ ha => Submodule.subset_span (genTSet_sizeClosed.adjoint ha)) hf
  assoc U V W := Submodule.subset_span (genTSet_sizeClosed.assoc U V W)
  assocI U V W := Submodule.subset_span (genTSet_sizeClosed.assocI U V W)
  lu U := Submodule.subset_span (genTSet_sizeClosed.lu U)
  luI U := Submodule.subset_span (genTSet_sizeClosed.luI U)
  ru U := Submodule.subset_span (genTSet_sizeClosed.ru U)
  ruI U := Submodule.subset_span (genTSet_sizeClosed.ruI U)
  zero := Submodule.zero_mem _

end Sizes

variable (fin Z r s p m) in
/-- The values of the expressions between two words. -/
def valsC (U V : Word Bool) : Set (real D U ⟶ real D V) :=
  {f | ∃ t : UTm, tvC (d := d) fin Z r s p m t = some ⟨U, V, f⟩}

/-- The value of a listed generator term is its index value. -/
theorem tvC_gen_idx {k : ℕ} (hk : k < (symIdx p m).length) :
    tvC (d := d) fin Z r s p m (.gen k) =
      some ⟨(symIdxW (symIdx p m)[k]).1, (symIdxW (symIdx p m)[k]).2, symIdxV fin r s (symIdx p m)[k]⟩ := by
  simp only [tvC, tvA, genC, dite_of hk]

/-- Every listed index value is the value of some generator term. -/
theorem exists_tvC_gen {g : Bool ⊕ (List Bool × ℕ)} (hg : g ∈ symIdx p m) :
    ∃ k, tvC (d := d) fin Z r s p m (.gen k) = some ⟨(symIdxW g).1, (symIdxW g).2, symIdxV fin r s g⟩ := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  exact ⟨k, tvC_gen_idx hk⟩

/-- **Every generator of the symmetry is the value of an expression.** -/
theorem stGens_vals (hp : ∀ l ∈ boolLists m, Module.finrank ℂ (𝟙_ C ⟶ real D (canonL l)) ≤ p ^ l.length)
    {x : Σ U V : Word Bool, real D U ⟶ real D V} (hx : x ∈ stGens fin r s m) :
    ∃ t, tvC (d := d) fin Z r s p m t = some x := by
  rcases List.mem_append.1 hx with hc | hst
  · simp only [cupsList, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · obtain ⟨k, hk⟩ := exists_tvC_gen (d := d) (fin := fin) (Z := Z) (r := r) (s := s) (g := .inl false)
        (by simp [symIdx])
      exact ⟨.gen k, hk⟩
    · obtain ⟨k, hk⟩ := exists_tvC_gen (d := d) (fin := fin) (Z := Z) (r := r) (s := s) (g := .inl true)
        (by simp [symIdx])
      exact ⟨.gen k, hk⟩
  · obtain ⟨l, hl, hxl⟩ := List.mem_flatMap.1 hst
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hxl
    have hi : i.val < p ^ l.length := lt_of_lt_of_le i.isLt (hp l hl)
    have hmem : (.inr (l, i.val) : Bool ⊕ (List Bool × ℕ)) ∈ symIdx p m :=
      List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, List.mem_map.2 ⟨i.val, List.mem_range.2 hi, rfl⟩⟩)
    obtain ⟨k, hk⟩ := exists_tvC_gen (d := d) (fin := fin) (Z := Z) (r := r) (s := s) hmem
    refine ⟨.gen k, hk.trans ?_⟩
    have e : symIdxV fin r s (.inr (l, i.val)) = padState (D := D) fin l i.val := rfl
    rw [e, padState, dite_of i.isLt]
    rfl

/-- **The symmetric maps of the sharp data are combinations of values of expressions.** -/
theorem stSpaces_le_span_tvC
    (hp : ∀ l ∈ boolLists m, Module.finrank ℂ (𝟙_ C ⟶ real D (canonL l)) ≤ p ^ l.length) (U V : Word Bool) :
    (stSpaces (d := d) fin r s m).S U V ≤ Submodule.span ℂ (valsC (d := d) fin Z r s p m U V) := by
  intro f hf
  refine mem_genS.1 hf (fun U V => Submodule.span ℂ (valsC (d := d) fin Z r s p m U V))
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U V g hg
    obtain ⟨t, ht⟩ := stGens_vals (d := d) (Z := Z) hp hg
    exact Submodule.subset_span ⟨t, ht⟩
  · intro U
    refine Submodule.subset_span ⟨.id (wE U), ?_⟩
    simp only [tvC, tvA]
    rw [wB_wE]
  · intro U V W f g hf hg
    refine spanC_comp (fun a ha b hb => ?_) hf hg
    obtain ⟨t, ht⟩ := ha
    obtain ⟨t', ht'⟩ := hb
    refine Submodule.subset_span ⟨.comp t t', ?_⟩
    rw [tvC_eq_tvA] at ht ht'
    simp only [tvC, tvA, ht, ht', dite_true, eqToHom_refl, Category.id_comp]
  · intro U V U' V' f g hf hg
    refine spanC_tensor (fun a ha b hb => ?_) hf hg
    obtain ⟨t, ht⟩ := ha
    obtain ⟨t', ht'⟩ := hb
    refine Submodule.subset_span ⟨.tensor t t', ?_⟩
    rw [tvC_eq_tvA] at ht ht'
    simp only [tvC, tvA, ht, ht']
  · intro U V f hf
    refine spanC_adjoint (fun a ha => ?_) hf
    obtain ⟨t, ht⟩ := ha
    refine Submodule.subset_span ⟨.adj t, ?_⟩
    rw [tvC_eq_tvA] at ht
    simp only [tvC, tvA, ht, Option.map_some]
  · intro U V W
    refine Submodule.subset_span ⟨.assoc (wE U) (wE V) (wE W), ?_⟩
    simp only [tvC, tvA]
    rw [wB_wE, wB_wE, wB_wE]
  · intro U
    refine Submodule.subset_span ⟨.lu (wE U), ?_⟩
    simp only [tvC, tvA]
    rw [wB_wE]
  · intro U
    refine Submodule.subset_span ⟨.ru (wE U), ?_⟩
    simp only [tvC, tvA]
    rw [wB_wE]

end Span

end SymPlGH.Decision.Spaces.Graded
