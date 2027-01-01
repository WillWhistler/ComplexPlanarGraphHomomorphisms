module

public import SymPlGH.Decision.Compile.Bal.Univ.SymDecode
public import SymPlGH.Decision.Spaces.Sharp.WordCat
public import SymPlGH.Decision.Spaces.Fibres.Statement

@[expose] public section

attribute [local simp] Function.swap

/-!
# The identities of the symmetry in a category with central letters

Lemmas 43.1 and 43.6 (the symmetric factors can be moved to either side by the given half-braiding, and the
cups are chosen from the positive source, exchanged by the swap).
In a monoidal dagger category with central letters `D false = D̄`, `D true = D` (`CentralLetters`), a
list `sg` of symmetric generators beginning with conjugate cups `r : 1 → D̄ D`, `s : 1 → D D̄` exchanged
by the half-braiding, a diagram expression has a value (`valC`, generators read from `sg`, the swaps
from the half-braidings), and both sides of every identity of the symmetry (`symPairsOf`) have the same
value (`srcEq_symPairs`): the snakes are the conjugate cups, the swaps are unitary and involutive, and
each letter slides through every map by naturality, its passage through a word being the half-braiding
(`valC_passT`, `passTok_eq`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Compile

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {D : Bool → C} {d : MonoidalDagger C}

/-- The letter of a letter number of a source word: `0` is `false`, `1` is `true`. -/
def lbS : ℕ → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

/-- The source word of a word in letter numbers. -/
def wSrc (W : Word ℕ) : Word Bool := wdec lbS W

variable (D d) (Z : CentralLetters D d) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))

/-- The value of the generator `k`: the listed generators, then the swaps `c_{a,b}` at index
`sg.length + 2a + b`. -/
def genC (k : ℕ) : Option (Σ U V : Word Bool, real D U ⟶ real D V) :=
  if h : k < sg.length then some sg[k]
  else if k < sg.length + 4 then
    some ⟨.tensor (.letter (decide ((k - sg.length) / 2 = 1))) (.letter (decide ((k - sg.length) % 2 = 1))),
      .tensor (.letter (decide ((k - sg.length) % 2 = 1))) (.letter (decide ((k - sg.length) / 2 = 1))),
      Z.hb (decide ((k - sg.length) / 2 = 1)) (D (decide ((k - sg.length) % 2 = 1)))⟩
  else none

/-- **The value of a diagram expression** in the category with central letters. -/
def valC : UTm → Option (Σ U V : Word Bool, real D U ⟶ real D V)
  | .id W => some ⟨wSrc W, wSrc W, 𝟙 _⟩
  | .comp f g => match valC f, valC g with
    | some ⟨U, V, φ⟩, some ⟨V', W, ψ⟩ =>
      if h : V = V' then some ⟨U, W, φ ≫ eqToHom (congrArg (real D) h) ≫ ψ⟩ else none
    | _, _ => none
  | .tensor f g => match valC f, valC g with
    | some ⟨U, V, φ⟩, some ⟨U', V', ψ⟩ => some ⟨.tensor U U', .tensor V V', φ ⊗ₘ ψ⟩
    | _, _ => none
  | .adj f => (valC f).map fun r => ⟨r.2.1, r.1, d.adjoint r.2.2⟩
  | .assoc U V W => some ⟨.tensor (.tensor (wSrc U) (wSrc V)) (wSrc W), .tensor (wSrc U) (.tensor (wSrc V) (wSrc W)),
      (α_ (real D (wSrc U)) (real D (wSrc V)) (real D (wSrc W))).hom⟩
  | .assocI U V W => some ⟨.tensor (wSrc U) (.tensor (wSrc V) (wSrc W)), .tensor (.tensor (wSrc U) (wSrc V)) (wSrc W),
      (α_ (real D (wSrc U)) (real D (wSrc V)) (real D (wSrc W))).inv⟩
  | .lu U => some ⟨.tensor .empty (wSrc U), wSrc U, (λ_ (real D (wSrc U))).hom⟩
  | .luI U => some ⟨wSrc U, .tensor .empty (wSrc U), (λ_ (real D (wSrc U))).inv⟩
  | .ru U => some ⟨.tensor (wSrc U) .empty, wSrc U, (ρ_ (real D (wSrc U))).hom⟩
  | .ruI U => some ⟨wSrc U, .tensor (wSrc U) .empty, (ρ_ (real D (wSrc U))).inv⟩
  | .gen k => genC D d Z sg k

/-! ### Values of composites -/

variable {D d Z sg}

/-- The value of a composite term is the composite of the values. -/
theorem valC_comp {f g : UTm} {U V W : Word Bool} {φ : real D U ⟶ real D V} {ψ : real D V ⟶ real D W}
    (hf : valC D d Z sg f = some ⟨U, V, φ⟩) (hg : valC D d Z sg g = some ⟨V, W, ψ⟩) :
    valC D d Z sg (.comp f g) = some ⟨U, W, φ ≫ ψ⟩ := by
  simp only [valC, hf, hg, dite_true, eqToHom_refl, Category.id_comp]

/-- The value of a tensor term is the tensor product of the values. -/
theorem valC_tensor {f g : UTm} {U V U' V' : Word Bool} {φ : real D U ⟶ real D V}
    {ψ : real D U' ⟶ real D V'}
    (hf : valC D d Z sg f = some ⟨U, V, φ⟩) (hg : valC D d Z sg g = some ⟨U', V', ψ⟩) :
    valC D d Z sg (.tensor f g) = some ⟨.tensor U U', .tensor V V', φ ⊗ₘ ψ⟩ := by
  simp only [valC, hf, hg]

/-- The value of an adjoint term is the adjoint of the value. -/
theorem valC_adj {f : UTm} {U V : Word Bool} {φ : real D U ⟶ real D V}
    (hf : valC D d Z sg f = some ⟨U, V, φ⟩) :
    valC D d Z sg (.adj f) = some ⟨V, U, d.adjoint φ⟩ := by
  simp only [valC, hf, Option.map_some]

/-! ### The passage of a letter through a word -/

/-- Equal maps give equal signed maps. -/
theorem some_sig_eq {U V : Word Bool} {φ ψ : real D U ⟶ real D V} (h : φ = ψ) :
    (some ⟨U, V, φ⟩ : Option (Σ U V : Word Bool, real D U ⟶ real D V)) = some ⟨U, V, ψ⟩ := h ▸ rfl

/-- **The passage of a letter** through a word has the value of the half-braiding. -/
theorem valC_passT (b : Bool) (W : Word ℕ) :
    valC D d Z sg (passT b.toNat sg.length W) =
      some ⟨.tensor (.letter b) (wSrc W), .tensor (wSrc W) (.letter b), Z.hb b (real D (wSrc W))⟩ := by
  induction W with
  | empty =>
    rw [passT, passE, valC_comp (by simp only [valC]; rfl) (by simp only [valC]; rfl)]
    cases b <;> exact some_sig_eq (Z.unit _).symm
  | letter c =>
    by_cases hc : c < 2
    · rw [passT, ite_of hc]
      have hb : b.toNat < 2 := by cases b <;> decide
      have e1 : ¬ (sg.length + 2 * b.toNat + c < sg.length) := by omega
      have e2 : sg.length + 2 * b.toNat + c < sg.length + 4 := by omega
      have e3 : sg.length + 2 * b.toNat + c - sg.length = 2 * b.toNat + c := by omega
      simp only [valC, genC]
      rw [dite_of_not e1, ite_of e2, e3]
      cases b <;> interval_cases c <;> rfl
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
      rw [passT, ite_of_not hc, passE]
      cases b <;>
      · rw [valC_comp (by simp only [valC]; rfl) (by simp only [valC]; rfl)]
        exact some_sig_eq (Z.unit _).symm
  | tensor W₁ W₂ h1 h2 =>
    rw [passT]
    cases b <;>
    · refine (valC_comp (by simp only [valC]; rfl) (valC_comp (valC_tensor h1 (by simp only [valC]; rfl))
        (valC_comp (by simp only [valC]; rfl) (valC_comp (valC_tensor (by simp only [valC]; rfl) h2)
          (by simp only [valC]; rfl))))).trans (some_sig_eq ?_)
      simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
      exact (Z.tensor _ (real D (wSrc W₁)) (real D (wSrc W₂))).symm

/-! ### The generators -/

/-- The value of a generator term is the listed generator. -/
theorem valC_gen_of {k : ℕ} {g : Σ U V : Word Bool, real D U ⟶ real D V} (h : sg[k]? = some g) :
    valC D d Z sg (.gen k) = some g := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 h
  simp only [valC, genC]
  rw [dite_of hk, e]

/-- The value of the swap `c_{b,c}`. -/
theorem valC_swap (b c : Bool) :
    valC D d Z sg (.gen (sg.length + 2 * b.toNat + c.toNat)) =
      some ⟨.tensor (.letter b) (.letter c), .tensor (.letter c) (.letter b), Z.hb b (D c)⟩ := by
  have hb : b.toNat < 2 := by cases b <;> decide
  have hc : c.toNat < 2 := by cases c <;> decide
  have e1 : ¬ (sg.length + 2 * b.toNat + c.toNat < sg.length) := by omega
  have e2 : sg.length + 2 * b.toNat + c.toNat < sg.length + 4 := by omega
  have e3 : sg.length + 2 * b.toNat + c.toNat - sg.length = 2 * b.toNat + c.toNat := by omega
  simp only [valC, genC]
  rw [dite_of_not e1, ite_of e2, e3]
  cases b <;> cases c <;> rfl

/-! ### The identities -/

/-- Both sides of an identity have the same value. -/
def SrcEq (q : List ℕ × List ℕ) : Prop :=
  ∃ x, (decT q.1).bind (valC D d Z sg) = some x ∧ (decT q.2).bind (valC D d Z sg) = some x

/-- Two terms with equal values satisfy the source equality. -/
theorem srcEq_of {t₁ t₂ : UTm} {U V : Word Bool} {φ ψ : real D U ⟶ real D V}
    (h₁ : valC D d Z sg t₁ = some ⟨U, V, φ⟩) (h₂ : valC D d Z sg t₂ = some ⟨U, V, ψ⟩) (h : φ = ψ) :
    SrcEq (D := D) (d := d) (Z := Z) (sg := sg) (encT t₁, encT t₂) := by
  refine ⟨⟨U, V, φ⟩, ?_, ?_⟩
  · simp only [decT_encT, Option.bind_some, h₁]
  · simp only [decT_encT, Option.bind_some, h₂, h]

/-- The slide of a letter through a generator with source and target words `X`, `Y`. -/
theorem srcEq_slide {k : ℕ} {X Y : Word Bool} {φ : real D X ⟶ real D Y}
    (hk : valC D d Z sg (.gen k) = some ⟨X, Y, φ⟩) (g : List ℕ × List ℕ × ℕ)
    (hX : wSrc (decW g.1) = X) (hY : wSrc (decW g.2.1) = Y) (b : Bool) :
    SrcEq (D := D) (d := d) (Z := Z) (sg := sg) (slidePair sg.length k b.toNat g) := by
  subst hX hY
  have e : slidePair sg.length k b.toNat g =
      (encT (.comp (.tensor (.id (.letter b.toNat)) (.gen k)) (passT b.toNat sg.length (decW g.2.1))),
        encT (.comp (passT b.toNat sg.length (decW g.1)) (.tensor (.gen k) (.id (.letter b.toNat))))) := by
    simp only [slidePair, passTok_eq]
    rfl
  rw [e]
  have h := Z.natural b φ
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id] at h
  cases b <;>
  · exact srcEq_of (valC_comp (valC_tensor (by simp only [valC]; rfl) hk) (valC_passT _ _))
      (valC_comp (valC_passT _ _) (valC_tensor hk (by simp only [valC]; rfl))) h

variable {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}

/-- **The identities of the symmetry hold for the source values**: the snakes are the conjugate
cups, the swap exchanges the cups, the swaps are unitary and involutive, and every letter slides
through every listed generator. -/
theorem srcEq_symPairs (hr : sg[0]? = some ⟨.empty, .tensor (.letter false) (.letter true), r⟩)
    (hs : sg[1]? = some ⟨.empty, .tensor (.letter true) (.letter false), s⟩)
    (hc : Fibres.ConjugateCups (T := C) d D r s) (hx : s ≫ Z.hb true (D false) = r)
    (gens : List (List ℕ × List ℕ × ℕ))
    (hg : ∀ k < gens.length, ∃ φ, valC D d Z sg (.gen k) =
      some ⟨wSrc (decW (gens.getD k ([], [], 0)).1), wSrc (decW (gens.getD k ([], [], 0)).2.1), φ⟩) :
    ∀ q ∈ symPairsOf sg.length gens, SrcEq (D := D) (d := d) (Z := Z) (sg := sg) q := by
  have g0 := valC_gen_of (D := D) (d := d) (Z := Z) hr
  have g1 := valC_gen_of (D := D) (d := d) (Z := Z) hs
  intro q hq
  simp only [symPairsOf, fixedPairs, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.mem_map, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl | rfl) | ⟨a, ha, b, hb, hq⟩) | ⟨k, hk, a, ha, rfl⟩
  · -- the first snake
    refine srcEq_of (t₁ := .comp (.luI (.letter 0)) (.comp (.tensor (.gen 0) (.id (.letter 0)))
      (.comp (.assoc (.letter 0) (.letter 1) (.letter 0)) (.comp (.tensor (.id (.letter 0)) (.adj (.gen 1)))
        (.ru (.letter 0)))))) (t₂ := .id (.letter 0))
      (valC_comp (by simp only [valC]; rfl) (valC_comp (valC_tensor g0 (by simp only [valC]; rfl))
        (valC_comp (by simp only [valC]; rfl) (valC_comp (valC_tensor (by simp only [valC]; rfl) (valC_adj g1))
          (by simp only [valC]; rfl))))) (by simp only [valC]; rfl) ?_
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
    exact hc.2
  · -- the second snake
    refine srcEq_of (t₁ := .comp (.luI (.letter 1)) (.comp (.tensor (.gen 1) (.id (.letter 1)))
      (.comp (.assoc (.letter 1) (.letter 0) (.letter 1)) (.comp (.tensor (.id (.letter 1)) (.adj (.gen 0)))
        (.ru (.letter 1)))))) (t₂ := .id (.letter 1))
      (valC_comp (by simp only [valC]; rfl) (valC_comp (valC_tensor g1 (by simp only [valC]; rfl))
        (valC_comp (by simp only [valC]; rfl) (valC_comp (valC_tensor (by simp only [valC]; rfl) (valC_adj g0))
          (by simp only [valC]; rfl))))) (by simp only [valC]; rfl) ?_
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
    exact hc.1
  · -- the exchange of the cups
    exact srcEq_of (t₁ := .comp (.gen 0) (.gen (sg.length + 2 * false.toNat + true.toNat))) (t₂ := .gen 1)
      (valC_comp g0 (valC_swap false true)) g1
      (by rw [← hx, Category.assoc, Z.symm, Category.comp_id])
  · -- the swaps
    obtain ⟨a', rfl⟩ : ∃ a' : Bool, a = a'.toNat := ⟨decide (a = 1), by interval_cases a <;> rfl⟩
    obtain ⟨b', rfl⟩ : ∃ b' : Bool, b = b'.toNat := ⟨decide (b = 1), by interval_cases b <;> rfl⟩
    simp only [swapPairs, swI, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact srcEq_of (t₁ := .adj (.gen (sg.length + 2 * a'.toNat + b'.toNat)))
        (t₂ := .gen (sg.length + 2 * b'.toNat + a'.toNat)) (valC_adj (valC_swap a' b')) (valC_swap b' a')
        (by rw [← Category.comp_id (d.adjoint _), ← Z.symm a' b', ← Category.assoc, Z.unitary,
          Category.id_comp])
    · refine srcEq_of (t₁ := .comp (.gen (sg.length + 2 * a'.toNat + b'.toNat))
        (.gen (sg.length + 2 * b'.toNat + a'.toNat))) (t₂ := .id (.tensor (.letter a'.toNat) (.letter b'.toNat)))
        (valC_comp (valC_swap a' b') (valC_swap b' a')) ?_ (Z.symm a' b')
      cases a' <;> cases b' <;> rfl
  · -- the slides
    obtain ⟨a', rfl⟩ : ∃ a' : Bool, a = a'.toNat := ⟨decide (a = 1), by interval_cases a <;> rfl⟩
    obtain ⟨φ, hφ⟩ := hg k hk
    exact srcEq_slide hφ _ rfl rfl a'

end SymPlGH.Decision.Compile.Bal.Univ
