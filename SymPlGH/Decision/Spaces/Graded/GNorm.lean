module

public import SymPlGH.Decision.Spaces.Graded.GAns
public import SymPlGH.Decision.Spaces.Pair.Relabelling

/-!
# Answers on mixed words

Section 44: the embeddings of the input objects into sums of mixed words are used, checking the projections
and the specified maps; for words of unequal grade the answer is zero, and at equal grade it is the space of
`f` with `L_Y f L_X^*` admissible, for any chosen complete reductions.

Mixed words are words in the letters of the original problem, the valid grading letters and the input letters.
Each mixed word `X` has a normal shape `nmap X : X → A_X x` (the objects of `T` slid to the left by the slide
isometry, the input letters embedded by `e_Z`), an isometry up to a positive scalar. A map
`f : X → Y` is an answer when its
normal shape `nmap X^* f nmap Y` is an answer in the sense of `NAns`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

open PObj SPath

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- The valid grading letters. -/
def VL (Φ : Factors) : Type := {a : GLetter Φ.n // Φ.Valid [a]}

variable (gc : GradedChecks (d := d) G) (gi : GradedInputs G gc)

/-- The letters of mixed words besides those of `D`: the letters of `R`, the valid grading letters and the input
letters. -/
abbrev MK : Type := κ ⊕ (VL gc.Φ ⊕ gi.ι)

/-- Their objects. -/
@[reducible] def mR : MK gc gi → C :=
  Sum.elim R (Sum.elim (fun a => (GStrand.letter (gc.ltr a.1)).V) gi.Z)

/-- The reading of a mixed word. -/
abbrev mreal (X : Word (Λ ⊕ MK gc gi)) : C := real (gl (mR gc gi) D) X

/-- **The string of a mixed word.** -/
def nstr : Word (Λ ⊕ MK gc gi) → List (GLetter gc.Φ.n)
  | .empty => []
  | .letter (.inl _) => []
  | .letter (.inr (.inl _)) => []
  | .letter (.inr (.inr (.inl a))) => [a.1]
  | .letter (.inr (.inr (.inr z))) => gi.v z
  | .tensor X Y => nstr X ++ nstr Y

/-- **The presented object of a mixed word.** -/
def nobj : Word (Λ ⊕ MK gc gi) → PObj (genWordCat d G)
  | .empty => ofWord _ .empty
  | .letter (.inl l) => ofWord _ (.letter (.inl l))
  | .letter (.inr (.inl k)) => ofWord _ (.letter (.inr k))
  | .letter (.inr (.inr (.inl _))) => ofWord _ .empty
  | .letter (.inr (.inr (.inr z))) => gi.A z
  | .tensor X Y => (nobj X).tensor ((strS gc.ltr (nstr gc gi X)).F (nobj Y))

/-- **The normal shape of a mixed word** `X → A_X x`. -/
def nmap : (X : Word (Λ ⊕ MK gc gi)) →
    mreal gc gi X ⟶ (nobj gc gi X).X ⊗ (strS gc.ltr (nstr gc gi X)).V
  | .empty => (λ_ _).inv
  | .letter (.inl _) => (ρ_ _).inv
  | .letter (.inr (.inl _)) => (ρ_ _).inv
  | .letter (.inr (.inr (.inl _))) => (ρ_ _).inv ≫ (λ_ _).inv
  | .letter (.inr (.inr (.inr z))) => gi.e z
  | .tensor X Y => (nmap X ⊗ₘ nmap Y) ≫ sigmaN gc.ltr (nobj gc gi X) (nobj gc gi Y) (nstr gc gi X) (nstr gc gi Y)

/-- The scalar of the normal shape. -/
def nscal : Word (Λ ⊕ MK gc gi) → ℝ
  | .empty => 1
  | .letter (.inl _) => 1
  | .letter (.inr (.inl _)) => 1
  | .letter (.inr (.inr (.inl _))) => 1
  | .letter (.inr (.inr (.inr z))) => gi.c z
  | .tensor X Y => nscal X * nscal Y * (strS gc.ltr (nstr gc gi X)).lam

/-- The normal scale of every word is positive. -/
theorem nscal_pos : ∀ X : Word (Λ ⊕ MK gc gi), 0 < nscal gc gi X
  | .empty => one_pos
  | .letter (.inl _) => one_pos
  | .letter (.inr (.inl _)) => one_pos
  | .letter (.inr (.inr (.inl _))) => one_pos
  | .letter (.inr (.inr (.inr z))) => gi.c_pos z
  | .tensor X Y => mul_pos (mul_pos (nscal_pos X) (nscal_pos Y)) (GStrand.lam_pos _)

/-- The normal string of every word is valid. -/
theorem nstr_valid : ∀ X : Word (Λ ⊕ MK gc gi), gc.Φ.Valid (nstr gc gi X)
  | .empty => fun _ h => absurd h List.not_mem_nil
  | .letter (.inl _) => fun _ h => absurd h List.not_mem_nil
  | .letter (.inr (.inl _)) => fun _ h => absurd h List.not_mem_nil
  | .letter (.inr (.inr (.inl a))) => a.2
  | .letter (.inr (.inr (.inr z))) => gi.v_valid z
  | .tensor X Y => gc.Φ.valid_append.2 ⟨nstr_valid X, nstr_valid Y⟩

/-- **The normal shape is an isometry up to a positive scalar.** -/
theorem nmap_iso : ∀ X : Word (Λ ⊕ MK gc gi),
    nmap gc gi X ≫ d.adjoint (nmap gc gi X) = ((nscal gc gi X : ℝ) : ℂ) • 𝟙 _
  | .empty => by
    show (λ_ _).inv ≫ d.adjoint (λ_ _).inv = _
    rw [adjoint_leftUnitor_inv]; simp [nscal]
  | .letter (.inl _) => by
    show (ρ_ _).inv ≫ d.adjoint (ρ_ _).inv = _
    rw [adjoint_rightUnitor_inv]; simp [nscal]
  | .letter (.inr (.inl _)) => by
    show (ρ_ _).inv ≫ d.adjoint (ρ_ _).inv = _
    rw [adjoint_rightUnitor_inv, nscal]; simp only [Iso.inv_hom_id, Complex.ofReal_one, one_smul]
  | .letter (.inr (.inr (.inl _))) => by
    show ((ρ_ _).inv ≫ (λ_ _).inv) ≫ d.adjoint ((ρ_ _).inv ≫ (λ_ _).inv) = _
    rw [d.adjoint_comp, adjoint_rightUnitor_inv, adjoint_leftUnitor_inv, nscal]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Complex.ofReal_one, one_smul]
  | .letter (.inr (.inr (.inr z))) => gi.e_iso z
  | .tensor X Y => by
    have hX := nmap_iso X
    have hY := nmap_iso Y
    have hσ := sigmaN_iso (ltr := gc.ltr) (nobj gc gi X) (nobj gc gi Y) (nstr gc gi X) (nstr gc gi Y)
    show ((nmap gc gi X ⊗ₘ nmap gc gi Y) ≫ sigmaN gc.ltr _ _ _ _) ≫
      d.adjoint ((nmap gc gi X ⊗ₘ nmap gc gi Y) ≫ sigmaN gc.ltr _ _ _ _) = _
    rw [d.adjoint_comp, Category.assoc, ← Category.assoc (sigmaN _ _ _ _ _), hσ, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, adjoint_tensorHom, tensorHom_comp_tensorHom, hX, hY]
    simp only [nscal, tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    push_cast; ring_nf

/-- The normal form of a map between mixed words. -/
def nform {X Y : Word (Λ ⊕ MK gc gi)} (f : mreal gc gi X ⟶ mreal gc gi Y) :
    (nobj gc gi X).X ⊗ (strS gc.ltr (nstr gc gi X)).V ⟶ (nobj gc gi Y).X ⊗ (strS gc.ltr (nstr gc gi Y)).V :=
  d.adjoint (nmap gc gi X) ≫ f ≫ nmap gc gi Y

/-- **The answers** (Section 44): zero at unequal grade, and at equal grade the normal form conjugated by any two
complete reductions to the common irreducible string is admissible. -/
def Ans (X Y : Word (Λ ⊕ MK gc gi)) : Set (mreal gc gi X ⟶ mreal gc gi Y) :=
  {f | (gc.Φ.grade (nstr gc gi X) ≠ gc.Φ.grade (nstr gc gi Y) → f = 0) ∧
    ∀ (L : SPath gc.Φ (nstr gc gi Y)) (M : SPath gc.Φ (nstr gc gi X)) (w' : List (GLetter gc.Φ.n))
      (hL : L.last = w') (hM : M.last = w'), gc.Φ.Irreducible w' →
        (strS gc.ltr w').Adm (A := (nobj gc gi X).tensor (M.obj gc.Rs))
          (B := (nobj gc gi Y).tensor (L.obj gc.Rs)) (conjLM gc.Rs L M hL hM (nform gc gi f))}

/-- Recovering a map from its normal form. -/
theorem nform_recover {X Y : Word (Λ ⊕ MK gc gi)} (f : mreal gc gi X ⟶ mreal gc gi Y) :
    nmap gc gi X ≫ nform gc gi f ≫ d.adjoint (nmap gc gi Y) =
      ((nscal gc gi X * nscal gc gi Y : ℝ) : ℂ) • f := by
  unfold nform
  simp only [← Category.assoc]
  rw [nmap_iso]
  simp only [Category.assoc]
  rw [nmap_iso]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, smul_smul]
  push_cast; ring_nf

/-- A map is an answer exactly when its normal form is a normal answer. -/
theorem ans_iff_nAns {X Y : Word (Λ ⊕ MK gc gi)} (f : mreal gc gi X ⟶ mreal gc gi Y) :
    f ∈ Ans gc gi X Y ↔ NAns gc.Rs (nobj gc gi X) (nobj gc gi Y) (nstr gc gi X) (nstr gc gi Y) (nform gc gi f) := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun h => ?_, h1⟩
    unfold nform; rw [h0 h]; simp
  · rintro ⟨h0, h1⟩
    refine ⟨fun h => ?_, h1⟩
    have e := nform_recover gc gi f
    rw [h0 h] at e
    simp only [Limits.zero_comp, Limits.comp_zero] at e
    have hc : (((nscal gc gi X * nscal gc gi Y : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (nscal_pos gc gi X) (nscal_pos gc gi Y)).ne'
    exact (smul_eq_zero.1 e.symm).resolve_left hc

variable {gc gi}

/-- The normal form of zero is zero. -/
theorem nform_zero {X Y : Word (Λ ⊕ MK gc gi)} : nform gc gi (0 : mreal gc gi X ⟶ mreal gc gi Y) = 0 := by
  unfold nform; simp

/-- The normal form is additive. -/
theorem nform_add {X Y : Word (Λ ⊕ MK gc gi)} (f g : mreal gc gi X ⟶ mreal gc gi Y) :
    nform gc gi (f + g) = nform gc gi f + nform gc gi g := by
  unfold nform; simp only [Preadditive.add_comp, Preadditive.comp_add]

/-- The normal form commutes with scalars. -/
theorem nform_smul {X Y : Word (Λ ⊕ MK gc gi)} (c : ℂ) (f : mreal gc gi X ⟶ mreal gc gi Y) :
    nform gc gi (c • f) = c • nform gc gi f := by
  unfold nform; simp only [Linear.smul_comp, Linear.comp_smul]

/-- The normal form commutes with adjoints. -/
theorem nform_adjoint {X Y : Word (Λ ⊕ MK gc gi)} (f : mreal gc gi X ⟶ mreal gc gi Y) :
    nform gc gi (d.adjoint f) = d.adjoint (nform gc gi f) := by
  unfold nform; simp only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc]

/-- The normal form of a composite is the inverse middle scalar times the composite of the normal
    forms. -/
theorem nform_comp {X Y W : Word (Λ ⊕ MK gc gi)} (f : mreal gc gi X ⟶ mreal gc gi Y)
    (g : mreal gc gi Y ⟶ mreal gc gi W) :
    nform gc gi (f ≫ g) = ((nscal gc gi Y : ℝ) : ℂ)⁻¹ • (nform gc gi f ≫ nform gc gi g) := by
  have hc : ((nscal gc gi Y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (nscal_pos gc gi Y).ne'
  rw [eq_comm, inv_smul_eq_iff₀ hc]
  unfold nform
  simp only [Category.assoc]
  rw [← Category.assoc (nmap gc gi Y), nmap_iso]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp]

/-- Conjugating a tensor of maps by tensors of maps followed by `s` and `t` is the tensor of the
    conjugates between `s` and `t`. -/
theorem tensor_conj_gen {X₁ X₂ Y₁ Y₂ A₁ A₂ B₁ B₂ S T : C} (a : X₁ ⟶ A₁) (b : X₂ ⟶ A₂) (c : Y₁ ⟶ B₁)
    (e : Y₂ ⟶ B₂) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (s : A₁ ⊗ A₂ ⟶ S) (t : B₁ ⊗ B₂ ⟶ T) :
    d.adjoint ((a ⊗ₘ b) ≫ s) ≫ (f ⊗ₘ g) ≫ ((c ⊗ₘ e) ≫ t) =
      d.adjoint s ≫ ((d.adjoint a ≫ f ≫ c) ⊗ₘ (d.adjoint b ≫ g ≫ e)) ≫ t := by
  rw [d.adjoint_comp, adjoint_tensorHom]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]

/-- The normal form of a tensor of maps is the tensor of the normal forms conjugated by the normal
    tensorators. -/
theorem nform_tensor {X Y X' Y' : Word (Λ ⊕ MK gc gi)} (f : mreal gc gi X ⟶ mreal gc gi Y)
    (g : mreal gc gi X' ⟶ mreal gc gi Y') :
    nform gc gi (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) =
      d.adjoint (sigmaN gc.ltr (nobj gc gi X) (nobj gc gi X') (nstr gc gi X) (nstr gc gi X')) ≫
        (nform gc gi f ⊗ₘ nform gc gi g) ≫
          sigmaN gc.ltr (nobj gc gi Y) (nobj gc gi Y') (nstr gc gi Y) (nstr gc gi Y') := by
  exact tensor_conj_gen (nmap gc gi X) (nmap gc gi X') (nmap gc gi Y) (nmap gc gi Y') f g _ _

/-- The zero map is an answer. -/
theorem ans_zero {X Y : Word (Λ ⊕ MK gc gi)} : (0 : mreal gc gi X ⟶ mreal gc gi Y) ∈ Ans gc gi X Y := by
  rw [ans_iff_nAns, nform_zero]; exact NAns.zero (Rs := gc.Rs)

/-- Answers are closed under addition. -/
theorem ans_add {X Y : Word (Λ ⊕ MK gc gi)} {f g : mreal gc gi X ⟶ mreal gc gi Y} (hf : f ∈ Ans gc gi X Y)
    (hg : g ∈ Ans gc gi X Y) : f + g ∈ Ans gc gi X Y := by
  rw [ans_iff_nAns] at *; rw [nform_add]; exact hf.add hg

/-- Answers are closed under scalar multiplication. -/
theorem ans_smul {X Y : Word (Λ ⊕ MK gc gi)} (c : ℂ) {f : mreal gc gi X ⟶ mreal gc gi Y}
    (hf : f ∈ Ans gc gi X Y) : c • f ∈ Ans gc gi X Y := by
  rw [ans_iff_nAns] at *; rw [nform_smul]; exact hf.smul c

/-- Answers are closed under adjoints. -/
theorem ans_adjoint {X Y : Word (Λ ⊕ MK gc gi)} {f : mreal gc gi X ⟶ mreal gc gi Y}
    (hf : f ∈ Ans gc gi X Y) : d.adjoint f ∈ Ans gc gi Y X := by
  rw [ans_iff_nAns] at *; rw [nform_adjoint]; exact hf.adjoint

/-- Answers are closed under composition. -/
theorem ans_comp {X Y W : Word (Λ ⊕ MK gc gi)} {f : mreal gc gi X ⟶ mreal gc gi Y}
    {g : mreal gc gi Y ⟶ mreal gc gi W} (hf : f ∈ Ans gc gi X Y) (hg : g ∈ Ans gc gi Y W) :
    f ≫ g ∈ Ans gc gi X W := by
  rw [ans_iff_nAns] at *; rw [nform_comp]
  exact (hf.comp (nstr_valid gc gi X) (nstr_valid gc gi Y) hg).smul _

/-- Answers are closed under tensor products. -/
theorem ans_tensor {X Y X' Y' : Word (Λ ⊕ MK gc gi)} {f : mreal gc gi X ⟶ mreal gc gi Y}
    {g : mreal gc gi X' ⟶ mreal gc gi Y'} (hf : f ∈ Ans gc gi X Y) (hg : g ∈ Ans gc gi X' Y') :
    (f ⊗ₘ g) ∈ Ans gc gi (.tensor X X') (.tensor Y Y') := by
  rw [ans_iff_nAns] at *; rw [nform_tensor]
  exact NAns.tensor gc.comparison' gc.nchecks (nstr_valid gc gi X) (nstr_valid gc gi Y)
    (nstr_valid gc gi X') (nstr_valid gc gi Y') hf hg

/-- The identity: the range projection of the normal shape is an answer. -/
theorem ans_id : ∀ X : Word (Λ ⊕ MK gc gi), 𝟙 (mreal gc gi X) ∈ Ans gc gi X X
  | .empty => by
    rw [ans_iff_nAns]
    refine nAns_of_adm gc.comparison' (nstr_valid gc gi _) gc.nchecks (GStrand.Adm.congr ?_ (GStrand.Adm.id _))
    show d.adjoint (λ_ _).inv ≫ 𝟙 _ ≫ (λ_ _).inv = 𝟙 _
    rw [adjoint_leftUnitor_inv]; simp
  | .letter (.inl _) => by
    rw [ans_iff_nAns]
    refine nAns_of_adm gc.comparison' (nstr_valid gc gi _) gc.nchecks (GStrand.Adm.congr ?_ (GStrand.Adm.id _))
    show d.adjoint (ρ_ _).inv ≫ 𝟙 _ ≫ (ρ_ _).inv = 𝟙 _
    rw [adjoint_rightUnitor_inv]; simp
  | .letter (.inr (.inl _)) => by
    rw [ans_iff_nAns]
    refine nAns_of_adm gc.comparison' (nstr_valid gc gi _) gc.nchecks (GStrand.Adm.congr ?_ (GStrand.Adm.id _))
    show d.adjoint (ρ_ _).inv ≫ 𝟙 _ ≫ (ρ_ _).inv = 𝟙 _
    rw [adjoint_rightUnitor_inv]; simp
  | .letter (.inr (.inr (.inl _))) => by
    rw [ans_iff_nAns]
    refine nAns_of_adm gc.comparison' (nstr_valid gc gi _) gc.nchecks (GStrand.Adm.congr ?_ (GStrand.Adm.id _))
    show d.adjoint ((ρ_ _).inv ≫ (λ_ _).inv) ≫ 𝟙 _ ≫ (ρ_ _).inv ≫ (λ_ _).inv = 𝟙 _
    rw [d.adjoint_comp, adjoint_rightUnitor_inv, adjoint_leftUnitor_inv]; simp
  | .letter (.inr (.inr (.inr z))) => by
    rw [ans_iff_nAns]
    refine nAns_of_adm gc.comparison' (nstr_valid gc gi _) gc.nchecks (GStrand.Adm.congr ?_ (gi.proj z))
    show d.adjoint (gi.e z) ≫ 𝟙 _ ≫ gi.e z = d.adjoint (gi.e z) ≫ gi.e z
    rw [Category.id_comp]
  | .tensor X Y => by
    have h := ans_tensor (ans_id X) (ans_id Y)
    rwa [tensorHom_id, id_whiskerRight] at h

/-- A map of `T` on the objects, with the strings equal, is an answer. -/
theorem nAns_T {A B : PObj (genWordCat d G)} {x x' : List (GLetter gc.Φ.n)} (hx : gc.Φ.Valid x)
    (h : x = x') {τ : A.X ⟶ B.X} (hτ : Mem A B τ) :
    NAns gc.Rs A B x x' (τ ▷ (strS gc.ltr x).V ≫ B.X ◁ eqToHom (congrArg (fun l => (strS gc.ltr l).V) h)) := by
  subst h
  simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id]
  exact nAns_of_adm gc.comparison' hx gc.nchecks
    (GStrand.Adm.congr (Category.id_comp _).symm (GStrand.Adm.post hτ (GStrand.Adm.id A)))

/-- **A map whose normal shape is a map of `T`** is an answer. -/
theorem ans_of_shape {X Y : Word (Λ ⊕ MK gc gi)} (f : mreal gc gi X ⟶ mreal gc gi Y)
    (h : nstr gc gi X = nstr gc gi Y) {τ : (nobj gc gi X).X ⟶ (nobj gc gi Y).X} (hτ : Mem _ _ τ)
    (e : f ≫ nmap gc gi Y = nmap gc gi X ≫ τ ▷ _ ≫ _ ◁ eqToHom (congrArg (fun l => (strS gc.ltr l).V) h)) :
    f ∈ Ans gc gi X Y := by
  rw [ans_iff_nAns]
  have h1 := (ans_iff_nAns gc gi _).1 (ans_id X)
  have h2 := h1.comp (nstr_valid gc gi X) (nstr_valid gc gi X) (nAns_T (nstr_valid gc gi X) h hτ)
  refine (congrArg _ ?_).mp h2
  unfold nform
  rw [e]
  simp only [Category.assoc, Category.id_comp]

/-- The left unitor followed by `n` factors through the unit strand. -/
theorem lu_gen {A Vx X : C} (n : X ⟶ A ⊗ Vx) :
    (λ_ X).hom ≫ n = (((λ_ (𝟙_ C)).inv ⊗ₘ n) ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ ((λ_ (A ⊗ Vx)).hom ≫ 𝟙 _ ≫
      d.adjoint (GStrand.uU A) ▷ Vx ≫ (𝟙_ C ⊗ (A ⊗ 𝟙_ C)) ◁ (λ_ Vx).inv) ≫ (α_ _ _ _).inv ≫
        _ ◁ (λ_ Vx).hom) ≫ ((λ_ _).hom ≫ GStrand.uU A) ▷ Vx := by
  rw [GStrand.adjoint_uU]
  unfold GStrand.uU
  rw [tensorHom_def]
  monoidal

/-- Left unitors are answers. -/
theorem ans_leftUnitor (X : Word (Λ ⊕ MK gc gi)) :
    (λ_ (mreal gc gi X)).hom ∈ Ans gc gi (.tensor .empty X) X := by
  refine ans_of_shape _ rfl ((Mem.leftUnitor _).comp (Pres.mem_ofUnitary (nobj gc gi X) (GStrand.uU _)
    (GStrand.uU_u _) (GStrand.uU_u' _))) ?_
  erw [eqToHom_refl, whiskerLeft_id, Category.comp_id]
  have e : nmap gc gi (.tensor .empty X) = ((λ_ (𝟙_ C)).inv ⊗ₘ nmap gc gi X) ≫
      sigmaN gc.ltr (ofWord _ .empty) (nobj gc gi X) [] (nstr gc gi X) := rfl
  rw [e]
  unfold sigmaN
  erw [GStrand.wrapO_unit]
  exact lu_gen (d := d) (nmap gc gi X)

/-- Two maps composing to the right unitor give the right unitor of a tensor. -/
theorem rho_gen {W V U : C} (s : V ⊗ 𝟙_ C ⟶ U) (t : U ⟶ V) (h : s ≫ t = (ρ_ V).hom) :
    ((α_ W V (𝟙_ C)).hom ≫ W ◁ s) ≫ W ◁ t = (ρ_ (W ⊗ V)).hom := by
  rw [Category.assoc, ← whiskerLeft_comp, h]
  monoidal

/-- Splitting off the empty suffix is the right unitor. -/
theorem split_nil : ∀ x : List (GLetter gc.Φ.n), (splitS gc.ltr x []).e.inv ≫
    eqToHom (congrArg (fun l => (strS gc.ltr l).V) (List.append_nil x)) = (ρ_ _).hom
  | [] => by
    show (λ_ (𝟙_ C)).hom ≫ eqToHom rfl = (ρ_ (𝟙_ C)).hom
    rw [eqToHom_refl, Category.comp_id, unitors_equal]
  | a :: x => by
    rw [splitE_inv_cons, eqToHom_cons' a (List.append_nil x) (by simp)]
    exact rho_gen _ _ (split_nil x)

/-- An admissible map followed by a change of string is an answer. -/
theorem nAns_adm_eq {A B : PObj (genWordCat d G)} {x x' : List (GLetter gc.Φ.n)} (hx : gc.Φ.Valid x)
    (h : x = x') {F : A.X ⊗ (strS gc.ltr x).V ⟶ B.X ⊗ (strS gc.ltr x).V} (hF : (strS gc.ltr x).Adm F) :
    NAns gc.Rs A B x x' (F ≫ B.X ◁ eqToHom (congrArg (fun l => (strS gc.ltr l).V) h)) := by
  subst h
  simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id]
  exact nAns_of_adm gc.comparison' hx gc.nchecks hF

/-- The bend of the right unitor wrap is the strand cup and contraction. -/
theorem ru_bend_gen (S : GStrand (genWordCat d G)) (A : C) :
    S.bend ((ρ_ (A ⊗ S.V)).inv ≫ (A ⊗ S.V) ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).hom ≫
      A ◁ S.wrapO (𝟙_ C) (𝟙 (𝟙_ C ⊗ 𝟙_ C)) ≫ (α_ _ _ _).inv ≫ _ ◁ (ρ_ S.V).hom) =
    (ρ_ A).inv ≫ A ◁ (S.c ≫ d.adjoint S.contr ≫ (S.V ◁ (λ_ S.Vb).inv) ▷ (S.V ⊗ S.Vb)) ≫ (α_ _ _ _).inv := by
  unfold GStrand.bend GStrand.contr GStrand.wrapO GStrand.slide
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_assoc_inv, d.adjoint_leftUnitor]
  monoidal

/-- The right unitor wrap is admissible. -/
theorem adm_ru (S : GStrand (genWordCat d G)) (A : PObj (genWordCat d G)) :
    S.Adm (A := A) (B := A.tensor (S.F (ofWord _ .empty)))
      ((ρ_ (A.X ⊗ S.V)).inv ≫ (A.X ⊗ S.V) ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).hom ≫
        A.X ◁ S.wrapO (𝟙_ C) (𝟙 (𝟙_ C ⊗ 𝟙_ C)) ≫ (α_ _ _ _).inv ≫ _ ◁ (ρ_ S.V).hom) := by
  unfold GStrand.Adm
  rw [ru_bend_gen]
  have hu : Mem S.pv (S.F (ofWord _ .empty)) (S.V ◁ (λ_ S.Vb).inv) :=
    Pres.mem_ofUnitary (S.F (ofWord _ .empty)) (S.V ◁ (λ_ S.Vb).inv) (S.lu_u S.V) (S.lu_u' S.V)
  have h2 : Mem (ofWord _ .empty) ((S.F (ofWord _ .empty)).tensor S.pv)
      (S.c ≫ d.adjoint S.contr ≫ (S.V ◁ (λ_ S.Vb).inv) ▷ (S.V ⊗ S.Vb)) :=
    S.mem_cup.comp (S.mem_contr.adjoint.comp (Grading.Mem.whiskerRight' hu))
  exact (GStrand.mem_rho_inv A).comp ((Grading.Mem.whiskerLeft' h2).comp (Grading.Mem.assoc_inv _ _ _))

/-- A map composed with a transport equal to `r` is `r` composed with the inverse transport. -/
theorem eq_comp_eqToHom_symm {A B B' : C} (s : A ⟶ B) (p : B = B') (r : A ⟶ B')
    (h : s ≫ eqToHom p = r) : s = r ≫ eqToHom p.symm := by
  subst p; simpa using h

/-- A coherence rearrangement: after `n† ≫ n`, the right unitor wrap by `wr` followed by `t` equals
    `n†`, the inverse right unitor of `X`, `n` tensored with the inverse unitor of the unit, and
    then the wrap by `wr` followed by the right unitor and `t`. -/
theorem ru_gen {X A V V' W : C} (n : X ⟶ A ⊗ V) (wr : V ⊗ (𝟙_ C ⊗ 𝟙_ C) ⟶ W ⊗ (V ⊗ 𝟙_ C))
    (t : V ⟶ V') :
    (d.adjoint n ≫ 𝟙 _ ≫ n) ≫ ((ρ_ (A ⊗ V)).inv ≫ (A ⊗ V) ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).hom ≫
      A ◁ wr ≫ (α_ _ _ _).inv ≫ _ ◁ (ρ_ V).hom) ≫ _ ◁ t =
    d.adjoint n ≫ (ρ_ X).inv ≫ (n ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
      ((α_ _ _ _).hom ≫ A ◁ wr ≫ (α_ _ _ _).inv ≫ _ ◁ ((ρ_ V).hom ≫ t)) := by
  rw [tensorHom_def]
  monoidal

/-- The inverse right unitor is an answer. -/
theorem ans_rightUnitor_inv (X : Word (Λ ⊕ MK gc gi)) :
    (ρ_ (mreal gc gi X)).inv ∈ Ans gc gi X (.tensor X .empty) := by
  rw [ans_iff_nAns]
  have hK := adm_ru (strS gc.ltr (nstr gc gi X)) (nobj gc gi X)
  have h1 := (ans_iff_nAns gc gi _).1 (ans_id X)
  have h2 := h1.comp (nstr_valid gc gi X) (nstr_valid gc gi X)
    (nAns_adm_eq (nstr_valid gc gi X) (List.append_nil (nstr gc gi X)).symm hK)
  refine (congrArg _ ?_).mp h2
  have e : nmap gc gi (.tensor X .empty) = (nmap gc gi X ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
      sigmaN gc.ltr (nobj gc gi X) (ofWord _ .empty) (nstr gc gi X) [] := rfl
  have hs : (splitS gc.ltr (nstr gc gi X) []).e.inv = (ρ_ _).hom ≫
      eqToHom (congrArg (fun l => (strS gc.ltr l).V) (List.append_nil (nstr gc gi X)).symm) := by
    exact eq_comp_eqToHom_symm _ _ _ (split_nil (nstr gc gi X))
  unfold nform
  rw [e]
  unfold sigmaN
  rw [hs]
  exact ru_gen (d := d) (nmap gc gi X) _ _

section ShapesAssoc

variable {A B E FE Vx Vy Vz Vyz Vxy Vxyz Vxyz' FB FZ FFE FxyE : C}

/-- The shape of the associativity of the normal shapes. -/
theorem assoc_gen (h₁ : Vy ⊗ (E ⊗ Vz) ⟶ FE ⊗ (Vy ⊗ Vz)) (syz : Vy ⊗ Vz ⟶ Vyz) (sxyz : Vx ⊗ Vyz ⟶ Vxyz)
    (eq : Vxyz ⟶ Vxyz') (sxy : Vx ⊗ Vy ⟶ Vxy) (sxyz' : Vxy ⊗ Vz ⟶ Vxyz')
    (WZ1 : Vx ⊗ ((B ⊗ FE) ⊗ Vyz) ⟶ FZ ⊗ (Vx ⊗ Vyz))
    (WZ1' : Vx ⊗ ((B ⊗ FE) ⊗ (Vy ⊗ Vz)) ⟶ FZ ⊗ (Vx ⊗ (Vy ⊗ Vz)))
    (WZg : Vx ⊗ ((B ⊗ Vy) ⊗ (E ⊗ Vz)) ⟶ FZ ⊗ (Vx ⊗ (Vy ⊗ Vz)))
    (wB : Vx ⊗ (B ⊗ Vy) ⟶ FB ⊗ (Vx ⊗ Vy))
    (wBa : Vx ⊗ ((B ⊗ Vy) ⊗ (E ⊗ Vz)) ⟶ FB ⊗ (Vx ⊗ (Vy ⊗ (E ⊗ Vz))))
    (wF : Vx ⊗ (Vy ⊗ (E ⊗ Vz)) ⟶ FFE ⊗ (Vx ⊗ (Vy ⊗ Vz)))
    (Wxy : Vxy ⊗ (E ⊗ Vz) ⟶ FxyE ⊗ (Vxy ⊗ Vz)) (mu : FZ ⟶ FB ⊗ FFE) (zt : FFE ⟶ FxyE)
    (hW : Vx ◁ ((B ⊗ FE) ◁ syz) ≫ WZ1 = WZ1' ≫ FZ ◁ (Vx ◁ syz))
    (hpre : Vx ◁ ((α_ _ _ _).hom ≫ B ◁ h₁ ≫ (α_ _ _ _).inv) ≫ WZ1' = WZg)
    (hcomp : WZg ≫ mu ▷ (Vx ⊗ (Vy ⊗ Vz)) = wBa ≫ FB ◁ wF ≫ (α_ _ _ _).inv)
    (hwr : (α_ _ _ _).hom ≫ wBa = wB ▷ (E ⊗ Vz) ≫ (α_ _ _ _).hom ≫ FB ◁ (α_ _ _ _).hom)
    (hsplit : sxy ▷ (E ⊗ Vz) ≫ Wxy =
      (α_ _ _ _).hom ≫ wF ≫ zt ▷ (Vx ⊗ (Vy ⊗ Vz)) ≫ FxyE ◁ ((α_ _ _ _).inv ≫ sxy ▷ Vz))
    (hpent : (α_ _ _ _).inv ≫ sxy ▷ Vz ≫ sxyz' = Vx ◁ syz ≫ sxyz ≫ eq) :
    (α_ _ _ _).hom ≫ (A ⊗ Vx) ◁ ((α_ _ _ _).hom ≫ B ◁ h₁ ≫ (α_ _ _ _).inv ≫ (B ⊗ FE) ◁ syz) ≫
        ((α_ _ _ _).hom ≫ A ◁ WZ1 ≫ (α_ _ _ _).inv ≫ (A ⊗ FZ) ◁ sxyz) ≫
        (A ◁ mu ≫ (α_ _ _ _).inv ≫ (A ⊗ FB) ◁ zt) ▷ Vxyz ≫ ((A ⊗ FB) ⊗ FxyE) ◁ eq =
      ((α_ _ _ _).hom ≫ A ◁ wB ≫ (α_ _ _ _).inv ≫ (A ⊗ FB) ◁ sxy) ▷ (E ⊗ Vz) ≫
        ((α_ _ _ _).hom ≫ (A ⊗ FB) ◁ Wxy ≫ (α_ _ _ _).inv ≫ ((A ⊗ FB) ⊗ FxyE) ◁ sxyz') := by
  have L1 : (α_ _ _ _).hom ≫ (A ⊗ Vx) ◁ ((α_ _ _ _).hom ≫ B ◁ h₁ ≫ (α_ _ _ _).inv ≫ (B ⊗ FE) ◁ syz) ≫
        ((α_ _ _ _).hom ≫ A ◁ WZ1 ≫ (α_ _ _ _).inv ≫ (A ⊗ FZ) ◁ sxyz) ≫
        (A ◁ mu ≫ (α_ _ _ _).inv ≫ (A ⊗ FB) ◁ zt) ▷ Vxyz ≫ ((A ⊗ FB) ⊗ FxyE) ◁ eq =
      𝟙 (((A ⊗ Vx) ⊗ (B ⊗ Vy)) ⊗ (E ⊗ Vz)) ⊗≫ A ◁ (Vx ◁ ((α_ _ _ _).hom ≫ B ◁ h₁ ≫ (α_ _ _ _).inv) ≫ (Vx ◁
          ((B ⊗ FE) ◁ syz) ≫ WZ1)) ⊗≫
        (A ⊗ FZ) ◁ sxyz ⊗≫ (A ◁ mu ≫ (α_ _ _ _).inv ≫ (A ⊗ FB) ◁ zt) ▷ Vxyz ⊗≫
          ((A ⊗ FB) ⊗ FxyE) ◁ eq ⊗≫ 𝟙 (((A ⊗ FB) ⊗ FxyE) ⊗ Vxyz') := by monoidal
  rw [L1, hW, reassoc_of% hpre]
  have L3 : 𝟙 (((A ⊗ Vx) ⊗ (B ⊗ Vy)) ⊗ (E ⊗ Vz)) ⊗≫ A ◁ (WZg ≫ FZ ◁ (Vx ◁ syz)) ⊗≫
        (A ⊗ FZ) ◁ sxyz ⊗≫ (A ◁ mu ≫ (α_ _ _ _).inv ≫ (A ⊗ FB) ◁ zt) ▷ Vxyz ⊗≫
          ((A ⊗ FB) ⊗ FxyE) ◁ eq ⊗≫ 𝟙 (((A ⊗ FB) ⊗ FxyE) ⊗ Vxyz') =
      𝟙 (((A ⊗ Vx) ⊗ (B ⊗ Vy)) ⊗ (E ⊗ Vz)) ⊗≫ A ◁ WZg ⊗≫ ((A ⊗ FZ) ◁ (Vx ◁ syz ≫ sxyz) ≫
        (A ◁ mu ≫ (α_ _ _ _).inv ≫ (A ⊗ FB) ◁ zt) ▷ Vxyz) ⊗≫ ((A ⊗ FB) ⊗ FxyE) ◁ eq ⊗≫ 𝟙
            (((A ⊗ FB) ⊗ FxyE) ⊗ Vxyz') := by monoidal
  rw [L3, whisker_exchange]
  have L5 : 𝟙 (((A ⊗ Vx) ⊗ (B ⊗ Vy)) ⊗ (E ⊗ Vz)) ⊗≫ A ◁ WZg ⊗≫ ((A ◁ mu ≫ (α_ _ _ _).inv ≫ (A ⊗ FB) ◁ zt) ▷
      (Vx ⊗ (Vy ⊗ Vz)) ≫
        ((A ⊗ FB) ⊗ FxyE) ◁ (Vx ◁ syz ≫ sxyz)) ⊗≫ ((A ⊗ FB) ⊗ FxyE) ◁ eq ⊗≫ 𝟙 (((A ⊗ FB) ⊗ FxyE) ⊗ Vxyz') =
      𝟙 (((A ⊗ Vx) ⊗ (B ⊗ Vy)) ⊗ (E ⊗ Vz)) ⊗≫ A ◁ (WZg ≫ mu ▷ (Vx ⊗ (Vy ⊗ Vz))) ⊗≫ (A ⊗ FB) ◁ (zt ▷ (Vx ⊗ (Vy ⊗ Vz))) ⊗≫
        ((A ⊗ FB) ⊗ FxyE) ◁ (Vx ◁ syz ≫ sxyz ≫ eq) ⊗≫ 𝟙 (((A ⊗ FB) ⊗ FxyE) ⊗ Vxyz') := by monoidal
  rw [L5, hcomp, ← hpent]
  have L7 : 𝟙 (((A ⊗ Vx) ⊗ (B ⊗ Vy)) ⊗ (E ⊗ Vz)) ⊗≫ A ◁ (wBa ≫ FB ◁ wF ≫ (α_ _ _ _).inv) ⊗≫ (A ⊗ FB) ◁ (zt ▷
      (Vx ⊗ (Vy ⊗ Vz))) ⊗≫
        ((A ⊗ FB) ⊗ FxyE) ◁ ((α_ _ _ _).inv ≫ sxy ▷ Vz ≫ sxyz') ⊗≫ 𝟙 (((A ⊗ FB) ⊗ FxyE) ⊗ Vxyz') =
      𝟙 (((A ⊗ Vx) ⊗ (B ⊗ Vy)) ⊗ (E ⊗ Vz)) ⊗≫ A ◁ ((α_ _ _ _).hom ≫ wBa) ⊗≫ (A ⊗ FB) ◁ (wF ≫ zt ▷ (Vx ⊗ (Vy ⊗ Vz)) ≫
        FxyE ◁ ((α_ _ _ _).inv ≫ sxy ▷ Vz)) ⊗≫ ((A ⊗ FB) ⊗ FxyE) ◁ sxyz' ⊗≫ 𝟙 (((A ⊗ FB) ⊗ FxyE) ⊗ Vxyz') := by monoidal
  rw [L7, hwr]
  have R1 : ((α_ _ _ _).hom ≫ A ◁ wB ≫ (α_ _ _ _).inv ≫ (A ⊗ FB) ◁ sxy) ▷ (E ⊗ Vz) ≫
        ((α_ _ _ _).hom ≫ (A ⊗ FB) ◁ Wxy ≫ (α_ _ _ _).inv ≫ ((A ⊗ FB) ⊗ FxyE) ◁ sxyz') =
      𝟙 (((A ⊗ Vx) ⊗ (B ⊗ Vy)) ⊗ (E ⊗ Vz)) ⊗≫ A ◁ (wB ▷ (E ⊗ Vz)) ⊗≫ (A ⊗ FB) ◁ (sxy ▷ (E ⊗ Vz) ≫ Wxy) ⊗≫
        ((A ⊗ FB) ⊗ FxyE) ◁ sxyz' ⊗≫ 𝟙 (((A ⊗ FB) ⊗ FxyE) ⊗ Vxyz') := by monoidal
  rw [R1, hsplit]
  monoidal

end ShapesAssoc

/-- The inverse splittings of three strings satisfy the pentagon. -/
theorem split_pentagon_inv (x y z : List (GLetter gc.Φ.n)) :
    (α_ _ _ _).inv ≫ (splitS gc.ltr x y).e.inv ▷ (strS gc.ltr z).V ≫ (splitS gc.ltr (x ++ y) z).e.inv =
      (strS gc.ltr x).V ◁ (splitS gc.ltr y z).e.inv ≫ (splitS gc.ltr x (y ++ z)).e.inv ≫
        eqToHom (congrArg (fun l => (strS gc.ltr l).V) (List.append_assoc x y z).symm) := by
  have P := split_pentagon (ltr := gc.ltr) x y z
  have e := congrArg Iso.inv (Iso.ext (α := (splitS gc.ltr (x ++ y) z).e ≪≫
    whiskerRightIso (splitS gc.ltr x y).e (strS gc.ltr z).V ≪≫ α_ _ _ _)
    (β := eqToIso (congrArg (fun l => (strS gc.ltr l).V) (List.append_assoc x y z)) ≪≫
      (splitS gc.ltr x (y ++ z)).e ≪≫ whiskerLeftIso (strS gc.ltr x).V (splitS gc.ltr y z).e)
    (by simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom] using P))
  simpa only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, eqToIso.inv, Category.assoc] using e

/-- **Associativity of the normal shapes.** -/
theorem sigma_assoc (A B E : PObj (genWordCat d G)) (x y z : List (GLetter gc.Φ.n)) :
    (α_ _ _ _).hom ≫ (A.X ⊗ (strS gc.ltr x).V) ◁ sigmaN gc.ltr B E y z ≫
        sigmaN gc.ltr A (B.tensor ((strS gc.ltr y).F E)) x (y ++ z) ≫
        (A.X ◁ d.adjoint (muE (strS gc.ltr x).ev B.X ((strS gc.ltr y).F E).X) ≫ (α_ _ _ _).inv ≫
          (A.X ⊗ ((strS gc.ltr x).F B).X) ◁ d.adjoint (ζw gc.ltr x y E.X)) ▷ (strS gc.ltr (x ++ (y ++ z))).V ≫
        _ ◁ eqToHom (congrArg (fun l => (strS gc.ltr l).V) (List.append_assoc x y z).symm) =
      sigmaN gc.ltr A B x y ▷ (E.X ⊗ (strS gc.ltr z).V) ≫
        sigmaN gc.ltr (A.tensor ((strS gc.ltr x).F B)) E (x ++ y) z := by
  set Sx := strS gc.ltr x
  set Sy := strS gc.ltr y
  have hW : ∀ {Z Y Y' : C} (s : Y ⟶ Y'), Sx.V ◁ (Z ◁ s) ≫ Sx.wrapO Z (𝟙 (Z ⊗ Y')) =
      Sx.wrapO Z (𝟙 (Z ⊗ Y)) ≫ _ ◁ (Sx.V ◁ s) := by
    intro Z Y Y' s
    rw [← GStrand.wrapO_pre, ← GStrand.wrapO_post, Category.comp_id, Category.id_comp]
  have hpre : ∀ {Z X Y : C} (g : X ⟶ Z ⊗ Y), Sx.V ◁ g ≫ Sx.wrapO Z (𝟙 (Z ⊗ Y)) = Sx.wrapO Z g := by
    intro Z X Y g
    rw [← GStrand.wrapO_pre, Category.comp_id]
  have hwr := Sx.wrapO_whiskerRight B.X (𝟙 (B.X ⊗ Sy.V)) (E.X ⊗ (strS gc.ltr z).V)
  rw [id_whiskerRight, Category.id_comp] at hwr
  unfold sigmaN
  exact assoc_gen (Sy.wrapO E.X (𝟙 _)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hW _) (hpre _)
    (Sx.wrapO_comp (α_ _ _ _).hom (Sy.wrapO E.X (𝟙 _))) hwr
    (wrapO_split_l gc.ltr x y (𝟙 _)) (split_pentagon_inv x y z)

/-- For tensors related by the stated identity the two bracketings of the composite agree. -/
theorem na_gen {X₁ X₂ X₃ M N₁ N₂ P Q Q' Rr : C} (a : X₁ ⟶ M) (b : X₂ ⟶ N₁) (c : X₃ ⟶ N₂) (s₁ : N₁ ⊗ N₂ ⟶ P)
    (s₂ : M ⊗ P ⟶ Q) (K : Q ⟶ Q') (s₃ : M ⊗ N₁ ⟶ Rr) (s₄ : Rr ⊗ N₂ ⟶ Q')
    (P1 : (α_ _ _ _).hom ≫ M ◁ s₁ ≫ s₂ ≫ K = s₃ ▷ N₂ ≫ s₄) :
    (a ⊗ₘ ((b ⊗ₘ c) ≫ s₁)) ≫ s₂ ≫ K = (α_ _ _ _).inv ≫ (((a ⊗ₘ b) ≫ s₃) ⊗ₘ c) ≫ s₄ := by
  calc _ = (α_ _ _ _).inv ≫ ((a ⊗ₘ b) ⊗ₘ c) ≫ ((α_ _ _ _).hom ≫ M ◁ s₁ ≫ s₂ ≫ K) := by
        simp only [tensorHom_def]; monoidal
    _ = (α_ _ _ _).inv ≫ ((a ⊗ₘ b) ⊗ₘ c) ≫ (s₃ ▷ N₂ ≫ s₄) := by rw [P1]
    _ = _ := by
        have e : ((a ⊗ₘ b) ≫ s₃) ⊗ₘ c = ((a ⊗ₘ b) ⊗ₘ c) ≫ s₃ ▷ N₂ := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
        rw [e, Category.assoc]

/-- **The associator** (inverse direction) is an answer. -/
theorem ans_assoc_inv (X Y Z : Word (Λ ⊕ MK gc gi)) :
    (α_ (mreal gc gi X) (mreal gc gi Y) (mreal gc gi Z)).inv ∈
      Ans gc gi (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z) := by
  have hτ : Mem (nobj gc gi (.tensor X (.tensor Y Z))) (nobj gc gi (.tensor (.tensor X Y) Z))
      ((nobj gc gi X).X ◁ d.adjoint (muE (strS gc.ltr (nstr gc gi X)).ev (nobj gc gi Y).X
        ((strS gc.ltr (nstr gc gi Y)).F (nobj gc gi Z)).X) ≫ (α_ _ _ _).inv ≫
        ((nobj gc gi X).X ⊗ ((strS gc.ltr (nstr gc gi X)).F (nobj gc gi Y)).X) ◁
          d.adjoint (ζw gc.ltr (nstr gc gi X) (nstr gc gi Y) (nobj gc gi Z).X)) :=
    (Grading.Mem.whiskerLeft' ((strS gc.ltr (nstr gc gi X)).mem_mu _ _).adjoint).comp
      ((Grading.Mem.assoc_inv _ _ _).comp
        (Grading.Mem.whiskerLeft' (mem_ζw gc.ltr (nstr gc gi X) (nstr gc gi Y) (nobj gc gi Z)).adjoint))
  refine ans_of_shape _ (List.append_assoc _ _ _).symm hτ ?_
  have P1 := sigma_assoc (nobj gc gi X) (nobj gc gi Y) (nobj gc gi Z) (nstr gc gi X) (nstr gc gi Y)
    (nstr gc gi Z)
  have e := na_gen (nmap gc gi X) (nmap gc gi Y) (nmap gc gi Z) _ _ _ _ _ P1
  exact ((Category.assoc _ _ _).trans e).symm

/-- Associators are answers. -/
theorem ans_assoc (X Y Z : Word (Λ ⊕ MK gc gi)) :
    (α_ (mreal gc gi X) (mreal gc gi Y) (mreal gc gi Z)).hom ∈
      Ans gc gi (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) := by
  have h := ans_adjoint (ans_assoc_inv X Y Z)
  rwa [adjoint_assoc_inv] at h

/-- Right unitors are answers. -/
theorem ans_rightUnitor (X : Word (Λ ⊕ MK gc gi)) :
    (ρ_ (mreal gc gi X)).hom ∈ Ans gc gi (.tensor X .empty) X := by
  have h := ans_adjoint (ans_rightUnitor_inv X)
  rwa [adjoint_rightUnitor_inv] at h

/-! ### The maps of `T` and the generated maps -/

variable (gc gi) in
/-- A word of the original problem as a mixed word. -/
def liftW : Word (Λ ⊕ κ) → Word (Λ ⊕ MK gc gi)
  | .empty => .empty
  | .letter (.inl l) => .letter (.inl l)
  | .letter (.inr k) => .letter (.inr (.inl k))
  | .tensor X Y => .tensor (liftW X) (liftW Y)

variable (gc gi) in
/-- The realization of the lifted word is the realization of the word. -/
theorem real_lift : ∀ X : Word (Λ ⊕ κ), mreal gc gi (liftW gc gi X) = real (gl R D) X
  | .empty => rfl
  | .letter (.inl _) => rfl
  | .letter (.inr _) => rfl
  | .tensor X Y => by
    show mreal gc gi (liftW gc gi X) ⊗ mreal gc gi (liftW gc gi Y) = real (gl R D) X ⊗ real (gl R D) Y
    rw [real_lift X, real_lift Y]

variable (gc gi) in
/-- **The generators of `T` on mixed words.** -/
def liftG (X' Y' : Word (Λ ⊕ MK gc gi)) : Set (mreal gc gi X' ⟶ mreal gc gi Y') :=
  {g | ∃ (X Y : Word (Λ ⊕ κ)) (g₀ : real (gl R D) X ⟶ real (gl R D) Y), g₀ ∈ G X Y ∧
    ∃ (hX : liftW gc gi X = X') (hY : liftW gc gi Y = Y'),
      g = eqToHom (by subst hX; exact real_lift gc gi X) ≫ g₀ ≫ eqToHom (by subst hY; exact (real_lift gc gi Y).symm)}

/-! ### Independence of the reductions and the case without factors -/

/-- **Independence of the reductions** (Section 44): at equal grade, one pair of complete reductions with an
admissible conjugate suffices. -/
theorem ans_iff_exists {X Y : Word (Λ ⊕ MK gc gi)} (f : mreal gc gi X ⟶ mreal gc gi Y)
    (h : gc.Φ.grade (nstr gc gi X) = gc.Φ.grade (nstr gc gi Y)) :
    f ∈ Ans gc gi X Y ↔ ∃ (L : SPath gc.Φ (nstr gc gi Y)) (M : SPath gc.Φ (nstr gc gi X))
      (w' : List (GLetter gc.Φ.n)) (hL : L.last = w') (hM : M.last = w'), gc.Φ.Irreducible w' ∧
        (strS gc.ltr w').Adm (A := (nobj gc gi X).tensor (M.obj gc.Rs))
          (B := (nobj gc gi Y).tensor (L.obj gc.Rs)) (conjLM gc.Rs L M hL hM (nform gc gi f)) := by
  constructor
  · intro hf
    obtain ⟨L, hLi⟩ := SPath.exists_complete (nstr gc gi Y)
    obtain ⟨M, hMi⟩ := SPath.exists_complete (nstr gc gi X)
    have hML : M.last = L.last := gc.Φ.reduce_unique (nstr_valid gc gi X) (nstr_valid gc gi Y) h (rtg M)
      (rtg L) hMi hLi
    exact ⟨L, M, L.last, rfl, hML, hLi, hf.2 L M L.last rfl hML hLi⟩
  · rintro ⟨L, M, w', hL, hM, hw, ha⟩
    rw [ans_iff_nAns]
    exact nAns_of_exists gc.comparison' (nstr_valid gc gi X) (nstr_valid gc gi Y) _ (fun h' => absurd h h')
      (fun _ => ⟨L, M, w', hL, hM, hw, ha⟩)

end SymPlGH.Decision.Spaces.Graded
