module

public import SymPlGH.Decision.Branch.PrimQuad
public import SymPlGH.Decision.Branch.PrimGroup
public import SymPlGH.Structure.Primary.MomentLaws

/-!
# The quadratic test on the numbered group

Lemma 45.1. The decision
sees the odd group only through the numbering of its elements by the rows of the
odd table: `a = x·g` is the relation `SRel T x g a` (entrywise products of rows).
`QuadIdx T f` is the finite test `QuadCheck` written with this relation. Along any
numbering `e : Fin m ≃ J` of a commutative group whose products are read by
`SRel` (`rowEquiv` for the group of rows, `colEquiv` for its characters, with the
transposed table), the test gives `QuadCheck` on `Additive J`
(`quadCheck_of_quadIdx`), hence an easy mark, and the support of the mark is a
coset (`cosetSupport_of_quadCheck`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Core
open scoped ComplexConjugate

variable {m : ℕ}

/-- `a = x · g` in the numbering by the rows of `T`. -/
def SRel (T : Fin m → Fin m → ℂ) (x g a : Fin m) : Prop := ∀ β, T x β * T g β = T a β

/-- **The quadratic test on numbered elements.** -/
def QuadIdx (T : Fin m → Fin m → ℂ) (f : Fin m → ℂ) : Prop :=
  (∀ a, f a = 0) ∨
    ((∀ x y z a c, SRel T x z c → SRel T a y c → f x ≠ 0 → f y ≠ 0 → f z ≠ 0 → f a ≠ 0) ∧
      (∀ x y, f x ≠ 0 → f y ≠ 0 → f x * conj (f x) = f y * conj (f y)) ∧
      (∀ x x' g h xg xh xgh x'g x'h x'gh, SRel T x g xg → SRel T x h xh → SRel T xg h xgh →
        SRel T x' g x'g → SRel T x' h x'h → SRel T x'g h x'gh →
        f x ≠ 0 → f x' ≠ 0 → f xg ≠ 0 → f xh ≠ 0 → f x'g ≠ 0 → f x'h ≠ 0 →
        f xgh * f x * f x'g * f x'h = f x'gh * f x' * f xg * f xh))

variable {T : Fin m → Fin m → ℂ} {J : Type*} [CommGroup J]

/-- The numbered quadratic test on the rows of the odd table gives the quadratic test on the group,
    through any numbering compatible with the products of rows. -/
theorem quadCheck_of_quadIdx (e : Fin m ≃ J) (hrel : ∀ x g a, e x * e g = e a ↔ SRel T x g a)
    {f : Fin m → ℂ} (h : QuadIdx T f) :
    QuadCheck (fun j : Additive J => f (e.symm j.toMul)) := by
  have rel : ∀ X G : J, SRel T (e.symm X) (e.symm G) (e.symm (X * G)) := fun X G =>
    (hrel _ _ _).1 (by simp)
  rcases h with h0 | ⟨hcos, hmod, hind⟩
  · exact .inl fun a => h0 _
  refine .inr ⟨fun X Y Z hX hY hZ => ?_, fun X Y hX hY => hmod _ _ hX hY,
    fun X X' G H hX hX' hXG hXH hX'G hX'H => ?_⟩
  · refine hcos (e.symm X.toMul) (e.symm Y.toMul) (e.symm Z.toMul) _ (e.symm (X.toMul * Z.toMul))
      (rel _ _) ((hrel _ _ _).1 ?_) hX hY hZ
    simp only [Equiv.apply_symm_apply, toMul_add, toMul_sub]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  · have e1 := rel X.toMul G.toMul
    have e2 := rel X.toMul H.toMul
    have e3 := rel (X.toMul * G.toMul) H.toMul
    have e4 := rel X'.toMul G.toMul
    have e5 := rel X'.toMul H.toMul
    have e6 := rel (X'.toMul * G.toMul) H.toMul
    have := hind _ _ _ _ _ _ _ _ _ _ e1 e2 e3 e4 e5 e6 hX hX'
      (by simpa using hXG) (by simpa using hXH) (by simpa using hX'G) (by simpa using hX'H)
    simpa [toMul_add, mul_assoc] using this

/-- The support of a mark passing `QuadCheck` is a coset (`MomentLaws.leftCoset`). -/
theorem cosetSupport_of_quadCheck {K : Type*} [Zero K] (e : Fin m ≃ J) (f : Fin m → K)
    (φ : K → ℂ) (hφ : ∀ z, φ z = 0 ↔ z = 0)
    (h : QuadCheck (fun j : Additive J => φ (f (e.symm j.toMul)))) :
    SymPlGH.TwoSorted.TwinPhaseCompletionData.CosetSupport e f := by
  by_cases hz : ∀ a, f a = 0
  · exact .inl hz
  right
  push Not at hz
  obtain ⟨a₁, ha₁⟩ := hz
  have nz : ∀ a, φ (f a) ≠ 0 ↔ f a ≠ 0 := fun a => not_congr (hφ _)
  rcases h with h0 | ⟨hcos, -, -⟩
  · exact absurd (by simpa using h0 (Additive.ofMul (e a₁))) ((nz a₁).2 ha₁)
  set a₀ := e a₁
  let H : Subgroup J :=
    { carrier := {g | f (e.symm (a₀ * g)) ≠ 0}
      mul_mem' := fun {g k} hg hk => by
        have := hcos (Additive.ofMul (a₀ * g)) (Additive.ofMul a₀) (Additive.ofMul (a₀ * k))
          ((nz _).2 hg) ((nz _).2 (by simpa [a₀] using ha₁)) ((nz _).2 hk)
        have e' : (Additive.ofMul (a₀ * g) - Additive.ofMul a₀ + Additive.ofMul (a₀ * k)).toMul =
            a₀ * (g * k) := by
          simp only [toMul_add, toMul_sub, toMul_ofMul]
          simp [div_eq_mul_inv, mul_comm, mul_assoc]
        simp only [e'] at this
        exact (nz _).1 this
      one_mem' := by simpa [a₀] using ha₁
      inv_mem' := fun {g} hg => by
        have := hcos (Additive.ofMul a₀) (Additive.ofMul (a₀ * g)) (Additive.ofMul a₀)
          ((nz _).2 (by simpa [a₀] using ha₁)) ((nz _).2 hg) ((nz _).2 (by simpa [a₀] using ha₁))
        have e' : (Additive.ofMul a₀ - Additive.ofMul (a₀ * g) + Additive.ofMul a₀).toMul =
            a₀ * g⁻¹ := by
          simp only [toMul_add, toMul_sub, toMul_ofMul]
          simp [div_eq_mul_inv, mul_comm, mul_left_comm]
        simp only [e'] at this
        exact (nz _).1 this }
  refine ⟨a₀, H, fun a => ?_⟩
  show f a ≠ 0 ↔ f (e.symm (a₀ * (a₀⁻¹ * e a))) ≠ 0
  simp

/-- The group element of row `a` has the entries of row `a`. -/
theorem rowEquiv_val {P : ℕ} (h : RowTable T P) (a β : Fin m) :
    (((rowEquiv h a).1 β : ℂˣ) : ℂ) = T a β := by
  show ((rowUnit h a β : ℂˣ) : ℂ) = T a β
  simp [rowUnit]

/-- The numbering by rows reads products of rows. -/
theorem rowEquiv_rel {P : ℕ} (h : RowTable T P) (x g a : Fin m) :
    rowEquiv h x * rowEquiv h g = rowEquiv h a ↔ SRel T x g a := by
  constructor
  · intro e β
    have := congrArg (fun u : rowGroup h => ((u.1 β : ℂˣ) : ℂ)) e
    simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, rowEquiv_val] at this
    exact this
  · intro e
    apply Subtype.ext
    funext β
    apply Units.ext
    simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, rowEquiv_val]
    exact e β

/-- The numbering of the characters by columns reads products of columns. -/
theorem colEquiv_rel {P : ℕ} (h : RowTable T P) (x g a : Fin m) :
    colEquiv h x * colEquiv h g = colEquiv h a ↔ SRel (fun b α => T α b) x g a := by
  constructor
  · intro e α
    have := congrArg (fun χ : rowGroup h →* ℂˣ => ((χ (rowEquiv h α) : ℂˣ) : ℂ)) e
    simpa [colEquiv_rowEquiv] using this
  · intro e
    apply MonoidHom.ext
    intro u
    obtain ⟨α, rfl⟩ := (rowEquiv h).surjective u
    apply Units.ext
    simpa [colEquiv_rowEquiv] using e α

end SymPlGH.Decision.Branch
