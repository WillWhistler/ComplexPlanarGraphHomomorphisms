module

public import SymPlGH.Evaluation.Odd.Fine.CodedStrand

/-!
# The powers of an endomorphism coded at one point Section 13, Lemma 13.19

Section 13 (the powers rule: an endomorphism whose serial powers are actual at one boundary has one
nonzero eigenvalue) and Lemma 13.19 (the actual maps of the opening have finitely many rays at
every fixed boundary), Lemma 15.17.

Let `L` be a class of arrows with points `q_a` of an object `K` (`PointClass`), containing a COPY of `K` that copies the
points, `q_a COPY = q_a ⊗ q_a`. An endomorphism of `X` is coded at the point `a` when it is the point `q_a` beside `X`
followed by one member of the class (`PointClass.CodedEndo`). The composite of two endomorphisms coded at `a` is coded
at the shape of two points (`PointClass.coded_comp`), and the two points are the point `q_a` copied, so it is again
coded at `a` (`codedEndo_comp`). Hence every positive power of an endomorphism coded at `a` is coded at `a`
(`codedEndo_pow`), and when the members of the class at the fixed boundary `K ⊗ X ⟶ X` lie on finitely many rays,
the positive powers lie on finitely many rays (`finitePowerRays_of_codedEndo`): the input of the powers rule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace PointClass

variable {K : C} {P : Type} {q : P → (𝟙_ C ⟶ K)} (L : PointClass K P q)

/-- **An endomorphism coded at one point**: the point `q_a` beside `X`, then one member of the class. -/
def CodedEndo (a : P) {X : C} (f : X ⟶ X) : Prop :=
  ∃ T : K ⊗ X ⟶ X, L.mem T ∧ f = (λ_ X).inv ≫ (q a ▷ X) ≫ T

variable {L}

/-- **The composite of two endomorphisms coded at one point is coded at that point**: its two points are the point
copied by the COPY of the code. -/
theorem codedEndo_comp {copy : K ⟶ K ⊗ K} (hcopy : L.mem copy) {a : P}
    (hcp : q a ≫ copy = ptensor (q a) (q a)) {X : C} {f g : X ⟶ X}
    (hf : L.CodedEndo a f) (hg : L.CodedEndo a g) : L.CodedEndo a (f ≫ g) := by
  have hF : L.CodedAt .point (fun _ : Unit => a) (fun _ : Unit => f) := by
    obtain ⟨T, hT, e⟩ := hf
    exact ⟨T, hT, fun _ => e⟩
  have hG : L.CodedAt .point (fun _ : Unit => a) (fun _ : Unit => g) := by
    obtain ⟨T, hT, e⟩ := hg
    exact ⟨T, hT, fun _ => e⟩
  obtain ⟨T, hT, e⟩ := L.coded_comp .point .point hF hG
  refine ⟨(copy ▷ X) ≫ T, L.comp (L.whiskerRight hcopy X) hT, (e ()).trans ?_⟩
  change (λ_ X).inv ≫ (ptensor (q a) (q a) ▷ X) ≫ T = _
  rw [← hcp, comp_whiskerRight, Category.assoc]

/-- **Every positive power of an endomorphism coded at one point is coded at that point.** -/
theorem codedEndo_pow {copy : K ⟶ K ⊗ K} (hcopy : L.mem copy) {a : P}
    (hcp : q a ≫ copy = ptensor (q a) (q a)) {X : C} {f : X ⟶ X} (hf : L.CodedEndo a f) :
    ∀ n : ℕ, L.CodedEndo a (End.of f ^ (n + 1)).asHom
  | 0 => by
    rw [zero_add, pow_one]
    exact hf
  | n + 1 => by
    rw [pow_succ, End.mul_asHom]
    exact codedEndo_comp hcopy hcp hf (codedEndo_pow hcopy hcp hf n)

/-- **The positive powers of an endomorphism coded at one point lie on finitely many rays** Section 13, Lemma 13.19
when the members of the class at the boundary `K ⊗ X ⟶ X` do. -/
theorem finitePowerRays_of_codedEndo {copy : K ⟶ K ⊗ K} (hcopy : L.mem copy) {a : P}
    (hcp : q a ≫ copy = ptensor (q a) (q a)) {X : C}
    (hfin : (projectiveRay ℂ '' {T : K ⊗ X ⟶ X | L.mem T}).Finite) {f : X ⟶ X} (hf : L.CodedEndo a f) :
    (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of f ^ (n + 1)).asHom).Finite := by
  let φ : (K ⊗ X ⟶ X) →ₗ[ℂ] (X ⟶ X) :=
    { toFun := fun T => (λ_ X).inv ≫ (q a ▷ X) ≫ T
      map_add' := fun T T' => by simp only [Preadditive.comp_add]
      map_smul' := fun c T => by simp only [Linear.comp_smul, RingHom.id_apply] }
  refine (hfin.image (fun l => l.map φ)).subset ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  obtain ⟨T, hT, e⟩ := codedEndo_pow hcopy hcp hf n
  refine ⟨projectiveRay ℂ T, ⟨T, hT, rfl⟩, ?_⟩
  change Submodule.map φ (ℂ ∙ T) = projectiveRay ℂ (End.of f ^ (n + 1)).asHom
  rw [Submodule.map_span, Set.image_singleton, projectiveRay, e]
  rfl

end PointClass

end SymPlGH.Evaluation.Odd.Fine
