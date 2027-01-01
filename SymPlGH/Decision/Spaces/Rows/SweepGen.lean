module

public import SymPlGH.Decision.Spaces.Rows.Containment

/-!
# Diagrams of primitive states are sums of states of the sweep

Theorem 43.4: for a diagram with boundary `β`, the encoded state `ι_β s` is obtained from the empty state by
insertions of primitive states in arbitrary gaps and caps on adjacent letters. The plane diagram is swept from
bottom to top with the ports at the top; at a primitive, its state is inserted immediately after the input
block and the nested input caps are closed from the inside out.

A diagram here is a map generated (`GenS`) from the physical maps (`Ph`, closed under the operations of
a monoidal linear category), the primitive states, and the effects obtained from a primitive state by
inserting it before the input block and closing it with a physical map (the adjoints of primitives,
Theorem 43.4), under composition, tensor products, sums and scalars. Applied in any gap of a sum of states of
the sweep, such a map gives a sum of states of the sweep (`genS_act`); in particular every generated
state is one (`genS_state_mem`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Rows

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {Ph : ∀ {U V : Word Λ}, (real D U ⟶ real D V) → Prop}
  (prims : ∀ W : Word Λ, Set (𝟙_ C ⟶ real D W))

variable (Ph) in
/-- **The span of the states of the sweep.** -/
def SweepSpan (W : Word Λ) : Submodule ℂ (𝟙_ C ⟶ real D W) :=
  Submodule.span ℂ {f | Sweep Ph prims W f}

/-- Composing a member of the sweep span with an admissible map stays in the sweep span. -/
theorem SweepSpan.post_mem {U V : Word Λ} {g : real D U ⟶ real D V} (hg : Ph g) {f : 𝟙_ C ⟶ real D U}
    (hf : f ∈ SweepSpan Ph prims U) : f ≫ g ∈ SweepSpan Ph prims V :=
  map_span_mem (postL g) (fun _ hx => Submodule.subset_span (Sweep.post hx hg)) hf

/-- Inserting a primitive state into a member of the sweep span gives a member of the sweep span. -/
theorem SweepSpan.insert_mem {P Q X : Word Λ} {σ : 𝟙_ C ⟶ real D X} (hσ : σ ∈ prims X)
    {f : 𝟙_ C ⟶ real D P ⊗ real D Q} (hf : f ∈ SweepSpan Ph prims (.tensor P Q)) :
    f ≫ real D P ◁ ((λ_ (real D Q)).inv ≫ σ ▷ real D Q) ∈ SweepSpan Ph prims (.tensor P (.tensor X Q)) :=
  map_span_mem (postL (real D P ◁ ((λ_ (real D Q)).inv ≫ σ ▷ real D Q)))
    (fun _ hx => Submodule.subset_span (Sweep.insert hx hσ)) hf

variable (Ph) in
/-- **Maps generated from physical maps, primitive states and closed primitive states.** -/
inductive GenS : ∀ {X Y : Word Λ}, (real D X ⟶ real D Y) → Prop
  | ph {X Y : Word Λ} {g : real D X ⟶ real D Y} : Ph g → GenS g
  | prim {X : Word Λ} {σ : 𝟙_ C ⟶ real D X} : σ ∈ prims X → GenS (X := .empty) (Y := X) σ
  | eff {X X' : Word Λ} {σ : 𝟙_ C ⟶ real D X'} (hσ : σ ∈ prims X')
      {k : real D (.tensor X' X) ⟶ real D .empty} (hk : Ph k) :
      GenS (X := X) (Y := .empty) ((λ_ (real D X)).inv ≫ σ ▷ real D X ≫ k)
  | comp {X Y Z : Word Λ} {f : real D X ⟶ real D Y} {g : real D Y ⟶ real D Z} :
      GenS f → GenS g → GenS (f ≫ g)
  | tensor {X Y X' Y' : Word Λ} {f : real D X ⟶ real D Y} {g : real D X' ⟶ real D Y'} :
      GenS f → GenS g → GenS (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g)
  | add {X Y : Word Λ} {f g : real D X ⟶ real D Y} : GenS f → GenS g → GenS (f + g)
  | smul {X Y : Word Λ} {f : real D X ⟶ real D Y} (a : ℂ) : GenS f → GenS (a • f)

/-- **A generated map applied in a gap of a sum of states of the sweep** gives a sum of states of the
sweep Theorem 43.4. -/
theorem genS_act (h : WordClosed D Ph) {X Y : Word Λ} {g : real D X ⟶ real D Y}
    (hg : GenS Ph prims g) :
    ∀ (P Q : Word Λ) {f : 𝟙_ C ⟶ real D P ⊗ (real D X ⊗ real D Q)},
      f ∈ SweepSpan Ph prims (.tensor P (.tensor X Q)) →
      f ≫ real D P ◁ (g ▷ real D Q) ∈ SweepSpan Ph prims (.tensor P (.tensor Y Q)) := by
  induction hg with
  | ph hg =>
    intro P Q f hf
    exact SweepSpan.post_mem prims (h.whiskerLeft P (h.whiskerRight hg Q)) hf
  | @prim X σ hσ =>
    intro P Q f hf
    have hf' := SweepSpan.post_mem prims (h.whiskerLeft P (h.leftUnitor Q)) hf
    have := SweepSpan.insert_mem prims hσ hf'
    have e : (f ≫ real D P ◁ (λ_ (real D Q)).hom) ≫ real D P ◁ ((λ_ (real D Q)).inv ≫ σ ▷ real D Q) =
        f ≫ real D P ◁ (σ ▷ real D Q) := by
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc]
    rwa [e] at this
  | @eff X X' σ hσ k hk =>
    intro P Q f hf
    have h1 := SweepSpan.insert_mem prims (Q := .tensor X Q) hσ hf
    have h2 := SweepSpan.post_mem prims
      (h.whiskerLeft P (h.comp (h.assocInv X' X Q) (h.whiskerRight hk Q))) h1
    have e : (f ≫ real D P ◁ ((λ_ (real D X ⊗ real D Q)).inv ≫ σ ▷ (real D X ⊗ real D Q))) ≫
        real D P ◁ ((α_ (real D X') (real D X) (real D Q)).inv ≫ k ▷ real D Q) =
        f ≫ real D P ◁ (((λ_ (real D X)).inv ≫ σ ▷ real D X ≫ k) ▷ real D Q) := by
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      congr 2
      monoidal
    rwa [e] at h2
  | comp _ _ ih₁ ih₂ =>
    intro P Q f hf
    have := ih₂ P Q (ih₁ P Q hf)
    simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, comp_whiskerRight] using this
  | @tensor X Y X' Y' f₁ g₁ _ _ ih₁ ih₂ =>
    intro P Q f hf
    have s1 := SweepSpan.post_mem prims (h.whiskerLeft P (h.assoc X X' Q)) hf
    have s2 := ih₁ P (.tensor X' Q) s1
    have s3 := SweepSpan.post_mem prims (h.assocInv P Y (.tensor X' Q)) s2
    have s4 := ih₂ (.tensor P Y) Q s3
    have s5 := SweepSpan.post_mem prims
      (h.comp (h.assoc P Y (.tensor Y' Q)) (h.whiskerLeft P (h.assocInv Y Y' Q))) s4
    have e : ((((f ≫ real D P ◁ (α_ (real D X) (real D X') (real D Q)).hom) ≫
        real D P ◁ (f₁ ▷ (real D X' ⊗ real D Q))) ≫ (α_ (real D P) (real D Y) (real D X' ⊗ real D Q)).inv) ≫
        (real D P ⊗ real D Y) ◁ (g₁ ▷ real D Q)) ≫
        ((α_ (real D P) (real D Y) (real D Y' ⊗ real D Q)).hom ≫
          real D P ◁ (α_ (real D Y) (real D Y') (real D Q)).inv) =
        f ≫ real D P ◁ ((f₁ ⊗ₘ g₁) ▷ real D Q) := by
      simp only [Category.assoc, tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      congr 1
      rw [tensor_whiskerLeft]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_left,
        MonoidalCategory.whiskerLeft_comp_assoc]
      congr 1
      simp only [← MonoidalCategory.whiskerLeft_comp]
      congr 1
      rw [← associator_naturality_middle_assoc, Iso.hom_inv_id, Category.comp_id]
    rwa [e] at s5
  | add _ _ ih₁ ih₂ =>
    intro P Q f hf
    have := Submodule.add_mem _ (ih₁ P Q hf) (ih₂ P Q hf)
    simpa only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.comp_add] using this
  | smul a _ ih =>
    intro P Q f hf
    have := Submodule.smul_mem _ a (ih P Q hf)
    simpa only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul] using this

/-- **Every generated state is a sum of states of the sweep** (Theorem 43.4). -/
theorem genS_state_mem (h : WordClosed D Ph) {W : Word Λ} {F : real D .empty ⟶ real D W}
    (hF : GenS Ph prims F) : F ∈ SweepSpan Ph prims W := by
  have h0 : (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ∈
      SweepSpan Ph prims (.tensor .empty (.tensor .empty .empty)) := by
    have e : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ real D .empty) ∈ SweepSpan Ph prims .empty :=
      Submodule.subset_span (Sweep.empty (Ph := Ph) (prims := prims))
    have := SweepSpan.post_mem prims (h.comp (h.leftUnitorInv .empty)
      (h.whiskerLeft .empty (h.leftUnitorInv .empty))) e
    simpa using this
  have h1 := genS_act prims h hF .empty .empty h0
  have h2 := SweepSpan.post_mem prims (h.comp (h.leftUnitor (.tensor W .empty)) (h.rightUnitor W)) h1
  have e : ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (F ▷ 𝟙_ C)) ≫
      ((λ_ (real D W ⊗ 𝟙_ C)).hom ≫ (ρ_ (real D W)).hom) = F := by
    monoidal
  simpa only [Category.assoc, e] using h2

end SymPlGH.Decision.Rows
