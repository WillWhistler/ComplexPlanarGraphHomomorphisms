module

public import SymPlGH.Evaluation.Frames.KinLine
public import SymPlGH.Evaluation.Frames.KinRegular

/-!
# Linear physical rules

See Section 13. A physical rule of the literal code category is
linear when its realization of generated literal maps is additive and homogeneous
(`PhysicalRule.IsLinear`). The rule on one point is a conjugation by an isometry, and the rule of
width at least two is a conjugation of the unique intertwiner, so both are linear
(`CopyCoordinates.lineRule_isLinear`, `RealizationData.rule_isLinear`), and every copy basis carries
a linear physical rule (`CopyCoordinates.exists_linearPhysicalRule`). The realization functor of a
linear rule is additive and linear (`PhysicalRule.rangeFunctor_additive`,
`PhysicalRule.rangeFunctor_linear`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates

open CategoryTheory MonoidalCategory Idempotents
open Matrix SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}

/-- **A linear physical rule**: the realization of generated literal maps is additive and
homogeneous. -/
def PhysicalRule.IsLinear {k : ℕ} {x₀ : Fin k} (D : PhysicalRule Kin k x₀) : Prop :=
  (∀ {X Y : Word Bool} (M N : Word.Mat (fun _ => k) X Y) (hM : M ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y)
      (hN : N ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y),
      D.phys (M + N) (Submodule.add_mem _ hM hN) = D.phys M hM + D.phys N hN) ∧
  ∀ {X Y : Word Bool} (c : ℂ) (M : Word.Mat (fun _ => k) X Y) (hM : M ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y),
    D.phys (c • M) (Submodule.smul_mem _ c hM) = c • D.phys M hM

namespace CopyCoordinates

/-- The rule on one point is linear. -/
theorem lineRule_isLinear (B : CopyCoordinates Kin) (hk : B.k = 1) :
    (B.lineRule hk).IsLinear :=
  ⟨fun M N _ _ => by
      change B.kinIota hk _ * (M + N) * (B.kinIota hk _)ᴴ =
        B.kinIota hk _ * M * (B.kinIota hk _)ᴴ + B.kinIota hk _ * N * (B.kinIota hk _)ᴴ
      rw [Matrix.mul_add, Matrix.add_mul],
    fun c M _ => by
      change B.kinIota hk _ * (c • M) * (B.kinIota hk _)ᴴ = c • (B.kinIota hk _ * M * (B.kinIota hk _)ᴴ)
      rw [Matrix.mul_smul, Matrix.smul_mul]⟩

/-- The rule of width at least two is linear: its coordinates are the unique intertwiners. -/
theorem RealizationData.rule_isLinear {B : CopyCoordinates Kin} {n : ℕ} {hk : B.k = n + 2}
    {x₀ a₀ : Fin (n + 2)} (D : B.RealizationData hk (codeGenRead x₀) a₀ x₀) : D.rule.IsLinear := by
  refine ⟨fun M N hM hN => ?_, fun c M hM => ?_⟩
  · change B.kinIota hk _ * D.physCoord (M + N) _ * (B.kinIota hk _)ᴴ =
      B.kinIota hk _ * D.physCoord M hM * (B.kinIota hk _)ᴴ +
        B.kinIota hk _ * D.physCoord N hN * (B.kinIota hk _)ᴴ
    erw [D.physCoord_eq _ ((D.physCoord_spec M hM).2.add (D.physCoord_spec N hN).2)]
    simp only [Matrix.mul_add, Matrix.add_mul]
  · change B.kinIota hk _ * D.physCoord (c • M) _ * (B.kinIota hk _)ᴴ =
      c • (B.kinIota hk _ * D.physCoord M hM * (B.kinIota hk _)ᴴ)
    erw [D.physCoord_eq _ ((D.physCoord_spec M hM).2.smul c)]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- **Every copy basis carries a linear physical rule** (Lemmas 13.19 and 17.6 and Theorem 13.16). -/
theorem exists_linearPhysicalRule (B : CopyCoordinates Kin) :
    ∃ (x₀ : Fin B.k) (D : PhysicalRule Kin B.k x₀), D.IsLinear := by
  obtain ⟨a, ha⟩ := B.exists_point_eq
  suffices h : ∀ k (hk : B.k = k), ∃ (x₀ : Fin k) (D : PhysicalRule Kin k x₀), D.IsLinear from
    h _ rfl
  intro k hk
  match k, hk with
  | 0, hk => exact (Fin.cast hk a).elim0
  | 1, hk => exact ⟨0, B.lineRule hk, B.lineRule_isLinear hk⟩
  | n + 2, hk =>
    have point : Kin.point = (B.reindex (n + 2) hk).e (Fin.cast hk a) := by
      rw [ha]
      change B.e a = B.e (Fin.cast hk.symm (Fin.cast hk a))
      simp
    obtain ⟨x₀, slot⟩ := WordOpening.exists_slotPoint_ne_zero (B.kinR hk)
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_flip ()) (Fin.cast hk a)
    exact ⟨x₀, _, RealizationData.rule_isLinear (realization_data B hk x₀ (Fin.cast hk a) point slot)⟩

end CopyCoordinates

variable {k : ℕ} {x₀ : Fin k}

/-- **The realization functor of a linear rule is additive.** -/
theorem PhysicalRule.rangeFunctor_additive (D : PhysicalRule Kin k x₀) (h : D.IsLinear) :
    D.rangeFunctor.Additive where
  map_add {A A'} {f g} := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    change D.phys (litRead (f + g).hom.f) (litRead_mem _) =
      D.phys (litRead f.hom.f) (litRead_mem _) + D.phys (litRead g.hom.f) (litRead_mem _)
    rw [D.phys_congr (show litRead (f + g).hom.f = litRead f.hom.f + litRead g.hom.f from rfl) _
      (Submodule.add_mem _ (litRead_mem _) (litRead_mem _)), h.1]

/-- **The realization functor of a linear rule is linear.** -/
theorem PhysicalRule.rangeFunctor_linear (D : PhysicalRule Kin k x₀) (h : D.IsLinear) :
    D.rangeFunctor.Linear ℂ where
  map_smul {A A'} f c := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    change D.phys (litRead (c • f).hom.f) (litRead_mem _) = c • D.phys (litRead f.hom.f) (litRead_mem _)
    rw [D.phys_congr (show litRead (c • f).hom.f = c • litRead f.hom.f from rfl) _
      (Submodule.smul_mem _ c (litRead_mem _)), h.2]

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
