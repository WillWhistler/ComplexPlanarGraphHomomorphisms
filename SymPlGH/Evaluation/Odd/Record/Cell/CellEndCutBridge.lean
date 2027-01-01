module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndCutTransport

/-!
# The closed leg as the end cut through the passage (Section 15)

Lemma 15.17 (the controlled cup `b (Z ⊗ 1) w = Σ_i p_i ⊗ p_i`),
Lemma 15.17 (the end cut `x ↦ t_1 κ(t_2, x)`).

With the two cup inputs (`hP`, `hZ`), a closed leg of the scaled inclusion with the centre idempotent on a retract is
the compression of the end cut `rawEnd m (a • u ≫ (F ⊗ P)) v` through the passage of the vacuum, with
`a = |κ|² c²` (`end_transport`; `closeLeg_projection`, `closeLeg_rawEnd`, `closeLeg_scale`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Chains
open CategoryTheory MonoidalCategory
open SymPlGH SymPlGH.Decision.Spaces.Pair
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B H L : C}

/-- The closed leg through the passage as a projection. -/
theorem closeLeg_projection (m : L ⊗ L ⟶ L) (p : B ⊗ L ⟶ L ⊗ B)
    (u : 𝟙_ C ⟶ L ⊗ L) (P F : L ⟶ L) (j : B ⟶ L) (t : L ⟶ B) (e : B ⟶ B)
    (hj : j ≫ t = 𝟙 _) (ht : t ≫ j = P) (hf : (t ≫ e) ≫ j = F)
    (he : e ≫ e = e) (hp : p ≫ (L ◁ e) = (e ▷ L) ≫ p)
    (hP : u ≫ (L ◁ P) = u ≫ (P ⊗ₘ P))
    (hZ : (u ≫ (P ⊗ₘ P)) ≫ (L ◁ F) = (u ≫ (P ⊗ₘ P)) ≫ (F ▷ L)) :
    closeLeg m (u ≫ (L ◁ (t ≫ e))) (p ≫ (L ◁ (e ≫ j)) ≫ m) =
      closeLeg m (u ≫ (F ⊗ₘ P)) (((t ▷ L) ≫ p ≫ (L ◁ j)) ≫ m) := by
  have ht' : P ≫ t = t := by rw [← ht, Category.assoc, hj, Category.comp_id]
  have hf' : F ≫ t = t ≫ e := by rw [← hf, Category.assoc, hj, Category.comp_id]
  have hpf : P ≫ F = F := by rw [← hf, ← Category.assoc, ← Category.assoc, ht']
  apply pass_cut_reduce m p u _ j t e he hp
  apply pass_cut_cup u P F t e ht' hf' hP
  rw [hZ, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, hpf, Category.comp_id]

/-- The raw end map of a multiplication, a cup and a map on the square. -/
def rawEnd (m : L ⊗ L ⟶ L) (w : 𝟙_ C ⟶ L ⊗ L) (v : L ⊗ L ⟶ L ⊗ L) : L ⟶ L :=
  (λ_ L).inv ≫ (w ▷ L) ≫ (α_ L L L).hom ≫ (L ◁ v) ≫ (α_ L L L).inv ≫ (m ▷ L) ≫ m

/-- The closed leg is the raw end map, for an associative multiplication. -/
theorem closeLeg_rawEnd (m : L ⊗ L ⟶ L) (w : 𝟙_ C ⟶ L ⊗ L) (v : L ⊗ L ⟶ L ⊗ L)
    (hm : (m ▷ L) ≫ m = (α_ L L L).hom ≫ (L ◁ m) ≫ m) :
    closeLeg m w (v ≫ m) = rawEnd m w v := by
  simpa only [whiskerLeft_id, Category.id_comp, rawEnd] using closeLeg_formula m w v (𝟙 L) hm

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Scaling the multiplication by `c`, the cut by `star κ` and the inclusion by `κ` scales the
    closed leg by `star κ κ c²`. -/
theorem closeLeg_scale (m : L ⊗ L ⟶ L) (u : 𝟙_ C ⟶ L ⊗ L)
    (i : B ⟶ L) (t : L ⟶ B) (p : B ⊗ L ⟶ L ⊗ B) (κ c : ℂ) :
    closeLeg (c • m) (u ≫ (L ◁ (star κ • t))) (p ≫ (L ◁ (κ • i)) ≫ (c • m)) =
      (star κ * κ * c ^ 2) • closeLeg m (u ≫ (L ◁ t)) (p ≫ (L ◁ i) ≫ m) := by
  simp only [closeLeg, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, sq, mul_assoc, mul_left_comm, mul_comm]

/-- Transporting the end map along an inclusion and a retraction. -/
theorem end_transport (D : MonoidalDagger C)
    (I : L ⟶ H) (T : H ⟶ L) (m : L ⊗ L ⟶ L) (M : H ⊗ H ⟶ H)
    (p : B ⊗ L ⟶ L ⊗ B) (q : B ⊗ H ⟶ H ⊗ B) (u : 𝟙_ C ⟶ L ⊗ L)
    (P F : L ⟶ L) (j : B ⟶ L) (t : L ⟶ B) (e : B ⟶ B) (κ c a : ℂ)
    (hI : D.adjoint I = T) (hj' : D.adjoint j = t) (he' : D.adjoint e = e)
    (hi : I ≫ T = 𝟙 _) (hM : M = (T ⊗ₘ T) ≫ (c • m) ≫ I)
    (hq : q ≫ (T ▷ B) = (B ◁ T) ≫ p)
    (hj : j ≫ t = 𝟙 _) (ht : t ≫ j = P) (hf : (t ≫ e) ≫ j = F)
    (he : e ≫ e = e) (hp : p ≫ (L ◁ e) = (e ▷ L) ≫ p)
    (hP : u ≫ (L ◁ P) = u ≫ (P ⊗ₘ P))
    (hZ : (u ≫ (P ⊗ₘ P)) ≫ (L ◁ F) = (u ≫ (P ⊗ₘ P)) ≫ (F ▷ L))
    (hm : (m ▷ L) ≫ m = (α_ L L L).hom ≫ (L ◁ m) ≫ m)
    (hs : star κ * κ * c ^ 2 = a) :
    closeLeg M ((u ≫ (I ⊗ₘ I)) ≫ (H ◁ D.adjoint (κ • (e ≫ j ≫ I))))
        (q ≫ (H ◁ (κ • (e ≫ j ≫ I))) ≫ M) =
      T ≫ rawEnd m (a • (u ≫ (F ⊗ₘ P))) ((t ▷ L) ≫ p ≫ (L ◁ j)) ≫ I := by
  have h₁ : D.adjoint (κ • (e ≫ j ≫ I)) = T ≫ (star κ • (t ≫ e)) := by
    rw [map_smulₛₗ, D.adjoint_comp, D.adjoint_comp, he', hj', hI, Category.assoc, Linear.comp_smul]
    rfl
  have h₂ : κ • (e ≫ j ≫ I) = (κ • (e ≫ j)) ≫ I := by rw [Linear.smul_comp, Category.assoc]
  rw [h₁, h₂, pass_cup_transfer I T hi,
    closeLeg_transfer I T (c • m) M (p ≫ (L ◁ (κ • (e ≫ j))) ≫ (c • m)) _ _ hi hM
      (pass_product_transfer I T (c • m) M _ p q hi hM hq),
    closeLeg_scale, hs, closeLeg_projection m p u P F j t e hj ht hf he hp hP hZ,
    closeLeg_rawEnd _ _ _ hm]
  simp only [rawEnd, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end SymPlGH.Evaluation.Odd.Chains
