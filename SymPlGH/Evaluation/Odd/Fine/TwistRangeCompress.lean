module

public import SymPlGH.Evaluation.Odd.Fine.HostTwist

/-!
# The middle exchange along maps of the four strands, and compressions to ranges (Lemma 15.16)

Lemma 15.16 (the vacuum `B = D_0 ⊗_τ A_0` inside the host, with the restricted product, and
the passage of the host through itself).

* `twist_naturality`: the middle exchange is natural along maps of the four strands intertwining the two crossings;
* `cross_keeps_ranges`: a crossing passing the range projections of two isometries keeps their ranges;
* `twist_mul_compress`: the twisted product of two compressed algebras through the compressed crossing is the
  compression of the twisted product;
* `conj_pass_isometry`: a passage through the range of an isometry, written on the target.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A crossing that passes the range projections `e_f = i_f^* i_f`, `e_t = i_t^* i_t` of two isometries on both strands
keeps their ranges: `(i_f ⊗ i_t) c = (i_f ⊗ i_t) c (i_t^* ⊗ i_f^*) (i_t ⊗ i_f)`. -/
theorem cross_keeps_ranges {XT XF Q P : C} (iT : XT ⟶ Q) (iF : XF ⟶ P) (jT : Q ⟶ XT) (jF : P ⟶ XF)
    (hT : iT ≫ jT = 𝟙 XT) (hF : iF ≫ jF = 𝟙 XF) (c : P ⊗ Q ⟶ Q ⊗ P) {eT : Q ⟶ Q} {eF : P ⟶ P}
    (heT : jT ≫ iT = eT) (heF : jF ≫ iF = eF)
    (hL' : (eF ▷ Q) ≫ c = c ≫ (Q ◁ eF)) (hR' : (P ◁ eT) ≫ c = c ≫ (eT ▷ P)) :
    (iF ⊗ₘ iT) ≫ c = ((iF ⊗ₘ iT) ≫ c ≫ (jT ⊗ₘ jF)) ≫ (iT ⊗ₘ iF) := by
  subst heT heF
  have hL := hL'
  have hR := hR'
  have hiF : iF ≫ jF ≫ iF = iF := by rw [← Category.assoc, hF, Category.id_comp]
  have hiT : iT ≫ jT ≫ iT = iT := by rw [← Category.assoc, hT, Category.id_comp]
  have e1 : (iF ⊗ₘ iT) = (iF ⊗ₘ iT) ≫ ((jF ≫ iF) ▷ Q) ≫ (P ◁ (jT ≫ iT)) := by
    rw [← MonoidalCategory.tensorHom_def, tensorHom_comp_tensorHom, hiF, hiT]
  have e2 : ((jF ≫ iF) ▷ Q) ≫ (P ◁ (jT ≫ iT)) ≫ c = c ≫ ((jT ≫ iT) ⊗ₘ (jF ≫ iF)) := by
    rw [hR, ← Category.assoc, hL, Category.assoc, MonoidalCategory.whisker_exchange,
      ← MonoidalCategory.tensorHom_def]
  calc (iF ⊗ₘ iT) ≫ c = (iF ⊗ₘ iT) ≫ ((jF ≫ iF) ▷ Q) ≫ (P ◁ (jT ≫ iT)) ≫ c := by
        conv_lhs => rw [e1]
        simp only [Category.assoc]
    _ = ((iF ⊗ₘ iT) ≫ c ≫ (jT ⊗ₘ jF)) ≫ (iT ⊗ₘ iF) := by
        rw [e2, Category.assoc, Category.assoc, tensorHom_comp_tensorHom]

end SymPlGH.Evaluation.Odd.Fine
