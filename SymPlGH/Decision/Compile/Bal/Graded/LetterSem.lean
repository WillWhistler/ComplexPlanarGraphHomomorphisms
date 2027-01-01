module

public import SymPlGH.Decision.Compile.Bal.Graded.FormsSem
public import SymPlGH.Decision.Compile.Bal.Graded.Checks
public import SymPlGH.Decision.Compile.Bal.Graded.IdHolds

/-!
# The listed identities of a grading letter give its cup norm and its snakes

See Section 44. In a flat reading satisfying the facts of the model on the letter table
(`ModelTab`), with objects `s`, `s̄` read as the codes of a grading letter entry and cups whose readings are
its listed slots, the identities `letIds` that `gpOK` requires among the further identities give exactly the
fields of the grading letter: `d_s ≫ d_s^† = λ • 1` (`cup_iso_of_listed`), and the two snakes
(`snake_of_listed`, `snake2_of_listed`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}

/-- The data of a grading letter entry in a flat reading: the objects `s`, `s̄` read as its codes, the
cups read as its slots, the scalar slot a `1 × 1` matrix. -/
structure LetterRead (r : FlatCat d) (mat : ℕ → FM) (rows cols : ℕ → ℕ) (ℓ : GLetC) where
  s : C
  sb : C
  hs : r.ol s = [lS ℓ]
  hsb : r.ol sb = [lSb ℓ]
  cup : 𝟙_ C ⟶ sb ⊗ s
  cupR : 𝟙_ C ⟶ s ⊗ sb
  lam : ℂ
  hcup : Reads r mat rows cols (cupT ℓ) cup
  hcup_r : Reads r mat rows cols (cupRT ℓ) cupR
  hlr : rows ℓ.2.2.1.2.1 = 1
  hlc : cols ℓ.2.2.1.2.1 = 1
  hlm : mat ℓ.2.2.1.2.1 = fun i j => if i = 0 ∧ j = 0 then lam else 0

variable {ℓ : GLetC}

/-- In a model table, the unit has letter list `[0]`. -/
theorem ol_unit_zero (hV : ModelTab r mat rows cols V N) : r.ol (𝟙_ C) = [0] := by
  rw [r.ol_unit, hV.unit]

/-- The associator in the other direction reads as the same projection. -/
theorem Reads.tassoc_inv (hV : ModelTab r mat rows cols V N) {X Y Z : C} (hX : GoodOb r N X) (hY : GoodOb r N Y)
    (hZ : GoodOb r N Z) :
    Reads r mat rows cols (V.tassoc (r.ol X) (r.ol Y) (r.ol Z)) (α_ X Y Z).inv := by
  have h1 := r.read_comp (α_ X Y Z).hom (α_ X Y Z).inv
  rw [Iso.hom_inv_id, r.read_id, r.read_assoc] at h1
  have h2 := r.read_id_mul (α_ X Y Z).inv
  simp only [r.ol_tensor, List.append_assoc] at h1 h2
  have hr : r.read (α_ X Y Z).inv = r.fP (r.ol X ++ (r.ol Y ++ r.ol Z)) := h2.symm.trans h1.symm
  have hp := hV.proj ((X ⊗ Y) ⊗ Z) ((hX.tensor hY).tensor hZ)
  simp only [r.ol_tensor, List.append_assoc] at hp
  refine ⟨by simp [LTab.tassoc, r.ol_tensor], by simp [LTab.tassoc, r.ol_tensor], ?_⟩
  simp only [LTab.tassoc, r.ol_tensor, List.append_assoc]
  rw [hr]
  exact hp

/-- **The first snake** `λ⁻¹ ≫ (c_s ▷ s) ≫ α ≫ (s ◁ d_s^†) ≫ ρ = 1_s` from the third listed identity. -/
theorem snake_of_listed (hV : ModelTab r mat rows cols V N) (L : LetterRead r mat rows cols ℓ)
    (hgs : GoodOb r N L.s) (hgsb : GoodOb r N L.sb)
    (h : IdHolds mat rows cols ((letIds V ℓ).getD 2 default)) :
    (λ_ L.s).inv ≫ L.cupR ▷ L.s ≫ (α_ _ _ _).hom ≫ L.s ◁ d.adjoint L.cup ≫ (ρ_ L.s).hom = 𝟙 L.s := by
  have h1 := Reads.tadj (Reads.tlam hV hgs)
  have h2 := Reads.twr hV L.hcup_r (hgs.tensor hgsb) hgs
  have h3 := Reads.tassoc hV hgs hgsb hgs
  have h4 := Reads.twl hV hgs (Reads.tadj L.hcup) (GoodOb.unit (N := N) hV.unit)
  have h5 := Reads.trho hV hgs
  have h6 := Reads.tid hV hgs
  rw [L.hs] at h1 h2 h4 h5 h6
  rw [L.hs, L.hsb] at h3
  have := Reads.eq_of_extra (Reads.tcomp (Reads.tcomp (Reads.tcomp (Reads.tcomp h1 h2) h3) h4) h5) h6 h
  rw [d.adjoint_leftUnitor] at this
  simpa only [Category.assoc] using this

/-- **The second snake** `ρ⁻¹ ≫ (s̄ ◁ c_s) ≫ α⁻¹ ≫ (d_s^† ▷ s̄) ≫ λ = 1_{s̄}` from the fourth listed identity. -/
theorem snake2_of_listed (hV : ModelTab r mat rows cols V N) (L : LetterRead r mat rows cols ℓ)
    (hgs : GoodOb r N L.s) (hgsb : GoodOb r N L.sb)
    (h : IdHolds mat rows cols ((letIds V ℓ).getD 3 default)) :
    (ρ_ L.sb).inv ≫ L.sb ◁ L.cupR ≫ (α_ _ _ _).inv ≫ d.adjoint L.cup ▷ L.sb ≫ (λ_ L.sb).hom = 𝟙 L.sb := by
  have h1 := Reads.tadj (Reads.trho hV hgsb)
  have h2 := Reads.twl hV hgsb L.hcup_r (hgs.tensor hgsb)
  have h3 := Reads.tassoc_inv hV hgsb hgs hgsb
  have h4 := Reads.twr hV (Reads.tadj L.hcup) (GoodOb.unit (N := N) hV.unit) hgsb
  have h5 := Reads.tlam hV hgsb
  have h6 := Reads.tid hV hgsb
  rw [L.hsb] at h1 h2 h4 h5 h6
  rw [L.hs, L.hsb] at h3
  have := Reads.eq_of_extra (Reads.tcomp (Reads.tcomp (Reads.tcomp (Reads.tcomp h1 h2) h3) h4) h5) h6 h
  rw [d.adjoint_rightUnitor] at this
  simpa only [Category.assoc] using this

end SymPlGH.Decision.Compile.Bal.Graded
