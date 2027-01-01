module

public import SymPlGH.Decision.Compile.Bal.OddCol.FlatJoin
public import SymPlGH.Decision.Compile.Bal.OddCol.Table

/-!
# The bend of a flat column

Theorem 43.9, the bend row of the column form (`bendLhsC`). The
flat column of the bend of a vector at a carrier, `Σ t_{ij} j(e_i) ⋆ (v ⋆ j(e_j))` carried into the realized word
`y T yᵛ` by the tail of the bend, is the value of the bend row of the column form at the flat column of the vector
(`flat_bend`): `(J_y ⋆ (r ⋆ J_{yᵛ})) t`, through the left unitor of the dual carrier when the word of the vector is
empty.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Compile.Bal.OddPal

universe u v

/-! ### Vectors -/

section Vec

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- A left whiskering acts on the second factor of balanced classes. -/
theorem mat_whiskerLeft_balancedVec (X : BimCat F) {N N' : BimCat F} (g : N ⟶ N') (u : X.bim.ι → ℂ)
    (z : N.bim.ι → ℂ) : mat (X ◁ g) *ᵥ balancedVec u z = balancedVec u (mat g *ᵥ z) := by
  rw [← MonoidalCategory.id_tensorHom, mat_tensorHom_balancedVec, mat_id, Matrix.one_mulVec]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (G : BimFunctor d F)

/-- The realization of the inverse right unitor takes a vector to its class beside the unit. -/
theorem map_rightUnitor_inv (X : C) :
    G.map (ρ_ X).inv = (ρ_ (G.obj X)).inv ≫ (G.obj X ◁ G.ε.hom) ≫ (G.μ X (𝟙_ C)).hom := by
  have h : G.map (ρ_ X).hom ≫ ((ρ_ (G.obj X)).inv ≫ (G.obj X ◁ G.ε.hom) ≫ (G.μ X (𝟙_ C)).hom) = 𝟙 _ := by
    rw [G.map_rightUnitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  calc G.map (ρ_ X).inv = G.map (ρ_ X).inv ≫ G.map (ρ_ X).hom ≫
        ((ρ_ (G.obj X)).inv ≫ (G.obj X ◁ G.ε.hom) ≫ (G.μ X (𝟙_ C)).hom) := by rw [h, Category.comp_id]
    _ = _ := by rw [← Category.assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id, Category.id_comp]

/-- The inverse right unitor acts on vectors by balancing with the realized unit vector. -/
theorem map_rightUnitor_inv_vec (X : C) (x : (G.obj X).bim.ι → ℂ) :
    mat (G.map (ρ_ X).inv) *ᵥ x = mat (G.μ X (𝟙_ C)).hom *ᵥ balancedVec x (mat G.ε.hom *ᵥ unitVec F) := by
  have hρ : mat (ρ_ (G.obj X)).inv *ᵥ x = balancedVec x (unitVec F) := mat_rightUnitor_inv_mulVec _ x
  rw [map_rightUnitor_inv, mat_comp_mulVec, mat_comp_mulVec, hρ, mat_whiskerLeft_balancedVec]

/-- The bimodule functor applied to `X ◁ f`, acting on a balanced vector, acts by `f` on the second
    factor. -/
theorem map_whiskerLeft_vec (X : C) {Y Z : C} (f : Y ⟶ Z) (v : (G.obj X).bim.ι → ℂ) (x : (G.obj Y).bim.ι → ℂ) :
    mat (G.map (X ◁ f)) *ᵥ (mat (G.μ X Y).hom *ᵥ balancedVec v x) =
      mat (G.μ X Z).hom *ᵥ balancedVec v (mat (G.map f) *ᵥ x) := by
  rw [G.map_whiskerLeft', mat_comp_mulVec, mat_comp_mulVec, Matrix.mulVec_mulVec (balancedVec v x), ← mat_comp,
    Iso.hom_inv_id, mat_id, Matrix.one_mulVec, mat_whiskerLeft_balancedVec]

end Vec

/-! ### The bend row -/

section Bend

variable {Db : BalData} {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  {D : ChainData dw act} {Gw : BimFunctor dw Db.F} (L : CarrierLetters Db D Gw) {q : ℕ}
  (enc : ∀ b, Fin q → (Gw.obj (D.letter b)).bim.ι → ℂ)

variable (D Gw) in
/-- A vector of a carrier as a vector of the one-letter word. -/
def unitR (b : Bool) (x : (Gw.obj (D.letter b)).bim.ι → ℂ) : (Gw.obj (D.wordObj [b])).bim.ι → ℂ :=
  mat (Gw.μ (D.letter b) (D.wordObj [])).hom *ᵥ balancedVec x (wordUnit Db D Gw)

/-- The realization of the letter word map acts on vectors by `unitR`. -/
theorem map_letterWord_vec (b : Bool) (x : (Gw.obj (D.letter b)).bim.ι → ℂ) :
    mat (Gw.map (letterWord D b)) *ᵥ x = unitR D Gw b x :=
  map_rightUnitor_inv_vec Gw (D.letter b) x

/-- The bend tail map applied to a balanced vector is the tensorator applied to the balanced vector
    with the unit inserted. -/
theorem bend_vec (y : Bool) (T : List Bool) (u : (Gw.obj (D.letter y)).bim.ι → ℂ)
    (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) (x : (Gw.obj (D.letter (!y))).bim.ι → ℂ) :
    mat (bendTail D Gw y T) *ᵥ balancedVec u (balancedVec v x) =
      mat (muCons D Gw y (T ++ [!y])) *ᵥ balancedVec u
        (mat (Gw.map (D.appendIso T [!y]).inv) *ᵥ (mat (Gw.μ (D.wordObj T) (D.wordObj [!y])).hom *ᵥ
          balancedVec v (unitR D Gw (!y) x))) := by
  unfold bendTail
  rw [mat_comp_mulVec, mat_whiskerLeft_balancedVec, mat_comp_mulVec, Gw.map_comp, mat_comp_mulVec,
    map_whiskerLeft_vec, map_letterWord_vec]

namespace CarrierLetters

/-- The flat vector of the unit-right image of `x` on the one-letter word `[b]` is the flat letter
    vector of `x`. -/
theorem flat_unitR (b : Bool) (x : (Gw.obj (D.letter b)).bim.ι → ℂ) :
    L.flat [b] (unitR D Gw b x) = L.letterFlat b x := L.flat_single b x

/-- **The bend of a balanced class of three vectors.** -/
theorem bend_term (y : Bool) (T : List Bool) (u : (Gw.obj (D.letter y)).bim.ι → ℂ)
    (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) (x : (Gw.obj (D.letter (!y))).bim.ι → ℂ) :
    L.flat (y :: (T ++ [!y])) (mat (bendTail D Gw y T) *ᵥ balancedVec u (balancedVec v x)) =
      starOn Db.flatCat [L.cL y] (L.codes (T ++ [!y])) 1 1 (L.letterFlat y u)
        (joinL Db.flatCat (L.codes T, L.flat T v) ([L.cL (!y)], L.letterFlat (!y) x)) := by
  calc L.flat (y :: (T ++ [!y])) (mat (bendTail D Gw y T) *ᵥ balancedVec u (balancedVec v x))
      = L.flat (y :: (T ++ [!y])) (mat (muCons D Gw y (T ++ [!y])) *ᵥ balancedVec u
          (mat (Gw.map (D.appendIso T [!y]).inv) *ᵥ (mat (Gw.μ (D.wordObj T) (D.wordObj [!y])).hom *ᵥ
            balancedVec v (unitR D Gw (!y) x)))) := congrArg _ (bend_vec y T u v x)
    _ = starOn Db.flatCat [L.cL y] (L.codes (T ++ [!y])) 1 1 (L.letterFlat y u)
          (L.flat (T ++ [!y]) (mat (Gw.map (D.appendIso T [!y]).inv) *ᵥ
            (mat (Gw.μ (D.wordObj T) (D.wordObj [!y])).hom *ᵥ balancedVec v (unitR D Gw (!y) x)))) :=
        L.flat_cons' y (by simp) u _
    _ = _ := by
        rw [L.flat_join T [!y] v (unitR D Gw (!y) x), L.flat_unitR]
        rfl

/-- The star product with the encoding of a letter applied to a column is the combination of star
    products with letter columns. -/
theorem starOn_encF_mul (b : Bool) (l : List ℕ) (A : FM) (hA : Boxed (szL Db.flatCat.dim l) 1 A) (σ : FM) :
    fmul (szL Db.flatCat.dim (l ++ [L.cL b])) (1 * q) 1 (starOn Db.flatCat l [L.cL b] 1 q A (L.encF enc b)) σ =
      ∑ j : Fin q, σ j 0 • starOn Db.flatCat l [L.cL b] 1 1 A (L.letterFlat b (enc b j)) := by
  rw [starOn_mul, Fin.sum_univ_one, fmul_eq_sum_ecol (szL Db.flatCat.dim [L.cL b]) q (L.encF enc b)]
  simp only [L.encF_ecol enc b]
  have hA' : fmul (szL Db.flatCat.dim l) 1 1 A (ecol ((0 : Fin 1) : ℕ)) = A := by
    refine Boxed.ext (boxed_fmul _ _ _ _ _) hA fun a ha c hc => ?_
    obtain rfl : c = 0 := by omega
    exact fmul_ecol_apply Nat.one_pos ha
  rw [hA', starOn_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [fblk]

/-- The left unitor of the dual carrier inside a balanced product. -/
theorem wl_starOn (y : Bool) (u : (Gw.obj (D.letter y)).bim.ι → ℂ) (v₀ : (Gw.obj (D.wordObj [])).bim.ι → ℂ)
    (x : (Gw.obj (D.letter (!y))).bim.ι → ℂ) :
    fmul (szL Db.flatCat.dim [L.cL y, L.cL (!y)]) (szL Db.flatCat.dim [L.cL y, Db.flatCat.u, L.cL (!y)]) 1
        (wlL Db.flatCat [L.cL y] [Db.flatCat.u, L.cL (!y)] [L.cL (!y)] (luL Db.flatCat [L.cL (!y)]))
        (starOn Db.flatCat [L.cL y] [Db.flatCat.u, L.cL (!y)] 1 1 (L.letterFlat y u)
          (starOn Db.flatCat [Db.flatCat.u] [L.cL (!y)] 1 1 (L.flat [] v₀) (L.letterFlat (!y) x))) =
      starOn Db.flatCat [L.cL y] [L.cL (!y)] 1 1 (L.letterFlat y u)
        (fmul (szL Db.flatCat.dim [L.cL (!y)]) (szL Db.flatCat.dim [Db.flatCat.u, L.cL (!y)]) 1
          (luL Db.flatCat [L.cL (!y)])
          (starOn Db.flatCat [Db.flatCat.u] [L.cL (!y)] 1 1 (L.flat [] v₀) (L.letterFlat (!y) x))) := by
  let X : BalObj Db.A := ⟨.letter (L.gC y)⟩
  let X' : BalObj Db.A := ⟨.letter (L.gC (!y))⟩
  have hB : starOn Db.flatCat [Db.flatCat.u] [L.cL (!y)] 1 1 (L.flat [] v₀) (L.letterFlat (!y) x) =
      flatX Db (𝟙_ (BalObj Db.A) ⊗ X') (balancedVec (mat (L.tau []).hom *ᵥ v₀) (mat (L.ι (!y)).inv *ᵥ x)) :=
    ((flatX_balanced Db (𝟙_ (BalObj Db.A)) X' _ _).trans (tensorEnc_eq_starOn _ _ _ _ _)).symm
  have hA : starOn Db.flatCat [L.cL y] [Db.flatCat.u, L.cL (!y)] 1 1 (L.letterFlat y u)
      (flatX Db (𝟙_ (BalObj Db.A) ⊗ X') (balancedVec (mat (L.tau []).hom *ᵥ v₀) (mat (L.ι (!y)).inv *ᵥ x))) =
      flatX Db (X ⊗ (𝟙_ (BalObj Db.A) ⊗ X')) (balancedVec (mat (L.ι y).inv *ᵥ u)
        (balancedVec (mat (L.tau []).hom *ᵥ v₀) (mat (L.ι (!y)).inv *ᵥ x))) :=
    ((flatX_balanced Db X (𝟙_ (BalObj Db.A) ⊗ X') _ _).trans (tensorEnc_eq_starOn _ _ _ _ _)).symm
  have hW : wlL Db.flatCat [L.cL y] [Db.flatCat.u, L.cL (!y)] [L.cL (!y)] (luL Db.flatCat [L.cL (!y)]) =
      Db.flatCat.read (X ◁ (λ_ X').hom) := by
    rw [read_whiskerLeft_eq, read_leftUnitor_eq]
    rfl
  have hL : luL Db.flatCat [L.cL (!y)] = Db.flatCat.read (λ_ X').hom := (read_leftUnitor_eq Db.flatCat X').symm
  rw [hB, hA, hW, hL]
  refine (read_flatX Db (X ◁ (λ_ X').hom) _).trans ?_
  refine Eq.trans ?_ (congrArg (starOn Db.flatCat [L.cL y] [L.cL (!y)] 1 1 (L.letterFlat y u))
    (read_flatX Db (λ_ X').hom _).symm)
  have hv : mat (BalObj.hom (X ◁ (λ_ X').hom)) *ᵥ balancedVec (mat (L.ι y).inv *ᵥ u)
      (balancedVec (mat (L.tau []).hom *ᵥ v₀) (mat (L.ι (!y)).inv *ᵥ x)) =
      balancedVec (mat (L.ι y).inv *ᵥ u) (mat (BalObj.hom (λ_ X').hom) *ᵥ
        balancedVec (mat (L.tau []).hom *ᵥ v₀) (mat (L.ι (!y)).inv *ᵥ x)) :=
    mat_whiskerLeft_balancedVec _ _ _ _
  rw [hv]
  exact (flatX_balanced Db X X' _ _).trans (tensorEnc_eq_starOn _ _ _ _ _)

/-- **The value of the bend row as a combination of joins.** -/
theorem bendL_eq (y : Bool) (T : List Bool) (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) (t : FM) :
    bendL Db.flatCat q (L.cL y) (L.cL (!y)) (L.encF enc y) (L.encF enc (!y)) t (L.codes T, L.flat T v) =
      ∑ i : Fin q, ∑ j : Fin q, t (i * q + j) 0 • starOn Db.flatCat [L.cL y] (L.codes (T ++ [!y])) 1 1
        (L.letterFlat y (enc y i))
        (joinL Db.flatCat (L.codes T, L.flat T v)
          ([L.cL (!y)], L.letterFlat (!y) (enc (!y) j))) := by
  cases T with
  | nil =>
    have hb : bendL Db.flatCat q (L.cL y) (L.cL (!y)) (L.encF enc y) (L.encF enc (!y)) t (L.codes [], L.flat [] v) =
        fmul (szL Db.flatCat.dim [L.cL y, L.cL (!y)]) (szL Db.flatCat.dim [L.cL y, Db.flatCat.u, L.cL (!y)]) 1
          (wlL Db.flatCat [L.cL y] [Db.flatCat.u, L.cL (!y)] [L.cL (!y)] (luL Db.flatCat [L.cL (!y)]))
          (fmul (szL Db.flatCat.dim ([L.cL y] ++ [Db.flatCat.u, L.cL (!y)])) (q * (1 * q)) 1
            (starOn Db.flatCat [L.cL y] [Db.flatCat.u, L.cL (!y)] q (1 * q) (L.encF enc y)
              (starOn Db.flatCat [Db.flatCat.u] [L.cL (!y)] 1 q (L.flat [] v) (L.encF enc (!y)))) t) :=
      ite_eq_left rfl
    rw [hb, starOn_mul, SymPlGH.Decision.Diagram.fmul_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.encF_ecol enc y i, show [Db.flatCat.u, L.cL (!y)] = [Db.flatCat.u] ++ [L.cL (!y)] from rfl,
      L.starOn_encF_mul enc (!y) [Db.flatCat.u] (L.flat [] v) (L.boxed_flat [] v),
      show [Db.flatCat.u] ++ [L.cL (!y)] = [Db.flatCat.u, L.cL (!y)] from rfl, starOn_sum_right,
      SymPlGH.Decision.Diagram.fmul_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fmul_smul_right, L.wl_starOn y _ v _]
    simp only [fblk, one_mul]
    rfl
  | cons b T₁ =>
    have hne := L.codes_cons_ne b T₁
    have hb : bendL Db.flatCat q (L.cL y) (L.cL (!y)) (L.encF enc y) (L.encF enc (!y)) t
        (L.codes (b :: T₁), L.flat (b :: T₁) v) =
        fmul (szL Db.flatCat.dim ([L.cL y] ++ (L.codes (b :: T₁) ++ [L.cL (!y)]))) (q * (1 * q)) 1
          (starOn Db.flatCat [L.cL y] (L.codes (b :: T₁) ++ [L.cL (!y)]) q (1 * q) (L.encF enc y)
            (starOn Db.flatCat (L.codes (b :: T₁)) [L.cL (!y)] 1 q (L.flat (b :: T₁) v) (L.encF enc (!y)))) t :=
      ite_eq_right hne
    have hA : Boxed (szL Db.flatCat.dim (L.codes (b :: T₁))) 1 (L.flat (b :: T₁) v) := by
      have h := L.boxed_flat (b :: T₁) v
      rwa [olc, ite_eq_right hne] at h
    rw [hb, starOn_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.encF_ecol enc y i, L.starOn_encF_mul enc (!y) (L.codes (b :: T₁)) (L.flat (b :: T₁) v) hA,
      starOn_sum_right, L.codes_append]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : joinL Db.flatCat (L.codes (b :: T₁), L.flat (b :: T₁) v)
        ([L.cL (!y)], L.letterFlat (!y) (enc (!y) j)) =
        starOn Db.flatCat (L.codes (b :: T₁)) [L.cL (!y)] 1 1 (L.flat (b :: T₁) v)
          (L.letterFlat (!y) (enc (!y) j)) := by
      unfold joinL
      rw [ite_eq_right hne, ite_eq_right (List.cons_ne_nil _ _)]
    rw [hj]
    simp only [fblk, one_mul]
    rfl

/-- **The flat column of the bend of a vector is the value of the bend row** at its flat column
(Theorem 43.9, the bend row
`bendLhsC`). -/
theorem flat_bend (y : Bool) (T : List Bool) (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) (t : FM) :
    L.flat (y :: (T ++ [!y])) (mat (bendTail D Gw y T) *ᵥ ∑ i : Fin q, ∑ j : Fin q, t (i * q + j) 0 •
      balancedVec (enc y i) (balancedVec v (enc (!y) j))) =
      bendL Db.flatCat q (L.cL y) (L.cL (!y)) (L.encF enc y) (L.encF enc (!y)) t (L.codes T, L.flat T v) := by
  rw [L.bendL_eq enc y T v t, Matrix.mulVec_sum, L.flat_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_sum, L.flat_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, L.flat_smul, L.bend_term]

end CarrierLetters

end Bend

end SymPlGH.Decision.Compile.Bal.OddCol
