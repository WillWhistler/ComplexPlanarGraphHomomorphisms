module

public import SymPlGH.Paper.Section15StepsLiftsContractionRowsStrip
public import SymPlGH.Paper.Section15StepsLiftsConcatAssoc

/-!
# Section 15.11, Lemma 15.42 (8a) at one number: the contraction read through the gluing maps

On the strings at one number, the contraction `ε_{S,S'}` of `(S Vᵛ)^p ⊗ (V S')^p` read through the gluing maps
`Θ_{S,Vᵛ}` and `Θ_{V,S'}` is the gluing map `Θ_{S,S'}` after a map `χ` of the middle factors (15.contraction):
`ε (Θ_{S,Vᵛ} ⊗ Θ_{V,S'}) = Θ_{S,S'} (1 ⊗ χ ⊗ 1)`, where `χ : 𝒥 ⊗ Vᵛ ⊗ V ⊗ 𝒥 → 𝒥` contracts the second letter
of the first `𝒥`, the two legs and the first letter of the second `𝒥`, cut by the place.

* `funMat`: the matrix of a map of coordinates, with its algebra;
* `capCast_apply`, `capApp_eq_sum`: the cap at the junction of two strings, letter by letter;
* `middleContract`, `middleCut`: the map `χ` without and with the cuts;
* `regroupSix`: the regrouping of `(S 𝒥 Vᵛ)(V 𝒥 S')` into `S (𝒥 Vᵛ V 𝒥) S'`, a map of the passages;
* `capApp_thetaContract`: the identity of the coordinates;
* `stripCap_gluing`: **`ε (Θ_{S,Vᵛ} ⊗ Θ_{V,S'}) = Θ_{S,S'} ((1 ⊗ χ) ⊗ 1) R`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section FunMat

variable {W X Y Z X' Y' : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

/-- **The matrix of a map of coordinates**, read on the rows: the row `a` is the unit vector at `f a`. -/
def funMat (f : X → Y) : Matrix X Y ℂ := Matrix.of fun a b => if b = f a then 1 else 0

theorem funMat_apply (f : X → Y) (a : X) (b : Y) : funMat f a b = if b = f a then 1 else 0 := rfl

theorem funMat_mulVec (f : X → Y) (g : Y → ℂ) (a : X) : (funMat f *ᵥ g) a = g (f a) := by
  simp [funMat, Matrix.mulVec, dotProduct]

theorem funMat_mul_apply (f : X → Y) (B : Matrix Y Z ℂ) (a : X) (c : Z) : (funMat f * B) a c = B (f a) c := by
  simp [funMat, Matrix.mul_apply]

theorem funMat_mul (f : X → Y) (g : Y → Z) : funMat f * funMat g = funMat (g ∘ f) := by
  ext a c
  rw [funMat_mul_apply]
  rfl

theorem funMat_kron (f : X → Y) (f' : X' → Y') : funMat f ⊗ₖ funMat f' = funMat (Prod.map f f') := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [funMat, kroneckerMap_apply, Matrix.of_apply, Prod.map_apply, Prod.mk.injEq]
  by_cases h1 : b = f a <;> by_cases h2 : b' = f' a' <;> simp [h1, h2]

theorem one_eq_funMat : (1 : Matrix X X ℂ) = funMat id := by
  ext a b
  simp [funMat, Matrix.one_apply, eq_comm]

theorem mul_funMat_equiv (A : Matrix W X ℂ) (e : X ≃ Y) (w : W) (y : Y) :
    (A * funMat e) w y = A w (e.symm y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm y)]
  · simp [funMat]
  · intro x _ hx
    have : y ≠ e x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
    simp [funMat, this]
  · simp

theorem funMat_conj_equiv (e : X ≃ Y) : (funMat e)ᴴ = funMat e.symm := by
  ext y x
  simp only [conjTranspose_apply, funMat, Matrix.of_apply]
  by_cases h : y = e x
  · rw [if_pos h, if_pos (by rw [h, Equiv.symm_apply_apply]), star_one]
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', Equiv.apply_symm_apply])), star_zero]

theorem funMat_equiv_unitary (e : X ≃ Y) :
    (funMat e)ᴴ * funMat e = 1 ∧ funMat e * (funMat e)ᴴ = 1 := by
  rw [funMat_conj_equiv, funMat_mul, funMat_mul, one_eq_funMat, one_eq_funMat]
  constructor
  · congr 1; funext y; simp
  · congr 1; funext x; simp

theorem assocMat_eq_funMat :
    Carrier.assocMat X Y Z = funMat (fun a : (X × Y) × Z => (a.1.1, (a.1.2, a.2))) := by
  ext ⟨⟨x, y⟩, z⟩ ⟨x', ⟨y', z'⟩⟩
  simp only [Carrier.assocMat, funMat, Matrix.of_apply, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> by_cases h3 : z = z' <;> simp [h1, h2, h3, eq_comm]

theorem assocMat_conj_eq_funMat :
    (Carrier.assocMat X Y Z)ᴴ = funMat (fun a : X × (Y × Z) => ((a.1, a.2.1), a.2.2)) := by
  ext ⟨x', ⟨y', z'⟩⟩ ⟨⟨x, y⟩, z⟩
  simp only [conjTranspose_apply, Carrier.assocMat, funMat, Matrix.of_apply, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> by_cases h3 : z = z' <;> simp [h1, h2, h3, eq_comm]

end FunMat

section Regroup

variable {D A B C E F G : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]

/-- **The regrouping of `((A B) C)((E F) G)` into `(A ((B C)(E F))) G`.** -/
def regroupSix : Matrix ((A × ((B × C) × (E × F))) × G) (((A × B) × C) × ((E × F) × G)) ℂ :=
  Carrier.assocMat A ((B × C) × (E × F)) G * (((1 : Matrix A A ℂ) ⊗ₖ Carrier.assocMat (B × C) (E × F) G) *
    ((Carrier.assocMat A (B × C) ((E × F) × G))ᴴ *
      ((Carrier.assocMat A B C)ᴴ ⊗ₖ (1 : Matrix ((E × F) × G) ((E × F) × G) ℂ))))

/-- The coordinates of the regrouping. -/
def regroupSixEquiv : (A × ((B × C) × (E × F))) × G ≃ ((A × B) × C) × ((E × F) × G) where
  toFun x := (((x.1.1, x.1.2.1.1), x.1.2.1.2), (x.1.2.2, x.2))
  invFun y := ((y.1.1.1, ((y.1.1.2, y.1.2), y.2.1)), y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem regroupSix_eq : regroupSix (A := A) (B := B) (C := C) (E := E) (F := F) (G := G) =
    funMat (regroupSixEquiv (A := A) (B := B) (C := C) (E := E) (F := F) (G := G)) := by
  rw [regroupSix, assocMat_eq_funMat, assocMat_eq_funMat, assocMat_conj_eq_funMat, assocMat_conj_eq_funMat,
    one_eq_funMat, one_eq_funMat, funMat_kron, funMat_kron, funMat_mul, funMat_mul, funMat_mul]
  rfl

theorem regroupSix_unitary :
    (regroupSix (A := A) (B := B) (C := C) (E := E) (F := F) (G := G))ᴴ * regroupSix = 1 ∧
      regroupSix (A := A) (B := B) (C := C) (E := E) (F := F) (G := G) * (regroupSix)ᴴ = 1 := by
  rw [regroupSix_eq]
  exact funMat_equiv_unitary _

/-- **The regrouping commutes with the passages**, letter by letter. -/
theorem regroupSix_commutes (cA : Matrix (A × D) (D × A) ℂ) (cB : Matrix (B × D) (D × B) ℂ)
    (cC : Matrix (C × D) (D × C) ℂ) (cE : Matrix (E × D) (D × E) ℂ) (cF : Matrix (F × D) (D × F) ℂ)
    (cG : Matrix (G × D) (D × G) ℂ) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (successiveCarrierPassage cA cB) cC)
        (successiveCarrierPassage (successiveCarrierPassage cE cF) cG))
      (successiveCarrierPassage (successiveCarrierPassage cA (successiveCarrierPassage (successiveCarrierPassage cB cC)
        (successiveCarrierPassage cE cF))) cG) (regroupSix (A := A) (B := B) (C := C) (E := E) (F := F) (G := G)) := by
  have ha := ((commutesPass_assoc cA cB cC).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2).passKron
    (CommutesPass.passOne (cX := successiveCarrierPassage (successiveCarrierPassage cE cF) cG))
  have hb := (commutesPass_assoc cA (successiveCarrierPassage cB cC)
    (successiveCarrierPassage (successiveCarrierPassage cE cF) cG)).adjoint_of_unitary assocMat_unitary.1
      assocMat_unitary.2
  have hc := (CommutesPass.passOne (cX := cA)).passKron
    (commutesPass_assoc (successiveCarrierPassage cB cC) (successiveCarrierPassage cE cF) cG)
  have hd := commutesPass_assoc cA (successiveCarrierPassage (successiveCarrierPassage cB cC)
    (successiveCarrierPassage cE cF)) cG
  exact ((ha.passComp hb).passComp hc).passComp hd

/-- **The regrouping is natural for the tensor products of maps.** -/
theorem regroupSix_kron (a : Matrix A A ℂ) (b : Matrix B B ℂ) (c : Matrix C C ℂ) (e : Matrix E E ℂ)
    (f : Matrix F F ℂ) (g : Matrix G G ℂ) :
    regroupSix (A := A) (B := B) (C := C) (E := E) (F := F) (G := G) * (((a ⊗ₖ b) ⊗ₖ c) ⊗ₖ ((e ⊗ₖ f) ⊗ₖ g)) =
      ((a ⊗ₖ ((b ⊗ₖ c) ⊗ₖ (e ⊗ₖ f))) ⊗ₖ g) * regroupSix := by
  rw [regroupSix_eq]
  ext x y
  rw [funMat_mul_apply, mul_funMat_equiv]
  obtain ⟨⟨xa, ⟨xb, xc⟩, ⟨xe, xf⟩⟩, xg⟩ := x
  obtain ⟨⟨⟨ya, yb⟩, yc⟩, ⟨⟨ye, yf⟩, yg⟩⟩ := y
  simp only [regroupSixEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, kroneckerMap_apply]
  ring

end Regroup

section Coords

variable {q : ℕ}

/-- **The coordinates of `S Vᵛ` and `V S'` read from those of `S Vᵛ V S'`**, at a point with equal middle letters. -/
theorem capCast_apply (S S' : List Bool) (z₁ : strType q S) (x : Fin q) (z₂ : strType q S') :
    strAppendEquiv (S ++ [false]) (true :: S') (Equiv.cast (congrArg (strType q) (append_cap_junction S S').symm)
        ((strAppendEquiv S (false :: true :: S')).symm (z₁, (x, (x, z₂))))) =
      ((strAppendEquiv S [false]).symm (z₁, (x, ())), (x, z₂)) := by
  have h := strAppendEquiv_assocCast S [false] (true :: S')
    ((strAppendEquiv S (false :: true :: S')).symm (z₁, (x, (x, z₂))))
  refine h.trans ?_
  change ((strAppendEquiv S [false]).symm
      (((strAppendEquiv S (false :: true :: S')) ((strAppendEquiv S (false :: true :: S')).symm (z₁, (x, (x, z₂))))).1,
        ((strAppendEquiv [false] (true :: S'))
          ((strAppendEquiv S (false :: true :: S')) ((strAppendEquiv S (false :: true :: S')).symm
            (z₁, (x, (x, z₂))))).2).1),
      ((strAppendEquiv [false] (true :: S'))
        ((strAppendEquiv S (false :: true :: S')) ((strAppendEquiv S (false :: true :: S')).symm
          (z₁, (x, (x, z₂))))).2).2) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem capLetters_mk (S' : List Bool) (c c' : Fin q) (y : strType q S') :
    capLetters S' ((c, (c', y)) : strType q (false :: true :: S')) = (c, (c', y)) := rfl

/-- The cap at the junction of `S Vᵛ` and `V S'`, onto `S S'`. -/
abbrev capApp (S S' : List Bool) : Matrix (strType q (S ++ S')) (strType q (S ++ [false]) × strType q (true :: S')) ℂ :=
  capCore (q := q) S S' (S ++ S') rfl * appendCore (q := q) (S ++ [false]) (true :: S') (S ++ (false :: true :: S'))
    (append_cap_junction S S')

/-- The pair of strings that the cap reads at a letter `c`: `(u c, c u')` for `u u'`. -/
def capPick (S S' : List Bool) (c : Fin q) (a : strType q (S ++ S')) :
    strType q (S ++ [false]) × strType q (true :: S') :=
  ((strAppendEquiv S [false]).symm ((strAppendEquiv S S' a).1, (c, ())), (c, (strAppendEquiv S S' a).2))

theorem capApp_mulVec (S S' : List Bool) (g : strType q (S ++ [false]) × strType q (true :: S') → ℂ)
    (a : strType q (S ++ S')) :
    (capApp (q := q) S S' *ᵥ g) a = ∑ c : Fin q, g (capPick S S' c a) := by
  rw [← Matrix.mulVec_mulVec]
  have hA : ∀ w : strType q (S ++ (false :: true :: S')),
      (appendCore (q := q) (S ++ [false]) (true :: S') (S ++ (false :: true :: S')) (append_cap_junction S S') *ᵥ g) w =
        g (strAppendEquiv (S ++ [false]) (true :: S')
          (Equiv.cast (congrArg (strType q) (append_cap_junction S S').symm) w)) := by
    intro w
    simp only [appendCore, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Matrix.mulVec, dotProduct] at hA ⊢
  simp only [hA]
  rw [← (strAppendEquiv S (false :: true :: S')).symm.sum_comp]
  simp only [Fintype.sum_prod_type, capCore, Matrix.of_apply, Equiv.apply_symm_apply, Equiv.cast_apply, cast_eq]
  rw [Finset.sum_eq_single (strAppendEquiv S S' a).1]
  · show ∑ x : Fin q × (Fin q × strType q S'), _ = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c, Finset.sum_eq_single (strAppendEquiv S S' a).2]
    · rw [if_pos ⟨rfl, rfl, rfl⟩, one_mul]
      erw [capCast_apply]
      rfl
    · intro y _ hy
      rw [if_neg (fun h => hy h.2.2.symm), zero_mul]
    · simp
    · intro c' _ hc
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [if_neg (fun h => hc h.2.1.symm), zero_mul]
    · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [Ne.symm hy]
  · simp

theorem capApp_eq_sum (S S' : List Bool) :
    capApp (q := q) S S' = ∑ c : Fin q, funMat (capPick (q := q) S S' c) := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  funext a
  rw [capApp_mulVec, Matrix.sum_mulVec, Finset.sum_apply]
  simp only [funMat_mulVec]

theorem thetaContract_eq_funMat (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    Corner.thetaContract (q := q) L₀ b b' L₁ = funMat (Corner.glueEmb (q := q) L₀ b b' L₁) := by
  ext y x
  rw [Corner.thetaContract_eq_emb]
  rfl

/-- The contraction of the gluing map `Θ_{V,S'}`, in the coordinates of the string `V S'`. -/
abbrev thetaContractFirst (b' : Bool) (L₁ : List Bool) :
    Matrix (strType q (true :: b' :: L₁)) ((strType q [true] × (Fin q × Fin q)) × strType q (b' :: L₁)) ℂ :=
  Corner.thetaContract (q := q) [] true b' L₁

/-- **The middle contraction** `𝒥 ⊗ Vᵛ ⊗ V ⊗ 𝒥 → 𝒥`, on the coordinates: the second letter of the first `𝒥`, the
two legs and the first letter of the second `𝒥` equal, the first and the last letters kept. -/
def middleContract : Matrix (Fin q × Fin q) (((Fin q × Fin q) × strType q [false]) × (strType q [true] × (Fin q × Fin q))) ℂ :=
  ∑ c : Fin q, funMat (fun j : Fin q × Fin q =>
    (((j.1, c), ((c, ()) : strType q [false])), (((c, ()) : strType q [true]), (c, j.2))))

/-- **The coordinates of the contraction read through the gluing maps** (15.contraction without the cuts). -/
theorem capApp_thetaContract (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    capApp (q := q) (L₀ ++ [b]) (b' :: L₁) *
        (Corner.thetaContract (q := q) L₀ b false [] ⊗ₖ thetaContractFirst (q := q) b' L₁) =
      Corner.thetaContract (q := q) L₀ b b' L₁ *
        ((((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleContract (q := q)) ⊗ₖ
          (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) * regroupSix) := by
  rw [capApp_eq_sum, thetaContractFirst, thetaContract_eq_funMat, thetaContract_eq_funMat, thetaContract_eq_funMat,
    funMat_kron,
    middleContract, kronecker_sum_right, kronecker_sum_left_gen, regroupSix_eq, Matrix.sum_mul, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [one_eq_funMat, one_eq_funMat, funMat_kron, funMat_kron, funMat_mul, funMat_mul, funMat_mul]
  congr 1
  funext a
  simp only [Function.comp_apply, Prod.map, capPick, regroupSixEquiv, Equiv.coe_fn_mk, id_eq]
  simp only [Corner.glueEmb, Equiv.apply_symm_apply]
  rfl

end Coords

section Strip

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

local notation "JJ" => Fin q × Fin q

/-- **The middle contraction cut by the place**: `χ = B_{AA} χ₀ ((B_{AA} ⊗ B_{Vᵛ}) ⊗ (B_V ⊗ B_{AA}))`. -/
def middleCut : Matrix JJ ((JJ × strType q [false]) × (strType q [true] × JJ)) ℂ :=
  blockAA M * middleContract (q := q) * ((blockAA M ⊗ₖ refBlock M [false]) ⊗ₖ (refBlock M [true] ⊗ₖ blockAA M))

theorem blockAA_middleCut : blockAA M * middleCut M = middleCut M := by
  rw [middleCut, ← Matrix.mul_assoc, ← Matrix.mul_assoc, blockAA_idem]

/-- **The contraction at the place, on the strings**: `ε_{S,S'} = B_{S S'} cap (B_{S Vᵛ} ⊗ B_{V S'})`. -/
abbrev stripCap (S₁ S₂ : List Bool) :
    Matrix (strType q (S₁ ++ S₂)) (strType q (S₁ ++ [false]) × strType q (true :: S₂)) ℂ :=
  refBlock M (S₁ ++ S₂) * (capApp (q := q) S₁ S₂ * (refBlock M (S₁ ++ [false]) ⊗ₖ refBlock M (true :: S₂)))

/-- The gluing map `Θ_{V,S'}` on the strings, in the coordinates of `V S'`. -/
abbrev stripGluingFirst (b' : Bool) (L₁ : List Bool) :
    Matrix (strType q (true :: b' :: L₁)) ((strType q [true] × JJ) × strType q (b' :: L₁)) ℂ :=
  stripGluing M [] true b' L₁

theorem refBlock_stripGluing (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    refBlock M ((L₀ ++ [b]) ++ (b' :: L₁)) * stripGluing M L₀ b b' L₁ = stripGluing M L₀ b b' L₁ := by
  unfold stripGluing stripTheta
  simp only [← Matrix.mul_assoc, refBlock_idem]

/-- **(15.contraction) on the strings**: `ε_{S,S'} (Θ_{S,Vᵛ} ⊗ Θ_{V,S'}) = Θ_{S,S'} ((1 ⊗ χ) ⊗ 1) R`, `R` the
regrouping. -/
theorem stripCap_gluing (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    stripCap M (L₀ ++ [b]) (b' :: L₁) * (stripGluing M L₀ b false [] ⊗ₖ stripGluingFirst M b' L₁) =
      stripGluing M L₀ b b' L₁ *
        ((((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleCut M) ⊗ₖ
          (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) * regroupSix) := by
  have h1 := refBlock_stripGluing M L₀ b false []
  have h2 : refBlock M (true :: b' :: L₁) * stripGluingFirst M b' L₁ = stripGluingFirst M b' L₁ :=
    refBlock_stripGluing M [] true b' L₁
  have e1 := stripGluing_eq M L₀ b false []
  have e2 : stripGluingFirst M b' L₁ = thetaContractFirst (q := q) b' L₁ *
      ((refBlock M [true] ⊗ₖ blockAA M) ⊗ₖ refBlock M (b' :: L₁)) := stripGluing_eq M [] true b' L₁
  have e3 := stripGluing_eq M L₀ b b' L₁
  have hcap := capApp_thetaContract (q := q) L₀ b b' L₁
  have ePG : (glueCarrier M L₀ b b' L₁).pass true = successiveCarrierPassage (successiveCarrierPassage
      (((shoreKindCharts M).strCarrier (L₀ ++ [b])).pass true) ((M.AL.tensor M.AL).pass true))
      (((shoreKindCharts M).strCarrier (b' :: L₁)).pass true) := rfl
  have hom : refBlock M ((L₀ ++ [b]) ++ (b' :: L₁)) * thetaContract (q := q) L₀ b b' L₁ =
      thetaContract (q := q) L₀ b b' L₁ * passageBlock ((glueCarrier M L₀ b b' L₁).pass true) (refC M) (refC M) := by
    rw [refBlock_eq]; exact thetaContract_hom M L₀ b b' L₁ true (refC M) (refC M)
  have b3 : ∀ {Y' : Type} [Fintype Y'] [DecidableEq Y'] (W : Matrix JJ Y' ℂ), passageBlock ((glueCarrier M L₀ b b' L₁).pass true) (refC M) (refC M) *
      ((refBlock M (L₀ ++ [b]) ⊗ₖ W) ⊗ₖ refBlock M (b' :: L₁)) =
      (refBlock M (L₀ ++ [b]) ⊗ₖ (blockAA M * W)) ⊗ₖ refBlock M (b' :: L₁) := fun W => by
    rw [ePG, refBlock_eq, refBlock_eq, block_three_absorb (((shoreKindCharts M).strCarrier (L₀ ++ [b])).magic true)
      (((shoreKindCharts M).strCarrier (b' :: L₁)).magic true)]
  have hmid : (((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleContract (q := q)) ⊗ₖ
        (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) *
      ((refBlock M (L₀ ++ [b]) ⊗ₖ ((blockAA M ⊗ₖ refBlock M [false]) ⊗ₖ (refBlock M [true] ⊗ₖ blockAA M))) ⊗ₖ
        refBlock M (b' :: L₁)) =
      (refBlock M (L₀ ++ [b]) ⊗ₖ (middleContract (q := q) *
        ((blockAA M ⊗ₖ refBlock M [false]) ⊗ₖ (refBlock M [true] ⊗ₖ blockAA M)))) ⊗ₖ refBlock M (b' :: L₁) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hcut : (((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleCut M) ⊗ₖ
        (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) =
      ((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleCut M) ⊗ₖ
        (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ) := rfl
  have hmid' : ∀ Rg : Matrix ((strType q (L₀ ++ [b]) × ((JJ × strType q [false]) × (strType q [true] × JJ))) ×
      strType q (b' :: L₁)) ((((strType q (L₀ ++ [b])) × JJ) × strType q [false]) ×
        ((strType q [true] × JJ) × strType q (b' :: L₁))) ℂ,
      (((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleContract (q := q)) ⊗ₖ
        (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) *
      (((refBlock M (L₀ ++ [b]) ⊗ₖ ((blockAA M ⊗ₖ refBlock M [false]) ⊗ₖ (refBlock M [true] ⊗ₖ blockAA M))) ⊗ₖ
        refBlock M (b' :: L₁)) * Rg) =
      ((refBlock M (L₀ ++ [b]) ⊗ₖ (middleContract (q := q) *
        ((blockAA M ⊗ₖ refBlock M [false]) ⊗ₖ (refBlock M [true] ⊗ₖ blockAA M)))) ⊗ₖ refBlock M (b' :: L₁)) * Rg :=
    fun Rg => by rw [← Matrix.mul_assoc, hmid]
  have hom' : ∀ {Z : Type} [Fintype Z] (X : Matrix ((strType q (L₀ ++ [b]) × JJ) × strType q (b' :: L₁)) Z ℂ),
      refBlock M ((L₀ ++ [b]) ++ (b' :: L₁)) * (thetaContract (q := q) L₀ b b' L₁ * X) =
      thetaContract (q := q) L₀ b b' L₁ * (passageBlock ((glueCarrier M L₀ b b' L₁).pass true) (refC M) (refC M) * X) :=
    fun X => by rw [← Matrix.mul_assoc, hom, Matrix.mul_assoc]
  have b3' : ∀ {Y' Z : Type} [Fintype Y'] [DecidableEq Y'] [Fintype Z] (W : Matrix JJ Y' ℂ)
      (X : Matrix ((strType q (L₀ ++ [b]) × Y') × strType q (b' :: L₁)) Z ℂ),
      passageBlock ((glueCarrier M L₀ b b' L₁).pass true) (refC M) (refC M) *
        (((refBlock M (L₀ ++ [b]) ⊗ₖ W) ⊗ₖ refBlock M (b' :: L₁)) * X) =
      ((refBlock M (L₀ ++ [b]) ⊗ₖ (blockAA M * W)) ⊗ₖ refBlock M (b' :: L₁)) * X :=
    fun W X => by rw [← Matrix.mul_assoc, b3]
  have lhs : stripCap M (L₀ ++ [b]) (b' :: L₁) * (stripGluing M L₀ b false [] ⊗ₖ stripGluingFirst M b' L₁) =
      thetaContract (q := q) L₀ b b' L₁ *
        (((refBlock M (L₀ ++ [b]) ⊗ₖ middleCut M) ⊗ₖ refBlock M (b' :: L₁)) * regroupSix) := by
    rw [stripCap, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, h1, h2, e1, e2, mul_kronecker_mul,
      ← Matrix.mul_assoc (capApp _ _), hcap]
    simp only [Matrix.mul_assoc]
    rw [regroupSix_kron, hmid', hom', b3', middleCut, Matrix.mul_assoc]
  have rhs : ((refBlock M (L₀ ++ [b]) ⊗ₖ blockAA M) ⊗ₖ refBlock M (b' :: L₁)) *
      ((((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleCut M) ⊗ₖ
        (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) * regroupSix (A := strType q (L₀ ++ [b]))
          (B := JJ) (C := strType q [false]) (E := strType q [true]) (F := JJ) (G := strType q (b' :: L₁))) =
      ((refBlock M (L₀ ++ [b]) ⊗ₖ middleCut M) ⊗ₖ refBlock M (b' :: L₁)) * regroupSix := by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      blockAA_middleCut]
  rw [lhs, e3, Matrix.mul_assoc, rhs]

end Corner

end Strip

end SymPlGH.Paper.Section15Steps
