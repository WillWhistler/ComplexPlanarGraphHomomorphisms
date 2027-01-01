module

public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.LetterProduct
public import SymPlGH.Evaluation.Odd.Chains.SHostSquares

@[expose] public section

attribute [local simp] Function.swap

/-!
# The S-host passage of the opened host through the opened fine algebra (Section 15)

Section 15 (the passage `c^S:= (I ⊗ S)(R_L ⊗ I)` of `D_L` through `Z_R` is an
actual unitary natural for the product, unit and adjoints of `Z_R`, with both unit flips; the product of `Z_R` in the
chart `G_L` is `(μ_(D_L) ⊗ μ_(A_R))(I ⊗ T^* ⊗ I)`, and the product naturality of `c^S` reduces to
`(I ⊗ S)(R_L ⊗ I)(I ⊗ T^*) = (T^* ⊗ I)(I ⊗ R_L)(S ⊗ I)`).

On a slot resolution at a passing component, for carriers `P = D_L` and `Q = A_R` with COPY products
and units, and natural matrices `r = R_L`, `s = S`, `u = T^*`:

* `SHostMatrixLaws`: the matrix laws of Step 2: `r` and `s` unitary, natural for the products and
  units of the strands they pass and of their passing strand, and the braid of `r`, `s`, `u`;
* `SHostPasses`: the component passes every carrier word on which the squares are read;
* `shostPassage`: the opened passage `φ (I ⊗ F(s))(F(r) ⊗ I) φ⁻¹` of `calA = F(D_L)` through
  `F(D_L ⊗ A_R)`, with `φ` the tensor comparison of `D_L ⊗ A_R`;
* `shostPassage_mulNatural`, `shostPassage_unitFlip`: its squares for the product and unit of `calA`;
* `shostPassage_throughMul`, `shostPassage_throughUnit`: its squares for the product and unit of
  `Z = F(Z_R)`, given that these read as `(μ_(calA) ⊗ μ_(F(A_R)))(I ⊗ F(u) ⊗ I)` and `η ⊗ η`
  through `φ`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The matrix laws of the S-host** (for Lemma 15.16), for the products
`μD`, `μA`, the units `uD`, `uA`, the self-passage `r = R_L` of `D_L`, the four-cycle
`s = S : D_L ⊗ A_R → A_R ⊗ D_L` and `u = T^* : A_R ⊗ D_L → D_L ⊗ A_R`. -/
structure SHostMatrixLaws (μD : Matrix X (X × X) ℂ) (μA : Matrix Y (Y × Y) ℂ)
    (uD : Matrix X Unit ℂ) (uA : Matrix Y Unit ℂ) (r : Matrix (X × X) (X × X) ℂ)
    (s : Matrix (Y × X) (X × Y) ℂ) (u : Matrix (X × Y) (Y × X) ℂ) : Prop where
  r_iso : rᴴ * r = 1
  r_coiso : r * rᴴ = 1
  s_iso : sᴴ * s = 1
  s_coiso : s * sᴴ = 1
  r_mul : r * (μD ⊗ₖ (1 : Matrix X X ℂ)) =
    ((1 : Matrix X X ℂ) ⊗ₖ μD) * (Carrier.assocMat X X X)ᴴ * (r ⊗ₖ (1 : Matrix X X ℂ)) *
      Carrier.assocMat X X X * ((1 : Matrix X X ℂ) ⊗ₖ r) * (Carrier.assocMat X X X)ᴴ
  r_through : r * ((1 : Matrix X X ℂ) ⊗ₖ μD) =
    (μD ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat X X X * ((1 : Matrix X X ℂ) ⊗ₖ r) *
      (Carrier.assocMat X X X)ᴴ * (r ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat X X X
  s_mul : s * (μD ⊗ₖ (1 : Matrix Y Y ℂ)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ μD) * (Carrier.assocMat Y X X)ᴴ * (s ⊗ₖ (1 : Matrix X X ℂ)) *
      Carrier.assocMat X Y X * ((1 : Matrix X X ℂ) ⊗ₖ s) * (Carrier.assocMat X X Y)ᴴ
  s_through : s * ((1 : Matrix X X ℂ) ⊗ₖ μA) =
    (μA ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y Y X * ((1 : Matrix Y Y ℂ) ⊗ₖ s) *
      (Carrier.assocMat Y X Y)ᴴ * (s ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat X Y Y
  r_unit : r * ((uD ⊗ₖ (1 : Matrix X X ℂ)) * (Carrier.leftUnitorMat X)ᴴ) =
    ((1 : Matrix X X ℂ) ⊗ₖ uD) * (Carrier.rightUnitorMat X)ᴴ
  r_unitThrough : r * (((1 : Matrix X X ℂ) ⊗ₖ uD) * (Carrier.rightUnitorMat X)ᴴ) =
    (uD ⊗ₖ (1 : Matrix X X ℂ)) * (Carrier.leftUnitorMat X)ᴴ
  s_unit : s * ((uD ⊗ₖ (1 : Matrix Y Y ℂ)) * (Carrier.leftUnitorMat Y)ᴴ) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ uD) * (Carrier.rightUnitorMat Y)ᴴ
  s_unitThrough : s * (((1 : Matrix X X ℂ) ⊗ₖ uA) * (Carrier.rightUnitorMat X)ᴴ) =
    (uA ⊗ₖ (1 : Matrix X X ℂ)) * (Carrier.leftUnitorMat X)ᴴ
  braid : ((1 : Matrix X X ℂ) ⊗ₖ s) * (Carrier.assocMat X X Y)ᴴ * (r ⊗ₖ (1 : Matrix Y Y ℂ)) *
      Carrier.assocMat X X Y * ((1 : Matrix X X ℂ) ⊗ₖ u) =
    (Carrier.assocMat X Y X)ᴴ * (u ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y X X *
      ((1 : Matrix Y Y ℂ) ⊗ₖ r) * (Carrier.assocMat Y X X)ᴴ * (s ⊗ₖ (1 : Matrix X X ℂ)) *
      Carrier.assocMat X Y X

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r₀ : ℕ} {V : Matrix (Fin k) (Fin r₀) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- **The component passes the carrier words of the S-host squares.** -/
structure SHostPasses (P : F.Carrier X) (Q : F.Carrier Y) : Prop where
  pP : CPass R V P
  pQ : CPass R V Q
  pPQ : CPass R V (P.tensor Q)
  pQP : CPass R V (Q.tensor P)
  pPP : CPass R V (P.tensor P)
  pQQ : CPass R V (Q.tensor Q)
  pP_PP : CPass R V (P.tensor (P.tensor P))
  pPP_P : CPass R V ((P.tensor P).tensor P)
  pP_PQ : CPass R V (P.tensor (P.tensor Q))
  pPP_Q : CPass R V ((P.tensor P).tensor Q)
  pP_QP : CPass R V (P.tensor (Q.tensor P))
  pPQ_P : CPass R V ((P.tensor Q).tensor P)
  pQ_PP : CPass R V (Q.tensor (P.tensor P))
  pQP_P : CPass R V ((Q.tensor P).tensor P)
  pP_QQ : CPass R V (P.tensor (Q.tensor Q))
  pPQ_Q : CPass R V ((P.tensor Q).tensor Q)
  pQ_PQ : CPass R V (Q.tensor (P.tensor Q))
  pQP_Q : CPass R V ((Q.tensor P).tensor Q)
  pQ_QP : CPass R V (Q.tensor (Q.tensor P))
  pQQ_P : CPass R V ((Q.tensor Q).tensor P)
  pU : CPass R V (Carrier.unitC F)
  pUP : CPass R V ((Carrier.unitC F).tensor P)
  pPU : CPass R V (P.tensor (Carrier.unitC F))
  pUQ : CPass R V ((Carrier.unitC F).tensor Q)
  pQU : CPass R V (Q.tensor (Carrier.unitC F))

variable {R hV hp}

variable {P : F.Carrier X} {Q : F.Carrier Y} {μD : Matrix X (X × X) ℂ} {μA : Matrix Y (Y × Y) ℂ}
  {uD : Matrix X Unit ℂ} {uA : Matrix Y Unit ℂ} {r : Matrix (X × X) (X × X) ℂ}
  {s : Matrix (Y × X) (X × Y) ℂ} {u : Matrix (X × Y) (Y × X) ℂ}
  (hμD : Carrier.Hom (P.tensor P) P μD) (hμA : Carrier.Hom (Q.tensor Q) Q μA)
  (huD : Carrier.Hom (Carrier.unitC F) P uD) (huA : Carrier.Hom (Carrier.unitC F) Q uA)
  (hr : Carrier.Hom (P.tensor P) (P.tensor P) r) (hs : Carrier.Hom (P.tensor Q) (Q.tensor P) s)
  (hu : Carrier.Hom (Q.tensor P) (P.tensor Q) u)
  (L : SHostMatrixLaws μD μA uD uA r s u) (π : SHostPasses R (V := V) P Q)

/-- The opened self-passage `F(r)` of `F(D_L)`. -/
def shostR : Passage (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (FO R hV hp P π.pP)
    (FO R hV hp P π.pP) :=
  tensorOpenedPassage R hV hp hr L.r_iso L.r_coiso π.pP π.pP π.pPP π.pPP

/-- The opened four-cycle `F(s)` of `F(D_L)` through `F(A_R)`. -/
def shostS : Passage (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (FO R hV hp P π.pP)
    (FO R hV hp Q π.pQ) :=
  tensorOpenedPassage R hV hp hs L.s_iso L.s_coiso π.pP π.pQ π.pPQ π.pQP

/-- **The opened S-host passage** `φ (I ⊗ F(s))(F(r) ⊗ I) φ⁻¹` of `F(D_L)` through `F(D_L ⊗ A_R)`. -/
def shostPassage : Passage (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
    (FO R hV hp P π.pP) (FO R hV hp (P.tensor Q) π.pPQ) :=
  conjPassage (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ) rfl
    (hostPassage (shostR hr L π) (shostS hs L π))

/-- The S-host passage is the host passage of the opened tensor algebras conjugated by the tensor
    comparison. -/
theorem shostPassage_map : (shostPassage hr hs L π).map =
    conjPass (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ)
      (hostPass (tensorOpened R hV hp hr π.pP π.pP π.pPP π.pP π.pP π.pPP)
        (tensorOpened R hV hp hs π.pP π.pQ π.pPQ π.pQ π.pP π.pQP)) := rfl

/-- The opened product `Φ F(μ)` of a carrier. -/
abbrev openedCarrierProd {Z : Type} [Fintype Z] [DecidableEq Z] (S : F.Carrier Z) {μ : Matrix Z (Z × Z) ℂ}
    (hμ : Carrier.Hom (S.tensor S) S μ) (pS : CPass R V S) (pSS : CPass R V (S.tensor S)) :
    FO R hV hp S pS ⊗ FO R hV hp S pS ⟶ FO R hV hp S pS :=
  (carrierTensorIso R S S hV hp pS pS pSS).hom ≫ carrierHom R hV hp hμ pSS pS

/-- **The S-host passage is natural for the product of `calA`.** -/
theorem shostPassage_mulNatural :
    (openedCarrierProd P hμD π.pP π.pPP ▷ FO R hV hp (P.tensor Q) π.pPQ) ≫ (shostPassage hr hs L π).map =
      (α_ (FO R hV hp P π.pP) (FO R hV hp P π.pP) (FO R hV hp (P.tensor Q) π.pPQ)).hom ≫
        (FO R hV hp P π.pP ◁ (shostPassage hr hs L π).map) ≫
        (α_ (FO R hV hp P π.pP) (FO R hV hp (P.tensor Q) π.pPQ) (FO R hV hp P π.pP)).inv ≫
        ((shostPassage hr hs L π).map ▷ FO R hV hp P π.pP) ≫
        (α_ (FO R hV hp (P.tensor Q) π.pPQ) (FO R hV hp P π.pP) (FO R hV hp P π.pP)).hom ≫
        (FO R hV hp (P.tensor Q) π.pPQ ◁ openedCarrierProd P hμD π.pP π.pPP) := by
  rw [shostPassage_map]
  exact conjPass_mulNatural (mD := openedCarrierProd P hμD π.pP π.pPP) _ _
    (hostPass_mulNatural _ _ _
      (tensorOpened_mulNatural hμD hr π.pP π.pP π.pPP π.pPP π.pPP π.pP_PP π.pPP_P π.pP_PP π.pPP_P
        π.pP_PP π.pPP_P L.r_mul)
      (tensorOpened_mulNatural hμD hs π.pP π.pQ π.pPQ π.pQP π.pPP π.pP_PQ π.pPP_Q π.pP_QP π.pPQ_P
        π.pQ_PP π.pQP_P L.s_mul))

/-- **The S-host passage is natural for a product of `F(D_L ⊗ A_R)`** that reads, through the tensor
comparison `φ`, as `(μ_(calA) ⊗ μ_(F(A_R)))(I ⊗ F(u) ⊗ I)`. -/
theorem shostPassage_throughMul
    (mZ : FO R hV hp (P.tensor Q) π.pPQ ⊗ FO R hV hp (P.tensor Q) π.pPQ ⟶ FO R hV hp (P.tensor Q) π.pPQ)
    (hZ : mZ = ((carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv ▷ FO R hV hp (P.tensor Q) π.pPQ) ≫
      ((FO R hV hp P π.pP ⊗ FO R hV hp Q π.pQ) ◁ (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv) ≫
      hostProd (openedCarrierProd P hμD π.pP π.pPP) (openedCarrierProd Q hμA π.pQ π.pQQ)
        (tensorOpened R hV hp hu π.pQ π.pP π.pQP π.pP π.pQ π.pPQ) ≫
      (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom) :
    (FO R hV hp P π.pP ◁ mZ) ≫ (shostPassage hr hs L π).map =
      (α_ (FO R hV hp P π.pP) (FO R hV hp (P.tensor Q) π.pPQ) (FO R hV hp (P.tensor Q) π.pPQ)).inv ≫
        ((shostPassage hr hs L π).map ▷ FO R hV hp (P.tensor Q) π.pPQ) ≫
        (α_ (FO R hV hp (P.tensor Q) π.pPQ) (FO R hV hp P π.pP) (FO R hV hp (P.tensor Q) π.pPQ)).hom ≫
        (FO R hV hp (P.tensor Q) π.pPQ ◁ (shostPassage hr hs L π).map) ≫
        (α_ (FO R hV hp (P.tensor Q) π.pPQ) (FO R hV hp (P.tensor Q) π.pPQ) (FO R hV hp P π.pP)).inv ≫
        (mZ ▷ FO R hV hp P π.pP) := by
  rw [hZ, shostPassage_map]
  exact conjPass_throughMul _ _ _
    (hostPass_throughMul _ _ _ _ _
      (tensorOpened_throughMul hμD hr π.pP π.pP π.pPP π.pPP π.pPP π.pP_PP π.pPP_P π.pP_PP π.pPP_P
        π.pP_PP π.pPP_P L.r_through)
      (tensorOpened_throughMul hμA hs π.pP π.pQ π.pPQ π.pQP π.pQQ π.pP_QQ π.pPQ_Q π.pQ_PQ π.pQP_Q
        π.pQ_QP π.pQQ_P L.s_through)
      (tensorOpened_braid hr hs hu π.pP π.pQ π.pPQ π.pQP π.pPP π.pP_PQ π.pPP_Q π.pP_QP π.pPQ_P
        π.pQ_PP π.pQP_P L.braid))

/-- The opened unit `U F(v)` of a carrier, with the unit comparison `U : 1 ≅ F(ℂ)`. -/
abbrev openedUnitOf (pU : CPass R V (Carrier.unitC F)) {Z : Type} [Fintype Z] [DecidableEq Z]
    (S : F.Carrier Z) {v : Matrix Z Unit ℂ} (hv : Carrier.Hom (Carrier.unitC F) S v)
    (pS : CPass R V S) : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ FO R hV hp S pS :=
  (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pS

section Units


/-- **The S-host passage has the unit flip of `calA`.** -/
theorem shostPassage_unitFlip :
    (λ_ (FO R hV hp (P.tensor Q) π.pPQ)).inv ≫
        (openedUnitOf π.pU P huD π.pP ▷ FO R hV hp (P.tensor Q) π.pPQ) ≫ (shostPassage hr hs L π).map =
      (ρ_ (FO R hV hp (P.tensor Q) π.pPQ)).inv ≫
        (FO R hV hp (P.tensor Q) π.pPQ ◁ openedUnitOf π.pU P huD π.pP) := by
  rw [shostPassage_map]
  exact conjPass_unitFlip (uD := openedUnitOf π.pU P huD π.pP) _ _
    (hostPass_unitFlip _ _ _
      (tensorOpened_unitFlip π.pU huD hr π.pP π.pP π.pPP π.pPP π.pUP π.pPU L.r_unit)
      (tensorOpened_unitFlip π.pU huD hs π.pP π.pQ π.pPQ π.pQP π.pUQ π.pQU L.s_unit))

/-- **The S-host passage passes a unit of `F(D_L ⊗ A_R)`** that reads through `φ` as `η ⊗ η`. -/
theorem shostPassage_throughUnit (uZ : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ FO R hV hp (P.tensor Q) π.pPQ)
    (hZ : uZ = hostUnit (openedUnitOf π.pU P huD π.pP) (openedUnitOf π.pU Q huA π.pQ) ≫
      (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom) :
    (ρ_ (FO R hV hp P π.pP)).inv ≫ (FO R hV hp P π.pP ◁ uZ) ≫ (shostPassage hr hs L π).map =
      (λ_ (FO R hV hp P π.pP)).inv ≫ (uZ ▷ FO R hV hp P π.pP) := by
  rw [hZ, shostPassage_map]
  exact conjPass_throughUnit _ _ _
    (hostPass_throughUnit _ _ _ _
      (tensorOpened_throughUnit π.pU huD hr π.pP π.pP π.pPP π.pPP π.pUP π.pPU
        L.r_unitThrough)
      (tensorOpened_throughUnit π.pU huA hs π.pP π.pQ π.pPQ π.pQP π.pUP π.pPU
        L.s_unitThrough))

end Units

section Chart


/-- **The chart product read through the tensor comparisons** (Section 15): the opened product
`(μ_D ⊗ μ_A)(I ⊗ F(u) ⊗ I)`
on `F(D_L) ⊗ F(A_R)`, followed by `φ`, is `(φ ⊗ φ) Φ F(m)` with `m` the matrix composite. -/
theorem hostProd_comp_tensorIso (pPP_QQ : CPass R V ((P.tensor P).tensor (Q.tensor Q)))
    (pP_PQQ : CPass R V (P.tensor (P.tensor (Q.tensor Q))))
    (pP_QPQ : CPass R V (P.tensor (Q.tensor (P.tensor Q))))
    (pPQ_PQ : CPass R V ((P.tensor Q).tensor (P.tensor Q)))
    (pP_PQ_Q : CPass R V (P.tensor ((P.tensor Q).tensor Q)))
    (pP_QP_Q : CPass R V (P.tensor ((Q.tensor P).tensor Q))) :
    hostProd (openedCarrierProd P hμD π.pP π.pPP) (openedCarrierProd Q hμA π.pQ π.pQQ)
        (tensorOpened R hV hp hu π.pQ π.pP π.pQP π.pP π.pQ π.pPQ) ≫
        (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom =
      ((FO R hV hp P π.pP ⊗ FO R hV hp Q π.pQ) ◁ (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom) ≫
        tripleL R hV hp P Q (P.tensor Q) π.pP π.pQ π.pPQ π.pPQ pPQ_PQ ≫
        carrierHom R hV hp (((((((Carrier.Hom.assoc P Q (P.tensor Q)).adjoint.comp
          ((Carrier.Hom.id P).kron (Carrier.Hom.assoc Q P Q))).comp
          ((Carrier.Hom.id P).kron (hu.kron (Carrier.Hom.id Q)))).comp
          ((Carrier.Hom.id P).kron (Carrier.Hom.assoc P Q Q).adjoint)).comp
          (Carrier.Hom.assoc P P (Q.tensor Q))).comp ((Carrier.Hom.id (P.tensor P)).kron hμA)).comp
          (hμD.kron (Carrier.Hom.id Q))) pPQ_PQ π.pPQ := by
  have h1 := push_mulLeft (hV := hV) (hp := hp) Q hμD π.pP π.pP π.pPP π.pP π.pQ π.pPP_Q π.pPQ
  have h2 := push_mulRight (hV := hV) (hp := hp) (P.tensor P) hμA π.pPP π.pQ π.pQ π.pQQ π.pQ pPP_QQ π.pPP_Q
  have h3 := push_assocInv (hV := hV) (hp := hp) P P (Q.tensor Q) π.pP π.pP π.pQQ π.pPP π.pP_QQ pPP_QQ pP_PQQ
  have h4 := push_assoc (hV := hV) (hp := hp) P Q Q π.pP π.pQ π.pQ π.pPQ π.pQQ π.pPQ_Q π.pP_QQ
  have h5 := push_whiskerRight (hV := hV) (hp := hp) Q hu π.pQ π.pP π.pQP π.pP π.pQ π.pPQ π.pQ π.pQP_Q π.pPQ_Q
  have h6 := push_assocInv (hV := hV) (hp := hp) Q P Q π.pQ π.pP π.pQ π.pQP π.pPQ π.pQP_Q π.pQ_PQ
  have h7 := push_assoc (hV := hV) (hp := hp) P Q (P.tensor Q) π.pP π.pQ π.pPQ π.pPQ π.pQ_PQ pPQ_PQ pP_QPQ
  unfold tripleL tripleR at *
  have h4' := congrArg (FO R hV hp P π.pP ◁ ·) h4
  have h5' := congrArg (FO R hV hp P π.pP ◁ ·) h5
  have h6' := congrArg (FO R hV hp P π.pP ◁ ·) h6
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h4' h5' h6'
  unfold hostProd openedCarrierProd
  simp only [Category.assoc]
  rw [h1]
  simp only [Category.assoc]
  rw [MonoidalCategory.whisker_exchange_assoc, reassoc_of% h2]
  rw [← MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.associator_inv_naturality_right_assoc, reassoc_of% h3]
  rw [reassoc_of% h4', reassoc_of% h5', reassoc_of% h6']
  rw [reassoc_of% (nat_right (hV := hV) (hp := hp) P _ π.pP _ _ pP_PQ_Q pP_PQQ),
    reassoc_of% (nat_right (hV := hV) (hp := hp) P _ π.pP _ _ pP_QP_Q pP_PQ_Q),
    reassoc_of% (nat_right (hV := hV) (hp := hp) P _ π.pP _ _ pP_QPQ pP_QP_Q),
    ← MonoidalCategory.associator_naturality_right_assoc, reassoc_of% h7]
  simp only [carrierHom_comp]
  congr 3
  apply carrierHom_congr
  simp only [Matrix.mul_assoc]


/-- **The product of `F(D_L ⊗ A_R)` is the chart product read through `φ`** (Section 15), for a
product `μZ` of `D_L ⊗ A_R` equal to the matrix of `(μ_D ⊗ μ_A)(I ⊗ u ⊗ I)`. -/
theorem letterMul_eq_hostProd {μZ : Matrix (X × Y) ((X × Y) × (X × Y)) ℂ} {uZ : Matrix (X × Y) Unit ℂ}
    (hSZ : SpecialDaggerFrobeniusMatrix μZ uZ 1)
    (hμZ : Carrier.Hom ((P.tensor Q).tensor (P.tensor Q)) (P.tensor Q) μZ)
    (huZ : Carrier.Hom (Carrier.unitC F) (P.tensor Q) uZ)
    (pPP_QQ : CPass R V ((P.tensor P).tensor (Q.tensor Q)))
    (pP_PQQ : CPass R V (P.tensor (P.tensor (Q.tensor Q))))
    (pP_QPQ : CPass R V (P.tensor (Q.tensor (P.tensor Q))))
    (pPQ_PQ : CPass R V ((P.tensor Q).tensor (P.tensor Q)))
    (pP_PQ_Q : CPass R V (P.tensor ((P.tensor Q).tensor Q)))
    (pP_QP_Q : CPass R V (P.tensor ((Q.tensor P).tensor Q)))
    (hchain : μZ = (μD ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ μA) *
      Carrier.assocMat X X (Y × Y) * ((1 : Matrix X X ℂ) ⊗ₖ (Carrier.assocMat X Y Y)ᴴ) *
      ((1 : Matrix X X ℂ) ⊗ₖ (u ⊗ₖ (1 : Matrix Y Y ℂ))) *
      ((1 : Matrix X X ℂ) ⊗ₖ Carrier.assocMat Y X Y) * (Carrier.assocMat X Y (X × Y))ᴴ) :
    (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).mul =
      ((carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv ▷ FO R hV hp (P.tensor Q) π.pPQ) ≫
      ((FO R hV hp P π.pP ⊗ FO R hV hp Q π.pQ) ◁ (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv) ≫
      hostProd (openedCarrierProd P hμD π.pP π.pPP) (openedCarrierProd Q hμA π.pQ π.pQQ)
        (tensorOpened R hV hp hu π.pQ π.pP π.pQP π.pP π.pQ π.pPQ) ≫
      (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom := by
  rw [letterMul_eq R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ pPQ_PQ,
    hostProd_comp_tensorIso hμD hμA hu π pPP_QQ pP_PQQ pP_QPQ pPQ_PQ pP_PQ_Q pP_QP_Q]
  unfold tripleL
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp]
  congr 1
  apply carrierHom_congr
  rw [hchain]
  simp only [Matrix.mul_assoc]


/-- **The unit of `F(D_L ⊗ A_R)` is `η ⊗ η` read through `φ`**, for a unit `uZ` of `D_L ⊗ A_R` equal
to the matrix of `uD ⊗ uA`. -/
theorem letterUnit_eq_hostUnit {μZ : Matrix (X × Y) ((X × Y) × (X × Y)) ℂ} {uZ : Matrix (X × Y) Unit ℂ}
    (hSZ : SpecialDaggerFrobeniusMatrix μZ uZ 1)
    (hμZ : Carrier.Hom ((P.tensor Q).tensor (P.tensor Q)) (P.tensor Q) μZ)
    (huZ : Carrier.Hom (Carrier.unitC F) (P.tensor Q) uZ)
    (huchain : uZ = ((1 : Matrix X X ℂ) ⊗ₖ uA) * (Carrier.rightUnitorMat X)ᴴ * uD) :
    (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).unit =
      hostUnit (openedUnitOf π.pU P huD π.pP) (openedUnitOf π.pU Q huA π.pQ) ≫
        (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom := by
  have hr := carrierTensorIso_rightUnit' R hV hp P π.pU π.pP π.pPU
  have hr' : (FO R hV hp P π.pP ◁ (unitCarrierIso R hV hp π.pU).hom) ≫
      (carrierTensorIso R P (Carrier.unitC F) hV hp π.pP π.pU π.pPU).hom =
      (ρ_ (FO R hV hp P π.pP)).hom ≫
        carrierHom R hV hp (Carrier.hom_rightUnitor P).adjoint π.pP π.pPU := by
    rw [← hr, Iso.hom_inv_id_assoc]
  rw [letterUnit_eq R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ π.pU]
  unfold hostUnit openedUnitOf
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [nat_right P huA π.pP π.pU π.pQ π.pPU π.pPQ, reassoc_of% hr',
    MonoidalCategory.rightUnitor_naturality_assoc, MonoidalCategory.rightUnitor_naturality_assoc,
    ← MonoidalCategory.unitors_equal, Iso.inv_hom_id_assoc]
  simp only [carrierHom_comp]
  congr 1
  apply carrierHom_congr
  rw [huchain]

end Chart

section Host

variable (hSD : SpecialDaggerFrobeniusMatrix μD uD 1) {μZ : Matrix (X × Y) ((X × Y) × (X × Y)) ℂ}
  {uZ : Matrix (X × Y) Unit ℂ} (hSZ : SpecialDaggerFrobeniusMatrix μZ uZ 1)
  (hμZ : Carrier.Hom ((P.tensor Q).tensor (P.tensor Q)) (P.tensor Q) μZ)
  (huZ : Carrier.Hom (Carrier.unitC F) (P.tensor Q) uZ)

/-- **The host data of the S-host** (Section 15): `Z = F(D_L ⊗ A_R)` and
`calA = F(D_L)` as opened letters, the passage `c = (φ (I ⊗ F(s))(F(r) ⊗ I) φ⁻¹)^*`, and the given
isometry `s` of `E = M Mᵛ` onto `pZ` and splitting `k` of `p calA`. The product and unit of `Z` are
those of the chart, read through `φ` (`hZmul`, `hZunit`). -/
def shostHost (A : EndAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))
    (hZmul : (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).mul =
      ((carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv ▷ FO R hV hp (P.tensor Q) π.pPQ) ≫
      ((FO R hV hp P π.pP ⊗ FO R hV hp Q π.pQ) ◁ (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv) ≫
      hostProd (openedCarrierProd P hμD π.pP π.pPP) (openedCarrierProd Q hμA π.pQ π.pQQ)
        (tensorOpened R hV hp hu π.pQ π.pP π.pQP π.pP π.pQ π.pPQ) ≫
      (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom)
    (hZunit : (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).unit =
      hostUnit (openedUnitOf π.pU P huD π.pP) (openedUnitOf π.pU Q huA π.pQ) ≫
        (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom)
    (p : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)))
    (hpZ : UnitCommutes p (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).obj)
    (hpA : UnitCommutes p (letterAlg R P hSD hV hp hμD huD π.pP).obj)
    (s : A.M ⊗ A.Md ⟶ (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).obj)
    (sr : s ≫ BimCat.adj s = 𝟙 _)
    (srange : BimCat.adj s ≫ s = unitLeft p (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).obj)
    (smul : (s ▷ (A.M ⊗ A.Md)) ≫ ((letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).obj ◁ s) ≫
      (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).mul = A.mul ≫ s)
    (sunit : (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).unit ≫ BimCat.adj s = A.unit)
    (E : BimCat (cornerRefFrobenius hV)) (k : E ⟶ (letterAlg R P hSD hV hp hμD huD π.pP).obj)
    (kiso : k ≫ BimCat.adj k = 𝟙 E)
    (krange : BimCat.adj k ≫ k = unitLeft p (letterAlg R P hSD hV hp hμD huD π.pP).obj) :
    ShoreHost A :=
  ShoreHost.ofPassage (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ)
    (letterAlg R P hSD hV hp hμD huD π.pP) p hpZ hpA s sr srange smul sunit
    (shostPassage hr hs L π)
    (by
      unfold Passage.MulNatural
      rw [letterMul_eq R P hSD hV hp hμD huD π.pP π.pPP]
      exact shostPassage_mulNatural hμD hr hs L π)
    (by
      unfold Passage.UnitFlip
      rw [letterUnit_eq R P hSD hV hp hμD huD π.pP π.pU]
      exact shostPassage_unitFlip huD hr hs L π)
    (by
      unfold Passage.ThroughMul
      exact shostPassage_throughMul hμD hμA hr hs hu L π _ hZmul)
    (by
      unfold Passage.ThroughUnit
      exact shostPassage_throughUnit huD huA hr hs L π _ hZunit)
    E k kiso krange

end Host

end SymPlGH.Evaluation.Odd.Fine
