module

public import SymPlGH.Paper.Section15StepsSingleLiftsStatements

/-!
# Section 15.11, Lemma 15.55 (10k): single wires and the lifts of grade zero, the statement

A **fine string** is a string of legs and of lifts of single wires, at any places; it is read through its
**realisation**, the product of the realisations of its lifts and of the identities of its legs, a map into a
string of legs (`fineLegs`). Its lifts are recorded by their realisations, and the fine string is the range of
the realised projection `J_F` (`fineProj`), the projections `ν⁻¹ ρ ρ^*` of its lifts and the identities of its legs
joined by the concatenation over `𝒩`. A map between fine strings is realisable if the map between the strings of
legs that it becomes between the realisations is realisable. The lift of an object of grade zero passes a fine
string letter by letter; between the realisations this passage is the passage through the string of legs.

* `FineComp`, `FineComp.legs`, `FineComp.proj`, `FineComp.Lawful`, `fineLegs`, `fineProj`.
* `realisedPair`, `realisedWireCross`, `realisedLegPass`, `realisedProduct`: the realisation of two lifts side by
  side, and the passages of single wires through one another and through a string of legs, and the lifted product,
  between the realisations.
* `gradeZeroFine_statement` (Lemma 15.55, (10k)): (K1)–(K6).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool)

/-- **A component of a fine string**: a leg (`V` for `true`, `Vᵛ` for `false`), or the lift of a single wire of
the side `b` at a place `c'`, with a realisation `ρ` into `𝒩 ⊗ Vᵛ V Vᵛ V` and `ρ^* ρ = ν`. -/
inductive FineComp : Type 1
  | leg (b : Bool)
  | wire (b : Bool) (pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ)
      (FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T))
      (Pw : LiftedString (FP := FP') [(b, false)])
      (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (ν : ℝ)

variable {M d sort}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fo" => shoreFamily M

/-- The string of legs of a component: the leg itself, or `Vᵛ V Vᵛ V` for a lift. -/
def FineComp.legs : FineComp M d sort → List Bool
  | .leg b => [b]
  | .wire _ _ _ _ _ _ => realPow 1

/-- The realised projection of a component: `1` on a leg, `ν⁻¹ ρ ρ^*` for a lift. -/
def FineComp.proj : (c : FineComp M d sort) → Matrix (G × strType q c.legs) (G × strType q c.legs) ℂ
  | .leg _ => 1
  | .wire _ _ _ _ ρ ν => ((ν : ℂ)⁻¹) • (ρ * ρᴴ)

/-- A component is **lawful**: a lift is at a place, and its realisation carries its lifted unit to a positive
multiple of the realised unit cut by its range (Lemma 15.46). -/
def FineComp.Lawful : FineComp M d sort → Prop
  | .leg _ => True
  | .wire _ pc' _ Pw ρ ν => IsPlace M sort pc' ∧ IsUnitRealisation Pw (fun _ => 1) 1 ρ ν

/-- **The string of legs of a fine string**: the strings of legs of its components, one after the other. -/
def fineLegs : List (FineComp M d sort) → List Bool
  | [] => []
  | c :: F => c.legs ++ fineLegs F

/-- **The realised projection `J_F` of a fine string**: those of its components, joined by the concatenation
over `𝒩`. -/
def fineProj : (F : List (FineComp M d sort)) → Matrix (G × strType q (fineLegs F)) (G × strType q (fineLegs F)) ℂ
  | [] => 1
  | c :: F => strConcat (shoreKindCharts M) sort c.legs (fineLegs F) * (c.proj ⊗ₖ fineProj F) *
      (strConcat (shoreKindCharts M) sort c.legs (fineLegs F))ᴴ

/-- A fine string all of whose components are lawful. -/
def FineLawful (F : List (FineComp M d sort)) : Prop := ∀ c ∈ F, c.Lawful

/-! ### Maps between the realisations -/

/-- **The realisation of two lifts side by side**, `P ⊗_𝒩 Q → 𝒩 ⊗ T_P T_Q`: the concatenation after `ρ_P ⊗ ρ_Q`. -/
def realisedPair {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] {T₁ T₂ : List Bool}
    (ρ₁ : Matrix (G × strType q T₁) L₁ ℂ) (ρ₂ : Matrix (G × strType q T₂) L₂ ℂ) :
    Matrix (G × strType q (T₁ ++ T₂)) (L₁ × L₂) ℂ :=
  strConcat (shoreKindCharts M) sort T₁ T₂ * (ρ₁ ⊗ₖ ρ₂)

/-- **The passage `c_{P,Q}` between the realisations**, from `𝒩 ⊗ T_P T_Q` to `𝒩 ⊗ T_Q T_P`. -/
def realisedWireCross {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (ρ₁ : Matrix (G × strType q (realPow 1)) L₁ ℂ) (ρ₂ : Matrix (G × strType q (realPow 1)) L₂ ℂ)
    (c : Matrix (L₂ × L₁) (L₁ × L₂) ℂ) :
    Matrix (G × strType q (realPow 1 ++ realPow 1)) (G × strType q (realPow 1 ++ realPow 1)) ℂ :=
  realisedPair ρ₂ ρ₁ * c * (realisedPair ρ₁ ρ₂)ᴴ

/-- **The passage `R_{P,T}` of a lift through a string of legs between the realisations**, from
`𝒩 ⊗ T_P T` to `𝒩 ⊗ T T_P`. -/
def realisedLegPass {L₁ : Type} [Fintype L₁] [DecidableEq L₁] (T : List Bool)
    (ρ : Matrix (G × strType q (realPow 1)) L₁ ℂ) (R : Matrix ((G × strType q T) × L₁) (L₁ × (G × strType q T)) ℂ) :
    Matrix (G × strType q (T ++ realPow 1)) (G × strType q (realPow 1 ++ T)) ℂ :=
  strConcat (shoreKindCharts M) sort T (realPow 1) * ((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ ρ) * R *
    (ρ ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ))ᴴ * (strConcat (shoreKindCharts M) sort (realPow 1) T)ᴴ

/-- **The lifted product `μ^♮` between the realisations**, from `𝒩 ⊗ T_P T_P` to `𝒩 ⊗ T_P`, read through the
identification `U` of the lift of the string of two letters with `P ⊗_𝒩 P`. -/
def realisedProduct {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (ρ : Matrix (G × strType q (realPow 1)) L₁ ℂ) (U : Matrix (L₁ × L₁) L₂ ℂ) (μl : Matrix L₁ L₂ ℂ) :
    Matrix (G × strType q (realPow 1)) (G × strType q (realPow 1 ++ realPow 1)) ℂ :=
  ρ * μl * Uᴴ * (realisedPair ρ ρ)ᴴ

/-- The seed normalised to a unit vector, beside the list algebra: `𝗐 : η ↦ η ⊗ w̃` from `𝒩` to `𝒩 ⊗ V`. -/
def seedUnitIns (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) :
    Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) (CodeFamily.Tup (shoreFamily M) sort) ℂ :=
  insertVec (shoreFamily M) sort fun t : strType q [true] =>
    (((∑ x, Complex.normSq (Corner.legSeed M x)) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * Corner.legSeed M t.1

variable {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **Lemma 15.55 ((10k) Single wires and the lifts of grade zero).** Let `Y` be an object of grade zero, lifted at
any place. Its lift passes every fine string, letter by letter, and:
(K1) the projection rule: the passage commutes with every realisable idempotent of the fine string that
commutes with the two actions;
(K2) the anchor rule: the passages commute with every realisable map between fine strings that carries one map
which is passed unchanged to a nonzero map which is passed unchanged;
(K3) the lift passes unchanged the cups and caps of the legs, the realised and the lifted units, the lifted
products of the single wires and their adjoints, the lifted cups and their adjoints, and the seed `𝗐` with the unit of the
numbering (15.seedpass);
(K4) the passages of the lift commute with the passages of the single wires through one another and through the
legs;
(K5) the lifted fusion identity `s (1 ⊗ μ^♮)(Π^♮ ⊗ 1)(1 ⊗ (μ^♮)^*) = 1` on `P ⊗_𝒩 P`, `Π` the projection of
`D ⊗ D` onto its part of grade zero and `s` the number of the grades of the side;
(K6) a fine string `X` of lifts between the legs `V` and `Vᵛ`, cut at a place `c₁`, is `X` beside the doubled
wire at `c₁`, by a unitary that commutes with the two actions and with the passages of the lifts of grade zero
(and the same with `Vᵛ` and `V` exchanged). -/
def gradeZeroFine_statement {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) : Prop :=
  -- (K1)
  (∀ (F : List (FineComp M d sort)) (E : Matrix (G × strType q (fineLegs F)) (G × strType q (fineLegs F)) ℂ),
    FineLawful F → (shoreKindCharts M).Realisable sort (fineLegs F) (fineLegs F) E → E * E = E →
    ActsCommute M sort (fineLegs F) (fineLegs F) E → E * fineProj F = E → fineProj F * E = E →
    relRule Y (fineLegs F) E) ∧
  -- (K2)
  (∀ (F F' : List (FineComp M d sort)) (f : Matrix (G × strType q (fineLegs F')) (G × strType q (fineLegs F)) ℂ)
      (g : Matrix (G × strType q (fineLegs F)) G ℂ),
    FineLawful F → FineLawful F' → (shoreKindCharts M).Realisable sort (fineLegs F) (fineLegs F') f →
    ActsCommute M sort (fineLegs F) (fineLegs F') f → f * fineProj F = f → fineProj F' * f = f →
    (∀ η, g * listLeft Fo sort η = adjLeft Fo sort η * g) →
    (∀ η, g * listRight Fo sort η = adjRight Fo sort ((shoreKindCharts M).strCarrier (fineLegs F)) η * g) →
    fineProj F * g = g → f * g ≠ 0 → LiftPassesUnchanged Y (fineLegs F) g →
    LiftPassesUnchanged Y (fineLegs F') (f * g) → anchorRule Y (fineLegs F) (fineLegs F') f) ∧
  -- (K3)
  (LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily M) sort) ∧
    LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily M) sort) ∧
    anchorRule Y [false, true] [] (cap M sort) ∧ anchorRule Y [true, false] [] (cap' M sort) ∧
    (∀ y : G → ℂ, IsPlace M sort y → LiftPassesUnchanged Y realString (realUnit (shoreKindCharts M) sort y)) ∧
    (∀ (b : Bool) (pc' : G → ℂ)
        (FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T))
        (Pw : LiftedString (FP := FP') [(b, false)]) (P2 : LiftedString (FP := FP') [(b, false), (b, false)])
        (ρ : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (ν : ℝ) (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ)
        (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (u : Matrix Pw.Λ.L G ℂ),
      (FineComp.wire b pc' FP' Pw ρ ν).Lawful → IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U → IsLiftOf P2 Pw (strMul d b) μl →
      IsLiftedVector Pw (fun _ => 1) u →
      LiftPassesUnchanged Y (realPow 1) (ρ * u) ∧
      anchorRule Y (realPow 1 ++ realPow 1) (realPow 1) (realisedProduct ρ U μl) ∧
      anchorRule Y (realPow 1) (realPow 1 ++ realPow 1) (realisedProduct ρ U μl)ᴴ ∧
      LiftPassesUnchanged Y (realPow 1 ++ realPow 1) (realisedPair ρ ρ * U * μlᴴ * u) ∧
      anchorRule Y (realPow 1 ++ realPow 1) []
        (emptyIns (M := M) (sort := sort) (q := q) * (realisedPair ρ ρ * U * μlᴴ * u)ᴴ)) ∧
    LiftPassesUnchanged Y [true] (seedUnitIns M sort)) ∧
  -- (K4)
  (∀ (b b' : Bool) (pc₁ pc₂ : G → ℂ)
      (FP₁ : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc₁ (padded T))
      (FP₂ : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc₂ (padded T))
      (Pw : LiftedString (FP := FP₁) [(b, false)]) (Qw : LiftedString (FP := FP₂) [(b', false)])
      (ρP : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
      (ρQ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ) (νQ : ℝ),
    (FineComp.wire b pc₁ FP₁ Pw ρP νP).Lawful → (FineComp.wire b' pc₂ FP₂ Qw ρQ νQ).Lawful →
    anchorRule Y (realPow 1 ++ realPow 1) (realPow 1 ++ realPow 1)
      (realisedWireCross ρP ρQ (liftCross Pw Qw 1 ρQ νQ)) ∧
    ∀ T : List Bool, anchorRule Y (realPow 1 ++ T) (T ++ realPow 1) (realisedLegPass T ρP (Pw.R T))) ∧
  -- (K5)
  (∀ (b : Bool) (Pw : LiftedString (FP := FP) [(b, false)]) (P2 : LiftedString (FP := FP) [(b, false), (b, false)])
      (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (Pil : Matrix P2.Λ.L P2.Λ.L ℂ),
    IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U → IsLiftOf P2 Pw (strMul d b) μl →
    IsLiftOf P2 P2 (gradeZeroProj d [(b, false), (b, false)]) Pil →
    ((fineCount d b : ℕ) : ℂ) •
        (((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (μl * Uᴴ)) *
          ((U * Pil * Uᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
            (Equiv.prodAssoc _ _ _).symm *
          ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (μl * Uᴴ)ᴴ)) =
      balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l) ∧
  -- (K6)
  (∀ (F : List (FineComp M d sort)) (y : G → ℂ), FineLawful F → (∀ c ∈ F, ∃ b pc' FP' Pw ρ ν,
      c = FineComp.wire b pc' FP' Pw ρ ν) → IsPlace M sort y → ∀ v : Bool,
    ∃ Ψ : Matrix (G × strType q (fineLegs F ++ [v, !v])) (G × strType q (v :: (fineLegs F ++ [!v]))) ℂ,
      let dom := returning (shoreKindCharts M) sort y (v :: (fineLegs F ++ [!v])) *
        (strConcatTo (shoreKindCharts M) sort [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl *
          ((1 : Matrix (G × strType q [v]) (G × strType q [v]) ℂ) ⊗ₖ
            (strConcat (shoreKindCharts M) sort (fineLegs F) [!v] *
              (fineProj F ⊗ₖ (1 : Matrix (G × strType q [!v]) (G × strType q [!v]) ℂ)) *
              (strConcat (shoreKindCharts M) sort (fineLegs F) [!v])ᴴ)) *
          (strConcatTo (shoreKindCharts M) sort [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl)ᴴ)
      let cod := strConcat (shoreKindCharts M) sort (fineLegs F) [v, !v] *
        (fineProj F ⊗ₖ returning (shoreKindCharts M) sort y [v, !v]) *
        (strConcat (shoreKindCharts M) sort (fineLegs F) [v, !v])ᴴ
      Ψᴴ * Ψ = dom ∧ Ψ * Ψᴴ = cod ∧
      ActsCommute M sort (v :: (fineLegs F ++ [!v])) (fineLegs F ++ [v, !v]) Ψ ∧
      anchorRule Y (v :: (fineLegs F ++ [!v])) (fineLegs F ++ [v, !v]) Ψ)

end SymPlGH.Paper.Section15Steps
