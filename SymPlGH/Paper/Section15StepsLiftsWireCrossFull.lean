module

public import SymPlGH.Paper.Section15StepsLiftsCrossRealisableSorts
public import SymPlGH.Paper.Section15StepsSingleLiftsDual
public import SymPlGH.Paper.Section15StepsLiftsYBRange

/-!
# Section 15.11, Lemma 15.54 ((10j) One single-wire lift passes another), in full

* `LiftSelfDual`: the lift `Q` of a single wire `V` is dual to itself: lifts of the strings `∅`, `V Vᵛ`, `Vᵛ V`,
  `V Vᵛ V`, of the two cups and of the juxtapositions exist, and for every such choice the two snake equations hold
  on `Q`.
* `liftSelfDual_holds`: the lift of a single wire at a place is dual to itself, for the passages of Lemma 15.39 with
  the properties of Lemma 15.43.
* `Corner.bothSides_wireCross_full`: **Lemma 15.54** in full at the passages of Lemma 15.39, for every realisation
  `ρ_Q` of `Q` that carries its lifted unit to a positive multiple of `𝗎_{c'}`: `c_{P,Q}` is a realisable unitary
  (read through the realisations of the two lifts) with the properties of `wireCross_statement`, and `Q` is dual to
  itself.
* `Corner.bothSides_wireCross_readout`: the same with `ρ_Q` the realisation read out of the string by the readout at
  the place `c'`, for which the hypotheses on `ρ_Q` hold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The lift `Q` of a single wire `V` is dual to itself** (Lemmas 15.50, 15.54): there are lifts of the strings
`∅`, `V Vᵛ`, `Vᵛ V`, `V Vᵛ V`, lifts `cup^♮`, `cup'^♮` of the two cups of `V` and identifications `U` of the lifts
of the juxtapositions `V ∅`, `V (Vᵛ V)`, `(V Vᵛ) V`, `∅ V` with the products of the lifts over `𝒩`; and for every
such choice the snake equations `(cup^{♮*} ⊗ 1)(1 ⊗ cup'^♮) = 1` and `(1 ⊗ cup'^{♮*})(cup^♮ ⊗ 1) = 1` hold on `Q`,
read through these identifications. -/
def LiftSelfDual (b : Bool) (Q : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)]) :
    Prop :=
  (∃ (Y0 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [])
      (Y12 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, true)])
      (Y21 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, true), (b, false)])
      (Y121 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, true), (b, false)])
      (cl : Matrix Y12.Λ.L Y0.Λ.L ℂ) (cl' : Matrix Y21.Λ.L Y0.Λ.L ℂ)
      (U₁ : Matrix (Q.Λ.L × Y0.Λ.L) Q.Λ.L ℂ) (U₂ : Matrix (Q.Λ.L × Y21.Λ.L) Y121.Λ.L ℂ)
      (U₃ : Matrix (Y12.Λ.L × Q.Λ.L) Y121.Λ.L ℂ) (U₄ : Matrix (Y0.Λ.L × Q.Λ.L) Q.Λ.L ℂ),
    IsLiftOf Y0 Y12 (snakeCup (d := d) b) cl ∧ IsLiftOf Y0 Y21 (snakeCup' (d := d) b) cl' ∧
      IsProductLift Q Y0 Q (snakeJuxtE' (d := d) b) U₁ ∧ IsProductLift Q Y21 Y121 (snakeJuxtR (d := d) b) U₂ ∧
      IsProductLift Y12 Q Y121 (snakeJuxtL (d := d) b) U₃ ∧ IsProductLift Y0 Q Q (snakeJuxtE (d := d) b) U₄) ∧
  ∀ (Y0 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [])
    (Y12 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, true)])
    (Y21 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, true), (b, false)])
    (Y121 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, true), (b, false)])
    (cl : Matrix Y12.Λ.L Y0.Λ.L ℂ) (cl' : Matrix Y21.Λ.L Y0.Λ.L ℂ)
    (U₁ : Matrix (Q.Λ.L × Y0.Λ.L) Q.Λ.L ℂ) (U₂ : Matrix (Q.Λ.L × Y21.Λ.L) Y121.Λ.L ℂ)
    (U₃ : Matrix (Y12.Λ.L × Q.Λ.L) Y121.Λ.L ℂ) (U₄ : Matrix (Y0.Λ.L × Q.Λ.L) Q.Λ.L ℂ),
    IsLiftOf Y0 Y12 (snakeCup (d := d) b) cl → IsLiftOf Y0 Y21 (snakeCup' (d := d) b) cl' →
    IsProductLift Q Y0 Q (snakeJuxtE' (d := d) b) U₁ → IsProductLift Q Y21 Y121 (snakeJuxtR (d := d) b) U₂ →
    IsProductLift Y12 Q Y121 (snakeJuxtL (d := d) b) U₃ → IsProductLift Y0 Q Q (snakeJuxtE (d := d) b) U₄ →
    U₄ᴴ * (clᴴ ⊗ₖ (1 : Matrix Q.Λ.L Q.Λ.L ℂ)) * U₃ * U₂ᴴ * ((1 : Matrix Q.Λ.L Q.Λ.L ℂ) ⊗ₖ cl') * U₁ = 1 ∧
      U₁ᴴ * ((1 : Matrix Q.Λ.L Q.Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂ * U₃ᴴ * (cl ⊗ₖ (1 : Matrix Q.Λ.L Q.Λ.L ℂ)) * U₄ = 1

/-- **The lift of a single wire is dual to itself** (Lemmas 15.50, 15.54): at a place, for the passages of
Lemma 15.39 with the properties of Lemma 15.43, the lift `Q` of a single wire `V` satisfies `LiftSelfDual`, whenever
the strings `∅`, `V Vᵛ`, `Vᵛ V`, `V Vᵛ V` have lifts. -/
theorem liftSelfDual_holds (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc)
    (hex : ∀ L : List FineLetter, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L))
    (b : Bool) (Q : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T))
      [(b, false)]) :
    LiftSelfDual b Q := by
  -- every map of `𝔉₁` between two lifts of strings has a lift
  have hlift : ∀ {L L' : List FineLetter}
      (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L)
      (Y' : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L')
      (f : Matrix (stringWire d L') (stringWire d L) ℂ),
      FineMap M d sort pc (fun T => FPc (padded T)) L L' f → ∃ fl, IsLiftOf Y Y' f fl :=
    fun Y Y' f hf => ⟨_, isLiftOf_liftOfMap hpc Y Y' f (liftHostPass_nat f ((FineMap.stringNatural h39 hf) []))⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨Y0⟩ := hex []
    obtain ⟨Y12⟩ := hex [(b, false), (b, true)]
    obtain ⟨Y21⟩ := hex [(b, true), (b, false)]
    obtain ⟨Y121⟩ := hex [(b, false), (b, true), (b, false)]
    obtain ⟨cl, hcl⟩ := hlift Y0 Y12 (snakeCup (d := d) b) (FineMap.cup b false)
    obtain ⟨cl', hcl'⟩ := hlift Y0 Y21 (snakeCup' (d := d) b) (FineMap.cup b true)
    obtain ⟨U₁, hU₁⟩ := rule_L2_product_string hpc [(b, false)] [] Q Y0 Q
    obtain ⟨U₂, hU₂⟩ := rule_L2_product_string hpc [(b, false)] [(b, true), (b, false)] Q Y21 Y121
    obtain ⟨U₃, hU₃⟩ := rule_L2_product_string hpc [(b, false), (b, true)] [(b, false)] Y12 Q Y121
    obtain ⟨U₄, hU₄⟩ := rule_L2_product_string hpc [] [(b, false)] Y0 Q Q
    exact ⟨Y0, Y12, Y21, Y121, cl, cl', U₁, U₂, U₃, U₄, hcl, hcl', hU₁, hU₂, hU₃, hU₄⟩
  intro Y0 Y12 Y21 Y121 cl cl' U₁ U₂ U₃ U₄ hcl hcl' hU₁ hU₂ hU₃ hU₄
  have hE := stringJuxt_unitary (d := d) [] [(b, false)]
  have hE' := stringJuxt_unitary (d := d) [(b, false)] []
  have hL := stringJuxt_unitary (d := d) [(b, false), (b, true)] [(b, false)]
  have hR := stringJuxt_unitary (d := d) [(b, false)] [(b, true), (b, false)]
  have h1 := isLiftOf_one_lift Q
  -- the four maps of `𝔉₁` of the snake identities and their lifts
  have fCR : FineMap M d sort pc (fun T => FPc (padded T)) [(b, false)] [(b, false), (b, true), (b, false)]
      (snakeCupRight (d := d) b) := by
    have e : snakeCupRight (d := d) b = ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
        strCup d b true).submatrix (stringAppendEquiv d [(b, false)] [(b, true), (b, false)])
          (stringAppendEquiv d [(b, false)] []) := stringJuxt_conj_kron _ _
    rw [e]
    exact FineMap.juxt (FineMap.id [(b, false)]) (FineMap.cup b true)
  have fCL : FineMap M d sort pc (fun T => FPc (padded T)) [(b, false), (b, true), (b, false)] [(b, false)]
      (snakeCapLeft (d := d) b) := by
    have e : snakeCapLeft (d := d) b = ((strCup d b false)ᴴ ⊗ₖ
        (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)).submatrix
          (stringAppendEquiv d [] [(b, false)]) (stringAppendEquiv d [(b, false), (b, true)] [(b, false)]) :=
      stringJuxt_conj_kron _ _
    rw [e]
    exact FineMap.juxt (FineMap.adjoint (FineMap.cup b false)) (FineMap.id _)
  have fUL : FineMap M d sort pc (fun T => FPc (padded T)) [(b, false)] [(b, false), (b, true), (b, false)]
      (snakeCupLeft (d := d) b) := by
    have e : snakeCupLeft (d := d) b = (strCup d b false ⊗ₖ
        (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)).submatrix
          (stringAppendEquiv d [(b, false), (b, true)] [(b, false)]) (stringAppendEquiv d [] [(b, false)]) :=
      stringJuxt_conj_kron _ _
    rw [e]
    exact FineMap.juxt (FineMap.cup b false) (FineMap.id _)
  have fUR : FineMap M d sort pc (fun T => FPc (padded T)) [(b, false), (b, true), (b, false)] [(b, false)]
      (snakeCapRight (d := d) b) := by
    have e : snakeCapRight (d := d) b = ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
        (strCup d b true)ᴴ).submatrix (stringAppendEquiv d [(b, false)] [])
          (stringAppendEquiv d [(b, false)] [(b, true), (b, false)]) := stringJuxt_conj_kron _ _
    rw [e]
    exact FineMap.juxt (FineMap.id [(b, false)]) (FineMap.adjoint (FineMap.cup b true))
  obtain ⟨Fl, hFl⟩ := hlift Q Y121 _ fCR
  obtain ⟨Gl, hGl⟩ := hlift Y121 Q _ fCL
  obtain ⟨Fl₂, hFl₂⟩ := hlift Q Y121 _ fUL
  obtain ⟨Gl₂, hGl₂⟩ := hlift Y121 Q _ fUR
  -- each lifted juxtaposition is read through the identifications
  have kF : U₂ * Fl = ((1 : Matrix Q.Λ.L Q.Λ.L ℂ) ⊗ₖ cl') * U₁ :=
    prodLift_tensor hpc hE'.1 hR.2 hR.1 hU₁ hU₂ h1 hcl' hFl
  have kG : U₄ * Gl = (clᴴ ⊗ₖ (1 : Matrix Q.Λ.L Q.Λ.L ℂ)) * U₃ :=
    prodLift_tensor hpc hL.1 hE.2 hE.1 hU₃ hU₄ (isLiftOf_adjoint hpc hcl) h1 hGl
  have kF₂ : U₃ * Fl₂ = (cl ⊗ₖ (1 : Matrix Q.Λ.L Q.Λ.L ℂ)) * U₄ :=
    prodLift_tensor hpc hE.1 hL.2 hL.1 hU₄ hU₃ hcl h1 hFl₂
  have kG₂ : U₁ * Gl₂ = ((1 : Matrix Q.Λ.L Q.Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂ :=
    prodLift_tensor hpc hR.1 hE'.2 hE'.1 hU₂ hU₁ h1 (isLiftOf_adjoint hpc hcl') hGl₂
  have sF : U₂ᴴ * ((1 : Matrix Q.Λ.L Q.Λ.L ℂ) ⊗ₖ cl') * U₁ = Fl := by
    rw [Matrix.mul_assoc, ← kF, ← Matrix.mul_assoc, hU₂.1, Matrix.one_mul]
  have sG : U₄ᴴ * (clᴴ ⊗ₖ (1 : Matrix Q.Λ.L Q.Λ.L ℂ)) * U₃ = Gl := by
    rw [Matrix.mul_assoc, ← kG, ← Matrix.mul_assoc, hU₄.1, Matrix.one_mul]
  have sF₂ : U₃ᴴ * (cl ⊗ₖ (1 : Matrix Q.Λ.L Q.Λ.L ℂ)) * U₄ = Fl₂ := by
    rw [Matrix.mul_assoc, ← kF₂, ← Matrix.mul_assoc, hU₃.1, Matrix.one_mul]
  have sG₂ : U₁ᴴ * ((1 : Matrix Q.Λ.L Q.Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂ = Gl₂ := by
    rw [Matrix.mul_assoc, ← kG₂, ← Matrix.mul_assoc, hU₁.1, Matrix.one_mul]
  -- the composites lift the snake identities, so they are the identity
  have c1 := isLiftOf_comp_lift hFl hGl
  rw [strCup_snake_left] at c1
  have c2 := isLiftOf_comp_lift hFl₂ hGl₂
  rw [strCup_snake_right] at c2
  refine ⟨?_, ?_⟩
  · calc U₄ᴴ * (clᴴ ⊗ₖ (1 : Matrix Q.Λ.L Q.Λ.L ℂ)) * U₃ * U₂ᴴ * ((1 : Matrix Q.Λ.L Q.Λ.L ℂ) ⊗ₖ cl') * U₁
        = (U₄ᴴ * (clᴴ ⊗ₖ (1 : Matrix Q.Λ.L Q.Λ.L ℂ)) * U₃) *
          (U₂ᴴ * ((1 : Matrix Q.Λ.L Q.Λ.L ℂ) ⊗ₖ cl') * U₁) := by simp only [Matrix.mul_assoc]
      _ = Gl * Fl := by rw [sG, sF]
      _ = 1 := isLiftOf_unique hpc c1 h1
  · calc U₁ᴴ * ((1 : Matrix Q.Λ.L Q.Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂ * U₃ᴴ * (cl ⊗ₖ (1 : Matrix Q.Λ.L Q.Λ.L ℂ)) * U₄
        = (U₁ᴴ * ((1 : Matrix Q.Λ.L Q.Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂) *
          (U₃ᴴ * (cl ⊗ₖ (1 : Matrix Q.Λ.L Q.Λ.L ℂ)) * U₄) := by simp only [Matrix.mul_assoc]
      _ = Gl₂ * Fl₂ := by rw [sG₂, sF₂]
      _ = 1 := isLiftOf_unique hpc c2 h1

end Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

variable {N : ℕ} {sort : Fin (N + 1) → Bool}

/-- **Lemma 15.54 ((10j) One single-wire lift passes another), in full**, at the passages of Lemma 15.39: let `P` and
`Q` be the lifts of two single wires, of either side, at places `c` and `c'`, and `ρ_Q` a realisation of `Q`. Then
`wireCross_statement` holds (when `ρ_Q` carries the lifted unit to a positive multiple of `𝗎_{c'}`, the compression
`c_{P,Q}` is a unitary from `P ⊗_𝒩 Q` onto `Q ⊗_𝒩 P` that commutes with the two actions, with
`R^c_{D,T_Q} (1 ⊗ ρ_Q) = (ρ_Q ⊗ 1) c_{P,Q}`, and (PR1)–(PR4) hold); `c_{P,Q}` is realisable: read through `ρ_Q` and
the realisation `ρ_P` of `P` read out of its string by the readout at `c`, it is a realisable map; and the lift `Q`
is dual to itself. -/
theorem bothSides_wireCross_full {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc') (b b' : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(b, false)])
    (Qw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b', false)])
    (ρ : Matrix ((shoreFamily M).Tup sort × strType q (realPow 1)) Qw.Λ.L ℂ) (ν : ℝ) :
    wireCross_statement b b' Pw Qw ρ ν ∧
      (IsRealisation Qw 1 ρ ν →
        (shoreKindCharts M).Realisable sort (realPow 1 ++ realPow 1) (realPow 1 ++ realPow 1)
          (liftCrossRealised Pw Qw 1 ρ ν 1
            (realOfString (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Pw)
            (placeScale pair [(b, false)]))) ∧
      LiftSelfDual b' Qw := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  have hex := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  have hex' := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc'
  have h39' := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc'
  have hJ := bothSides_stringReadout M xfer roots conj keep positive d hpc hex.2
  refine ⟨bothSides_wireCross_holds M xfer roots conj keep positive d hpc hpc' b b' Pw Qw ρ ν, fun h₂ => ?_,
    liftSelfDual_holds hpc' h39' hex'.2 b' Qw⟩
  exact liftCross_realisable_sort M xfer roots conj keep positive sort Pw Qw 1 ρ ν 1 _ _ h₂
    (hJ.1.1 [(b, false)] Pw).1 (string_passagesRealised M xfer roots conj keep d sort positive hpc [(b, false)] Pw)

/-- **Lemma 15.54 ((10j)), with the realisation read out of the string**, at the passages of Lemma 15.39: for the lifts
`P`, `Q` of two single wires at places `c`, `c'` and the realisation `ρ_Q` of `Q` read out of its string by the readout
at `c'`, `ρ_Q` is a realisation of `Q` carrying its lifted unit to a positive multiple of `𝗎_{c'}` (and `Q` has a
lifted unit); `c_{P,Q}` has the properties of `wireCross_statement`; it is realisable, read through the realisations
of the two lifts; and `Q` is dual to itself. -/
theorem bothSides_wireCross_readout {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc') (b b' : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(b, false)])
    (Qw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)) [(b', false)]) :
    IsUnitRealisation Qw (fun _ => 1) 1
        (realOfString (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Qw)
        (placeScale pair [(b', false)]) ∧
      (∃ u, IsLiftedVector Qw (fun _ => 1) u ∧ ∃ c : ℝ, 0 < c ∧
        realOfString (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Qw * u =
          (c : ℂ) • realUnitPow M sort pc' 1) ∧
      wireCross_statement b b' Pw Qw
        (realOfString (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Qw)
        (placeScale pair [(b', false)]) ∧
      (shoreKindCharts M).Realisable sort (realPow 1 ++ realPow 1) (realPow 1 ++ realPow 1)
        (liftCrossRealised Pw Qw 1
          (realOfString (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Qw)
          (placeScale pair [(b', false)]) 1
          (realOfString (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Pw)
          (placeScale pair [(b, false)])) ∧
      LiftSelfDual b' Qw := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  have hex' := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc'
  have h39' := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc'
  have hJ' := bothSides_stringReadout M xfer roots conj keep positive d hpc' hex'.2
  obtain ⟨hρ, hunit⟩ := hJ'.1.1 [(b', false)] Qw
  obtain ⟨u, hu⟩ := liftedString_unit_exists hpc' h39' Qw
  obtain ⟨hW, hreal, hdual⟩ := bothSides_wireCross_full M xfer roots conj keep positive d hpc hpc' b b' Pw Qw
    (realOfString (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Qw)
    (placeScale pair [(b', false)])
  exact ⟨isUnitRealisation_of_unit Qw (fun _ => 1) 1 _ _ hρ hunit, ⟨u, hu, hunit u hu⟩, hW, hreal hρ, hdual⟩

end Corner

end SymPlGH.Paper.Section15Steps
