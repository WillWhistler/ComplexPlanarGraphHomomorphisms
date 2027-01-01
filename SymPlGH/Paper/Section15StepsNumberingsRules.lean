module

public import SymPlGH.Paper.Section15StepsNumberingsRestriction
public import SymPlGH.Paper.Section15StepsLiftsRuleL5Shore
public import SymPlGH.Paper.Section15StepsLiftsProjectionRuleShore

/-!
# Section 15.11, Lemma 15.60: the rules (L4) and (L5) for the restrictions to the numberings

The projection `P_T = P ⊗ 1` onto the numberings commutes with every map of Steps 7 to 11, so every statement of
those steps holds for the restrictions to the numberings. Two clauses need more, because a realisable idempotent `E`
with a numbering is the restriction `E = F P_T` of a realisable map `F` with lists, which commutes with the two
actions and need not be an idempotent (Lemma 15.60, proof):

* `padStringMap_mul`: the padding of a product of maps commuting with the two actions is the product of the paddings;
* `padded_square_of_anchor`: the padding of a square `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`;
* `pass_comm_numProj`: the passage of an object of grade zero through `T⁺` commutes with the padding of
  `P_T`;
* `unit_of_idem_square`: a passage carrying a nonzero idempotent `D` up to a map `U` of the object, `U = 1`;
* `rule_L4_numberings`: **(15.relrule) for the restrictions to the numberings**: for every realisable map `F`
  commuting with the two actions whose restriction `E = F P_T` is idempotent, `R_{X,T} (1 ⊗ E) = (E ⊗ 1) R_{X,T}`;
* `LiftPassesUnchangedAt`, `rule_L5_numberings_of_rule_L5`, `rule_L5_numberings`: **the anchor rule (L5) for the
  restrictions to the numberings**: for a realisable `F` with lists and a numbered anchor `g` (zero outside the
  numberings, with the equivariances for numbered coefficients and the transparency of the hypothesis read with the
  unit `P 1` of the numberings), the restriction `F₀ = P_{T'} F` and its adjoint satisfy (15.anchor);
* `lift_numUnit_alike`: on a lift with a realisation the numberings act alike from both sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

/-- **A passage that carries a nonzero idempotent up to a map of the object carries it unchanged**: if
`cᴴ c = 1 ⊗ Q`, `Q D = D = D²`, `D ≠ 0` and `c (1 ⊗ D) = (D ⊗ 1) c (U ⊗ 1)`, then `U = 1`. -/
theorem unit_of_idem_square {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (c : Matrix (B × A) (A × B) ℂ) (Q D : Matrix B B ℂ) (U : Matrix A A ℂ) (hD : D * D = D) (hQD : Q * D = D)
    (hcc : cᴴ * c = (1 : Matrix A A ℂ) ⊗ₖ Q) (hD0 : D ≠ 0)
    (h : c * ((1 : Matrix A A ℂ) ⊗ₖ D) = (D ⊗ₖ (1 : Matrix A A ℂ)) * c * (U ⊗ₖ (1 : Matrix B B ℂ))) : U = 1 := by
  have hUD : (U ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ D) = U ⊗ₖ D := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hDU : ((1 : Matrix A A ℂ) ⊗ₖ D) * (U ⊗ₖ (1 : Matrix B B ℂ)) = U ⊗ₖ D := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hDD : ((1 : Matrix A A ℂ) ⊗ₖ D) * ((1 : Matrix A A ℂ) ⊗ₖ D) = (1 : Matrix A A ℂ) ⊗ₖ D := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hD]
  have hDD' : (D ⊗ₖ (1 : Matrix A A ℂ)) * (D ⊗ₖ (1 : Matrix A A ℂ)) = D ⊗ₖ (1 : Matrix A A ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hD]
  -- `c (1 ⊗ D) = (D ⊗ 1) c (U ⊗ D)`
  have e1 : c * ((1 : Matrix A A ℂ) ⊗ₖ D) = (D ⊗ₖ (1 : Matrix A A ℂ)) * c * (U ⊗ₖ D) := by
    calc c * ((1 : Matrix A A ℂ) ⊗ₖ D) = c * ((1 : Matrix A A ℂ) ⊗ₖ D) * ((1 : Matrix A A ℂ) ⊗ₖ D) := by
          rw [Matrix.mul_assoc, hDD]
      _ = _ := by rw [h, Matrix.mul_assoc _ (U ⊗ₖ _), hUD]
  -- `(D ⊗ 1) c (1 ⊗ D) = c (1 ⊗ D)`
  have e2 : (D ⊗ₖ (1 : Matrix A A ℂ)) * (c * ((1 : Matrix A A ℂ) ⊗ₖ D)) = c * ((1 : Matrix A A ℂ) ⊗ₖ D) := by
    rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD']
  have e3 : c * ((1 : Matrix A A ℂ) ⊗ₖ D) = c * (U ⊗ₖ D) := by
    calc c * ((1 : Matrix A A ℂ) ⊗ₖ D) = (D ⊗ₖ (1 : Matrix A A ℂ)) * c * (((1 : Matrix A A ℂ) ⊗ₖ D) *
          (U ⊗ₖ (1 : Matrix B B ℂ))) := by rw [e1, hDU]
      _ = (D ⊗ₖ (1 : Matrix A A ℂ)) * (c * ((1 : Matrix A A ℂ) ⊗ₖ D)) * (U ⊗ₖ (1 : Matrix B B ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = c * (U ⊗ₖ D) := by rw [e2, Matrix.mul_assoc, hDU]
  have e4 := congrArg (fun Z => cᴴ * Z) e3
  simp only [← Matrix.mul_assoc, hcc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQD] at e4
  -- `1 ⊗ D = U ⊗ D` with `D ≠ 0`
  obtain ⟨b, b', hb⟩ : ∃ b b', D b b' ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hD0 (Matrix.ext hc)
  ext a a'
  have := congrFun (congrFun e4 (a, b)) (a', b')
  simp only [Matrix.kroneckerMap_apply] at this
  exact (mul_right_cancel₀ hb this).symm

end Generic

section Padded

variable {l r : ℕ} {Pr : Presentation l r} {R₀ : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R₀ F q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : F.Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((F.Tup sort × strType q (padded T)) × Xo) (Xo × (F.Tup sort × strType q (padded T))) ℂ}

/-- **The padding of a product is the product of the paddings**, for maps that commute with the two actions, at a
place whose legs are idempotent: `(f g)⁺ = f⁺ g⁺`. -/
theorem padStringMap_mul (T T' T'' : List Bool)
    (f : Matrix (F.Tup sort × strType q T'') (F.Tup sort × strType q T') ℂ)
    (g : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T) ℂ)
    (hgl : ∀ η, g * adjLeft F sort η = adjLeft F sort η * g)
    (hgr : ∀ η, g * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T') η * g)
    (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc) :
    padStringMap (K := K) (pc := pc) T' T'' f * padStringMap (K := K) (pc := pc) T T' g =
      padStringMap (K := K) (pc := pc) T T'' (f * g) := by
  have hB := legsMap_gram (K := K) (pc := pc) T T' g hgl hgr
  have hCC : padConc K sort T * (padConc K sort T)ᴴ = 1 := padConc_coisometry (K := K) (sort := sort) T
  have hfg : ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * ((legMs (q := q) sort pc ⊗ₖ g) ⊗ₖ legHs K sort pc) =
      (legMs (q := q) sort pc ⊗ₖ (f * g)) ⊗ₖ legHs K sort pc := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hMi, hHi]
  unfold padStringMap
  calc padConc K sort T'' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * (padConc K sort T')ᴴ *
        (padConc K sort T' * ((legMs (q := q) sort pc ⊗ₖ g) ⊗ₖ legHs K sort pc) * (padConc K sort T)ᴴ)
      = padConc K sort T'' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) *
          (((padConc K sort T')ᴴ * padConc K sort T') * ((legMs (q := q) sort pc ⊗ₖ g) ⊗ₖ legHs K sort pc)) *
          (padConc K sort T)ᴴ := by simp only [Matrix.mul_assoc]
    _ = padConc K sort T'' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) *
          ((legMs (q := q) sort pc ⊗ₖ g) ⊗ₖ legHs K sort pc) *
          ((padConc K sort T)ᴴ * (padConc K sort T * (padConc K sort T)ᴴ)) := by
        rw [← hB]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hCC, Matrix.mul_one, Matrix.mul_assoc (padConc K sort T''), hfg]

/-- **The padding of a square of lift passages**: if `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` commutes with the two actions and
`R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`, then `c_{X,T'⁺} (1 ⊗ f⁺ C_T L) = (f⁺ ⊗ 1) c_{X,T⁺} (1 ⊗ C_T L)`, with
`L = M ⊗ 1 ⊗ H` the legs. -/
theorem padded_square_of_anchor (Λ : LiftAt K sort pc Xo cX)
    (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (T T' : List Bool) {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    {Rm' : Matrix ((F.Tup sort × strType q T') × Λ.L) (Λ.L × (F.Tup sort × strType q T')) ℂ}
    (hR : IsLiftPassage Λ T Rm) (hR' : IsLiftPassage Λ T' Rm')
    (f : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T) ℂ)
    (hfl : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f)
    (hfr : ∀ η, f * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T') η * f)
    (h : Rm' * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm) :
    cX T' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (padStringMap (K := K) (pc := pc) T T' f * padConc K sort T *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ⊗ₖ
          legHs K sort pc))) =
      (padStringMap (K := K) (pc := pc) T T' f ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX T *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (padConc K sort T *
          ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ⊗ₖ
            legHs K sort pc))) := by
  obtain ⟨hφL, hφR, hψL, hψR⟩ := lift_legs Λ hMi hHi
  set Fp := padStringMap (K := K) (pc := pc) T T' f with hFp
  set Pl := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ⊗ₖ
    legHs K sort pc with hPl
  set Pl' := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T') ℂ)) ⊗ₖ
    legHs K sort pc with hPl'
  set W := ((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
    (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ) with hW
  have hPW : Pl' * W = (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc := by
    simp only [hPl', hW, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hWP : W * Pl = (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc := by
    simp only [hPl, hW, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hC := padConc_padStringMap (K := K) (pc := pc) T T' f hfl hfr hMi hHi
  have hsrc' := padGen_src_legs (padConc K sort T') Λ.ψ Λ.φ Rm' (legMs (q := q) sort pc) (legHs K sort pc) hφR hψR
  have hsrc := padGen_src_legs (padConc K sort T) Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφR hψR
  have hpad := isLiftPassage_padGen Λ hR
  have hpad' := isLiftPassage_padGen Λ hR'
  have e1 : padGenR (padConc K sort T') Λ.ψ Λ.φ (Rm' * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ f)) =
      cX T' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Fp * padConc K sort T * Pl)) := by
    have e1a : padGenR (padConc K sort T') Λ.ψ Λ.φ (Rm' * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ f)) =
        padGen (padConc K sort T') Λ.ψ Λ.φ Rm' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pl') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ W) := by
      rw [padGenR_mul_right, hsrc']
    rw [e1a, Matrix.mul_assoc, oneKron_mul_oneKron_pad, hPW, hpad', Matrix.mul_assoc, oneKron_mul_oneKron_pad, hC]
  have e2 : (Fp ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (padGen (padConc K sort T) Λ.ψ Λ.φ Rm * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pl)) =
      padGenR (padConc K sort T') Λ.ψ Λ.φ ((f ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm) := by
    rw [hsrc, padGenR_mul_left]
    conv_rhs => rw [← padGen_conc_legs _ Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφL hψL,
      Matrix.mul_assoc, hWP, hC, Matrix.mul_assoc, padGen_mul_conc,
      padGen_conc_legs _ Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφL hψL]
  rw [← e1, h, ← e2, hpad, Matrix.mul_assoc (cX T), oneKron_mul_oneKron_pad, Matrix.mul_assoc]

end Padded

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

section Shore

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {k : ℕ} (R : (shoreFamily M).SlotResolution sort k)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M
local notation "Fo" => shoreFamily M

/-- **On a lift with a realisation the numberings act alike from the left and from the right** (Lemma 15.60, at
a lift of Lemma 15.46), by an orthogonal projection. -/
theorem lift_numUnit_alike {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) {m : ℕ} {ρ : Matrix (G × strType q (realPow m)) Y.Λ.L ℂ}
    {ν : ℝ} (hρ : IsRealisation Y m ρ ν) :
    Y.Λ.bim.l (numUnit R) = Y.Λ.bim.r (numUnit R) ∧
      Y.Λ.bim.l (numUnit R) * Y.Λ.bim.l (numUnit R) = Y.Λ.bim.l (numUnit R) ∧
      (Y.Λ.bim.l (numUnit R))ᴴ = Y.Λ.bim.l (numUnit R) := by
  obtain ⟨hν, hρρ, hact, -⟩ := hρ
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  exact ⟨bimod_numUnit_alike R Y.Λ.bim ((shoreKindCharts M).strCarrier (realPow m)) ρ ν hν0 hρρ
      (fun η => (hact η).1) (fun η => (hact η).2),
    bimod_numUnit_idem R Y.Λ.bim ρ ν hν0 hρρ (fun η => (hact η).1),
    bimod_numUnit_herm R Y.Λ.bim ρ ν hν.ne' hρρ (fun η => (hact η).1)⟩

/-- The projection onto the numberings on a string commutes with the two actions. -/
theorem numProj_actsCommute (T : List Bool) :
    ActsCommute M sort T T (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  intro η
  refine ⟨?_, ?_⟩
  · rw [adjLeft, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, numProj_listLeft_comm]
  · rw [← adjLeft_numUnit R]
    exact (adjLeft_adjRight_comm Fo sort _ (numUnit R) η)

/-- **The passage of an object of grade zero through `T⁺` commutes with the padding of the projection onto
the numberings**, when the numberings act alike on its lift. -/
theorem pass_comm_numProj (hpc : IsPlace M sort pc) {X : GradeZeroRange M d sort pc FP} (Y : Lifted X)
    (halike : Y.Λ.bim.l (numUnit R) = Y.Λ.bim.r (numUnit R)) (T : List Bool) :
    X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ
        padStringMap (K := Ks) (pc := pc) T T (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) =
      (padStringMap (K := Ks) (pc := pc) T T (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ
        (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  have hc := numProj_actsCommute R T
  set J := padStringMap (K := Ks) (pc := pc) T T (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) with hJ
  set Q := returning Ks sort pc (padded T) with hQdef
  set Pl := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) ⊗ₖ legHs Ks sort pc
    with hPl
  have key := padded_square_of_anchor Y.Λ hP hQ T T (Y.isPass T) (Y.isPass T) _ (fun η => (hc η).1)
    (fun η => (hc η).2) (liftPassage_numUnit R Y.Λ T (Y.isPass T) halike).2
  rw [← hJ] at key
  have hCPC : padConc Ks sort T * (Pl * (padConc Ks sort T)ᴴ) = Q := by
    rw [← Matrix.mul_assoc, hPl, ← returning_padConc, Matrix.mul_assoc, padConc_coisometry, Matrix.mul_one]
  have hJQ : J * Q = J := padStringMap_returning hpc T T _
  have hA : J * padConc Ks sort T * Pl * (padConc Ks sort T)ᴴ = J := by
    rw [Matrix.mul_assoc (J * padConc Ks sort T), Matrix.mul_assoc J, hCPC, hJQ]
  have hB : padConc Ks sort T * Pl * (padConc Ks sort T)ᴴ = Q := by rw [Matrix.mul_assoc, hCPC]
  have hcQ : X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q) = X.pass T := by
    unfold GradeZeroRange.pass
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, returning_idem_of hpc]
  calc X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ J)
      = X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (J * padConc Ks sort T * Pl * (padConc Ks sort T)ᴴ)) := by rw [hA]
    _ = X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (J * padConc Ks sort T * Pl)) *
          ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (padConc Ks sort T)ᴴ) := by
        rw [Matrix.mul_assoc (X.pass T), oneKron_mul_oneKron_pad, Matrix.mul_assoc (J * padConc Ks sort T)]
    _ = (J ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (padConc Ks sort T * Pl)) *
          ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (padConc Ks sort T)ᴴ) := by rw [key]
    _ = (J ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * (X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q)) := by
        rw [Matrix.mul_assoc _ ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (padConc Ks sort T * Pl)), oneKron_mul_oneKron_pad, hB,
          Matrix.mul_assoc]
    _ = _ := by rw [hcQ]

/-- **Lemma 15.60, (15.relrule) for the restrictions to the numberings** (the rule (L4) after restriction): for a
realisable map `F` of `𝒩 ⊗ T` that commutes with the two actions, whose restriction `E = F P_T` to the numberings is
an idempotent, `R_{X,T} (1 ⊗ E) = (E ⊗ 1) R_{X,T}`, at a lift on which the numberings act alike. -/
theorem rule_L4_numberings (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc) {X : GradeZeroRange M d sort pc FP} (Y : Lifted X)
    (halike : Y.Λ.bim.l (numUnit R) = Y.Λ.bim.r (numUnit R)) (T : List Bool)
    (Fm : Matrix (G × strType q T) (G × strType q T) ℂ) (hFr : (shoreKindCharts M).Realisable sort T T Fm)
    (hFc : ActsCommute M sort T T Fm)
    (hEE : Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) *
        (Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) =
      Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) :
    relRule Y T (Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) := by
  obtain ⟨hP, hQ, hM, hH, -⟩ := isPlace_legs hpc
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  set Pp := numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) with hPp
  have hPc := numProj_actsCommute R T
  have hFl : ∀ η, Fm * adjLeft Fo sort η = adjLeft Fo sort η * Fm := fun η => (hFc η).1
  have hFr' : ∀ η, Fm * adjRight Fo sort ((shoreKindCharts M).strCarrier T) η =
      adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * Fm := fun η => (hFc η).2
  have hEl : ∀ η, Fm * Pp * adjLeft Fo sort η = adjLeft Fo sort η * (Fm * Pp) := fun η => by
    rw [Matrix.mul_assoc, (hPc η).1, ← Matrix.mul_assoc, hFl, Matrix.mul_assoc]
  have hEr : ∀ η, Fm * Pp * adjRight Fo sort ((shoreKindCharts M).strCarrier T) η =
      adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * (Fm * Pp) := fun η => by
    rw [Matrix.mul_assoc, (hPc η).2, ← Matrix.mul_assoc, hFr', Matrix.mul_assoc]
  set J := padStringMap (K := Ks) (pc := pc) T T Pp with hJ
  set Fp := padStringMap (K := Ks) (pc := pc) T T Fm with hFp
  set Dp := padStringMap (K := Ks) (pc := pc) T T (Fm * Pp) with hDp
  have hDJ : Fp * J = Dp := padStringMap_mul T T T Fm Pp (fun η => (hPc η).1) (fun η => (hPc η).2) hP hQ
  have hDD : Dp * Dp = Dp := by
    rw [hDp, padStringMap_mul T T T (Fm * Pp) (Fm * Pp) hEl hEr hP hQ, hEE]
  have hQD : returning Ks sort pc (padded T) * Dp = Dp := returning_padStringMap hpc T T _
  have hJc := pass_comm_numProj R hpc Y halike T
  rw [← hJ] at hJc
  have hsq : X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Dp) = (Dp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T := by
    by_cases hD0 : Dp = 0
    · rw [hD0, Matrix.kronecker_zero, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
    · have hF0 : Fp ≠ 0 := fun h0 => hD0 (by rw [← hDJ, h0, Matrix.zero_mul])
      obtain ⟨U, hU⟩ := GradeZeroRange.pass_map_rule lxfer xfer roots conj keep positive hpc X T T Fp
        (padStringMap_realisable xfer roots conj keep positive hpc T T Fm hFr) (returning_padStringMap hpc T T Fm)
        (padStringMap_returning hpc T T Fm) hF0
      have hsqU : X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Dp) =
          (Dp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T * (U ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) := by
        have hUJ : (U ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ J) =
            ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ J) * (U ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_one, Matrix.one_mul]
        calc X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Dp)
            = X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Fp) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ J) := by
              rw [Matrix.mul_assoc, oneKron_mul_oneKron_pad, hDJ]
          _ = (Fp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * (X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ J)) *
                (U ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) := by
              rw [hU, Matrix.mul_assoc _ (U ⊗ₖ _), hUJ]; simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [hJc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hDJ, Matrix.one_mul]
      have hU1 := unit_of_idem_square (X.pass T) (returning Ks sort pc (padded T)) Dp U hDD hQD
        (GradeZeroRange.pass_unitary (GradeZeroRange.keepsAll xfer conj keep X) T).1 hD0 hsqU
      rw [hsqU, hU1, Matrix.one_kronecker_one, Matrix.mul_one]
  exact liftPassage_anchor_of_padded Y.Λ (legSize M) (legSize M) (mul_ne_zero hm hm) hM hH hP hQ T T
    (Y.isPass T) (Y.isPass T) (Fm * Pp) hEl hEr hsq

/-- **A lift passes `g : 𝒩 → 𝒩 ⊗ T` unchanged, read at a unit `v`**: `R_{X,T} (1 ⊗ g) (1 ⊗ v) = (g ⊗ 1) B (v ⊗ 1)`;
at `v = 1` this is `LiftPassesUnchanged`, at `v = P 1` it is the same statement for the numberings. -/
def LiftPassesUnchangedAt {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) (g : Matrix (G × strType q T) G ℂ)
    (v : G → ℂ) : Prop :=
  Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) * (Matrix.of fun (p : Y.Λ.L × G) (x : Y.Λ.L) =>
      if p.1 = x then v p.2 else 0) =
    (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight Fo sort) Y.Λ.bim.l *
      (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then v p.1 else 0)

theorem oneKron_mul_insUnit {A B L : Type} [Fintype A] [Fintype B] [Fintype L] [DecidableEq L]
    (g : Matrix A B ℂ) (v : B → ℂ) :
    ((1 : Matrix L L ℂ) ⊗ₖ g) * (Matrix.of fun (p : L × B) (x : L) => if p.1 = x then v p.2 else 0) =
      Matrix.of fun (p : L × A) (x : L) => if p.1 = x then (g *ᵥ v) p.2 else 0 := by
  ext ⟨a, t⟩ x
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : a = x
  · subst h; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp [h, Matrix.mulVec, dotProduct, Matrix.one_apply]

theorem kronOne_mul_insUnit {A B L : Type} [Fintype A] [Fintype B] [Fintype L] [DecidableEq L]
    (g : Matrix A B ℂ) (v : B → ℂ) :
    (g ⊗ₖ (1 : Matrix L L ℂ)) * (Matrix.of fun (p : B × L) (x : L) => if p.2 = x then v p.1 else 0) =
      Matrix.of fun (p : A × L) (x : L) => if p.2 = x then (g *ᵥ v) p.1 else 0 := by
  ext ⟨t, a⟩ x
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : a = x
  · subst h; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp [h, Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- **For a map vanishing off the numberings, passing it unchanged at the unit of the numberings is passing it
unchanged** (`g P = g`). -/
theorem liftPassesUnchanged_of_numbered {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) (g : Matrix (G × strType q T) G ℂ)
    (hgP : g * numProj R = g) (h : LiftPassesUnchangedAt Y T g (numUnit R)) : LiftPassesUnchanged Y T g := by
  have hB := balanceWith_commute_left (sort := sort) (rX := listRight Fo sort) (lX' := Y.Λ.bim.l)
    (A := numProj R) (fun η => numProj_listRight_comm R η)
  have hv : g *ᵥ numUnit R = g *ᵥ (Fo).frameUnit sort := by
    rw [numUnit, Matrix.mulVec_mulVec, hgP]
  unfold LiftPassesUnchangedAt at h
  unfold LiftPassesUnchanged
  have e0 : (Matrix.of fun (p : Y.Λ.L × G) (x : Y.Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
      Matrix.of fun (p : Y.Λ.L × G) (x : Y.Λ.L) => if p.1 = x then (Fo).frameUnit sort p.2 else 0 := rfl
  have e0' : (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (1 : ℂ) else 0) =
      Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (Fo).frameUnit sort p.1 else 0 := rfl
  rw [e0, e0']
  have eL : Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) * (Matrix.of fun (p : Y.Λ.L × G) (x : Y.Λ.L) =>
      if p.1 = x then (Fo).frameUnit sort p.2 else 0) = Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) *
        (Matrix.of fun (p : Y.Λ.L × G) (x : Y.Λ.L) => if p.1 = x then numUnit R p.2 else 0) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, oneKron_mul_insUnit, oneKron_mul_insUnit, hv]
  have hg' : g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) =
      (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (numProj R ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, hgP, Matrix.one_mul]
  have hu : (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then numUnit R p.1 else 0) =
      (numProj R ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (Fo).frameUnit sort p.1 else 0) := by
    rw [kronOne_mul_insUnit]; rfl
  have eR : (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight Fo sort) Y.Λ.bim.l *
      (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (Fo).frameUnit sort p.1 else 0) =
      (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight Fo sort) Y.Λ.bim.l *
        (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then numUnit R p.1 else 0) := by
    calc _ = (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (numProj R ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
          balanceWith sort (listRight Fo sort) Y.Λ.bim.l *
          (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (Fo).frameUnit sort p.1 else 0) := by
          rw [← hg']
      _ = (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (((numProj R ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
          balanceWith sort (listRight Fo sort) Y.Λ.bim.l) *
          (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (Fo).frameUnit sort p.1 else 0)) := by
          simp only [Matrix.mul_assoc]
      _ = (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (balanceWith sort (listRight Fo sort) Y.Λ.bim.l *
          ((numProj R ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
          (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (Fo).frameUnit sort p.1 else 0))) := by
          rw [hB]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hu]; simp only [Matrix.mul_assoc]
  rw [eL, eR]
  exact h

/-- `R_{P η} ⊗ ⋯`: on a wire with lists adjoined, the right action of a vector of the regular range is the right
action followed by the projection onto the numberings. -/
theorem adjRight_numProj_mulVec {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (Fo).Carrier Y) (η : G → ℂ) :
    adjRight Fo sort Pc (numProj R *ᵥ η) = (numProj R ⊗ₖ (1 : Matrix Y Y ℂ)) * adjRight Fo sort Pc η := by
  have hu := CodeFamily.cablePass_unitary (fun i => Pc.pass (sort i)) (fun i => Pc.magic (sort i))
  have e : (1 : Matrix Y Y ℂ) ⊗ₖ listRight Fo sort (numProj R *ᵥ η) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ numProj R) * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight Fo sort η) := by
    rw [listRight_numProj_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [adjRight_eq_conj, adjRight_eq_conj, e, ← adjRight_numUnit R Pc, adjRight_eq_conj, listRight_numUnit]
  change _ = ((shoreFamily M).framePassage Pc sort)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ numProj R) * (shoreFamily M).framePassage Pc sort *
    (((shoreFamily M).framePassage Pc sort)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight Fo sort η) * (shoreFamily M).framePassage Pc sort)
  calc ((shoreFamily M).framePassage Pc sort)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ numProj R) * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight Fo sort η)) *
        (shoreFamily M).framePassage Pc sort
      = ((shoreFamily M).framePassage Pc sort)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ numProj R) *
          ((shoreFamily M).framePassage Pc sort * ((shoreFamily M).framePassage Pc sort)ᴴ) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ listRight Fo sort η) * (shoreFamily M).framePassage Pc sort := by
        rw [hu.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The equivariances of a map vanishing off the numberings, for numbered coefficients, are its equivariances.** -/
theorem numbered_equivariance {T : List Bool} (g : Matrix (G × strType q T) G ℂ)
    (hPg : (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * g = g) (hgP : g * numProj R = g)
    (hgl : ∀ η, numProj R *ᵥ η = η → g * listLeft Fo sort η = adjLeft Fo sort η * g)
    (hgr : ∀ η, numProj R *ᵥ η = η →
      g * listRight Fo sort η = adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * g) :
    (∀ η, g * listLeft Fo sort η = adjLeft Fo sort η * g) ∧
      (∀ η, g * listRight Fo sort η = adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * g) := by
  have hfix : ∀ η, numProj R *ᵥ (numProj R *ᵥ η) = numProj R *ᵥ η := fun η => by
    rw [Matrix.mulVec_mulVec, numProj_idem]
  refine ⟨fun η => ?_, fun η => ?_⟩
  · calc g * listLeft Fo sort η = g * (numProj R * listLeft Fo sort η) := by
          rw [← Matrix.mul_assoc, hgP]
      _ = adjLeft Fo sort (numProj R *ᵥ η) * g := by
          rw [← listLeft_numProj_mulVec, hgl _ (hfix η)]
      _ = adjLeft Fo sort η * g := by
          rw [adjLeft, listLeft_numProj_mulVec, numProj_listLeft_comm, ← Matrix.mul_one (1 : Matrix (strType q T) _ ℂ),
            Matrix.mul_kronecker_mul, Matrix.mul_assoc, hPg]
  · calc g * listRight Fo sort η = g * (numProj R * listRight Fo sort η) := by
          rw [← Matrix.mul_assoc, hgP]
      _ = adjRight Fo sort ((shoreKindCharts M).strCarrier T) (numProj R *ᵥ η) * g := by
          rw [← listRight_numProj_mulVec, hgr _ (hfix η)]
      _ = adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * g := by
          rw [adjRight_numProj_mulVec, ← adjLeft_numUnit R,
            adjLeft_adjRight_comm Fo sort _ (numUnit R) η, Matrix.mul_assoc, adjLeft_numUnit, hPg]

/-- **Lemma 15.60, the anchor rule (L5) for the restrictions to the numberings**, from the anchor rule with lists:
for a realisable map `F : 𝒩 ⊗ T → 𝒩 ⊗ T'` with lists that commutes with the two actions and a numbered anchor
`g : 𝒩 → 𝒩 ⊗ T` (zero off the numberings, `P_T g = g = g P`, equivariant for numbered coefficients, with `F g ≠ 0`),
such that the lift passes `g` and `F g` unchanged at the unit `P 1` of the numberings, the restriction
`F₀ = P_{T'} F` satisfies `R_{X,T'} (1 ⊗ F₀) = (F₀ ⊗ 1) R_{X,T}`, and its adjoint the same. -/
theorem rule_L5_numberings_of_rule_L5 {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) (hL5 : rule_L5 Y)
    (halike : Y.Λ.bim.l (numUnit R) = Y.Λ.bim.r (numUnit R)) (T T' : List Bool)
    (Fm : Matrix (G × strType q T') (G × strType q T) ℂ) (g : Matrix (G × strType q T) G ℂ)
    (hFr : (shoreKindCharts M).Realisable sort T T' Fm) (hFc : ActsCommute M sort T T' Fm)
    (hPg : (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * g = g) (hgP : g * numProj R = g)
    (hgl : ∀ η, numProj R *ᵥ η = η → g * listLeft Fo sort η = adjLeft Fo sort η * g)
    (hgr : ∀ η, numProj R *ᵥ η = η →
      g * listRight Fo sort η = adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * g)
    (hFg : Fm * g ≠ 0) (hpg : LiftPassesUnchangedAt Y T g (numUnit R))
    (hpFg : LiftPassesUnchangedAt Y T' (Fm * g) (numUnit R)) :
    anchorRule Y T T' ((numProj R ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * Fm) ∧
      anchorRule Y T' T ((numProj R ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * Fm)ᴴ := by
  obtain ⟨hgl', hgr'⟩ := numbered_equivariance R g hPg hgP hgl hgr
  have hFgP : Fm * g * numProj R = Fm * g := by rw [Matrix.mul_assoc, hgP]
  obtain ⟨h1, h2⟩ := hL5 T T' Fm g hFr hFc hgl' hgr' hFg (liftPassesUnchanged_of_numbered R Y T g hgP hpg)
    (liftPassesUnchanged_of_numbered R Y T' (Fm * g) hFgP hpFg)
  have hT := (liftPassage_numUnit R Y.Λ T (Y.isPass T) halike).2
  have hT' := (liftPassage_numUnit R Y.Λ T' (Y.isPass T') halike).2
  set Pp' := numProj R ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ) with hPp'
  set Pp := numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) with hPp
  have hPh : Pp'ᴴ = Pp' := numProj_kron_herm R
  have hcomm : Fm * Pp = Pp' * Fm := by
    rw [hPp, hPp', ← adjLeft_numUnit R, ← adjLeft_numUnit R]
    exact (hFc (numUnit R)).1
  refine ⟨?_, ?_⟩
  · unfold anchorRule at h1 ⊢
    rw [← oneKron_mul_oneKron_pad, ← Matrix.mul_assoc, hT', Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · unfold anchorRule at h2 ⊢
    rw [Matrix.conjTranspose_mul, hPh, ← oneKron_mul_oneKron_pad, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, hT',
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **Lemma 15.60, the anchor rule (L5) for the restrictions to the numberings**, at the shores: at a place whose host
has a unit transparent for the fine classes (7d), for every lift on which the numberings act alike. -/
theorem rule_L5_numberings (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc)
    (h7 : ∀ b, Transparent (finePassOf (FP []) b) (hostUnit M sort pc)) {X : GradeZeroRange M d sort pc FP}
    (Y : Lifted X) (halike : Y.Λ.bim.l (numUnit R) = Y.Λ.bim.r (numUnit R)) (T T' : List Bool)
    (Fm : Matrix (G × strType q T') (G × strType q T) ℂ) (g : Matrix (G × strType q T) G ℂ)
    (hFr : (shoreKindCharts M).Realisable sort T T' Fm) (hFc : ActsCommute M sort T T' Fm)
    (hPg : (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * g = g) (hgP : g * numProj R = g)
    (hgl : ∀ η, numProj R *ᵥ η = η → g * listLeft Fo sort η = adjLeft Fo sort η * g)
    (hgr : ∀ η, numProj R *ᵥ η = η →
      g * listRight Fo sort η = adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * g)
    (hFg : Fm * g ≠ 0) (hpg : LiftPassesUnchangedAt Y T g (numUnit R))
    (hpFg : LiftPassesUnchangedAt Y T' (Fm * g) (numUnit R)) :
    anchorRule Y T T' ((numProj R ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * Fm) ∧
      anchorRule Y T' T ((numProj R ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * Fm)ᴴ :=
  rule_L5_numberings_of_rule_L5 R Y (rule_L5_shore_succ lxfer xfer roots conj keep positive hpc h7 Y) halike T T' Fm
    g hFr hFc hPg hgP hgl hgr hFg hpg hpFg

end Shore

end SymPlGH.Paper.Section15Steps
