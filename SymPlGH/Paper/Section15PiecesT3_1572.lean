module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15BundlesLegMates
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsLiftsCross
public import SymPlGH.Paper.Section15BundlesLegsCons
public import SymPlGH.Paper.Section15CutsLongerListCarrier
public import SymPlGH.Evaluation.Odd.Codes.FrobPairPass
public import SymPlGH.Paper.Section15PiecesPassages1572

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a)

Paper: Lemma 15.76; Lemma 15.75; Section 15.4.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### An operator carried past a wire by the passage of `𝒩` -/

section PassOver

variable {k : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Fin k) (Fin k × Y) ℂ)

/-- **A map of `𝒩 ⊗ T` into `𝒩 ⊗ T′` carried past a wire `Y`** by a passage `c : 𝒩 ⊗ Y → Y ⊗ 𝒩`:
`(c^* ⊗ 1)(1_Y ⊗ X)(c ⊗ 1)` from `(𝒩 ⊗ Y) ⊗ T` to `(𝒩 ⊗ Y) ⊗ T′`. -/
def passOver {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (X : Matrix (Fin k × T') (Fin k × T) ℂ) : Matrix ((Fin k × Y) × T') ((Fin k × Y) × T) ℂ :=
  (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
    ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
    (c ⊗ₖ (1 : Matrix T T ℂ))

variable {c}
variable {T T' T'' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype T'']
  [DecidableEq T'']

theorem passOver_mul (hc : c * cᴴ = 1) (X : Matrix (Fin k × T'') (Fin k × T') ℂ)
    (X' : Matrix (Fin k × T') (Fin k × T) ℂ) :
    passOver c X * passOver c X' = passOver c (X * X') := by
  unfold passOver
  have h1 : (c ⊗ₖ (1 : Matrix T' T' ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have h2 : ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ X').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (X * X')).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  calc _ = (cᴴ ⊗ₖ (1 : Matrix T'' T'' ℂ)) *
        ((((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
          ((c ⊗ₖ (1 : Matrix T' T' ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ))) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ X').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
        (c ⊗ₖ (1 : Matrix T T ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one, h2]

theorem passOver_conjTranspose (X : Matrix (Fin k × T') (Fin k × T) ℂ) :
    (passOver c X)ᴴ = passOver c Xᴴ := by
  unfold passOver
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem passOver_one (hc : cᴴ * c = 1) : passOver c (1 : Matrix (Fin k × T) (Fin k × T) ℂ) = 1 := by
  unfold passOver
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hc,
    Matrix.one_mul, Matrix.one_kronecker_one]

theorem passOver_add (X X' : Matrix (Fin k × T') (Fin k × T) ℂ) :
    passOver c (X + X') = passOver c X + passOver c X' := by
  unfold passOver
  have h : ((1 : Matrix Y Y ℂ) ⊗ₖ (X + X')).submatrix (Equiv.prodAssoc Y (Fin k) T') (Equiv.prodAssoc Y (Fin k) T) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) +
        ((1 : Matrix Y Y ℂ) ⊗ₖ X').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [Matrix.kronecker_add]; rfl
  rw [h, Matrix.mul_add, Matrix.add_mul]

theorem passOver_smul (a : ℂ) (X : Matrix (Fin k × T') (Fin k × T) ℂ) :
    passOver c (a • X) = a • passOver c X := by
  unfold passOver
  have h : ((1 : Matrix Y Y ℂ) ⊗ₖ (a • X)).submatrix (Equiv.prodAssoc Y (Fin k) T') (Equiv.prodAssoc Y (Fin k) T) =
      a • ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [Matrix.kronecker_smul]; rfl
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

end PassOver

/-! ### Placing a map of strings between two strings -/

section Place

variable {q k : ℕ} {ι : Type}

/-- The coordinates of `(Vᵛ V)^(A ++ B)` as those of `(Vᵛ V)^A ⊗ (Vᵛ V)^B`. -/
def dwSplit : (A B : List ι) →
    strType q (doubledWord (A ++ B).length) ≃ strType q (doubledWord A.length) × strType q (doubledWord B.length)
  | [], _ => (Equiv.punitProd _).symm
  | _ :: A, B => (Equiv.prodCongr (Equiv.refl (Fin q)) ((Equiv.prodCongr (Equiv.refl (Fin q)) (dwSplit A B)).trans
      (Equiv.prodAssoc _ _ _).symm)).trans (Equiv.prodAssoc _ _ _).symm

/-- The coordinates of `𝒩 ⊗ (Vᵛ V)^(A ++ B)` as those of `(𝒩 ⊗ (Vᵛ V)^A) ⊗ (Vᵛ V)^B`. -/
def numSplit (A B : List ι) :
    Fin k × strType q (doubledWord (A ++ B).length) ≃
      (Fin k × strType q (doubledWord A.length)) × strType q (doubledWord B.length) :=
  (Equiv.prodCongr (Equiv.refl _) (dwSplit A B)).trans (Equiv.prodAssoc _ _ _).symm

variable (c : Matrix (strType q [false, true] × Fin k) (Fin k × strType q [false, true]) ℂ)

/-- **A map of strings placed between two strings** (Section 15.4): for a map `f` from `𝒩 ⊗ (Vᵛ V)^B` to
`𝒩 ⊗ (Vᵛ V)^A`, the map `1_L ⊗ f ⊗ 1_R` from `𝒩 ⊗ (Vᵛ V)^(L B R)` to `𝒩 ⊗ (Vᵛ V)^(L A R)`, the algebra `𝒩`
carried past the doubled wires of `L` by its passage `c`. -/
def placeBetween : (L : List ι) → (A B Rw : List ι) →
    Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ →
    Matrix (Fin k × strType q (doubledWord (L ++ (A ++ Rw)).length))
      (Fin k × strType q (doubledWord (L ++ (B ++ Rw)).length)) ℂ
  | [], A, B, Rw, f =>
    (f ⊗ₖ (1 : Matrix (strType q (doubledWord Rw.length)) (strType q (doubledWord Rw.length)) ℂ)).submatrix
      (numSplit A Rw) (numSplit B Rw)
  | _ :: L, A, B, Rw, f =>
    (passOver c (placeBetween L A B Rw f)).submatrix (doubledSplit _) (doubledSplit _)

variable {c}

theorem placeBetween_mul (hc : c * cᴴ = 1) : ∀ (L A B B' Rw : List ι)
    (f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ)
    (g : Matrix (Fin k × strType q (doubledWord B.length)) (Fin k × strType q (doubledWord B'.length)) ℂ),
    placeBetween c L A B Rw f * placeBetween c L B B' Rw g = placeBetween c L A B' Rw (f * g)
  | [], A, B, B', Rw, f, g => by
    simp only [placeBetween]
    refine (Matrix.submatrix_mul_equiv _ _ _ (numSplit B Rw) _).trans ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  | _ :: L, A, B, B', Rw, f, g => by
    simp only [placeBetween]
    refine (Matrix.submatrix_mul_equiv _ _ _ (doubledSplit (L ++ (B ++ Rw)).length) _).trans ?_
    rw [passOver_mul hc, placeBetween_mul hc L A B B' Rw f g]

theorem placeBetween_conjTranspose : ∀ (L A B Rw : List ι)
    (f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ),
    (placeBetween c L A B Rw f)ᴴ = placeBetween c L B A Rw fᴴ
  | [], A, B, Rw, f => by
    simp only [placeBetween]
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  | _ :: L, A, B, Rw, f => by
    simp only [placeBetween]
    rw [Matrix.conjTranspose_submatrix, passOver_conjTranspose, placeBetween_conjTranspose L A B Rw f]

theorem placeBetween_one (hc : cᴴ * c = 1) : ∀ (L A Rw : List ι),
    placeBetween c L A A Rw (1 : Matrix (Fin k × strType q (doubledWord A.length)) _ ℂ) = 1
  | [], A, Rw => by
    simp only [placeBetween]
    rw [Matrix.one_kronecker_one]
    exact Matrix.submatrix_one_equiv (numSplit A Rw)
  | _ :: L, A, Rw => by
    simp only [placeBetween]
    rw [placeBetween_one hc L A Rw, passOver_one hc]
    exact Matrix.submatrix_one_equiv (doubledSplit (L ++ (A ++ Rw)).length)

theorem placeBetween_add : ∀ (L A B Rw : List ι)
    (f g : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ),
    placeBetween c L A B Rw (f + g) = placeBetween c L A B Rw f + placeBetween c L A B Rw g
  | [], A, B, Rw, f, g => by
    simp only [placeBetween]
    rw [Matrix.add_kronecker]; rfl
  | _ :: L, A, B, Rw, f, g => by
    simp only [placeBetween]
    rw [placeBetween_add L A B Rw f g, passOver_add]; rfl

theorem placeBetween_smul (a : ℂ) : ∀ (L A B Rw : List ι)
    (f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ),
    placeBetween c L A B Rw (a • f) = a • placeBetween c L A B Rw f
  | [], A, B, Rw, f => by
    simp only [placeBetween]
    rw [Matrix.smul_kronecker]; rfl
  | _ :: L, A, B, Rw, f => by
    simp only [placeBetween]
    rw [placeBetween_smul a L A B Rw f, passOver_smul]; rfl

end Place

/-! ### Systems of labelled arcs -/

section Arcs

variable {q k : ℕ} {ι : Type}

/-- **The cup of a doubled wire and of its dual**: two nested cups of legs on `Vᵛ V Vᵛ V`, the outer one joining the
first and the last leg and the inner one the two middle legs, with the standard cups of the legs. -/
def doubledCup : Matrix (strType q (doubledWord 2)) (strType q (doubledWord 0)) ℂ :=
  Matrix.of fun t _ => if t.1 = t.2.2.2.1 ∧ t.2.1 = t.2.2.1 then 1 else 0

variable (c : Matrix (strType q [false, true] × Fin k) (Fin k × strType q [false, true]) ℂ)
  (Θ : ι → Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
  (Sc : (Fin k → ℂ) → Prop) (𝒩 : RegAlgebra (Fin k) ℂ)

/-- A map of strings placed in front of a string `M₂`: `f ⊗ 1_{M₂}`. -/
def placeFront (M₁ M₂ : List ι)
    (f : Matrix (Fin k × strType q (doubledWord M₁.length)) (Fin k × strType q (doubledWord 0)) ℂ) :
    Matrix (Fin k × strType q (doubledWord (M₁ ++ M₂).length)) (Fin k × strType q (doubledWord M₂.length)) ℂ :=
  placeBetween c [] M₁ [] M₂ f

/-- A map of strings inserted at the junction of `U` and `V`: `1_U ⊗ g ⊗ 1_V`. -/
def placeInside (U Mi V : List ι)
    (g : Matrix (Fin k × strType q (doubledWord Mi.length)) (Fin k × strType q (doubledWord 0)) ℂ) :
    Matrix (Fin k × strType q (doubledWord (U ++ (Mi ++ V)).length))
      (Fin k × strType q (doubledWord (U ++ V).length)) ℂ :=
  placeBetween c U Mi [] V g

/-- **A system of labelled arcs** on a string of pieces with the projections `Θ x` (Lemma 15.76): a map from `𝒩`
into `𝒩 ⊗ (Vᵛ V)^M` generated by the cup of a doubled wire and its dual from `𝒩`; two systems side by side; a
system enclosed by another, inserted at the junction between its two ends; the projection of a piece applied at one
point; and the cut by a scalar of the lifts (`Sc`, a realisable central projection or a cut) from the left. -/
inductive ArcSystemM : (M : List ι) →
    Matrix (Fin k × strType q (doubledWord M.length)) (Fin k × strType q (doubledWord 0)) ℂ → Prop
  | cup (x y : ι) : ArcSystemM [x, y] ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup)
  | side {M₁ M₂ : List ι} {f g} : ArcSystemM M₁ f → ArcSystemM M₂ g →
      ArcSystemM (M₁ ++ M₂) (placeFront c M₁ M₂ f * g)
  | enclose {U V Mi : List ι} {f g} : ArcSystemM (U ++ V) f → ArcSystemM Mi g →
      ArcSystemM (U ++ (Mi ++ V)) (placeInside c U Mi V g * f)
  | reader {U V : List ι} (x : ι) {f} : ArcSystemM (U ++ ([x] ++ V)) f →
      ArcSystemM (U ++ ([x] ++ V)) (placeBetween c U [x] [x] V (Θ x) * f)
  | cut {M : List ι} {z : Fin k → ℂ} {f} : Sc z → ArcSystemM M f →
      ArcSystemM M ((leftMulR 𝒩 z ⊗ₖ (1 : Matrix (strType q (doubledWord M.length)) _ ℂ)) * f)

variable {c Θ Sc 𝒩}

/-- **Every system of labelled arcs is passed by whatever passes its generators** (the induction of
(15.arcpass)): a property of maps of strings that holds for the cups, is kept by composition, by placing between two
strings, by the projections of the pieces and by the cuts by the scalars of the lifts, holds for every system of
labelled arcs. -/
theorem arcSystemM_induction
    (Pa : ∀ {A B : List ι}, Matrix (Fin k × strType q (doubledWord A.length))
      (Fin k × strType q (doubledWord B.length)) ℂ → Prop)
    (hcup : ∀ x y : ι, Pa (A := [x, y]) (B := []) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup))
    (hcomp : ∀ {A B C : List ι} (f : Matrix (Fin k × strType q (doubledWord A.length))
      (Fin k × strType q (doubledWord B.length)) ℂ) (g : Matrix (Fin k × strType q (doubledWord B.length))
      (Fin k × strType q (doubledWord C.length)) ℂ), Pa f → Pa g → Pa (f * g))
    (hplace : ∀ (L A B Rw : List ι) (f : Matrix (Fin k × strType q (doubledWord A.length))
      (Fin k × strType q (doubledWord B.length)) ℂ), Pa f → Pa (placeBetween c L A B Rw f))
    (hΘ : ∀ x : ι, Pa (A := [x]) (B := [x]) (Θ x))
    (hcut : ∀ (M : List ι) (z : Fin k → ℂ), Sc z →
      Pa (A := M) (B := M) (leftMulR 𝒩 z ⊗ₖ (1 : Matrix (strType q (doubledWord M.length)) _ ℂ)))
    {M : List ι} {a} (ha : ArcSystemM c Θ Sc 𝒩 M a) : Pa (A := M) (B := []) a := by
  induction ha with
  | cup x y => exact hcup x y
  | @side M₁ M₂ f g _ _ ihf ihg => exact hcomp (A := M₁ ++ M₂) (B := M₂) (C := []) _ _ (hplace [] M₁ [] M₂ f ihf) ihg
  | @enclose U V Mi f g _ _ ihf ihg =>
    exact hcomp (A := U ++ (Mi ++ V)) (B := U ++ V) (C := []) _ _ (hplace U Mi [] V g ihg) ihf
  | reader x _ ih => exact hcomp _ _ (hplace _ _ _ _ _ (hΘ x)) ih
  | cut hz _ ih => exact hcomp _ _ (hcut _ _ hz) ih

end Arcs

/-! ### The insertion of a system of arcs -/

section Insertion

variable {q k : ℕ} {ι : Type} {c : Matrix (strType q [false, true] × Fin k) (Fin k × strType q [false, true]) ℂ}

variable (c) in
/-- **The insertion of arcs** `J = 1_{T₁} ⊗ arc ⊗ 1_{T₂}` (Lemma 15.76): the map `arc` from `𝒩` into the string
`T_I` placed between `T₁` and `T₂`, from `𝒩 ⊗ (Vᵛ V)^(T₁ T₂)` to `𝒩 ⊗ (Vᵛ V)^(T₁ T_I T₂)`. -/
def insJM (T₁ TI T₂ : List ι)
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ) :
    Matrix (Fin k × strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
      (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ :=
  placeBetween c T₁ TI [] T₂ a

variable (c) in
/-- **The insertion** `ins(X) = J X J^*` of a system of arcs into an operator `X` of `T₁ T₂`. -/
def insM (T₁ TI T₂ : List ι)
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ)
    (X : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length))
      (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ) :
    Matrix (Fin k × strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
      (Fin k × strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ :=
  insJM c T₁ TI T₂ a * X * (insJM c T₁ TI T₂ a)ᴴ

/-- `J^* J` is `arc^* arc` placed at the junction of `T₁` and `T₂`. -/
theorem insJM_adj_mul (hc : c * cᴴ = 1) (T₁ TI T₂ : List ι)
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ) :
    (insJM c T₁ TI T₂ a)ᴴ * insJM c T₁ TI T₂ a = placeBetween c T₁ [] [] T₂ (aᴴ * a) := by
  unfold insJM
  rw [placeBetween_conjTranspose, placeBetween_mul hc]

/-- `J J^*` is `arc arc^*` placed on `T_I`. -/
theorem insJM_mul_adj (hc : c * cᴴ = 1) (T₁ TI T₂ : List ι)
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ) :
    insJM c T₁ TI T₂ a * (insJM c T₁ TI T₂ a)ᴴ = placeBetween c T₁ TI TI T₂ (a * aᴴ) := by
  unfold insJM
  rw [placeBetween_conjTranspose, placeBetween_mul hc]

/-- **`J J^* = ϰ E`**, `E` the projection `E_arc = ϰ⁻¹ arc arc^*` placed on `T_I`. -/
theorem insJM_mul_adj_eq (hc : c * cᴴ = 1) (T₁ TI T₂ : List ι)
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ)
    {κ : ℂ} (hκ : κ ≠ 0) :
    insJM c T₁ TI T₂ a * (insJM c T₁ TI T₂ a)ᴴ = κ • placeBetween c T₁ TI TI T₂ (κ⁻¹ • (a * aᴴ)) := by
  rw [insJM_mul_adj hc, placeBetween_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul]

/-- **`E_arc` is a projection** when `arc^* arc = ϰ k` for a projection `k` of `𝒩 ⊗ 1` fixing `arc`. -/
theorem arcProj_mul_self {TI : List ι}
    (a : Matrix (Fin k × strType q (doubledWord (TI : List ι).length)) (Fin k × strType q (doubledWord 0)) ℂ)
    {κ : ℂ} (hκ : κ ≠ 0) {P : Matrix (Fin k × strType q (doubledWord 0)) (Fin k × strType q (doubledWord 0)) ℂ}
    (haa : aᴴ * a = κ • P) (haP : a * P = a) :
    (κ⁻¹ • (a * aᴴ)) * (κ⁻¹ • (a * aᴴ)) = κ⁻¹ • (a * aᴴ) := by
  have h : a * aᴴ * (a * aᴴ) = κ • (a * aᴴ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, haa, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, haP]
  rw [smul_mul_smul_comm, h, smul_smul]
  congr 1
  field_simp

/-- **The insertion law** (Lemma 15.76, the vector of `ins(X)`): if the arcs pass `X`, `J X = Y J` for an
operator `Y` of `T₁ T_I T₂` (`Y = ch(ι x)`, the placement of the vector of `X` with the unit on `T_I`), and
`J J^* = ϰ E`, then `ins(X) = ϰ Y E`. -/
theorem insM_eq (hc : c * cᴴ = 1) (T₁ TI T₂ : List ι)
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ)
    {κ : ℂ} (hκ : κ ≠ 0)
    {X : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length))
      (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ}
    {Y : Matrix (Fin k × strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
      (Fin k × strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ}
    (hXY : insJM c T₁ TI T₂ a * X = Y * insJM c T₁ TI T₂ a) :
    insM c T₁ TI T₂ a X = κ • (Y * placeBetween c T₁ TI TI T₂ (κ⁻¹ • (a * aᴴ))) := by
  unfold insM
  rw [hXY, Matrix.mul_assoc, insJM_mul_adj_eq hc T₁ TI T₂ a hκ, Matrix.mul_smul]

end Insertion

/-! ### The interchange law of a string -/

section Interchange

variable {k : ℕ} {Y Y₀ : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₀] [DecidableEq Y₀]
  {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] (A : RegAlgebra (Fin k) ℂ)

/-- **An operator of left-multiplication type from `Y₀ ⊗ 𝒩` to `Y ⊗ 𝒩` passes `1 ⊗ S`** for every left-linear map
`S` of `𝒩 ⊗ T` into `𝒩 ⊗ T′`. -/
theorem leftType_kron_comm {F : Matrix (Y × Fin k) (Y₀ × Fin k) ℂ}
    (hF : ∀ w, F * ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ rightMulR A w) = ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A w) * F)
    {S : Matrix (Fin k × T') (Fin k × T) ℂ}
    (hS : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix T' T' ℂ)) * S = S * (leftMulR A x ⊗ₖ (1 : Matrix T T ℂ))) :
    (F ⊗ₖ (1 : Matrix T' T' ℂ)) *
        ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (F ⊗ₖ (1 : Matrix T T ℂ)) := by
  have hT := eq_leftType_of_comm_rightMul A hF
  ext ⟨⟨y, a⟩, t'⟩ ⟨⟨y', b⟩, t⟩
  have e1 : ((F ⊗ₖ (1 : Matrix T' T' ℂ)) *
      ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) ((y, a), t')
        ((y', b), t) =
      ∑ a₁, F (y, a) (y', a₁) * S (a₁, t') (b, t) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y', Finset.sum_comm, Finset.sum_eq_single t']
    · refine Finset.sum_congr rfl fun a₁ _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
    · intro t₁ _ ht; refine Finset.sum_eq_zero fun a₁ _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm ht]
    · simp
    · intro y₁ _ hy; refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun t₁ _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, hy]
    · simp
  have e2 : (((1 : Matrix Y Y ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      (F ⊗ₖ (1 : Matrix T T ℂ))) ((y, a), t') ((y', b), t) =
      ∑ a₁, S (a, t') (a₁, t) * F (y, a₁) (y', b) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y, Finset.sum_comm, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun a₁ _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
    · intro t₁ _ ht; refine Finset.sum_eq_zero fun a₁ _ => ?_
      simp [Matrix.kroneckerMap_apply, ht]
    · simp
    · intro y₁ _ hy; refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun t₁ _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, Ne.symm hy]
    · simp
  rw [e1, e2]
  have h1 : ∑ a₁, F (y, a) (y', a₁) * S (a₁, t') (b, t) =
      ∑ a₁, (∑ s, (∑ u, A.unit u * F (y, s) (y', u)) * A.mul a (s, a₁)) * S (a₁, t') (b, t) :=
    Finset.sum_congr rfl fun a₁ _ => by rw [hT y a y' a₁]
  have h2 : ∑ a₁, S (a, t') (a₁, t) * F (y, a₁) (y', b) =
      ∑ a₁, S (a, t') (a₁, t) * ∑ s, (∑ u, A.unit u * F (y, s) (y', u)) * A.mul a₁ (s, b) :=
    Finset.sum_congr rfl fun a₁ _ => by rw [hT y a₁ y' b]
  rw [h1, h2]
  exact leftType_pass A hS _ a t' b t

/-- **The interchange law** (Section 15.4, the strings `Y ⊗_𝒩 T`): for passages `c₀` of `𝒩` through `Y₀` and `c`
through `Y`, a map `f` of `𝒩 ⊗ Y₀` into `𝒩 ⊗ Y` that is right-linear (`c f c₀^*` commutes with the right
multiplications) and a left-linear map `S` placed after the wires commute: `(f ⊗ 1)(1 ⊗_𝒩 S) = (1 ⊗_𝒩 S)(f ⊗ 1)`. -/
theorem passOver_interchange {c : Matrix (Y × Fin k) (Fin k × Y) ℂ} {c₀ : Matrix (Y₀ × Fin k) (Fin k × Y₀) ℂ}
    (hc : cᴴ * c = 1) (hc' : c * cᴴ = 1) (hc₀ : c₀ᴴ * c₀ = 1) (hc₀' : c₀ * c₀ᴴ = 1)
    {f : Matrix (Fin k × Y) (Fin k × Y₀) ℂ}
    (hf : ∀ w, c * f * c₀ᴴ * ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ rightMulR A w) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A w) * (c * f * c₀ᴴ))
    {S : Matrix (Fin k × T') (Fin k × T) ℂ}
    (hS : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix T' T' ℂ)) * S = S * (leftMulR A x ⊗ₖ (1 : Matrix T T ℂ))) :
    (f ⊗ₖ (1 : Matrix T' T' ℂ)) * passOver c₀ S = passOver c S * (f ⊗ₖ (1 : Matrix T T ℂ)) := by
  have hfe : f = cᴴ * (c * f * c₀ᴴ) * c₀ := by
    simp only [← Matrix.mul_assoc, hc, Matrix.one_mul]; rw [Matrix.mul_assoc, hc₀, Matrix.mul_one]
  have hk : ∀ (U : Type) [Fintype U] [DecidableEq U], f ⊗ₖ (1 : Matrix U U ℂ) =
      (cᴴ ⊗ₖ (1 : Matrix U U ℂ)) * ((c * f * c₀ᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * (c₀ ⊗ₖ (1 : Matrix U U ℂ)) := by
    intro U _ _
    conv_lhs => rw [hfe]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have hcc : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (d : Matrix (Z × Fin k) (Fin k × Z) ℂ), d * dᴴ = 1 →
      ∀ (U : Type) [Fintype U] [DecidableEq U], (d ⊗ₖ (1 : Matrix U U ℂ)) * (dᴴ ⊗ₖ (1 : Matrix U U ℂ)) = 1 := by
    intro Z _ _ d hd U _ _
    rw [← Matrix.mul_kronecker_mul, hd, Matrix.one_mul, Matrix.one_kronecker_one]
  have key := leftType_kron_comm A hf hS
  unfold passOver
  rw [hk T', hk T]
  calc (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) * ((c * f * c₀ᴴ) ⊗ₖ (1 : Matrix T' T' ℂ)) *
        (c₀ ⊗ₖ (1 : Matrix T' T' ℂ)) *
        ((c₀ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
          ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (c₀ ⊗ₖ (1 : Matrix T T ℂ)))
      = (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) * (((c * f * c₀ᴴ) ⊗ₖ (1 : Matrix T' T' ℂ)) *
          ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
          (c₀ ⊗ₖ (1 : Matrix T T ℂ)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (c₀ ⊗ₖ (1 : Matrix T' T' ℂ)), hcc c₀ hc₀' T', Matrix.one_mul]
    _ = (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) * ((c * f * c₀ᴴ) ⊗ₖ (1 : Matrix T T ℂ))) *
          (c₀ ⊗ₖ (1 : Matrix T T ℂ)) := by rw [key]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (c ⊗ₖ (1 : Matrix T T ℂ)) (cᴴ ⊗ₖ (1 : Matrix T T ℂ)), hcc c hc' T, Matrix.one_mul]

end Interchange

/-! ### The passage of `𝒩` through a whole string -/

section Composite

variable {k : ℕ} {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']

theorem passOver_apply {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Fin k) (Fin k × Y) ℂ)
    (X : Matrix (Fin k × T') (Fin k × T) ℂ) (a a' : Fin k) (y y' : Y) (t' : T') (t : T) :
    passOver c X ((a, y), t') ((a', y'), t) =
      ∑ y₁, ∑ b, ∑ b', star (c (y₁, b) (a, y)) * X (b, t') (b', t) * c (y₁, b') (a', y') := by
  unfold passOver
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Matrix.one_apply, Matrix.conjTranspose_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]

/-- **The passage of `𝒩` through two wires, one after the other**: `𝒩 ⊗ Y₁ ⊗ Y₂ → Y₁ ⊗ 𝒩 ⊗ Y₂ → Y₁ ⊗ Y₂ ⊗ 𝒩`. -/
def passComp (c₁ : Matrix (Y₁ × Fin k) (Fin k × Y₁) ℂ) (c₂ : Matrix (Y₂ × Fin k) (Fin k × Y₂) ℂ) :
    Matrix ((Y₁ × Y₂) × Fin k) (Fin k × (Y₁ × Y₂)) ℂ :=
  Matrix.of fun p r => ∑ b, c₁ (p.1.1, b) (r.1, r.2.1) * c₂ (p.1.2, p.2) (b, r.2.2)

/-- **Passing two wires one after the other is passing them together.** -/
theorem passOver_passOver (c₁ : Matrix (Y₁ × Fin k) (Fin k × Y₁) ℂ) (c₂ : Matrix (Y₂ × Fin k) (Fin k × Y₂) ℂ)
    (X : Matrix (Fin k × T') (Fin k × T) ℂ) :
    passOver c₁ ((passOver c₂ X).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      (passOver (passComp c₁ c₂) X).submatrix (fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2))
        (fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2)) := by
  ext ⟨⟨a, y⟩, ⟨z, t'⟩⟩ ⟨⟨a', y'⟩, ⟨z', t⟩⟩
  rw [Matrix.submatrix_apply, passOver_apply, passOver_apply]
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, passOver_apply, passComp, Matrix.of_apply,
    Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [SymPlGH.Evaluation.Odd.Codes.sum_comm₄]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem passOver_submatrix {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Fin k) (Fin k × Y) ℂ)
    {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
    (X : Matrix (Fin k × T') (Fin k × T) ℂ) (g' : U' → T') (g : U → T) :
    passOver c (X.submatrix (Prod.map id g') (Prod.map id g)) =
      (passOver c X).submatrix (Prod.map id g') (Prod.map id g) := by
  ext ⟨⟨a, y⟩, u'⟩ ⟨⟨a', y'⟩, u⟩
  simp only [passOver_apply, Matrix.submatrix_apply, Prod.map_apply, id]

theorem passOver_reindexPassage {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (e : Z ≃ Y) (X : Matrix (Fin k × T') (Fin k × T) ℂ) :
    passOver (c.submatrix (Prod.map e id) (Prod.map id e)) X =
      (passOver c X).submatrix (Prod.map (Prod.map id e) id) (Prod.map (Prod.map id e) id) := by
  ext ⟨⟨a, y⟩, t'⟩ ⟨⟨a', y'⟩, t⟩
  simp only [passOver_apply, Matrix.submatrix_apply, Prod.map_apply, id]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl)

theorem passOver_reindexPassage' {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (e : Z ≃ Y) (X : Matrix (Fin k × T') (Fin k × T) ℂ) :
    passOver (c.submatrix (Equiv.prodCongr e (Equiv.refl _)) (Equiv.prodCongr (Equiv.refl _) e)) X =
      (passOver c X).submatrix (Prod.map (Prod.map id e) id) (Prod.map (Prod.map id e) id) :=
  passOver_reindexPassage c e X

/-- `passComp` as a product: `(1 ⊗ c₂)(c₁ ⊗ 1)`, reassociated. -/
theorem passComp_eq (c₁ : Matrix (Y₁ × Fin k) (Fin k × Y₁) ℂ) (c₂ : Matrix (Y₂ × Fin k) (Fin k × Y₂) ℂ) :
    passComp c₁ c₂ = ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ c₂).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      (c₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm := by
  ext ⟨⟨y, z⟩, j⟩ ⟨i, ⟨y', z'⟩⟩
  simp only [passComp, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.refl_apply]
  rw [Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single z']
    · simp; ring
    · intro z₁ _ hz; simp only [if_neg hz, mul_zero, zero_mul]
    · simp
  · intro y₁ _ hy; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun z₁ _ => ?_
    simp [Ne.symm hy]
  · simp

/-- The passage through two wires is unitary when the two passages are. -/
theorem passComp_unitary {c₁ : Matrix (Y₁ × Fin k) (Fin k × Y₁) ℂ} {c₂ : Matrix (Y₂ × Fin k) (Fin k × Y₂) ℂ}
    (h₁ : c₁ᴴ * c₁ = 1 ∧ c₁ * c₁ᴴ = 1) (h₂ : c₂ᴴ * c₂ = 1 ∧ c₂ * c₂ᴴ = 1) :
    (passComp c₁ c₂)ᴴ * passComp c₁ c₂ = 1 ∧ passComp c₁ c₂ * (passComp c₁ c₂)ᴴ = 1 := by
  rw [passComp_eq]
  set P := ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ c₂).submatrix (Equiv.prodAssoc Y₁ Y₂ (Fin k)) (Equiv.prodAssoc Y₁ (Fin k) Y₂)
  set Q := (c₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix (Equiv.refl _) (Equiv.prodAssoc (Fin k) Y₁ Y₂).symm
  have hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1 := by
    simp only [P, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    constructor
    · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, h₂.1, Matrix.one_mul, Matrix.one_kronecker_one]
      exact Matrix.submatrix_one_equiv _
    · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, h₂.2, Matrix.one_mul, Matrix.one_kronecker_one]
      exact Matrix.submatrix_one_equiv _
  have hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by
    simp only [Q, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    constructor
    · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, h₁.1, Matrix.one_mul,
        Matrix.one_kronecker_one]
      exact Matrix.submatrix_one_equiv _
    · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, h₁.2,
        Matrix.one_mul, Matrix.one_kronecker_one]
      exact Matrix.submatrix_one_equiv (Equiv.refl _)
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP.1, Matrix.one_mul, hQ.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ.2, Matrix.one_mul, hP.2]

/-- **Conjugating `1 ⊗ N` by the passage through two wires** is conjugating by the second, then carrying past the
first. -/
theorem passComp_conj_one_kron (c₁ : Matrix (Y₁ × Fin k) (Fin k × Y₁) ℂ) (c₂ : Matrix (Y₂ × Fin k) (Fin k × Y₂) ℂ)
    (N : Matrix (Fin k) (Fin k) ℂ) :
    (passComp c₁ c₂)ᴴ * ((1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) ⊗ₖ N) * passComp c₁ c₂ =
      (passOver c₁ (c₂ᴴ * ((1 : Matrix Y₂ Y₂ ℂ) ⊗ₖ N) * c₂)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm := by
  ext ⟨i, y, z⟩ ⟨i', y', z'⟩
  rw [Matrix.submatrix_apply, passOver_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, passComp, Matrix.of_apply, Equiv.prodAssoc_symm_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Prod.mk.injEq, ite_and]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun w _ => ?_
  conv_lhs => enter [2, v, 2, j', 2, b']; rw [Finset.sum_comm]
  conv_lhs => enter [2, v, 2, j']; rw [Finset.sum_comm]
  conv_lhs => enter [2, v]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => enter [2, v]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A physical operator beside the identity of `𝒩` is carried past a wire unchanged. -/
theorem passOver_one_kron {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × Fin k) (Fin k × Y) ℂ}
    (hc : cᴴ * c = 1) (g : Matrix T' T ℂ) :
    passOver c ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g) = (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ) ⊗ₖ g := by
  have h1 : ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g)).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) = (1 : Matrix (Y × Fin k) (Y × Fin k) ℂ) ⊗ₖ g := by
    ext ⟨⟨a, b⟩, t⟩ ⟨⟨a', b'⟩, t'⟩
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
  unfold passOver
  rw [h1, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hc]

/-- An operator beside an identity on the right is carried past a wire beside that identity. -/
theorem passOver_kron_one {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (X : Matrix (Fin k × T') (Fin k × T) ℂ) :
    passOver c ((X ⊗ₖ (1 : Matrix U U ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      ((passOver c X ⊗ₖ (1 : Matrix U U ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
  ext ⟨⟨a, y⟩, t', u⟩ ⟨⟨a', y'⟩, t, u'⟩
  simp only [passOver_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

theorem kron_one_mul' {A B C : Type} [Fintype B] (X : Matrix A B ℂ) (Y : Matrix B C ℂ) (U : Type) [Fintype U]
    [DecidableEq U] : (X * Y) ⊗ₖ (1 : Matrix U U ℂ) = (X ⊗ₖ (1 : Matrix U U ℂ)) * (Y ⊗ₖ (1 : Matrix U U ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **Carrying past two passages intertwined by a physical map** (the naturality of the passage of `𝒩`): if
`c₁ (1 ⊗ g) = (g ⊗ 1) c₀`, then `1 ⊗_𝒩 X` carried past `c₁` and past `c₀` are intertwined by `1 ⊗ g`. -/
theorem passOver_intertwine {Y₀ Y₁ : Type} [Fintype Y₀] [DecidableEq Y₀] [Fintype Y₁] [DecidableEq Y₁]
    {c₀ : Matrix (Y₀ × Fin k) (Fin k × Y₀) ℂ} {c₁ : Matrix (Y₁ × Fin k) (Fin k × Y₁) ℂ} {g : Matrix Y₁ Y₀ ℂ}
    (h₁ : c₁ᴴ * c₁ = 1) (h₀ : c₀ * c₀ᴴ = 1)
    (hg : c₁ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g) = (g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * c₀)
    (X : Matrix (Fin k × T') (Fin k × T) ℂ) :
    passOver c₁ X * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g) ⊗ₖ (1 : Matrix T T ℂ)) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g) ⊗ₖ (1 : Matrix T' T' ℂ)) * passOver c₀ X := by
  have hg' : c₁ᴴ * (g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g) * c₀ᴴ := by
    calc c₁ᴴ * (g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = c₁ᴴ * ((g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * c₀) * c₀ᴴ := by
          simp only [Matrix.mul_assoc, h₀, Matrix.mul_one]
      _ = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g) * c₀ᴴ := by rw [← hg, ← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have hcomm : ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      ((g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) =
      ((g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ (1 : Matrix T' T' ℂ)) *
        ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    have e1 : ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) =
        ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((g ⊗ₖ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix T T ℂ))).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _)) := by
      congr 1
      ext ⟨⟨y, a⟩, t⟩ ⟨⟨y', a'⟩, t'⟩
      by_cases ha : a = a' <;> by_cases ht : t = t' <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, ht]
    have e2 : ((g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ (1 : Matrix T' T' ℂ)) =
        (g ⊗ₖ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix T' T' ℂ))).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) := by
      ext ⟨⟨y, a⟩, t⟩ ⟨⟨y', a'⟩, t'⟩
      by_cases ha : a = a' <;> by_cases ht : t = t' <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, ht]
    rw [e1, e2, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
      Matrix.one_mul, Matrix.mul_one]
  unfold passOver
  calc (c₁ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) * ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) * (c₁ ⊗ₖ (1 : Matrix T T ℂ)) *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g) ⊗ₖ (1 : Matrix T T ℂ))
      = (c₁ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) * (((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) * ((g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ (1 : Matrix T T ℂ))) *
          (c₀ ⊗ₖ (1 : Matrix T T ℂ)) := by
        rw [Matrix.mul_assoc _ (c₁ ⊗ₖ _), ← kron_one_mul', hg, kron_one_mul']
        simp only [Matrix.mul_assoc]
    _ = ((c₁ᴴ * (g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) ⊗ₖ (1 : Matrix T' T' ℂ)) *
          ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (c₀ ⊗ₖ (1 : Matrix T T ℂ)) := by
        rw [hcomm, kron_one_mul']; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hg', kron_one_mul']; simp only [Matrix.mul_assoc]

/-- An operator of `𝒩` beside an identity is carried past a wire as its conjugate by the passage. -/
theorem passOver_kron_one_right {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (N : Matrix (Fin k) (Fin k) ℂ) :
    passOver c (N ⊗ₖ (1 : Matrix U U ℂ)) = (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ N) * c) ⊗ₖ (1 : Matrix U U ℂ) := by
  ext ⟨⟨a, y⟩, u⟩ ⟨⟨a', y'⟩, u'⟩
  simp only [passOver_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.one_apply, Finset.sum_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases hu : u = u'
  · subst hu; simp only [ite_true]
    exact Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
  · simp [hu]

end Composite

/-! ### Strings of doubled wires: the passage of `𝒩` and placements -/

section StringPass

variable {q k : ℕ} {ι : Type} (c : Matrix (strType q [false, true] × Fin k) (Fin k × strType q [false, true]) ℂ)

/-- The coordinates of `(Vᵛ V)^(n+1)` as `Vᵛ V ⊗ (Vᵛ V)^n`. -/
def dwCons (n : ℕ) : strType q (doubledWord (n + 1)) ≃ strType q [false, true] × strType q (doubledWord n) :=
  strAppendEquiv [false, true] (doubledWord n)

/-- The passage of `𝒩` through the empty string. -/
def passNil : Matrix (Unit × Fin k) (Fin k × Unit) ℂ :=
  Matrix.of fun p r => if p.2 = r.1 then 1 else 0

/-- **The passage of `𝒩` through a whole string of doubled wires** `𝒩 ⊗ (Vᵛ V)^A → (Vᵛ V)^A ⊗ 𝒩`, one doubled wire
after the other, by the passage `c` through one doubled wire. -/
def numPassString : (A : List ι) →
    Matrix (strType q (doubledWord A.length) × Fin k) (Fin k × strType q (doubledWord A.length)) ℂ
  | [] => passNil
  | _ :: A => (passComp c (numPassString A)).submatrix
      (Equiv.prodCongr (dwCons A.length) (Equiv.refl _)) (Equiv.prodCongr (Equiv.refl _) (dwCons A.length))

variable {c}

theorem passNil_unitary :
    (passNil (k := k))ᴴ * passNil = 1 ∧ passNil (k := k) * passNilᴴ = 1 := by
  constructor
  · ext ⟨i, u⟩ ⟨j, u'⟩
    rcases eq_or_ne i j with h | h
    · subst h; simp [passNil, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    · simp [passNil, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, h, Ne.symm h]
  · ext ⟨u, i⟩ ⟨u', j⟩
    rcases eq_or_ne i j with h | h
    · subst h; simp [passNil, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    · simp [passNil, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, h]

theorem numPassString_unitary (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) : ∀ A : List ι,
    (numPassString c A)ᴴ * numPassString c A = 1 ∧ numPassString c A * (numPassString c A)ᴴ = 1
  | [] => passNil_unitary
  | _ :: A => by
    obtain ⟨h1, h2⟩ := passComp_unitary hc (numPassString_unitary hc A)
    simp only [numPassString, Matrix.conjTranspose_submatrix]
    constructor
    · have e := Matrix.submatrix_mul_equiv (passComp c (numPassString c A))ᴴ (passComp c (numPassString c A))
        (Equiv.prodCongr (Equiv.refl (Fin k)) (dwCons (q := q) A.length))
        (Equiv.prodCongr (dwCons (q := q) A.length) (Equiv.refl (Fin k)))
        (Equiv.prodCongr (Equiv.refl (Fin k)) (dwCons (q := q) A.length))
      rw [h1] at e
      exact e.trans (Matrix.submatrix_one_equiv _)
    · have e := Matrix.submatrix_mul_equiv (passComp c (numPassString c A)) (passComp c (numPassString c A))ᴴ
        (Equiv.prodCongr (dwCons (q := q) A.length) (Equiv.refl (Fin k)))
        (Equiv.prodCongr (Equiv.refl (Fin k)) (dwCons (q := q) A.length))
        (Equiv.prodCongr (dwCons (q := q) A.length) (Equiv.refl (Fin k)))
      rw [h2] at e
      exact e.trans (Matrix.submatrix_one_equiv _)

theorem passOver_passNil {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (X : Matrix (Fin k × T') (Fin k × T) ℂ) :
    (passOver (passNil (k := k)) X).submatrix (fun p => ((p.1, ()), p.2)) (fun p => ((p.1, ()), p.2)) = X := by
  ext ⟨a, t'⟩ ⟨a', t⟩
  simp [passOver_apply, passNil]

/-- **A placement after a string is the map carried past the whole string**: `1_L ⊗ f ⊗ 1_R` is
`c_L^* (1 ⊗ (f ⊗ 1_R)) c_L`, `c_L` the passage of `𝒩` through `L`. -/
theorem placeBetween_eq_passOver : ∀ (L A B Rw : List ι)
    (f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ),
    placeBetween c L A B Rw f =
      (passOver (numPassString c L) (placeBetween c [] A B Rw f)).submatrix (numSplit L (A ++ Rw))
        (numSplit L (B ++ Rw))
  | [], A, B, Rw, f => by
    exact (passOver_passNil (placeBetween c [] A B Rw f)).symm
  | _ :: L, A, B, Rw, f => by
    conv_lhs => rw [placeBetween, placeBetween_eq_passOver L A B Rw f]
    set P₀ := placeBetween c [] A B Rw f
    rw [show (passOver (numPassString c L) P₀).submatrix (numSplit L (A ++ Rw)) (numSplit L (B ++ Rw)) =
        ((passOver (numPassString c L) P₀).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
          (Prod.map id (dwSplit L (A ++ Rw))) (Prod.map id (dwSplit L (B ++ Rw))) from rfl,
      passOver_submatrix, passOver_passOver]
    rw [numPassString.eq_2]
    refine Eq.trans ?_ (congrArg (fun M => Matrix.submatrix M (numSplit (_ :: L) (A ++ Rw)) (numSplit (_ :: L) (B ++ Rw)))
      (passOver_reindexPassage' (passComp c (numPassString c L)) (dwCons L.length) P₀)).symm
    ext ⟨a, y⟩ ⟨a', y'⟩
    rfl

theorem kron_one_numSplit (A W : List ι) (N : Matrix (Fin k) (Fin k) ℂ) :
    N ⊗ₖ (1 : Matrix (strType q (doubledWord (A ++ W).length)) (strType q (doubledWord (A ++ W).length)) ℂ) =
      ((N ⊗ₖ (1 : Matrix (strType q (doubledWord A.length)) (strType q (doubledWord A.length)) ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord W.length)) (strType q (doubledWord W.length)) ℂ)).submatrix
        (numSplit A W) (numSplit A W) := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  have h : (y = y') ↔ ((dwSplit A W y).1 = (dwSplit A W y').1 ∧ (dwSplit A W y).2 = (dwSplit A W y').2) := by
    rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
  simp only [numSplit, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hy : y = y'
  · have := h.1 hy; simp [hy]
  · have : ¬ ((dwSplit A W y).1 = (dwSplit A W y').1 ∧ (dwSplit A W y).2 = (dwSplit A W y').2) := fun h' => hy (h.2 h')
    rw [if_neg hy]
    by_cases h1 : (dwSplit A W y).1 = (dwSplit A W y').1
    · rw [if_pos h1, if_neg fun h2 => this ⟨h1, h2⟩]; ring
    · rw [if_neg h1]; ring

variable (c) in
/-- **A map of strings placed at the head of a string** `W`: `f ⊗ 1_W`. -/
def placeHead (A B W : List ι)
    (f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ) :
    Matrix (Fin k × strType q (doubledWord (A ++ W).length)) (Fin k × strType q (doubledWord (B ++ W).length)) ℂ :=
  placeBetween c [] A B W f

variable (𝒩 : RegAlgebra (Fin k) ℂ)

/-- **A left-linear map placed in front of a string stays left-linear.** -/
theorem placeFront_leftLin (A B W : List ι)
    {g : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ}
    (hg : ∀ x, (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord A.length)) _ ℂ)) * g =
      g * (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord B.length)) _ ℂ))) (x : Fin k → ℂ) :
    (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord (A ++ W).length)) _ ℂ)) * placeHead c A B W g =
      placeHead c A B W g * (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord (B ++ W).length)) _ ℂ)) := by
  rw [kron_one_numSplit A W, kron_one_numSplit B W]
  change _ * (g ⊗ₖ (1 : Matrix (strType q (doubledWord W.length)) _ ℂ)).submatrix (numSplit A W) (numSplit B W) =
    (g ⊗ₖ (1 : Matrix (strType q (doubledWord W.length)) _ ℂ)).submatrix (numSplit A W) (numSplit B W) * _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hg x]

variable {𝒩}

/-- **The interchange law of strings** (Section 15.4, `X₁ ⊗_𝒩 X₂`): a right-linear map `f` of `𝒩 ⊗ (Vᵛ V)^B` into
`𝒩 ⊗ (Vᵛ V)^A` (the passage of `𝒩` through the strings carries it to an operator commuting with the right
multiplications) and a left-linear map `g` placed after it commute: `(f ⊗ 1)(1_B ⊗ g ⊗ 1) = (1_A ⊗ g ⊗ 1)(f ⊗ 1)`. -/
theorem string_interchange (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) (A B C D V : List ι)
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ}
    (hf : ∀ w, numPassString c A * f * (numPassString c B)ᴴ *
        ((1 : Matrix (strType q (doubledWord B.length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w) =
      ((1 : Matrix (strType q (doubledWord A.length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w) *
        (numPassString c A * f * (numPassString c B)ᴴ))
    {g : Matrix (Fin k × strType q (doubledWord C.length)) (Fin k × strType q (doubledWord D.length)) ℂ}
    (hg : ∀ x, (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord C.length)) _ ℂ)) * g =
      g * (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord D.length)) _ ℂ))) :
    placeHead c A B (C ++ V) f * placeBetween c B C D V g =
      placeBetween c A C D V g * placeHead c A B (D ++ V) f := by
  obtain ⟨hA, hA'⟩ := numPassString_unitary hc A
  obtain ⟨hB, hB'⟩ := numPassString_unitary hc B
  have key := passOver_interchange 𝒩 hA hA' hB hB' hf (placeFront_leftLin (c := c) 𝒩 C D V hg)
  rw [placeBetween_eq_passOver B C D V g, placeBetween_eq_passOver A C D V g]
  change (f ⊗ₖ (1 : Matrix (strType q (doubledWord (C ++ V).length)) _ ℂ)).submatrix (numSplit A (C ++ V))
      (numSplit B (C ++ V)) * _ =
    _ * (f ⊗ₖ (1 : Matrix (strType q (doubledWord (D ++ V).length)) _ ℂ)).submatrix (numSplit A (D ++ V))
      (numSplit B (D ++ V))
  rw [Matrix.submatrix_mul_equiv]
  exact (congrArg (fun M => Matrix.submatrix M (numSplit A (C ++ V)) (numSplit B (D ++ V))) key).trans
    (Matrix.submatrix_mul_equiv _ _ _ (numSplit A (D ++ V)) _).symm

variable (c) in
/-- **The right action of `z ∈ 𝒩` on `𝒩 ⊗ (Vᵛ V)^L`**: `c_L^* (1 ⊗ R_z) c_L`, through the passage of `𝒩` through
the whole string. -/
def rightString (𝒩 : RegAlgebra (Fin k) ℂ) (L : List ι) (z : Fin k → ℂ) :
    Matrix (Fin k × strType q (doubledWord L.length)) (Fin k × strType q (doubledWord L.length)) ℂ :=
  (numPassString c L)ᴴ * ((1 : Matrix (strType q (doubledWord L.length)) _ ℂ) ⊗ₖ rightMulR 𝒩 z) *
    numPassString c L

/-- **A map of strings commuting with the right actions is right-linear in the sense of `string_interchange`.** -/
theorem passString_comm_of_rightString (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) {A B : List ι}
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ}
    (hf : ∀ w, f * rightString c 𝒩 B w = rightString c 𝒩 A w * f) (w : Fin k → ℂ) :
    numPassString c A * f * (numPassString c B)ᴴ *
        ((1 : Matrix (strType q (doubledWord B.length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w) =
      ((1 : Matrix (strType q (doubledWord A.length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w) *
        (numPassString c A * f * (numPassString c B)ᴴ) := by
  obtain ⟨hA, hA'⟩ := numPassString_unitary hc A
  obtain ⟨hB, hB'⟩ := numPassString_unitary hc B
  have h := congrArg (fun M => numPassString c A * M * (numPassString c B)ᴴ) (hf w)
  simp only [rightString] at h
  calc numPassString c A * f * (numPassString c B)ᴴ *
        ((1 : Matrix (strType q (doubledWord B.length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w)
      = numPassString c A * (f * ((numPassString c B)ᴴ *
          ((1 : Matrix (strType q (doubledWord B.length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w) * numPassString c B)) *
          (numPassString c B)ᴴ := by
        simp only [Matrix.mul_assoc]; rw [hB', Matrix.mul_one]
    _ = numPassString c A * ((numPassString c A)ᴴ *
          ((1 : Matrix (strType q (doubledWord A.length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w) * numPassString c A * f) *
          (numPassString c B)ᴴ := h
    _ = _ := by
        simp only [← Matrix.mul_assoc]; rw [hA', Matrix.one_mul]

/-- **The passage of `𝒩` through a juxtaposition of strings is the passage through the first, then the second.** -/
theorem numPassString_append : ∀ L X : List ι,
    numPassString c (L ++ X) = (passComp (numPassString c L) (numPassString c X)).submatrix
      (Prod.map (dwSplit L X) id) (Prod.map id (dwSplit L X))
  | [], X => by
    ext ⟨y, j⟩ ⟨i, y'⟩
    simp only [Matrix.submatrix_apply, Prod.map_apply, id, passComp, Matrix.of_apply, passNil]
    show _ = ∑ x, passNil (k := k) ((), x) (i, ()) * numPassString c X (y, j) (x, y')
    simp [passNil]
  | _ :: L, X => by
    ext ⟨⟨a, b, y⟩, j⟩ ⟨i, ⟨a', b', y'⟩⟩
    show (passComp c (numPassString c (L ++ X))) ((dwCons _ (a, b, y)), j) (i, dwCons _ (a', b', y')) = _
    rw [numPassString_append L X]
    show _ = ∑ m, (passComp c (numPassString c L)).submatrix (Equiv.prodCongr (dwCons L.length) (Equiv.refl _))
      (Equiv.prodCongr (Equiv.refl _) (dwCons L.length)) ((dwSplit (_ :: L) X (a, b, y)).1, m)
        (i, (dwSplit (_ :: L) X (a', b', y')).1) *
      numPassString c X ((dwSplit (_ :: L) X (a, b, y)).2, j) (m, (dwSplit (_ :: L) X (a', b', y')).2)
    simp only [passComp, Matrix.of_apply, Matrix.submatrix_apply, Prod.map_apply, id, Equiv.prodCongr_apply,
      Equiv.coe_refl, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc]
    rfl

/-- **The right action on a juxtaposition of strings** is the right action on the second, carried past the first. -/
theorem rightString_append (L X : List ι) (w : Fin k → ℂ) :
    rightString c 𝒩 (L ++ X) w =
      (passOver (numPassString c L) (rightString c 𝒩 X w)).submatrix (numSplit L X) (numSplit L X) := by
  have h1 : ((1 : Matrix (strType q (doubledWord (L ++ X).length)) (strType q (doubledWord (L ++ X).length)) ℂ) ⊗ₖ rightMulR 𝒩 w) =
      ((1 : Matrix (strType q (doubledWord L.length) × strType q (doubledWord X.length)) (strType q (doubledWord L.length) × strType q (doubledWord X.length)) ℂ) ⊗ₖ
        rightMulR 𝒩 w).submatrix (Equiv.prodCongr (dwSplit L X) (Equiv.refl _))
        (Equiv.prodCongr (dwSplit L X) (Equiv.refl _)) := by
    ext ⟨y, i⟩ ⟨y', i'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, (dwSplit L X).apply_eq_iff_eq]
  unfold rightString
  rw [numPassString_append, h1, Matrix.conjTranspose_submatrix]
  have e2 := Matrix.submatrix_mul_equiv ((passComp (numPassString c L) (numPassString c X))ᴴ)
    ((1 : Matrix (strType q (doubledWord L.length) × strType q (doubledWord X.length)) (strType q (doubledWord L.length) × strType q (doubledWord X.length)) ℂ) ⊗ₖ rightMulR 𝒩 w)
    (Equiv.prodCongr (Equiv.refl (Fin k)) (dwSplit L X)) (Equiv.prodCongr (dwSplit L X) (Equiv.refl _))
    (Equiv.prodCongr (dwSplit L X) (Equiv.refl _))
  have e3 := Matrix.submatrix_mul_equiv ((passComp (numPassString c L) (numPassString c X))ᴴ *
      ((1 : Matrix (strType q (doubledWord L.length) × strType q (doubledWord X.length)) (strType q (doubledWord L.length) × strType q (doubledWord X.length)) ℂ) ⊗ₖ rightMulR 𝒩 w))
    (passComp (numPassString c L) (numPassString c X))
    (Equiv.prodCongr (Equiv.refl (Fin k)) (dwSplit L X)) (Equiv.prodCongr (dwSplit L X) (Equiv.refl _))
    (Equiv.prodCongr (Equiv.refl (Fin k)) (dwSplit L X))
  erw [e2, e3, passComp_conj_one_kron]
  rfl

/-- The right action on the empty string is the right multiplication. -/
theorem rightString_nil (w : Fin k → ℂ) :
    rightString c 𝒩 ([] : List ι) w = rightMulR 𝒩 w ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) _ ℂ) := by
  have hcard : Fintype.card (strType q (doubledWord 0)) = 1 := rfl
  ext ⟨i, u⟩ ⟨i', u'⟩
  have hu : u = u' := rfl
  simp [rightString, numPassString, passNil, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, hcard, hu]

/-- **The two actions of `𝒩` on a string commute**: the right action on a string is left-linear, given that the
two multiplications of `𝒩` commute and the left multiplication passes one doubled wire as an operator commuting
with the right multiplications. -/
theorem rightString_leftLin (hc : cᴴ * c = 1 ∧ c * cᴴ = 1)
    (hLR : ∀ x w, leftMulR 𝒩 x * rightMulR 𝒩 w = rightMulR 𝒩 w * leftMulR 𝒩 x)
    (hcL : ∀ (y : ι) x w, numPassString c [y] *
        (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord [y].length)) _ ℂ)) * (numPassString c [y])ᴴ *
        ((1 : Matrix (strType q (doubledWord [y].length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w) =
      ((1 : Matrix (strType q (doubledWord [y].length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w) * (numPassString c [y] *
        (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord [y].length)) _ ℂ)) * (numPassString c [y])ᴴ)) :
    ∀ (L : List ι) (x w : Fin k → ℂ),
      (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord L.length)) _ ℂ)) * rightString c 𝒩 L w =
        rightString c 𝒩 L w * (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord L.length)) _ ℂ))
  | [], x, w => by
    rw [rightString_nil, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hLR]
  | y :: L, x, w => by
    have ih := rightString_leftLin hc hLR hcL L
    obtain ⟨h1, h2⟩ := numPassString_unitary hc [y]
    have key := passOver_interchange 𝒩 h1 h2 h1 h2 (hcL y x) (ih · w)
    have e := rightString_append (c := c) (𝒩 := 𝒩) [y] L w
    rw [show y :: L = [y] ++ L from rfl, e, kron_one_numSplit [y] L]
    exact (Matrix.submatrix_mul_equiv _ _ _ (numSplit [y] L) _).trans
      ((congrArg (fun M => M.submatrix (numSplit [y] L) (numSplit [y] L)) key).trans
        (Matrix.submatrix_mul_equiv _ _ _ (numSplit [y] L) _).symm)

variable (c 𝒩) in
/-- **A right-linear map of strings**: it intertwines the right actions of `𝒩`. -/
def RightLinStr {A B : List ι}
    (f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ) : Prop :=
  ∀ w, f * rightString c 𝒩 B w = rightString c 𝒩 A w * f

variable (𝒩) in
/-- **A left-linear map of strings**: it commutes with the left actions of `𝒩`. -/
def LeftLinStr {A B : List ι}
    (f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ) : Prop :=
  ∀ x, (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord A.length)) _ ℂ)) * f =
    f * (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord B.length)) _ ℂ))

theorem RightLinStr.mul {A B C : List ι}
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ}
    {g : Matrix (Fin k × strType q (doubledWord B.length)) (Fin k × strType q (doubledWord C.length)) ℂ}
    (hf : RightLinStr c 𝒩 f) (hg : RightLinStr c 𝒩 g) : RightLinStr c 𝒩 (f * g) := by
  intro w
  rw [Matrix.mul_assoc, hg w, ← Matrix.mul_assoc, hf w, Matrix.mul_assoc]

theorem LeftLinStr.mul {A B C : List ι}
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ}
    {g : Matrix (Fin k × strType q (doubledWord B.length)) (Fin k × strType q (doubledWord C.length)) ℂ}
    (hf : LeftLinStr 𝒩 f) (hg : LeftLinStr 𝒩 g) : LeftLinStr 𝒩 (f * g) := by
  intro x
  rw [← Matrix.mul_assoc, hf x, Matrix.mul_assoc, hg x, Matrix.mul_assoc]

section Lin

variable (hc : cᴴ * c = 1 ∧ c * cᴴ = 1)
  (hLR : ∀ x w, leftMulR 𝒩 x * rightMulR 𝒩 w = rightMulR 𝒩 w * leftMulR 𝒩 x)
  (hcL : ∀ (y : ι) x w, numPassString c [y] *
        (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord [y].length)) _ ℂ)) * (numPassString c [y])ᴴ *
        ((1 : Matrix (strType q (doubledWord [y].length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w) =
      ((1 : Matrix (strType q (doubledWord [y].length)) _ ℂ) ⊗ₖ rightMulR 𝒩 w) * (numPassString c [y] *
        (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q (doubledWord [y].length)) _ ℂ)) * (numPassString c [y])ᴴ))

include hc hLR hcL in
/-- **A right-linear map stays right-linear in front of a string.** -/
theorem RightLinStr.placeHead {A B : List ι} (Rw : List ι)
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ}
    (hf : RightLinStr c 𝒩 f) : RightLinStr c 𝒩 (A := A ++ Rw) (B := B ++ Rw) (placeHead c A B Rw f) := by
  intro w
  obtain ⟨hA, hA'⟩ := numPassString_unitary hc A
  obtain ⟨hB, hB'⟩ := numPassString_unitary hc B
  have key := passOver_interchange 𝒩 hA hA' hB hB' (passString_comm_of_rightString hc hf)
    (rightString_leftLin hc hLR hcL Rw · w)
  rw [rightString_append, rightString_append]
  change (f ⊗ₖ (1 : Matrix (strType q (doubledWord Rw.length)) _ ℂ)).submatrix (numSplit A Rw) (numSplit B Rw) * _ =
    _ * (f ⊗ₖ (1 : Matrix (strType q (doubledWord Rw.length)) _ ℂ)).submatrix (numSplit A Rw) (numSplit B Rw)
  exact (Matrix.submatrix_mul_equiv _ _ _ (numSplit B Rw) _).trans
    ((congrArg (fun M => M.submatrix (numSplit A Rw) (numSplit B Rw)) key).trans
      (Matrix.submatrix_mul_equiv _ _ _ (numSplit A Rw) _).symm)

include hc hLR hcL in
/-- **A right-linear map stays right-linear placed between two strings.** -/
theorem RightLinStr.placeBetween (L : List ι) {A B : List ι} (Rw : List ι)
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ}
    (hf : RightLinStr c 𝒩 f) :
    RightLinStr c 𝒩 (A := L ++ (A ++ Rw)) (B := L ++ (B ++ Rw)) (placeBetween c L A B Rw f) := by
  intro w
  obtain ⟨hL, hL'⟩ := numPassString_unitary hc L
  have h := hf.placeHead hc hLR hcL Rw w
  rw [placeBetween_eq_passOver, rightString_append L (B ++ Rw), rightString_append L (A ++ Rw)]
  refine (Matrix.submatrix_mul_equiv _ _ _ (numSplit L (B ++ Rw)) _).trans ?_
  refine Eq.trans ?_ (Matrix.submatrix_mul_equiv _ _ _ (numSplit L (A ++ Rw)) _).symm
  rw [passOver_mul hL', passOver_mul hL']
  exact congrArg (fun M => (passOver (numPassString c L) M).submatrix (numSplit L (A ++ Rw)) (numSplit L (B ++ Rw))) h

theorem kron_one_doubledSplit (n : ℕ) (N : Matrix (Fin k) (Fin k) ℂ) :
    N ⊗ₖ (1 : Matrix (strType q (doubledWord (n + 1))) (strType q (doubledWord (n + 1))) ℂ) =
      ((N ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)).submatrix
        (doubledSplit n) (doubledSplit n) := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  set e := strAppendEquiv (q := q) [false, true] (doubledWord n)
  have h : (y = y') ↔ ((e y).1 = (e y').1 ∧ (e y).2 = (e y').2) := by
    rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
  simp only [doubledSplit, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  change N a a' * (if y = y' then 1 else 0) = N a a' * (if (e y).1 = (e y').1 then 1 else 0) *
    (if (e y).2 = (e y').2 then 1 else 0)
  by_cases hy : y = y'
  · have := h.1 hy; simp [hy]
  · have : ¬ ((e y).1 = (e y').1 ∧ (e y).2 = (e y').2) := fun h' => hy (h.2 h')
    rw [if_neg hy]
    by_cases h1 : (e y).1 = (e y').1
    · rw [if_pos h1, if_neg fun h2 => this ⟨h1, h2⟩]; ring
    · rw [if_neg h1]; ring

include hc in
/-- **A left-linear map stays left-linear placed between two strings**, given that the left multiplication passes
one doubled wire as an operator commuting with the right multiplications. -/
theorem LeftLinStr.placeBetween
    (hcL1 : ∀ x w, c * (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q [false, true]) _ ℂ)) * cᴴ *
        ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR 𝒩 w) =
      ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR 𝒩 w) *
        (c * (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q [false, true]) _ ℂ)) * cᴴ)) :
    ∀ (L : List ι) {A B : List ι} (Rw : List ι)
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ},
    LeftLinStr 𝒩 f → LeftLinStr 𝒩 (A := L ++ (A ++ Rw)) (B := L ++ (B ++ Rw)) (placeBetween c L A B Rw f)
  | [], A, B, Rw, f, hf => placeFront_leftLin (c := c) 𝒩 A B Rw hf
  | _ :: L, A, B, Rw, f, hf => by
    intro x
    have ih := LeftLinStr.placeBetween hcL1 L Rw hf
    have key := passOver_interchange 𝒩 hc.1 hc.2 hc.1 hc.2 (hcL1 x) ih
    rw [kron_one_doubledSplit, kron_one_doubledSplit]
    exact (Matrix.submatrix_mul_equiv _ _ _ (doubledSplit (L ++ (A ++ Rw)).length) _).trans
      ((congrArg (fun M => M.submatrix (doubledSplit (L ++ (A ++ Rw)).length)
        (doubledSplit (L ++ (B ++ Rw)).length)) key).trans
        (Matrix.submatrix_mul_equiv _ _ _ (doubledSplit (L ++ (B ++ Rw)).length) _).symm)

include hc hLR hcL in
/-- **Every system of labelled arcs is right-linear** (the passage of `𝒩` in (15.arcpass)), given that the cups of the
doubled wires and the projections of the pieces are. -/
theorem arcSystemM_rightLin
    {Θ : ι → Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {Sc : (Fin k → ℂ) → Prop}
    (hcup : ∀ x y : ι, RightLinStr c 𝒩 (A := [x, y]) (B := []) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup))
    (hΘ : ∀ x : ι, RightLinStr c 𝒩 (A := [x]) (B := [x]) (Θ x))
    {M : List ι} {a} (ha : ArcSystemM c Θ Sc 𝒩 M a) : RightLinStr c 𝒩 (A := M) (B := []) a :=
  arcSystemM_induction (fun {A B} f => RightLinStr c 𝒩 (A := A) (B := B) f) hcup (fun _ _ hf hg => hf.mul hg)
    (fun L _ _ Rw _ hf => hf.placeBetween hc hLR hcL L Rw) hΘ
    (fun M z _ w => rightString_leftLin hc hLR hcL M z w) ha

include hc in
/-- **Every system of labelled arcs is left-linear**, given that the projections of the pieces are and that the
scalars cutting it are central. -/
theorem arcSystemM_leftLin
    (hcL1 : ∀ x w, c * (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q [false, true]) _ ℂ)) * cᴴ *
        ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR 𝒩 w) =
      ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR 𝒩 w) *
        (c * (leftMulR 𝒩 x ⊗ₖ (1 : Matrix (strType q [false, true]) _ ℂ)) * cᴴ))
    {Θ : ι → Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {Sc : (Fin k → ℂ) → Prop}
    (hΘ : ∀ x : ι, LeftLinStr 𝒩 (A := [x]) (B := [x]) (Θ x))
    (hSc : ∀ z, Sc z → ∀ x, leftMulR 𝒩 x * leftMulR 𝒩 z = leftMulR 𝒩 z * leftMulR 𝒩 x)
    {M : List ι} {a} (ha : ArcSystemM c Θ Sc 𝒩 M a) : LeftLinStr 𝒩 (A := M) (B := []) a := by
  refine arcSystemM_induction (fun {A B} f => LeftLinStr 𝒩 (A := A) (B := B) f) (fun x y z => ?_)
    (fun _ _ hf hg => hf.mul hg) (fun L _ _ Rw _ hf => LeftLinStr.placeBetween hc hcL1 L Rw hf) hΘ
    (fun M z hz x => ?_) ha
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    ext ⟨i, t⟩ ⟨j, u⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, doubledCup]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hSc z hz x]

end Lin

end StringPass

/-- A nested sum in which the middle factor closes to a scalar. -/
theorem sum_nested_aux {H X : Type} [Fintype H] [DecidableEq H] [Fintype X] (f : H → ℂ) (g : H → H → X → ℂ)
    (t : H → ℂ) (c : ℂ) (hg : ∀ a b, ∑ x, g a b x = if a = b then c else 0) :
    ∑ x, ∑ h, f h * ∑ a, g a h x * t a = c * ∑ h, f h * t h := by
  have e : ∀ h a, ∑ x, f h * (g a h x * t a) = f h * ((if a = h then c else 0) * t a) := by
    intro h a
    rw [← Finset.mul_sum, ← Finset.sum_mul, hg]
  calc ∑ x, ∑ h, f h * ∑ a, g a h x * t a = ∑ h, ∑ a, ∑ x, f h * (g a h x * t a) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ = ∑ h, ∑ a, f h * ((if a = h then c else 0) * t a) := by simp only [e]
    _ = c * ∑ h, f h * t h := by
        simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by ring


/-! ### The passage of a lift through one more doubled wire -/

section LiftCons

open SymPlGH.CopyPartition

variable {k : ℕ} {D Zl T T' : Type} [Fintype D] [DecidableEq D] [Fintype Zl] [DecidableEq Zl]
  [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']

/-- `(𝒩 ⊗ Z) ⊗ (D ⊗ T) ≃ (𝒩 ⊗ (Z ⊗ D)) ⊗ T`. -/
def eZD (k : ℕ) (Zl D T : Type) : (Fin k × Zl) × (D × T) ≃ (Fin k × (Zl × D)) × T :=
  ((Equiv.prodAssoc (Fin k) Zl (D × T)).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc Zl D T).symm)).trans
    (Equiv.prodAssoc (Fin k) (Zl × D) T).symm

/-- `(𝒩 ⊗ D) ⊗ (Z ⊗ T) ≃ (𝒩 ⊗ (D ⊗ Z)) ⊗ T`. -/
def eDZ (k : ℕ) (D Zl T : Type) : (Fin k × D) × (Zl × T) ≃ (Fin k × (D × Zl)) × T :=
  ((Equiv.prodAssoc (Fin k) D (Zl × T)).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc D Zl T).symm)).trans
    (Equiv.prodAssoc (Fin k) (D × Zl) T).symm

/-- `(𝒩 ⊗ (D ⊗ T)) ⊗ Z ≃ (𝒩 ⊗ D) ⊗ (T ⊗ Z)`. -/
def eRow (k : ℕ) (D T Zl : Type) : (Fin k × (D × T)) × Zl ≃ (Fin k × D) × (T × Zl) :=
  ((Equiv.prodAssoc (Fin k) (D × T) Zl).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc D T Zl))).trans
    (Equiv.prodAssoc (Fin k) D (T × Zl)).symm

/-- The passage `1 ⊗ (1_D ⊗ ρ)` of a lift through the rest of a string, beside the first wire. -/
def restPass (ρ : Matrix (T × Zl) (Zl × T) ℂ) :
    Matrix ((Fin k × (D × T)) × Zl) ((Fin k × (D × Zl)) × T) ℂ :=
  ((1 : Matrix (Fin k × D) (Fin k × D) ℂ) ⊗ₖ ρ).submatrix (eRow k D T Zl) (eDZ k D Zl T).symm

theorem liftStrandPass_successive (ρD : Matrix (D × Zl) (Zl × D) ℂ) (ρ : Matrix (T × Zl) (Zl × T) ℂ) :
    liftStrandPass (k := k) (successiveCarrierPassage ρD ρ) =
      restPass (D := D) ρ * ((((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρD) ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.refl _)
        (eZD k Zl D T)) := by
  ext ⟨⟨i, d, t⟩, l⟩ ⟨⟨i', l'⟩, d', t'⟩
  simp only [liftStrandPass, restPass, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, eRow, eDZ, eZD, Equiv.trans_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, Equiv.refl_apply,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm, successiveCarrierPassage_apply, Prod.mk.injEq]
  simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, Prod.map_apply, id, Equiv.coe_fn_mk]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun h _ => mul_comm (ρD (d, h) (l', d')) _]

/-- **The passage of a lift through one more doubled wire** (Lemma 15.76, (15.arcpass), the step of the induction on
the wires, by (L1) and the naturality of the passage of `𝒩`): if the lift passes `Y` through the rest of the string,
it passes `Y` carried past the doubled wire through the whole string. -/
theorem lift_cons_step {c : Matrix (D × Fin k) (Fin k × D) ℂ} {cZ : Matrix (Zl × Fin k) (Fin k × Zl) ℂ}
    (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) (hZ : cZᴴ * cZ = 1 ∧ cZ * cZᴴ = 1) {ρD : Matrix (D × Zl) (Zl × D) ℂ}
    (hHom : passComp c cZ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρD) = (ρD ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
      passComp cZ c)
    {ρA : Matrix (T' × Zl) (Zl × T') ℂ} {ρB : Matrix (T × Zl) (Zl × T) ℂ} {Y : Matrix (Fin k × T') (Fin k × T) ℂ}
    (ih : liftStrandPass (k := k) ρA * passOver cZ Y = (Y ⊗ₖ (1 : Matrix Zl Zl ℂ)) * liftStrandPass (k := k) ρB) :
    liftStrandPass (k := k) (successiveCarrierPassage ρD ρA) *
        passOver cZ ((passOver c Y).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      (((passOver c Y).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) ⊗ₖ
        (1 : Matrix Zl Zl ℂ)) * liftStrandPass (k := k) (successiveCarrierPassage ρD ρB) := by
  set X0 := passOver (passComp cZ c) Y
  set X1 := passOver (passComp c cZ) Y
  set pcY := passOver c Y
  obtain ⟨h1, -⟩ := passComp_unitary hc hZ
  obtain ⟨-, h0⟩ := passComp_unitary hZ hc
  have h3 := passOver_intertwine (T := T) (T' := T') h1 h0 hHom Y
  have hB : passOver cZ (pcY.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      X0.submatrix (eZD k Zl D T') (eZD k Zl D T) := passOver_passOver cZ c Y
  set W := (passOver cZ Y).submatrix (Equiv.prodAssoc (Fin k) Zl T').symm (Equiv.prodAssoc (Fin k) Zl T).symm
  have hD : passOver c W = X1.submatrix (eDZ k D Zl T') (eDZ k D Zl T) := passOver_passOver c cZ Y
  have k1 : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρA) * W =
      (liftStrandPass (k := k) ρA * passOver cZ Y).submatrix (Equiv.prodAssoc (Fin k) T' Zl).symm
        (Equiv.prodAssoc (Fin k) Zl T).symm := by
    ext ⟨i, t, l⟩ ⟨i', l', t'⟩
    simp only [W, liftStrandPass, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply]
  have k2 : ((Y ⊗ₖ (1 : Matrix Zl Zl ℂ)) * liftStrandPass (k := k) ρB).submatrix (Equiv.prodAssoc (Fin k) T' Zl).symm
        (Equiv.prodAssoc (Fin k) Zl T).symm =
      ((Y ⊗ₖ (1 : Matrix Zl Zl ℂ)).submatrix (Equiv.prodAssoc (Fin k) T' Zl).symm
        (Equiv.prodAssoc (Fin k) T Zl).symm) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρB) := by
    ext ⟨i, t, l⟩ ⟨i', l', t'⟩
    simp only [liftStrandPass, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply]
  have E : ((1 : Matrix (Fin k × D) (Fin k × D) ℂ) ⊗ₖ ρA) * X1.submatrix (eDZ k D Zl T') (eDZ k D Zl T) =
      ((pcY ⊗ₖ (1 : Matrix Zl Zl ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
        ((1 : Matrix (Fin k × D) (Fin k × D) ℂ) ⊗ₖ ρB) := by
    rw [← hD, ← passOver_one_kron hc.1, passOver_mul hc.2, k1, ih, k2, ← passOver_mul hc.2, passOver_one_kron hc.1,
      passOver_kron_one]
  have hX : (pcY.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) ⊗ₖ (1 : Matrix Zl Zl ℂ) =
      ((pcY ⊗ₖ (1 : Matrix Zl Zl ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
        (eRow k D T' Zl) (eRow k D T Zl) := by
    ext ⟨⟨i, d, t⟩, l⟩ ⟨⟨i', d', t'⟩, l'⟩
    simp [eRow, Matrix.kroneckerMap_apply]
  have key : restPass (k := k) (D := D) ρA * X1 =
      ((pcY.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) ⊗ₖ (1 : Matrix Zl Zl ℂ)) *
        restPass (k := k) (D := D) ρB := by
    have eX1 : X1 = (X1.submatrix (eDZ k D Zl T') (eDZ k D Zl T)).submatrix (eDZ k D Zl T').symm
        (eDZ k D Zl T).symm := by simp
    unfold restPass
    rw [eX1, Matrix.submatrix_mul_equiv, E, hX, Matrix.submatrix_mul_equiv]
  rw [liftStrandPass_successive, liftStrandPass_successive, hB, Matrix.mul_assoc,
    Matrix.submatrix_mul_equiv _ _ _ (eZD k Zl D T') _, ← h3]
  rw [show (X1 * ((((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρD) ⊗ₖ (1 : Matrix T T ℂ)))).submatrix (Equiv.refl _)
      (eZD k Zl D T) = X1 * ((((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρD) ⊗ₖ (1 : Matrix T T ℂ))).submatrix (Equiv.refl _)
      (eZD k Zl D T) by
    rw [← Matrix.submatrix_mul_equiv X1 _ (Equiv.refl _) (Equiv.refl _)]; simp only [Equiv.coe_refl,
      Matrix.submatrix_id_id]]
  rw [← Matrix.mul_assoc, key, Matrix.mul_assoc]

/-- **The lift passes a map placed in front of a string** (Lemma 15.76, (15.arcpass), by (L1)): if the lift passes `f`
through its strings, it passes `f ⊗ 1_R` through the strings followed by `R`. -/
theorem lift_head_step {TA TB TR : Type} [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB] [Fintype TR]
    [DecidableEq TR] {cZ : Matrix (Zl × Fin k) (Fin k × Zl) ℂ}
    {ρA : Matrix (TA × Zl) (Zl × TA) ℂ} {ρB : Matrix (TB × Zl) (Zl × TB) ℂ} {ρR : Matrix (TR × Zl) (Zl × TR) ℂ}
    {f : Matrix (Fin k × TA) (Fin k × TB) ℂ}
    (ih : liftStrandPass (k := k) ρA * passOver cZ f = (f ⊗ₖ (1 : Matrix Zl Zl ℂ)) * liftStrandPass (k := k) ρB) :
    liftStrandPass (k := k) (successiveCarrierPassage ρA ρR) *
        passOver cZ ((f ⊗ₖ (1 : Matrix TR TR ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      (((f ⊗ₖ (1 : Matrix TR TR ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) ⊗ₖ
        (1 : Matrix Zl Zl ℂ)) * liftStrandPass (k := k) (successiveCarrierPassage ρB ρR) := by
  rw [passOver_kron_one]
  set PO := passOver cZ f
  ext ⟨⟨i, a, r⟩, l⟩ ⟨⟨i', l'⟩, b, r'⟩
  have hih : ∀ m, ∑ l₂, ∑ a₂, ρA (a, m) (l₂, a₂) * PO ((i, l₂), a₂) ((i', l'), b) =
      ∑ b₂, f (i, a) (i', b₂) * ρB (b₂, m) (l', b) := by
    intro m
    have e := congrFun (congrFun ih ((i, a), m)) ((i', l'), b)
    simp only [liftStrandPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
      Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero] at e
    exact e
  simp only [liftStrandPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  calc ∑ x, ∑ x_1, (∑ x_2, ρA (a, x_2) (x, x_1) * ρR (r, l) (x_2, r')) * PO ((i, x), x_1) ((i', l'), b)
      = ∑ m, ρR (r, l) (m, r') * ∑ l₂, ∑ a₂, ρA (a, m) (l₂, a₂) * PO ((i, l₂), a₂) ((i', l'), b) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Eq.trans (Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l₂ _ => Finset.sum_congr rfl fun a₂ _ => by ring
    _ = ∑ m, ρR (r, l) (m, r') * ∑ b₂, f (i, a) (i', b₂) * ρB (b₂, m) (l', b) := by simp only [hih]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun m _ => by ring

end LiftCons

/-! ### The passage of the regular frame through carriers with the same blocks -/

section Reindex

open SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- `passComp` is the successive passage. -/
theorem passComp_eq_successive (c₁ : Matrix (Y × Fin k) (Fin k × Y) ℂ) (c₂ : Matrix (Y' × Fin k) (Fin k × Y') ℂ) :
    passComp c₁ c₂ = successiveCarrierPassage c₁ c₂ := by
  ext ⟨⟨y, z⟩, j⟩ ⟨i, ⟨y', z'⟩⟩
  rw [successiveCarrierPassage_apply]
  rfl

/-- **Carriers with the same blocks, read through an identification of their strands, have the same passage of the
regular frame.** -/
theorem carrierPass_reindex {V : F.Carrier Y} {V' : F.Carrier Y'} (e : Y' ≃ Y)
    (h : ∀ s a b y y', passageBlock (V'.pass s) a b y y' = passageBlock (V.pass s) a b (e y) (e y')) :
    R.carrierPass V' = (R.carrierPass V).submatrix (Prod.map e id) (Prod.map id e) := by
  let Pm : Matrix Y' Y ℂ := Matrix.of fun y p => if e y = p then 1 else 0
  have hom : FrobCodeFamily.Carrier.Hom V V' Pm := by
    intro s a b
    ext y p
    simp only [Pm, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      ← Equiv.eq_symm_apply e, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h, Equiv.apply_symm_apply]
    simp only [Equiv.eq_symm_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hc := carrierPass_mul_of_hom R hom
  ext ⟨y', i⟩ ⟨j, y⟩
  have e1 := congrFun (congrFun hc (y', i)) (j, e y)
  simp only [Pm, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, e.apply_eq_iff_eq] at e1
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at e1
  simpa using e1

/-- **The left multiplication passes a carrier as an operator commuting with the right multiplications**
(Lemma 13.19, the product law). -/
theorem carrierPass_leftMul_conj_comm (V : F.Carrier Y) (x w : Fin k → ℂ) :
    R.carrierPass V * (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix Y Y ℂ)) * (R.carrierPass V)ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) *
        (R.carrierPass V * (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix Y Y ℂ)) * (R.carrierPass V)ᴴ) := by
  obtain ⟨K, hK, hcK⟩ := passLeft_of_passMul (frobRegAlg R) (frobRefPass R V) (frobRefPass_productLaw R V) x
  have hc : R.carrierPass V * (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix Y Y ℂ)) = K * R.carrierPass V := hcK
  rw [hc, Matrix.mul_assoc K, (R.carrierPass_unitary V).2, Matrix.mul_one]
  exact leftType_comm_rightMul (frobRegAlg R) (frobRegAlg_assoc R) hK w

/-- **The two multiplications of an associative regular algebra commute.** -/
theorem leftMulR_rightMulR_comm {Λ : Type} [Fintype Λ] [DecidableEq Λ] (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (x w : Λ → ℂ) : leftMulR A x * rightMulR A w = rightMulR A w * leftMulR A x := by
  ext i b
  simp only [Matrix.mul_apply, leftMulR, rightMulR, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  have lhs : ∑ t, ∑ c, ∑ a, A.mul i (a, t) * x a * (A.mul t (b, c) * w c) =
      ∑ a, ∑ c, x a * w c * ∑ t, A.mul i (a, t) * A.mul t (b, c) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    conv_lhs => enter [2, c]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  have rhs : ∑ t, ∑ a, ∑ c, A.mul i (t, c) * w c * (A.mul t (a, b) * x a) =
      ∑ a, ∑ c, x a * w c * ∑ t, A.mul i (t, c) * A.mul t (a, b) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  rw [lhs, rhs]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [hA i a b c]

end Reindex

/-! ### The cup of the doubled wire passes every code of the joint family -/

section Cup

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)

/-- **The cup of `V Vᵛ` passes every coarse code unchanged.** -/
theorem legCupTF_block (r : Bool) (a b : (shoreFamily M).X r) :
    passageBlock (((shoreKindCharts M).strCarrier [true, false]).pass r) a b *ᵥ
        (legCupVec (q := q) [true, false] rfl) = if a = b then legCupVec [true, false] rfl else 0 := by
  have h := legCap'_hom M r a b
  rw [show (((shoreKindCharts M).strCarrier []).pass r) = coordinateCodeExchange from rfl,
    coordinateCodeExchange_block] at h
  have hh := (((shoreKindCharts M).strCarrier [true, false]).magic r).hermitian a b
  set B := passageBlock (((shoreKindCharts M).strCarrier [true, false]).pass r) a b with hB
  set c := legCupVec (q := q) [true, false] rfl with hc
  have hcap : ∀ y₁, (legCapVec q) () y₁ = c y₁ := fun _ => rfl
  have hreal : ∀ y₁, star (c y₁) = c y₁ := fun y₁ => by
    simp only [hc, legCupVec]
    split_ifs <;> simp
  have hb : ∀ y y₁, B y y₁ = star (B y₁ y) := fun y y₁ => by
    have := congrFun (congrFun hh.eq y) y₁
    rw [conjTranspose_apply] at this
    exact this.symm
  funext y
  have e := congrFun (congrFun h ()) y
  erw [Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [Fintype.sum_unique, hcap] at e
  have key : (B *ᵥ c) y = star (∑ j, c j * B j y) := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', hreal]
    exact Finset.sum_congr rfl fun j _ => by rw [hb y j, mul_comm]
  refine (key.trans (congrArg star e.symm)).trans ?_
  by_cases hab : a = b
  · subst hab
    have hcap2 : ∀ (x : Unit) y₁, legCapVec q x y₁ = c y₁ := fun _ _ => rfl
    simp only [if_true]
    rw [show (1 : Matrix Unit Unit ℂ) () default = 1 from rfl, one_mul]
    exact (congrArg star (hcap2 _ y)).trans (hreal y)
  · simp [hab]

/-- A vector of a string fixed by every block of the passages of the joint family. -/
def JointFixes {Y : Type} [Fintype Y] [DecidableEq Y] (V : (jointFamily lxfer W).Carrier Y) (v : Y → ℂ) : Prop :=
  ∀ s a b, passageBlock (V.pass s) a b *ᵥ v = if a = b then v else 0

/-- A bundle passing a vector unchanged, in block form. -/
theorem bundle_block_vec {Yt L : Type} [Fintype Yt] [DecidableEq Yt] [Fintype L] [DecidableEq L]
    {Pm : Matrix (Yt × L) (L × Yt) ℂ} {v : Yt → ℂ}
    (h : Pm * SymPlGH.Paper.Section15Steps.vecIn (L := L) v = SymPlGH.Paper.Section15Steps.vecOut v) (a b : L) :
    passageBlock Pm a b *ᵥ v = if a = b then v else 0 := by
  funext y
  have e := congrFun (congrFun h (y, a)) b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, vecIn, vecOut, Matrix.of_apply, mul_ite, mul_zero] at e
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [Matrix.mulVec, dotProduct, passageBlock]
  rw [e]
  by_cases hab : a = b <;> simp [hab]

/-- **The joint family passes the empty string trivially.** -/
theorem jointLeg_nil_block (s : Bool ⊕ ι) (a b : ((jointFamily lxfer W).code s).H) :
    passageBlock ((jointLegCarrier lxfer W []).pass s) a b = if a = b then 1 else 0 := by
  rcases s with s | t
  · exact coordinateCodeExchange_block a b
  · obtain ⟨hL1, -⟩ := Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc (W t).B.base (W t).B.base
    show passageBlock (bundlePass (W t).B.base []) a b = _
    rw [bundlePass_nil (shoreFamily_mixedLiteral (M := M)) _ hL1]
    exact coordinateCodeExchange_block a b

/-- **The joint family passes two strings side by side one after the other** (L1). -/
theorem jointLeg_append_block (T T' : List Bool) (s : Bool ⊕ ι) (a b : ((jointFamily lxfer W).code s).H)
    (y y' : strType q (T ++ T')) :
    passageBlock ((jointLegCarrier lxfer W (T ++ T')).pass s) a b y y' =
      ∑ h, passageBlock ((jointLegCarrier lxfer W T).pass s) h b (strAppendEquiv T T' y).1 (strAppendEquiv T T' y').1 *
        passageBlock ((jointLegCarrier lxfer W T').pass s) a h (strAppendEquiv T T' y).2
          (strAppendEquiv T T' y').2 := by
  rcases s with s | t
  · have e := congrFun (congrFun (strCarrier_append_block (shoreKindCharts M) s a b T T') y) y'
    refine e.trans ?_
    rw [Matrix.submatrix_apply, CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rfl
  · show bundlePassB M xfer roots conj keep positive d (W t).B (T ++ T') (y, a) (b, y') = _
    rw [bundlePassB_append M xfer roots conj keep positive d (W t).B T T', bundleAppendPass_apply]
    rfl

/-- **The cup of `Vᵛ V` passes every code of the joint family unchanged.** -/
theorem jointLeg_fixes_cupFT :
    JointFixes M xfer roots conj keep positive d lxfer hpc W (jointLegCarrier lxfer W [false, true])
      (legCupVec (q := q) [false, true] rfl) := by
  rintro (r | t) a b
  · exact legCup_block M r a b
  · have hcup := (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hpc (W t).B.base).2.2.1
    exact bundle_block_vec (bundlePass_vec (shoreFamily_mixedLiteral (M := M)) (W t).B.base [false, true]
      (legCupVec [false, true] rfl) (legCup_block M) hcup) a b

/-- **The cup of `V Vᵛ` passes every code of the joint family unchanged.** -/
theorem jointLeg_fixes_cupTF :
    JointFixes M xfer roots conj keep positive d lxfer hpc W (jointLegCarrier lxfer W [true, false])
      (legCupVec (q := q) [true, false] rfl) := by
  rintro (r | t) a b
  · exact legCupTF_block M r a b
  · have hcup := (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hpc (W t).B.base).2.2.2.1
    exact bundle_block_vec (bundlePass_vec (shoreFamily_mixedLiteral (M := M)) (W t).B.base [true, false]
      (legCupVec [true, false] rfl) (legCupTF_block M) hcup) a b

/-- **The doubled cup passes every code of the joint family unchanged**: the outer cup of `Vᵛ ⋯ V` and the inner cup
of `V Vᵛ`, nested, by (L1). -/
theorem jointLeg_fixes_doubledCup :
    JointFixes M xfer roots conj keep positive d lxfer hpc W (jointLegCarrier lxfer W (doubledWord 2))
      (fun y => doubledCup (q := q) y ()) := by
  intro s a b
  funext y
  obtain ⟨y₁, y₂, y₃, y₄, ⟨⟩⟩ := y
  set Bf := fun h b' => passageBlock ((jointLegCarrier lxfer W [false]).pass s) h b'
  set Btf := fun h b' => passageBlock ((jointLegCarrier lxfer W [true, false]).pass s) h b'
  set Bt := fun h b' => passageBlock ((jointLegCarrier lxfer W [true]).pass s) h b'
  have hsplit : ∀ x₁ x₂ x₃ x₄ : Fin q,
      passageBlock ((jointLegCarrier lxfer W (doubledWord 2)).pass s) a b (y₁, y₂, y₃, y₄, ())
        (x₁, x₂, x₃, x₄, ()) =
      ∑ h, Bf h b (y₁, ()) (x₁, ()) * ∑ g, Btf g h (y₂, y₃, ()) (x₂, x₃, ()) * Bt a g (y₄, ()) (x₄, ()) := by
    intro x₁ x₂ x₃ x₄
    have e1 := jointLeg_append_block M xfer roots conj keep positive d lxfer hpc W [false] [true, false, true] s a b
      (y₁, y₂, y₃, y₄, ()) (x₁, x₂, x₃, x₄, ())
    refine e1.trans (Finset.sum_congr rfl fun h _ => ?_)
    congr 1
    exact jointLeg_append_block M xfer roots conj keep positive d lxfer hpc W [true, false] [true] s a h
      (y₂, y₃, y₄, ()) (x₂, x₃, x₄, ())
  have hTF := fun g h => congrFun (jointLeg_fixes_cupTF M xfer roots conj keep positive d lxfer hpc W s g h)
    (y₂, y₃, ())
  have hFT : ∀ x₁ x₄ x₁' x₄' : Fin q,
      passageBlock ((jointLegCarrier lxfer W [false, true]).pass s) a b (x₁, x₄, ()) (x₁', x₄', ()) =
        ∑ h, Bf h b (x₁, ()) (x₁', ()) * Bt a h (x₄, ()) (x₄', ()) := fun x₁ x₄ x₁' x₄' =>
    jointLeg_append_block M xfer roots conj keep positive d lxfer hpc W [false] [true] s a b (x₁, x₄, ()) (x₁', x₄', ())
  have hcupFT := congrFun (jointLeg_fixes_cupFT M xfer roots conj keep positive d lxfer hpc W s a b) (y₁, y₄, ())
  have hsum4 : ∀ f : strType q (doubledWord 2) → ℂ, ∑ x, f x = ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, f (x₁, x₂, x₃, x₄, ()) := by
    intro f
    change ∑ x : Fin q × (Fin q × (Fin q × (Fin q × Unit))), f x = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have hsum2 : ∀ f : strType q [true, false] → ℂ, ∑ x, f x = ∑ x₁, ∑ x₂, f (x₁, x₂, ()) := by
    intro f
    change ∑ x : Fin q × (Fin q × Unit), f x = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have hsum2' : ∀ f : strType q [false, true] → ℂ, ∑ x, f x = ∑ x₁, ∑ x₂, f (x₁, x₂, ()) := by
    intro f
    change ∑ x : Fin q × (Fin q × Unit), f x = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [Matrix.mulVec, dotProduct] at hTF hcupFT ⊢
  rw [hsum4]
  simp only [hsplit, doubledCup, Matrix.of_apply]
  rw [hsum2'] at hcupFT
  simp only [hFT, legCupVec] at hcupFT
  have hTF' : ∀ g h, ∑ x, Btf g h (y₂, y₃, ()) (x, x, ()) = if g = h then (if y₂ = y₃ then 1 else 0) else 0 := by
    intro g h
    have e := hTF g h
    rw [hsum2] at e
    simp only [legCupVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e
    rw [show (∑ x, Btf g h (y₂, y₃, ()) (x, x, ())) = ∑ x, passageBlock ((jointLegCarrier lxfer W [true, false]).pass s)
      g h (y₂, y₃, ()) (x, x, ()) from rfl, e]
    by_cases hgh : g = h <;> simp [hgh]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    at hcupFT
  simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hmid : ∀ x : Fin q, (∑ x₁, ∑ h, Bf h b (y₁, ()) (x, ()) * ∑ g, Btf g h (y₂, y₃, ()) (x₁, x₁, ()) *
      Bt a g (y₄, ()) (x, ())) = (if y₂ = y₃ then 1 else 0) * ∑ h, Bf h b (y₁, ()) (x, ()) * Bt a h (y₄, ()) (x, ()) :=
    fun x => sum_nested_aux (fun h => Bf h b (y₁, ()) (x, ())) (fun g h x₁ => Btf g h (y₂, y₃, ()) (x₁, x₁, ()))
      (fun g => Bt a g (y₄, ()) (x, ())) _ hTF'
  rw [Finset.sum_congr rfl fun x _ => hmid x, ← Finset.mul_sum, hcupFT]
  by_cases hab : a = b
  · subst hab
    by_cases h14 : y₁ = y₄ <;> by_cases h23 : y₂ = y₃ <;> simp [h14, h23]
  · simp [hab]

/-- The bundle passes two strings side by side one after the other (L1), in blocks. -/
theorem bundle_append_block
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (T T' : List Bool) (a b : Z.L) (y y' : strType q (T ++ T')) :
    passageBlock (bundlePassB M xfer roots conj keep positive d Z (T ++ T')) a b y y' =
      ∑ h, passageBlock (bundlePassB M xfer roots conj keep positive d Z T) h b (strAppendEquiv T T' y).1
          (strAppendEquiv T T' y').1 *
        passageBlock (bundlePassB M xfer roots conj keep positive d Z T') a h (strAppendEquiv T T' y).2
          (strAppendEquiv T T' y').2 := by
  show bundlePassB M xfer roots conj keep positive d Z (T ++ T') (y, a) (b, y') = _
  rw [bundlePassB_append M xfer roots conj keep positive d Z T T', bundleAppendPass_apply]
  rfl

include lxfer in
theorem bundle_fixes_cupFT
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (a b : Z.L) :
    passageBlock (bundlePassB M xfer roots conj keep positive d Z [false, true]) a b *ᵥ legCupVec (q := q) [false, true] rfl =
      if a = b then legCupVec [false, true] rfl else 0 :=
  bundle_block_vec (bundlePass_vec (shoreFamily_mixedLiteral (M := M)) Z.base [false, true]
    (legCupVec [false, true] rfl) (legCup_block M)
    (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hpc Z.base).2.2.1) a b

include lxfer in
theorem bundle_fixes_cupTF
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (a b : Z.L) :
    passageBlock (bundlePassB M xfer roots conj keep positive d Z [true, false]) a b *ᵥ legCupVec (q := q) [true, false] rfl =
      if a = b then legCupVec [true, false] rfl else 0 :=
  bundle_block_vec (bundlePass_vec (shoreFamily_mixedLiteral (M := M)) Z.base [true, false]
    (legCupVec [true, false] rfl) (legCupTF_block M)
    (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hpc Z.base).2.2.2.1) a b

include lxfer in
theorem bundle_fixes_doubledCup
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (a b : Z.L) :
    passageBlock (bundlePassB M xfer roots conj keep positive d Z (doubledWord 2)) a b *ᵥ (fun y => doubledCup (q := q) y ()) =
      if a = b then (fun y => doubledCup (q := q) y ()) else 0 := by
  funext y
  obtain ⟨y₁, y₂, y₃, y₄, ⟨⟩⟩ := y
  set Bf := fun h b' => passageBlock (bundlePassB M xfer roots conj keep positive d Z [false]) h b'
  set Btf := fun h b' => passageBlock (bundlePassB M xfer roots conj keep positive d Z [true, false]) h b'
  set Bt := fun h b' => passageBlock (bundlePassB M xfer roots conj keep positive d Z [true]) h b'
  have hsplit : ∀ x₁ x₂ x₃ x₄ : Fin q,
      passageBlock (bundlePassB M xfer roots conj keep positive d Z (doubledWord 2)) a b (y₁, y₂, y₃, y₄, ())
        (x₁, x₂, x₃, x₄, ()) =
      ∑ h, Bf h b (y₁, ()) (x₁, ()) * ∑ g, Btf g h (y₂, y₃, ()) (x₂, x₃, ()) * Bt a g (y₄, ()) (x₄, ()) := by
    intro x₁ x₂ x₃ x₄
    have e1 := bundle_append_block M xfer roots conj keep positive d hpc Z [false] [true, false, true] a b
      (y₁, y₂, y₃, y₄, ()) (x₁, x₂, x₃, x₄, ())
    refine e1.trans (Finset.sum_congr rfl fun h _ => ?_)
    congr 1
    exact bundle_append_block M xfer roots conj keep positive d hpc Z [true, false] [true] a h
      (y₂, y₃, y₄, ()) (x₂, x₃, x₄, ())
  have hTF := fun g h => congrFun (bundle_fixes_cupTF M xfer roots conj keep positive d lxfer hpc Z g h)
    (y₂, y₃, ())
  have hFT : ∀ x₁ x₄ x₁' x₄' : Fin q,
      passageBlock (bundlePassB M xfer roots conj keep positive d Z [false, true]) a b (x₁, x₄, ()) (x₁', x₄', ()) =
        ∑ h, Bf h b (x₁, ()) (x₁', ()) * Bt a h (x₄, ()) (x₄', ()) := fun x₁ x₄ x₁' x₄' =>
    bundle_append_block M xfer roots conj keep positive d hpc Z [false] [true] a b (x₁, x₄, ()) (x₁', x₄', ())
  have hcupFT := congrFun (bundle_fixes_cupFT M xfer roots conj keep positive d lxfer hpc Z a b) (y₁, y₄, ())
  have hsum4 : ∀ f : strType q (doubledWord 2) → ℂ, ∑ x, f x = ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, f (x₁, x₂, x₃, x₄, ()) := by
    intro f
    change ∑ x : Fin q × (Fin q × (Fin q × (Fin q × Unit))), f x = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have hsum2 : ∀ f : strType q [true, false] → ℂ, ∑ x, f x = ∑ x₁, ∑ x₂, f (x₁, x₂, ()) := by
    intro f
    change ∑ x : Fin q × (Fin q × Unit), f x = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have hsum2' : ∀ f : strType q [false, true] → ℂ, ∑ x, f x = ∑ x₁, ∑ x₂, f (x₁, x₂, ()) := by
    intro f
    change ∑ x : Fin q × (Fin q × Unit), f x = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [Matrix.mulVec, dotProduct] at hTF hcupFT ⊢
  rw [hsum4]
  simp only [hsplit, doubledCup, Matrix.of_apply]
  rw [hsum2'] at hcupFT
  simp only [hFT, legCupVec] at hcupFT
  have hTF' : ∀ g h, ∑ x, Btf g h (y₂, y₃, ()) (x, x, ()) = if g = h then (if y₂ = y₃ then 1 else 0) else 0 := by
    intro g h
    have e := hTF g h
    rw [hsum2] at e
    simp only [legCupVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e
    rw [show (∑ x, Btf g h (y₂, y₃, ()) (x, x, ())) = ∑ x, passageBlock (bundlePassB M xfer roots conj keep positive d Z [true, false])
      g h (y₂, y₃, ()) (x, x, ()) from rfl, e]
    by_cases hgh : g = h <;> simp [hgh]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    at hcupFT
  simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hmid : ∀ x : Fin q, (∑ x₁, ∑ h, Bf h b (y₁, ()) (x, ()) * ∑ g, Btf g h (y₂, y₃, ()) (x₁, x₁, ()) *
      Bt a g (y₄, ()) (x, ())) = (if y₂ = y₃ then 1 else 0) * ∑ h, Bf h b (y₁, ()) (x, ()) * Bt a h (y₄, ()) (x, ()) :=
    fun x => sum_nested_aux (fun h => Bf h b (y₁, ()) (x, ())) (fun g h x₁ => Btf g h (y₂, y₃, ()) (x₁, x₁, ()))
      (fun g => Bt a g (y₄, ()) (x, ())) _ hTF'
  rw [Finset.sum_congr rfl fun x _ => hmid x, ← Finset.mul_sum, hcupFT]
  by_cases hab : a = b
  · subst hab
    by_cases h14 : y₁ = y₄ <;> by_cases h23 : y₂ = y₃ <;> simp [h14, h23]
  · simp [hab]


include lxfer in
/-- **Every lift passes the cup of the doubled wire unchanged**: `R̲_{Z,(Vᵛ V)²} (1 ⊗ cup) = (cup ⊗ 1) R̲_{Z,∅}`. -/
theorem bundle_doubledCup_pass
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    bundlePassB M xfer roots conj keep positive d Z (doubledWord 2) * ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ doubledCup (q := q)) =
      (doubledCup (q := q) ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) *
        bundlePassB M xfer roots conj keep positive d Z (doubledWord 0) := by
  obtain ⟨hL1, -⟩ := Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc Z.base Z.base
  have hnil : bundlePassB M xfer roots conj keep positive d Z (doubledWord 0) = coordinateCodeExchange :=
    bundlePass_nil (shoreFamily_mixedLiteral (M := M)) Z.base hL1
  rw [hnil]
  ext ⟨y, a⟩ ⟨b, u⟩
  have e := congrFun (bundle_fixes_doubledCup M xfer roots conj keep positive d lxfer hpc Z a b) y
  simp only [Matrix.mulVec, dotProduct, passageBlock] at e
  have hu : u = PUnit.unit := rfl
  subst hu
  have l1 : (bundlePassB M xfer roots conj keep positive d Z (doubledWord 2) *
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ doubledCup (q := q))) (y, a) (b, PUnit.unit) =
      ∑ y', bundlePassB M xfer roots conj keep positive d Z (doubledWord 2) (y, a) (b, y') * doubledCup y' () := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [l1, e]
  rw [Matrix.mul_apply]
  change _ = ∑ x : Unit × Z.L, (doubledCup (q := q) ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) (y, a) x *
    coordinateCodeExchange (D := Z.L) (X := Unit) x (b, ())
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, coordinateCodeExchange, Matrix.submatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, id, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq,
    and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- **The cup of the doubled wire and of its dual is a map of carriers of the joint family** (Lemma 15.76, the
passage of the cups of the legs, (15.cuppass) and (L1)): every code of the family passes it unchanged. -/
theorem doubledCup_hom :
    FrobCodeFamily.Carrier.Hom (jointLegCarrier lxfer W []) (jointLegCarrier lxfer W (doubledWord 2))
      (doubledCup (q := q)) := by
  intro s a b
  rw [jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc W s a b]
  ext y u
  have e := congrFun (jointLeg_fixes_doubledCup M xfer roots conj keep positive d lxfer hpc W s a b) y
  simp only [Matrix.mulVec, dotProduct] at e
  rw [Matrix.mul_apply]
  refine e.trans ?_
  have hu : u = PUnit.unit := rfl
  subst hu
  change _ = ∑ x : Unit, doubledCup (q := q) y x * (if a = b then (1 : Matrix Unit Unit ℂ) else 0) x ()
  by_cases hab : a = b
  · simp [hab]
  · simp [hab]

/-- **The regular frame passes the empty string trivially.** -/
theorem carrierPass_jointLeg_nil {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k) :
    R.carrierPass (jointLegCarrier lxfer W []) = passNil (k := k) := by
  rw [carrierPass_reindex R (V := FrobCodeFamily.Carrier.unitC _) (Equiv.refl Unit)
    (fun s a b y y' => by
      rw [jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc W s a b, FrobCodeFamily.Carrier.unitC_pass,
        coordinateCodeExchange_block]), FrobCodeFamily.Coords.FrameResolution.carrierPass_unitC]
  ext ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
  simp [passNil]

/-- **The passage of the regular frame through a string of doubled wires is the passage through the doubled wires
one after the other** (`numPassString`), by (L1). -/
theorem carrierPass_jointLeg_eq {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k) {κ : Type} :
    ∀ L : List κ, R.carrierPass (jointLegCarrier lxfer W (doubledWord L.length)) =
      numPassString (R.carrierPass (jointLegCarrier lxfer W [false, true])) L
  | [] => carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc W R
  | _ :: L => by
    rw [numPassString, ← carrierPass_jointLeg_eq R L, passComp_eq_successive, ← carrierPass_tensor R]
    refine carrierPass_reindex R (strAppendEquiv [false, true] (doubledWord L.length)) fun s a b y y' => ?_
    refine (jointLeg_append_block M xfer roots conj keep positive d lxfer hpc W [false, true] (doubledWord L.length)
      s a b y y').trans ?_
    rw [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- **The cup of the doubled wire is right-linear**: the right action of `𝒩` passes it, the passage of `𝒩` through
the two doubled wires carrying it to `cup ⊗ 1` (`doubledCup_hom`). -/
theorem doubledCup_rightLin {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k) {κ : Type}
    (x y : κ) :
    RightLinStr (R.carrierPass (jointLegCarrier lxfer W [false, true])) (frobRegAlg R) (A := [x, y]) (B := [])
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q)) := by
  intro w
  set c := R.carrierPass (jointLegCarrier lxfer W [false, true])
  let S2 := strType q (doubledWord [x, y].length)
  let S0 := strType q (doubledWord ([] : List κ).length)
  let cupM : Matrix S2 S0 ℂ := doubledCup (q := q)
  let P0 : Matrix (S0 × Fin k) (Fin k × S0) ℂ := passNil
  let C2 : Matrix (S2 × Fin k) (Fin k × S2) ℂ := numPassString c [x, y]
  let Rw := rightMulR (frobRegAlg R) w
  have hom0 := carrierPass_mul_of_hom R (doubledCup_hom M xfer roots conj keep positive d lxfer hpc W)
  rw [carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc W R,
    show R.carrierPass (jointLegCarrier lxfer W (doubledWord 2)) = numPassString c [x, y] from
      carrierPass_jointLeg_eq M xfer roots conj keep positive d lxfer hpc W R [x, y]] at hom0
  have hom : C2 * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupM) = (cupM ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * P0 := hom0
  have hu0 := (R.carrierPass_unitary (jointLegCarrier lxfer W (doubledWord 2))).1
  rw [show R.carrierPass (jointLegCarrier lxfer W (doubledWord 2)) = numPassString c [x, y] from
      carrierPass_jointLeg_eq M xfer roots conj keep positive d lxfer hpc W R [x, y]] at hu0
  have hu : C2ᴴ * C2 = 1 := hu0
  have hswap : ((1 : Matrix S0 S0 ℂ) ⊗ₖ Rw) * P0 = P0 * (Rw ⊗ₖ (1 : Matrix S0 S0 ℂ)) := by
    ext ⟨u, i⟩ ⟨j, u'⟩
    have h1 : u = PUnit.unit := rfl
    have h2 : u' = PUnit.unit := rfl
    subst h1 h2
    simp [P0, passNil, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Rw]
  have hmix : ((1 : Matrix S2 S2 ℂ) ⊗ₖ Rw) * (cupM ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      (cupM ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix S0 S0 ℂ) ⊗ₖ Rw) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  have hnil : rightString c (frobRegAlg R) ([] : List κ) w = Rw ⊗ₖ (1 : Matrix S0 S0 ℂ) := rightString_nil w
  change ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupM) * rightString c (frobRegAlg R) ([] : List κ) w =
    C2ᴴ * ((1 : Matrix S2 S2 ℂ) ⊗ₖ Rw) * C2 * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupM)
  rw [hnil]
  calc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupM) * (Rw ⊗ₖ (1 : Matrix S0 S0 ℂ))
      = C2ᴴ * (C2 * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupM)) * (Rw ⊗ₖ (1 : Matrix S0 S0 ℂ)) := by
        rw [← Matrix.mul_assoc C2ᴴ, hu, Matrix.one_mul]
    _ = C2ᴴ * ((cupM ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (P0 * (Rw ⊗ₖ (1 : Matrix S0 S0 ℂ)))) := by
        rw [hom]; simp only [Matrix.mul_assoc]
    _ = C2ᴴ * (((1 : Matrix S2 S2 ℂ) ⊗ₖ Rw) * ((cupM ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * P0)) := by
        rw [← hswap, ← Matrix.mul_assoc (cupM ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)), ← hmix, Matrix.mul_assoc]
    _ = _ := by rw [← hom]; simp only [Matrix.mul_assoc]

/-- **The passage of a bundle through a string of legs is a map of carriers of the joint family**
`X̲ ⊗ T → T ⊗ X̲` (Lemma 15.57): for the coarse codes by `bundlePass_hom`, for the bundles by the Yang–Baxter
relation. -/
theorem bundlePassB_jointHom_string
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (T : List Bool) :
    FrobCodeFamily.Carrier.Hom ((bundleJointCarrier lxfer W B).tensor (jointLegCarrier lxfer W T))
      ((jointLegCarrier lxfer W T).tensor (bundleJointCarrier lxfer W B))
      (bundlePassB M xfer roots conj keep positive d B T) := by
  intro s a c
  rcases s with b | t
  · exact bundlePass_hom M xfer roots conj keep positive d B T b a c
  · exact blocks_of_probeHalfBraid _ _ _ ((probeHalfBraid_iff_matrices _ _ _).2
      (bundle_yb M xfer roots conj keep positive d (W t).B B lxfer T).symm) a c

include lxfer in
/-- **(L1) for the passage of a bundle through a juxtaposition of strings of doubled wires**, in coordinates: the
bundle passes the first string, then the second. -/
theorem bundlePassB_dwAppend
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {κ : Type} :
    ∀ (A Rw : List κ) (y : strType q (doubledWord (A ++ Rw).length)) (a b : B.L)
      (y' : strType q (doubledWord (A ++ Rw).length)),
    bundlePassB M xfer roots conj keep positive d B (doubledWord (A ++ Rw).length) (y, a) (b, y') =
      ∑ l, bundlePassB M xfer roots conj keep positive d B (doubledWord A.length) ((dwSplit A Rw y).1, l)
          (b, (dwSplit A Rw y').1) *
        bundlePassB M xfer roots conj keep positive d B (doubledWord Rw.length) ((dwSplit A Rw y).2, a)
          (l, (dwSplit A Rw y').2)
  | [], Rw, y, a, b, y' => by
    obtain ⟨hL1, -⟩ := Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc B.base B.base
    have hnil : bundlePassB M xfer roots conj keep positive d B (doubledWord ([] : List κ).length) =
        coordinateCodeExchange := bundlePass_nil (shoreFamily_mixedLiteral (M := M)) B.base hL1
    rw [hnil]
    show _ = ∑ l, coordinateCodeExchange ((), l) (b, ()) *
      bundlePassB M xfer roots conj keep positive d B (doubledWord Rw.length) (y, a) (l, y')
    simp [coordinateCodeExchange, Matrix.one_apply]
  | x :: A, Rw, ⟨y₁, y₂, y⟩, a, b, ⟨y₁', y₂', y'⟩ => by
    have ih := bundlePassB_dwAppend B A Rw
    show bundlePassB M xfer roots conj keep positive d B ([false, true] ++ doubledWord (A ++ Rw).length)
      ((y₁, y₂, y), a) (b, (y₁', y₂', y')) = _
    rw [bundlePassB_append M xfer roots conj keep positive d B, bundleAppendPass_apply]
    simp only [ih]
    have hcons : ∀ (n : ℕ) (p : strType q (doubledWord (n + 1))) (a' b' : B.L) (p' : strType q (doubledWord (n + 1))),
        bundlePassB M xfer roots conj keep positive d B (doubledWord (n + 1)) (p, a') (b', p') =
          ∑ m, bundlePass B.base [false, true] ((strAppendEquiv [false, true] (doubledWord n) p).1, m)
              (b', (strAppendEquiv [false, true] (doubledWord n) p').1) *
            bundlePassB M xfer roots conj keep positive d B (doubledWord n)
              ((strAppendEquiv [false, true] (doubledWord n) p).2, a') (m, (strAppendEquiv [false, true] (doubledWord n) p').2) := by
      intro n p a' b' p'
      show bundlePassB M xfer roots conj keep positive d B ([false, true] ++ doubledWord n) (p, a') (b', p') = _
      rw [bundlePassB_append M xfer roots conj keep positive d B, bundleAppendPass_apply]
    have hcons' : ∀ (p : strType q (doubledWord (x :: A).length)) (a' b' : B.L)
        (p' : strType q (doubledWord (x :: A).length)),
        bundlePassB M xfer roots conj keep positive d B (doubledWord (x :: A).length) (p, a') (b', p') =
          ∑ m, bundlePass B.base [false, true] ((strAppendEquiv [false, true] (doubledWord A.length) p).1, m)
              (b', (strAppendEquiv [false, true] (doubledWord A.length) p').1) *
            bundlePassB M xfer roots conj keep positive d B (doubledWord A.length)
              ((strAppendEquiv [false, true] (doubledWord A.length) p).2, a')
              (m, (strAppendEquiv [false, true] (doubledWord A.length) p').2) := hcons A.length
    simp only [hcons', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    exact (mul_assoc _ _ _).symm

/-- The passage of a bundle through one more doubled wire, as a successive passage. -/
theorem bundlePassB_succ
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (n : ℕ) :
    bundlePassB M xfer roots conj keep positive d B (doubledWord (n + 1)) =
      (successiveCarrierPassage (bundlePassB M xfer roots conj keep positive d B [false, true])
        (bundlePassB M xfer roots conj keep positive d B (doubledWord n))).submatrix
        (Prod.map (dwCons (q := q) n) id) (Prod.map id (dwCons (q := q) n)) := by
  ext ⟨y, a⟩ ⟨b, y'⟩
  show bundlePassB M xfer roots conj keep positive d B ([false, true] ++ doubledWord n) (y, a) (b, y') = _
  rw [bundlePassB_append M xfer roots conj keep positive d B, bundleAppendPass_apply, Matrix.submatrix_apply,
    Prod.map_apply, Prod.map_apply, successiveCarrierPassage_apply]
  rfl

theorem liftStrandPass_submatrix {k : ℕ} {U V V' : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] (ρ : Matrix (V × U) (U × V) ℂ) (e : V' ≃ V) :
    liftStrandPass (k := k) (ρ.submatrix (Prod.map e id) (Prod.map id e)) =
      (liftStrandPass (k := k) ρ).submatrix (Prod.map (Prod.map id e) id) (Prod.map id e) := by
  ext ⟨⟨i, y⟩, u⟩ ⟨⟨i', u'⟩, y'⟩
  rfl

variable {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The naturality of the passage of `𝒩` for the passage of a bundle through the doubled wire.** -/
theorem passComp_bundle_hom
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    passComp (R.carrierPass (jointLegCarrier lxfer W [false, true])) (R.carrierPass (bundleJointCarrier lxfer W B)) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B [false, true]) =
      (bundlePassB M xfer roots conj keep positive d B [false, true] ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        passComp (R.carrierPass (bundleJointCarrier lxfer W B)) (R.carrierPass (jointLegCarrier lxfer W [false, true])) := by
  have h := carrierPass_mul_of_hom R (bundlePassB_jointHom_string M xfer roots conj keep positive d lxfer hpc W B
    [false, true])
  rw [carrierPass_tensor, carrierPass_tensor] at h
  rw [passComp_eq_successive, passComp_eq_successive]
  exact h

/-- **A map of strings passed by the lift of every object of grade zero** ((15.arcpass)): for every bundle `Z`,
`R_{Z,A} (1_Z ⊗_𝒩 f) = (f ⊗ 1_Z) R_{Z,B}`, the lift taken whole. -/
def ArcPassLift {κ : Type} {A B : List κ}
    (f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ) : Prop :=
  ∀ Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc,
    liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d Z (doubledWord A.length)) *
        passOver (R.carrierPass (bundleJointCarrier lxfer W Z)) f =
      (f ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) *
        liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d Z (doubledWord B.length))

/-- **The lift passes a map carried past one more doubled wire.** -/
theorem ArcPassLift.cons {κ : Type} (x : κ) {A B : List κ}
    {Y : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ}
    (h : ArcPassLift M xfer roots conj keep positive d lxfer hpc W R Y) :
    ArcPassLift M xfer roots conj keep positive d lxfer hpc W R (A := x :: A) (B := x :: B)
      ((passOver (R.carrierPass (jointLegCarrier lxfer W [false, true])) Y).submatrix (doubledSplit A.length)
        (doubledSplit B.length)) := by
  intro Z
  set c := R.carrierPass (jointLegCarrier lxfer W [false, true])
  set cZ := R.carrierPass (bundleJointCarrier lxfer W Z)
  have core := lift_cons_step (R.carrierPass_unitary _) (R.carrierPass_unitary _)
    (passComp_bundle_hom M xfer roots conj keep positive d lxfer hpc W R Z) (h Z)
  have hs : (passOver c Y).submatrix (doubledSplit A.length) (doubledSplit B.length) =
      ((passOver c Y).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
        (Prod.map id (dwCons A.length)) (Prod.map id (dwCons B.length)) := rfl
  show liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d Z (doubledWord (A.length + 1))) * _ =
    _ * liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d Z (doubledWord (B.length + 1)))
  rw [bundlePassB_succ, bundlePassB_succ, liftStrandPass_submatrix, liftStrandPass_submatrix, hs, passOver_submatrix]
  set Xc := (passOver c Y).submatrix (Equiv.prodAssoc (Fin k) (strType q [false, true]) (strType q (doubledWord A.length))).symm
    (Equiv.prodAssoc (Fin k) (strType q [false, true]) (strType q (doubledWord B.length))).symm
  have hk : (Xc.submatrix (Prod.map id (dwCons A.length)) (Prod.map id (dwCons B.length))) ⊗ₖ (1 : Matrix Z.L Z.L ℂ) =
      (Xc ⊗ₖ (1 : Matrix Z.L Z.L ℂ)).submatrix (Prod.map (Prod.map id (dwCons A.length)) id)
        (Prod.map (Prod.map id (dwCons B.length)) id) := by
    ext ⟨⟨i, y⟩, u⟩ ⟨⟨i', y'⟩, u'⟩
    rfl
  rw [hk]
  refine (Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.refl _) (dwCons A.length)) _).trans ?_
  rw [core]
  exact (Matrix.submatrix_mul_equiv _ _ _
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (dwCons B.length)) (Equiv.refl _)) _).symm

theorem ArcPassLift.mul {κ : Type} {A B C : List κ}
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ}
    {g : Matrix (Fin k × strType q (doubledWord B.length)) (Fin k × strType q (doubledWord C.length)) ℂ}
    (hf : ArcPassLift M xfer roots conj keep positive d lxfer hpc W R f)
    (hg : ArcPassLift M xfer roots conj keep positive d lxfer hpc W R g) :
    ArcPassLift M xfer roots conj keep positive d lxfer hpc W R (f * g) := by
  intro Z
  rw [← passOver_mul (R.carrierPass_unitary _).2, ← Matrix.mul_assoc, hf Z, Matrix.mul_assoc, hg Z,
    ← Matrix.mul_assoc, kron_one_mul']

include lxfer in
/-- The passage of a bundle through a juxtaposition of strings of doubled wires, as a successive passage. -/
theorem bundlePassB_dwAppend_eq
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {κ : Type} (A Rw : List κ) :
    bundlePassB M xfer roots conj keep positive d B (doubledWord (A ++ Rw).length) =
      (successiveCarrierPassage (bundlePassB M xfer roots conj keep positive d B (doubledWord A.length))
        (bundlePassB M xfer roots conj keep positive d B (doubledWord Rw.length))).submatrix
        (Prod.map (dwSplit A Rw) id) (Prod.map id (dwSplit A Rw)) := by
  ext ⟨y, a⟩ ⟨b, y'⟩
  rw [bundlePassB_dwAppend M xfer roots conj keep positive d lxfer hpc B A Rw, Matrix.submatrix_apply, Prod.map_apply,
    Prod.map_apply, successiveCarrierPassage_apply]
  rfl

/-- **The lift passes a map placed in front of a string.** -/
theorem ArcPassLift.placeHead {κ : Type} {A B : List κ} (Rw : List κ)
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ}
    (h : ArcPassLift M xfer roots conj keep positive d lxfer hpc W R f) :
    ArcPassLift M xfer roots conj keep positive d lxfer hpc W R (A := A ++ Rw) (B := B ++ Rw)
      (Section15Steps.placeHead (R.carrierPass (jointLegCarrier lxfer W [false, true])) A B Rw f) := by
  intro Z
  have core := lift_head_step (ρR := bundlePassB M xfer roots conj keep positive d Z (doubledWord Rw.length)) (h Z)
  have hs : Section15Steps.placeHead (R.carrierPass (jointLegCarrier lxfer W [false, true])) A B Rw f =
      ((f ⊗ₖ (1 : Matrix (strType q (doubledWord Rw.length)) _ ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm).submatrix (Prod.map id (dwSplit A Rw)) (Prod.map id (dwSplit B Rw)) := rfl
  rw [bundlePassB_dwAppend_eq M xfer roots conj keep positive d lxfer hpc Z A Rw,
    bundlePassB_dwAppend_eq M xfer roots conj keep positive d lxfer hpc Z B Rw, liftStrandPass_submatrix,
    liftStrandPass_submatrix, hs, passOver_submatrix]
  set Xc := (f ⊗ₖ (1 : Matrix (strType q (doubledWord Rw.length)) _ ℂ)).submatrix
    (Equiv.prodAssoc (Fin k) (strType q (doubledWord A.length)) (strType q (doubledWord Rw.length))).symm
    (Equiv.prodAssoc (Fin k) (strType q (doubledWord B.length)) (strType q (doubledWord Rw.length))).symm
  have hk : (Xc.submatrix (Prod.map id (dwSplit A Rw)) (Prod.map id (dwSplit B Rw))) ⊗ₖ (1 : Matrix Z.L Z.L ℂ) =
      (Xc ⊗ₖ (1 : Matrix Z.L Z.L ℂ)).submatrix (Prod.map (Prod.map id (dwSplit A Rw)) id)
        (Prod.map (Prod.map id (dwSplit B Rw)) id) := by
    ext ⟨⟨i, y⟩, u⟩ ⟨⟨i', y'⟩, u'⟩
    rfl
  rw [hk]
  refine (Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.refl _) (dwSplit A Rw)) _).trans ?_
  rw [core]
  exact (Matrix.submatrix_mul_equiv _ _ _
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (dwSplit B Rw)) (Equiv.refl _)) _).symm

/-- **The lift passes a map placed between two strings.** -/
theorem ArcPassLift.placeBetween {κ : Type} : ∀ (L : List κ) {A B : List κ} (Rw : List κ)
    {f : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ},
    ArcPassLift M xfer roots conj keep positive d lxfer hpc W R f →
    ArcPassLift M xfer roots conj keep positive d lxfer hpc W R (A := L ++ (A ++ Rw)) (B := L ++ (B ++ Rw))
      (Section15Steps.placeBetween (R.carrierPass (jointLegCarrier lxfer W [false, true])) L A B Rw f)
  | [], A, B, Rw, f, h => ArcPassLift.placeHead M xfer roots conj keep positive d lxfer hpc W R Rw h
  | x :: L, A, B, Rw, f, h =>
    ArcPassLift.cons M xfer roots conj keep positive d lxfer hpc W R x (ArcPassLift.placeBetween L Rw h)

/-- **The lift passes the cup of the doubled wire.** -/
theorem ArcPassLift.cup {κ : Type} (x y : κ) :
    ArcPassLift M xfer roots conj keep positive d lxfer hpc W R (A := [x, y]) (B := [])
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q)) := by
  intro Z
  rw [passOver_one_kron (R.carrierPass_unitary _).1]
  have hc := bundle_doubledCup_pass M xfer roots conj keep positive d lxfer hpc Z
  ext ⟨⟨i, y⟩, u⟩ ⟨⟨i', u'⟩, v⟩
  have e := congrFun (congrFun hc (y, u)) (u', v)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [liftStrandPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  by_cases hi : i = i'
  · simp only [hi, ite_true]; exact e
  · simp only [hi, ite_false]

end Cup

/-! ### Systems of labelled arcs at the family of Lemma 15.67(a) are bimodule maps -/

section PrintedArcs

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-- The right action on one doubled wire through the passage. -/
theorem numRight_eq_conj (v : Fin k → ℂ) :
    numRight M xfer roots conj keep positive d lxfer hpc R v =
      (cP)ᴴ * ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulR (frobRegAlg R) v) *
        cP := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have e := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU v
  rw [numRight, ← e]
  rfl

/-- **The right action on a string of one piece is the right action on the doubled wire.** -/
theorem rightString_single {κ : Type} (x : κ) (v : Fin k → ℂ) :
    rightString (cP) (frobRegAlg R) [x] v = numRight M xfer roots conj keep positive d lxfer hpc R v := by
  rw [numRight_eq_conj, rightString, ← carrierPass_jointLeg_eq M xfer roots conj keep positive d lxfer hpc _ R [x]]
  rfl

/-- **A piece is right-linear as a map of strings.** -/
theorem pieceProj_rightLinStr {κ : Type} (y : κ) (x : Cs.X pieceSort) :
    RightLinStr (cP) (frobRegAlg R) (A := [y]) (B := [y]) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := by
  intro v
  rw [rightString_single]
  exact pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x v

/-- **A piece is left-linear as a map of strings.** -/
theorem pieceProj_leftLinStr {κ : Type} (y : κ) (x : Cs.X pieceSort) :
    LeftLinStr (frobRegAlg R) (A := [y]) (B := [y]) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) :=
  fun v => (pieceLabelProjections M xfer roots conj keep positive d lxfer hpc R).2.2.2.1 x v

/-- **Every system of labelled arcs on a string of pieces is a bimodule map** (the passage of `𝒩` in (15.arcpass)):
it intertwines the right actions of `𝒩` on the strings, and, cut by central elements, the left actions. -/
theorem arcSystemM_printed_bimodule {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ z, Sc z → RegAlgCentral (frobRegAlg R) z) {Ms : List (Cs.X pieceSort)} {a}
    (ha : ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) Ms a) :
    RightLinStr (cP) (frobRegAlg R) (A := Ms) (B := []) a ∧ LeftLinStr (frobRegAlg R) (A := Ms) (B := []) a := by
  have hc : (cP)ᴴ * cP = 1 ∧ cP * (cP)ᴴ = 1 := R.carrierPass_unitary _
  have hLR := leftMulR_rightMulR_comm (frobRegAlg R) (frobRegAlg_assoc R)
  refine ⟨arcSystemM_rightLin hc hLR (fun y x w => ?_)
      (doubledCup_rightLin M xfer roots conj keep positive d lxfer hpc _ R)
      (fun x => pieceProj_rightLinStr M xfer roots conj keep positive d lxfer hpc R x x) ha,
    arcSystemM_leftLin hc (carrierPass_leftMul_conj_comm R _)
      (fun x => pieceProj_leftLinStr M xfer roots conj keep positive d lxfer hpc R x x)
      (fun z hz x => ?_) ha⟩
  · rw [← carrierPass_jointLeg_eq M xfer roots conj keep positive d lxfer hpc _ R [y]]
    exact carrierPass_leftMul_conj_comm R _ x w
  · rw [show leftMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z from hSc z hz]
    exact hLR x z

/-- **The lift passes the projection of a piece** (`(15.relrule)`, Lemma 15.73 (T0a)). -/
theorem pieceProj_arcPassLift {κ : Type} (y : κ) (x : Cs.X pieceSort) :
    ArcPassLift M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc) R
      (A := [y]) (B := [y]) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) :=
  fun Z => liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R Z x

/-- **The lift passes the cut by an element of `𝒞`**: the two actions of `z` agree on the whole lift of every object of
grade zero. -/
theorem cut_arcPassLift (O : OuterOpening (shoreFamily M)) {z : Fin k → ℂ}
    (hz : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z)
    {κ : Type} (Ms : List κ) :
    ArcPassLift M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc) R
      (A := Ms) (B := Ms) (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord Ms.length)) _ ℂ)) := by
  intro Z
  set V := bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z
  have hP := frobRefPass_productLaw R V
  have hU := frobRefPass_unit R V
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have e := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU z
  have hw := (inNumberedC_algebra M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O).2.2.2.2.2.2.2 z hz Z
  have hconj : (R.carrierPass V)ᴴ * ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ leftMulR (frobRegAlg R) z) * R.carrierPass V =
      leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Z.L Z.L ℂ) := by
    have h1 : (1 : Matrix Z.L Z.L ℂ) ⊗ₖ leftMulR (frobRegAlg R) z = (1 : Matrix Z.L Z.L ℂ) ⊗ₖ rightMulR (frobRegAlg R) z := by
      rw [hz.1]
    rw [h1]
    exact e.trans hw
  rw [passOver_kron_one_right, hconj]
  ext ⟨⟨i, y⟩, u⟩ ⟨⟨i', u'⟩, y'⟩
  simp only [liftStrandPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact mul_comm _ _

/-- **(15.arcpass): the lift of every object of grade zero passes every system of labelled arcs unchanged**, at the
family of Lemma 15.67(a): for every bundle `Z`, `R_{Z,T_I} (1_Z ⊗_𝒩 arc) = (arc ⊗ 1_Z) R_{Z,∅}`, the lifts taken
whole, for arcs cut by elements of `𝒞`. -/
theorem arcSystemM_printed_liftPass (O : OuterOpening (shoreFamily M)) {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ z, Sc z →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z)
    {Ms : List (Cs.X pieceSort)} {a}
    (ha : ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) Ms a) :
    ArcPassLift M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc) R
      (A := Ms) (B := []) a :=
  arcSystemM_induction
    (fun {A B} f => ArcPassLift M xfer roots conj keep positive d lxfer hpc
      (partCFamily M xfer roots conj keep positive d hpc) R (A := A) (B := B) f)
    (fun x y => ArcPassLift.cup M xfer roots conj keep positive d lxfer hpc _ R x y)
    (fun _ _ hf hg => ArcPassLift.mul M xfer roots conj keep positive d lxfer hpc _ R hf hg)
    (fun L _ _ Rw _ hf => ArcPassLift.placeBetween M xfer roots conj keep positive d lxfer hpc _ R L Rw hf)
    (fun x => pieceProj_arcPassLift M xfer roots conj keep positive d lxfer hpc R x x)
    (fun M' z hz => cut_arcPassLift M xfer roots conj keep positive d lxfer hpc R O (hSc z hz) M') ha

end PrintedArcs

end SymPlGH.Paper.Section15Steps
