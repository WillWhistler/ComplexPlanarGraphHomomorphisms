module

public import SymPlGH.Paper.Section15StepsBundlesRenumber
public import SymPlGH.Paper.Section15StepsAssemblyConcrete

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemmas 15.57 and 15.59: the renumbered lists and the passages of the fine classes

A renumbering `β : 𝒩_A → 𝒩_B` of the lists (`ListIso`) that is natural for the passages of every wire through the
lists (`ListPassNatural`) carries, with `W_T = β ⊗ 1` on `𝒩 ⊗ T`, the two actions of the list algebra, the string
returning to a place and the passages of the fine classes through it at a place `p` to those at the place `β(p)`
(proofs of Lemmas 15.57 and 15.59: the lists of two numbers of each kind renumbered by the passage of the list wires
through each other).

* `ListPassNatural`: `β` commutes with the passage of every wire through the lists;
* `ListPassNatural.framePassage`, `ListPassNatural.strPassage`: `(1 ⊗ β) P_A = P_B (β ⊗ 1)`;
* `listLeft_listIso`, `listRight_listIso`, `adjLeft_listIso`, `adjRight_listIso`: the multiplications and the two
  actions;
* `returnProj_listIso`, `returning_listIso`: the projection onto the string returning to a place;
* `commutesPass_thetaPass`, `commutesPass_letterPassDual`, `commutesPass_stringPass`: carried passages, dual letters
  and strings;
* `Corner.rowsPass_listIso`, `Corner.colsPass_listIso`, `Corner.finePassOf_listIso`: the fine classes;
* `Corner.stringThrough_listIso`, `Corner.cutStringThrough_listIso`: strings of fine classes through `T⁺`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} {sA sB : Fin N → Bool} (β : Matrix (F.Tup sB) (F.Tup sA) ℂ)

/-- **`β` is natural for the passages of the wires through the lists**: every wire passes the lists `𝒩_A` and `𝒩_B`
(by `ρ`, the inverse of the passage of the list wire through it) compatibly with `β`. -/
def ListPassNatural : Prop :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y),
    CommutesPass (listRhoPass F sA P) (listRhoPass F sB P) β

variable {β}

/-- **The passage of the list wire through a wire, renumbered**: `(1 ⊗ β) P_A = P_B (β ⊗ 1)`. -/
theorem ListPassNatural.framePassage {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hn : CommutesPass (listRhoPass F sA P) (listRhoPass F sB P) β) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ β) * F.framePassage P sA = F.framePassage P sB * (β ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  unfold CommutesPass listRhoPass at hn
  obtain ⟨a1, a2⟩ := framePassage_unitary F sA P
  obtain ⟨b1, b2⟩ := framePassage_unitary F sB P
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ β) * F.framePassage P sA
      = F.framePassage P sB * ((F.framePassage P sB)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ β)) * F.framePassage P sA := by
        rw [← Matrix.mul_assoc, b1, Matrix.one_mul]
    _ = F.framePassage P sB * ((β ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.framePassage P sA)ᴴ) * F.framePassage P sA := by
        rw [hn]
    _ = F.framePassage P sB * (β ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, a2, Matrix.mul_one]

/-- **The passage of the list wire through a string of legs, renumbered** (the hypothesis of the transport of the
lifts): `(1 ⊗ β) P_{A,T} = P_{B,T} (β ⊗ 1)` for every string `T`. -/
theorem ListPassNatural.strPassage (hn : ListPassNatural β) {l r : ℕ} {Pr : Presentation l r}
    {R : ResiduePalette Pr} {q : ℕ} (K : KindCharts R F q) (T : List Bool) :
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ β) * F.framePassage (K.strCarrier T) sA =
      F.framePassage (K.strCarrier T) sB * (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) :=
  ListPassNatural.framePassage (K.strCarrier T) (hn (K.strCarrier T))

theorem brd_frameProd_eq (s : Fin N → Bool) (x y : F.Tup s → ℂ) :
    F.frameProd s x y = F.frameMul s *ᵥ (fun p => x p.1 * y p.2) := by
  funext z
  simp only [CodeFamily.frameProd, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem brd_kron_mulVec {A B C D : Type} [Fintype B] [Fintype D] (U : Matrix A B ℂ) (V : Matrix C D ℂ)
    (x : B → ℂ) (y : D → ℂ) : (U ⊗ₖ V) *ᵥ (fun p => x p.1 * y p.2) = fun p => (U *ᵥ x) p.1 * (V *ᵥ y) p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `β` is multiplicative, from the product law of `ListIso`. -/
theorem brd_listIso_frameProd (hβ : ListIso β) (x y : F.Tup sA → ℂ) :
    β *ᵥ F.frameProd sA x y = F.frameProd sB (β *ᵥ x) (β *ᵥ y) := by
  rw [brd_frameProd_eq, brd_frameProd_eq, Matrix.mulVec_mulVec, hβ.mul, ← Matrix.mulVec_mulVec, brd_kron_mulVec]

theorem brd_leftMulM_mulVec (s : Fin N → Bool) (w x : F.Tup s → ℂ) :
    listLeft F s w *ᵥ x = F.frameProd s w x := by
  funext z
  simp only [listLeft, leftMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, CodeFamily.frameProd, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem brd_rightMulM_mulVec (s : Fin N → Bool) (w x : F.Tup s → ℂ) :
    listRight F s w *ᵥ x = F.frameProd s x w := by
  funext z
  simp only [listRight, rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, CodeFamily.frameProd, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **`β` carries the left multiplications**: `β L_η = L_{βη} β`. -/
theorem listLeft_listIso (hβ : ListIso β) (η : F.Tup sA → ℂ) :
    β * listLeft F sA η = listLeft F sB (β *ᵥ η) * β := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    brd_leftMulM_mulVec, brd_leftMulM_mulVec, brd_listIso_frameProd hβ]

/-- **`β` carries the right multiplications**: `β R_η = R_{βη} β`. -/
theorem listRight_listIso (hβ : ListIso β) (η : F.Tup sA → ℂ) :
    β * listRight F sA η = listRight F sB (β *ᵥ η) * β := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    brd_rightMulM_mulVec, brd_rightMulM_mulVec, brd_listIso_frameProd hβ]

/-- `W = β ⊗ 1` is unitary. -/
theorem listIso_kron_iso (hβ : ListIso β) (Y : Type) [Fintype Y] [DecidableEq Y] :
    (β ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (β ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hβ.iso, Matrix.one_mul, one_kronecker_one]

theorem listIso_kron_coiso (hβ : ListIso β) (Y : Type) [Fintype Y] [DecidableEq Y] :
    (β ⊗ₖ (1 : Matrix Y Y ℂ)) * (β ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hβ.coiso, Matrix.one_mul, one_kronecker_one]

/-- **The left action, renumbered**: `W l_A(η) = l_B(βη) W`. -/
theorem adjLeft_listIso (hβ : ListIso β) (Y : Type) [Fintype Y] [DecidableEq Y] (η : F.Tup sA → ℂ) :
    (β ⊗ₖ (1 : Matrix Y Y ℂ)) * adjLeft (Y := Y) F sA η = adjLeft F sB (β *ᵥ η) * (β ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, listLeft_listIso hβ, Matrix.one_mul]

/-- **The right action, renumbered**: `W r_A(η) = r_B(βη) W`, the right action passing through the passage of the
list wire. -/
theorem adjRight_listIso (hβ : ListIso β) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hn : CommutesPass (listRhoPass F sA P) (listRhoPass F sB P) β) (η : F.Tup sA → ℂ) :
    (β ⊗ₖ (1 : Matrix Y Y ℂ)) * adjRight F sA P η = adjRight F sB P (β *ᵥ η) * (β ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hf := ListPassNatural.framePassage P hn
  have hr : ((1 : Matrix Y Y ℂ) ⊗ₖ β) * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sA η) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sB (β *ᵥ η)) * ((1 : Matrix Y Y ℂ) ⊗ₖ β) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, listRight_listIso hβ, Matrix.one_mul]
  unfold CommutesPass listRhoPass at hn
  rw [adjRight_eq_conj, adjRight_eq_conj]
  calc (β ⊗ₖ (1 : Matrix Y Y ℂ)) * ((F.framePassage P sA)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sA η) *
        F.framePassage P sA)
      = ((β ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.framePassage P sA)ᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sA η) *
          F.framePassage P sA := by simp only [Matrix.mul_assoc]
    _ = (F.framePassage P sB)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ β) * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sA η)) *
          F.framePassage P sA := by rw [← hn]; simp only [Matrix.mul_assoc]
    _ = (F.framePassage P sB)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sB (β *ᵥ η)) *
          (((1 : Matrix Y Y ℂ) ⊗ₖ β) * F.framePassage P sA) := by rw [hr]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hf]; simp only [Matrix.mul_assoc]

/-- **The projection onto the string returning to a place, renumbered**: `W l_A(p) r_A(p) = l_B(βp) r_B(βp) W`. -/
theorem returnProj_listIso (hβ : ListIso β) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hn : CommutesPass (listRhoPass F sA P) (listRhoPass F sB P) β) (p : F.Tup sA → ℂ) :
    (β ⊗ₖ (1 : Matrix Y Y ℂ)) * returnProj F sA P p = returnProj F sB P (β *ᵥ p) * (β ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  unfold returnProj
  rw [← Matrix.mul_assoc, adjLeft_listIso hβ Y, Matrix.mul_assoc, adjRight_listIso hβ P hn, Matrix.mul_assoc]

/-- **The string returning to a place, renumbered**: `W_T (T^{p_A}) = (T^{p_B}) W_T` for `p_B = β p_A`. -/
theorem returning_listIso (hβ : ListIso β) (hn : ListPassNatural β) {l r : ℕ} {Pr : Presentation l r}
    {R : ResiduePalette Pr} {q : ℕ} (K : KindCharts R F q) {pA : F.Tup sA → ℂ} {pB : F.Tup sB → ℂ}
    (hplace : β *ᵥ pA = pB) (T : List Bool) :
    (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * returning K sA pA T =
      returning K sB pB T * (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  rw [← hplace]
  exact returnProj_listIso hβ (K.strCarrier T) (hn (K.strCarrier T)) pA

/-- The adjoint form: `W Θ_A^* = Θ_B^* W` when `W Θ_A = Θ_B W` and `W` is unitary. -/
theorem conj_adjoint_of_conj {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {U : Matrix Y X ℂ} {Θ : Matrix X X ℂ} {Θ' : Matrix Y Y ℂ} (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1)
    (h : U * Θ = Θ' * U) : U * Θᴴ = Θ'ᴴ * U := by
  have e : Θ' = U * Θ * Uᴴ := by rw [h, Matrix.mul_assoc, coiso, Matrix.mul_one]
  rw [e, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, iso,
    Matrix.mul_one]

end Generic

section Carried

variable {D X Y X' Y' : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

/-- **A passage carried across `Θ` commutes with a map** `V` when the passage does with `U` and `V Θ = Θ' U`,
`U Θ^* = Θ'^* V`. -/
theorem commutesPass_thetaPass (κ : ℂ) {Θ : Matrix Y X ℂ} {Θ' : Matrix Y' X' ℂ} {c : Matrix (X × D) (D × X) ℂ}
    {c' : Matrix (X' × D) (D × X') ℂ} {U : Matrix X' X ℂ} {V : Matrix Y' Y ℂ} (hc : CommutesPass c c' U)
    (hΘ : V * Θ = Θ' * U) (hΘh : U * Θᴴ = Θ'ᴴ * V) :
    CommutesPass (thetaPass κ Θ c) (thetaPass κ Θ' c') V := by
  unfold CommutesPass at hc ⊢
  unfold thetaPass
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  have e1 : ((1 : Matrix D D ℂ) ⊗ₖ Θ'ᴴ) * ((1 : Matrix D D ℂ) ⊗ₖ V) =
      ((1 : Matrix D D ℂ) ⊗ₖ U) * ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, hΘh]
  have e2 : (Θ' ⊗ₖ (1 : Matrix D D ℂ)) * (U ⊗ₖ (1 : Matrix D D ℂ)) =
      (V ⊗ₖ (1 : Matrix D D ℂ)) * (Θ ⊗ₖ (1 : Matrix D D ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hΘ]
  calc (Θ' ⊗ₖ (1 : Matrix D D ℂ)) * c' * ((1 : Matrix D D ℂ) ⊗ₖ Θ'ᴴ) * ((1 : Matrix D D ℂ) ⊗ₖ V)
      = (Θ' ⊗ₖ (1 : Matrix D D ℂ)) * (c' * ((1 : Matrix D D ℂ) ⊗ₖ U)) * ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ) := by
        rw [Matrix.mul_assoc _ ((1 : Matrix D D ℂ) ⊗ₖ Θ'ᴴ), e1]; simp only [Matrix.mul_assoc]
    _ = (Θ' ⊗ₖ (1 : Matrix D D ℂ)) * ((U ⊗ₖ (1 : Matrix D D ℂ)) * c) * ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ) := by rw [hc]
    _ = (V ⊗ₖ (1 : Matrix D D ℂ)) * ((Θ ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ)) := by
        rw [← Matrix.mul_assoc (Θ' ⊗ₖ (1 : Matrix D D ℂ)), e2]; simp only [Matrix.mul_assoc]

/-- **A unitary map of the passages of a letter is a map of the passages of its dual.** -/
theorem commutesPass_letterPassDual {c : Matrix (X × D) (D × X) ℂ} {c' : Matrix (X' × D) (D × X') ℂ}
    {U : Matrix X' X ℂ} (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) (h : CommutesPass c c' U) :
    CommutesPass (letterPassDual c) (letterPassDual c') U := by
  rw [commutesPass_iff_block] at h ⊢
  intro a b
  rw [passageBlock_letterPassDual, passageBlock_letterPassDual]
  have h1 : Uᴴ * passageBlock c' a b = passageBlock c a b * Uᴴ := by
    calc Uᴴ * passageBlock c' a b = Uᴴ * (passageBlock c' a b * U) * Uᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, coiso, Matrix.mul_one]
      _ = passageBlock c a b * Uᴴ := by rw [h a b, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  have h2 := congrArg Matrix.conjTranspose h1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h2
  exact h2

end Carried

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {Tw Tw' : Type} [Fintype Tw] [DecidableEq Tw] [Fintype Tw'] [DecidableEq Tw']

/-- **A unitary map of the passages of the fine classes is a map of the passages of every letter.** -/
theorem commutesPass_letterPass {c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ}
    {c' : ∀ b : Bool, Matrix (Tw' × fineWire d b) (fineWire d b × Tw') ℂ} {U : Matrix Tw' Tw ℂ}
    (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) (h : ∀ b, CommutesPass (c b) (c' b) U) (l : FineLetter) :
    CommutesPass (letterPass d c l) (letterPass d c' l) U := by
  unfold letterPass
  split
  · exact commutesPass_letterPassDual iso coiso (h l.1)
  · exact h l.1

/-- **A unitary map of the passages of the fine classes is a map of the passages of every string**, letter by
letter. -/
theorem commutesPass_stringPass {c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ}
    {c' : ∀ b : Bool, Matrix (Tw' × fineWire d b) (fineWire d b × Tw') ℂ} {U : Matrix Tw' Tw ℂ}
    (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) (h : ∀ b, CommutesPass (c b) (c' b) U) :
    ∀ L : List FineLetter, CommutesPass (stringPass d c L) (stringPass d c' L) U
  | [] => by
    rw [commutesPass_iff_block]
    intro a b
    have e : ∀ (Z : Type) [Fintype Z] [DecidableEq Z],
        passageBlock (Matrix.of fun (p : Z × stringWire d []) (r : stringWire d [] × Z) =>
          if p.1 = r.2 then (1 : ℂ) else 0) a b = 1 := by
      intro Z _ _
      ext y z
      simp only [passageBlock, Matrix.of_apply, Matrix.one_apply]
    show passageBlock (Matrix.of fun (p : Tw' × stringWire d []) (r : stringWire d [] × Tw') =>
        if p.1 = r.2 then (1 : ℂ) else 0) a b * U =
      U * passageBlock (Matrix.of fun (p : Tw × stringWire d []) (r : stringWire d [] × Tw) =>
        if p.1 = r.2 then (1 : ℂ) else 0) a b
    rw [e Tw', e Tw, Matrix.one_mul, Matrix.mul_one]
  | l :: L => by
    have hl := commutesPass_letterPass d iso coiso h l
    have hL := commutesPass_stringPass iso coiso h L
    rw [commutesPass_iff_block] at hl hL ⊢
    rintro ⟨u, s⟩ ⟨v, t⟩
    show passageBlock (successiveCablePassage (letterPass d c' l) (stringPass d c' L)) (u, s) (v, t) * U =
      U * passageBlock (successiveCablePassage (letterPass d c l) (stringPass d c L)) (u, s) (v, t)
    rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, Matrix.mul_assoc, hL,
      ← Matrix.mul_assoc, hl, Matrix.mul_assoc]

end Strings

/-! ### The passages of the fine classes at the renumbered place -/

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

variable {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β) {pA : (shoreFamily M).Tup sA → ℂ} {pB : (shoreFamily M).Tup sB → ℂ}
  (hplace : β *ᵥ pA = pB)

include hβ hn hplace

/-- The string returning to the place, renumbered, in both forms. -/
theorem returning_listIso_both (T : List Bool) :
    (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * returning (shoreKindCharts M) sA pA T =
        returning (shoreKindCharts M) sB pB T * (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ∧
      (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * (returning (shoreKindCharts M) sA pA T)ᴴ =
        (returning (shoreKindCharts M) sB pB T)ᴴ * (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  have h := returning_listIso hβ hn (shoreKindCharts M) hplace T
  exact ⟨h, conj_adjoint_of_conj (listIso_kron_iso hβ _) (listIso_kron_coiso hβ _) h⟩

/-- **The fine classes of rows at the renumbered place** (Lemmas 15.57, 15.59): `W_T` carries the passage of the
fine classes of rows through the string returning to `p_A` to that through the string returning to `p_B = β p_A`. -/
theorem rowsPass_listIso (T : List Bool) :
    CommutesPass (rowsPass M sA pA T) (rowsPass M sB pB T)
      (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  have hc : CommutesPass (rowListPass M sA T) (rowListPass M sB T)
      (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) :=
    CommutesPass.passKron (hn M.DL) CommutesPass.passOne
  obtain ⟨h1, h2⟩ := returning_listIso_both M hβ hn hplace T
  exact commutesPass_thetaPass 1 hc h1 h2

/-- **The fine classes of columns at the renumbered place** (Lemmas 15.57, 15.59). -/
theorem colsPass_listIso (T : List Bool) :
    CommutesPass (colsPass M sA pA T) (colsPass M sB pB T)
      (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  have hc : CommutesPass (colListPass M sA T) (colListPass M sB T)
      (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) :=
    CommutesPass.passKron (hn M.DR) CommutesPass.passOne
  obtain ⟨h1, h2⟩ := returning_listIso_both M hβ hn hplace T
  exact commutesPass_thetaPass 1 hc h1 h2

end Corner

namespace Corner

variable {N : ℕ} {sA sB : Fin (N + 1) → Bool} {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β) {pA : (shoreFamily M).Tup sA → ℂ} {pB : (shoreFamily M).Tup sB → ℂ}
  (hpA : IsPlace M sA pA) (hpB : IsPlace M sB pB) (hplace : β *ᵥ pA = pB)

include hβ hn hplace

/-- **The passages of the fine classes of either side at the renumbered place** (Lemmas 15.57, 15.59): the passages
of Lemma 15.39 at `p_A` and at `p_B = β p_A` are carried into each other by `W_T = β ⊗ 1`. -/
theorem finePassOf_listIso (T : List Bool) (b : Bool) :
    CommutesPass (finePassOf (bothSidesFP M xfer roots conj keep positive d sA hpA T) b)
      (finePassOf (bothSidesFP M xfer roots conj keep positive d sB hpB T) b)
      (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  cases b
  · exact rowsPass_listIso M hβ hn hplace T
  · exact colsPass_listIso M hβ hn hplace T

/-- **Strings of fine classes through `T⁺` at the renumbered place**, letter by letter. -/
theorem stringThrough_listIso (T : List Bool) (L : List FineLetter) :
    CommutesPass
      (stringThrough M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) T L)
      (stringThrough M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) T L)
      (β ⊗ₖ (1 : Matrix (strType q (padded T)) (strType q (padded T)) ℂ)) :=
  commutesPass_stringPass d (listIso_kron_iso hβ _) (listIso_kron_coiso hβ _)
    (fun b => finePassOf_listIso M xfer roots conj keep positive d hβ hn hpA hpB hplace (padded T) b) L

/-- **Strings of fine classes through `T⁺`, cut to the string returning to the place, at the renumbered place**:
`(W ⊗ 1) c_A = c_B (1 ⊗ W)` with `W = β ⊗ 1` on `𝒩 ⊗ T⁺`. -/
theorem cutStringThrough_listIso (T : List Bool) (L : List FineLetter) :
    ((β ⊗ₖ (1 : Matrix (strType q (padded T)) (strType q (padded T)) ℂ)) ⊗ₖ
        (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
      cutStringThrough (M := M) (d := d) (sort := sA) (pc := pA)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) T L =
    cutStringThrough (M := M) (d := d) (sort := sB) (pc := pB)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) T L *
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
        (β ⊗ₖ (1 : Matrix (strType q (padded T)) (strType q (padded T)) ℂ))) := by
  have hs := stringThrough_listIso M xfer roots conj keep positive d hβ hn hpA hpB hplace T L
  unfold CommutesPass at hs
  have hr := returning_listIso hβ hn (shoreKindCharts M) hplace (padded T)
  have e : ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) sB pB (padded T)) *
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
        (β ⊗ₖ (1 : Matrix (strType q (padded T)) (strType q (padded T)) ℂ))) =
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
        (β ⊗ₖ (1 : Matrix (strType q (padded T)) (strType q (padded T)) ℂ))) *
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) sA pA (padded T)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, hr]
  unfold cutStringThrough
  rw [Matrix.mul_assoc, e]
  simp only [← Matrix.mul_assoc]
  rw [hs]

end Corner

end SymPlGH.Paper.Section15Steps
