module

public import SymPlGH.Paper.Section15StepsLifts
public import SymPlGH.Paper.Section15StepsLiftsCupMaps

/-!
# Section 15.11, Lemma 15.43 (8b): the host, the padding of bimodules, the lift and its passage

With lists adjoined, `𝒩 = F.Tup sort` is the list algebra and `c` a place with its projection `p_c`.
Strings of legs are lists of letters (`true` for `V`, `false` for `Vᵛ`), with the space
`𝒩 ⊗ T = G × strType q T` and the two actions `adjLeft`, `adjRight`.

* `strConcat S S'`: the map `(𝒩 ⊗ S) ⊗ (𝒩 ⊗ S') → 𝒩 ⊗ S S'` that carries the second list to the left
  past `S` and multiplies the lists; it vanishes off the product over `𝒩` and is onto.
* `balanceWith r l`: the projection `∑ r(yᵢ) ⊗ l(y'ᵢ)` (with `m^*(1) = ∑ yᵢ ⊗ y'ᵢ`) onto the product
  over `𝒩` of a right and a left module.
* `legCap`: the cap `ev : H ⊗_𝒩 M → 𝒩` of the leg.
* `legMs`, `legHs`: the legs `M = l(p_c)(𝒩 ⊗ V)` and `H = r(p_c)(𝒩 ⊗ Vᵛ)` at the place, as
  projections on the strings `[true]` and `[false]`; `padConc T`: the map
  `M ⊗_𝒩 (𝒩 ⊗ T) ⊗_𝒩 H → T⁺ = (V T Vᵛ)^c`.
* `bimodPadProj B`, `bimodPadMap`: the padding `𝒳⁺ = M ⊗_𝒩 𝒳 ⊗_𝒩 H` of a bimodule wire `𝒳` over
  `𝒩`, as a projection, and the padding `1 ⊗ f ⊗ 1` of a map of bimodules.
* `LiftAt`: **the lift `X^♮` at `c`** of an object `X` with passages `c_{X, T⁺}` through the padded
  strings: a bimodule wire over `𝒩` with the isomorphisms `X ⊗ M ≅ M ⊗_𝒩 X^♮` (of right modules) and
  `X^♮ ⊗_𝒩 H ≅ H ⊗ X` (of left modules) whose composite through `M ⊗_𝒩 X^♮ ⊗_𝒩 H` is the passage of
  `X` through the host `E = T⁺` for the empty string: the bimodule whose padding is `X ⊗ E`, and
  which carries the cap `ev = legCap` of the leg to the projection `φ φ^*` (the Morita clause).
* `IsLiftPassage`: a unitary `R_{X,T} : X^♮ ⊗_𝒩 (𝒩 ⊗ T) → (𝒩 ⊗ T) ⊗_𝒩 X^♮` that commutes with the two
  actions and whose padding is the passage of `X` through `T⁺`.
* `liftPassage_statement`: Lemma 15.43(iv), the existence and uniqueness of `R_{X,T}` for every
  string `T`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-! ### Concatenation and products over the list algebra -/

/-- **The concatenation of two strings with lists adjoined**: the list of the second string is
carried to the left past the first string (the inverse of its passage) and multiplied with the list
of the first. -/
def strConcatTo (S S' U : List Bool) (h : S ++ S' = U) :
    Matrix (G × strType q U) ((G × strType q S) × (G × strType q S')) ℂ :=
  Matrix.of fun p r =>
    let y := strAppendEquiv S S' (Equiv.cast (congrArg (strType q) h.symm) p.2)
    ∑ ζ, F.frameMul sort p.1 (r.1.1, ζ) *
      (F.framePassage (K.strCarrier S) sort)ᴴ (ζ, y.1) (r.1.2, r.2.1) * (if y.2 = r.2.2 then 1 else 0)

/-- The concatenation onto the string `S S'` itself. -/
abbrev strConcat (S S' : List Bool) :
    Matrix (G × strType q (S ++ S')) ((G × strType q S) × (G × strType q S')) ℂ :=
  strConcatTo K sort S S' (S ++ S') rfl

/-- The passage of the list algebra through a string is unitary. -/
theorem strFramePassage_unitary (S : List Bool) :
    (F.framePassage (K.strCarrier S) sort)ᴴ * F.framePassage (K.strCarrier S) sort = 1 :=
  (CodeFamily.cablePass_unitary (fun i => (K.strCarrier S).pass (sort i)) fun i => (K.strCarrier S).magic _).2

/-- **The concatenation is a coisometry**, `ε ε^* = 1`: it is the product of `𝒩` after the passage of
the second list through the first string, which is unitary. -/
theorem strConcatTo_coisometry (S S' U : List Bool) (h : S ++ S' = U) :
    strConcatTo K sort S S' U h * (strConcatTo K sort S S' U h)ᴴ = 1 := by
  set P := F.framePassage (K.strCarrier S) sort with hPdef
  have hP : Pᴴ * P = 1 := strFramePassage_unitary K sort S
  set e : strType q U ≃ strType q S × strType q S' :=
    (Equiv.cast (congrArg (strType q) h.symm)).trans (strAppendEquiv S S') with he
  -- `ε = A B`: first `1 ⊗ P^* ⊗ 1`, then the product of the lists and the coordinates of `S S'`
  let B : Matrix (G × (G × (strType q S × strType q S'))) ((G × strType q S) × (G × strType q S')) ℂ :=
    Matrix.of fun p r => (if p.1 = r.1.1 then 1 else 0) * Pᴴ (p.2.1, p.2.2.1) (r.1.2, r.2.1) *
      (if p.2.2.2 = r.2.2 then 1 else 0)
  let A : Matrix (G × strType q U) (G × (G × (strType q S × strType q S'))) ℂ :=
    Matrix.of fun p r => F.frameMul sort p.1 (r.1, r.2.1) * (if e p.2 = r.2.2 then 1 else 0)
  have hAB : strConcatTo K sort S S' U h = A * B := by
    ext ⟨η₀, y⟩ ⟨⟨η, s⟩, ⟨η', s'⟩⟩
    simp only [strConcatTo, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, A, B, he,
      Equiv.trans_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    simp only [Prod.ext_iff, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    rfl
  have si : ∀ (c : Prop) [Decidable c] (x : ℂ), star (if c then x else 0) = if c then star x else 0 := by
    intro c _ x; split_ifs <;> simp
  have hB : B * Bᴴ = 1 := by
    ext ⟨η, ζ, y₁, y₂⟩ ⟨η₁, ζ₁, z₁, z₂⟩
    have k := congrFun (congrFun (show Pᴴ * (Pᴴ)ᴴ = 1 by rw [conjTranspose_conjTranspose, hP])
      (ζ, y₁)) (ζ₁, z₁)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, B, Matrix.of_apply,
      star_mul', si, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero] at k ⊢
    simp only [Matrix.one_apply, Prod.mk.injEq] at k ⊢
    by_cases a1 : η = η₁ <;> by_cases a2 : y₂ = z₂ <;> simp_all
  have hA : A * Aᴴ = 1 := by
    have hm := listMul_coisometry F sort
    ext ⟨η₀, y⟩ ⟨η₀', y'⟩
    have k := congrFun (congrFun hm η₀) η₀'
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, A, Matrix.of_apply,
      star_mul', si, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Matrix.conjTranspose_apply] at k ⊢
    rw [k]
    simp only [e.injective.eq_iff, Matrix.one_apply, Prod.mk.injEq]
    by_cases a1 : η₀ = η₀' <;> by_cases a2 : y = y' <;> simp [a1, a2]
  rw [hAB, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul, hA]

/-- **The product over `𝒩`** of a right module (action `rX`) and a left module (action `lX'`), as the
projection `∑ rX(yᵢ) ⊗ lX'(y'ᵢ)` with `m^*(1) = ∑ yᵢ ⊗ y'ᵢ`. -/
def balanceWith {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (rX : (G → ℂ) → Matrix X X ℂ) (lX' : (G → ℂ) → Matrix X' X' ℂ) : Matrix (X × X') (X × X') ℂ :=
  ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p • (rX (Pi.single p.1 1) ⊗ₖ lX' (Pi.single p.2 1))

/-- **The leg `M = l(p_c)(𝒩 ⊗ V)`** on the string `[true]`. -/
abbrev legMs (pc : G → ℂ) : Matrix (G × strType q [true]) (G × strType q [true]) ℂ := adjLeft F sort pc

/-- **The leg `H = r(p_c)(𝒩 ⊗ Vᵛ)`** on the string `[false]`. -/
abbrev legHs (pc : G → ℂ) : Matrix (G × strType q [false]) (G × strType q [false]) ℂ :=
  adjRight F sort (K.strCarrier [false]) pc

/-- **The cap `ev : H ⊗_𝒩 M → 𝒩` of the leg at the place**, in ambient coordinates:
`ev = cup^* ε_{Vᵛ,V} (r(p_c) ⊗ l(p_c))`. -/
def legCap (pc : G → ℂ) : Matrix G ((G × strType q [false]) × (G × strType q [true])) ℂ :=
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
    (@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (cupMap F (q := q) sort)ᴴ
      (strConcatTo K sort [false] [true] [false, true] rfl))
    (legHs K sort pc ⊗ₖ legMs sort pc)

/-- **The map `M ⊗_𝒩 (𝒩 ⊗ T) ⊗_𝒩 H → T⁺`**: the concatenation `V T Vᵛ`. -/
def padConc (T : List Bool) :
    Matrix (G × strType q (padded T))
      (((G × strType q [true]) × (G × strType q T)) × (G × strType q [false])) ℂ :=
  strConcatTo K sort (true :: T) [false] (padded T) rfl *
    (strConcatTo K sort [true] T (true :: T) rfl ⊗ₖ
      (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))

/-! ### The padding of a bimodule wire -/

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- **The padding `𝒳⁺ = M ⊗_𝒩 𝒳 ⊗_𝒩 H`** of a bimodule wire over `𝒩`, as a projection on
`(𝒩 ⊗ V) ⊗ 𝒳 ⊗ (𝒩 ⊗ Vᵛ)`. -/
def bimodPadProj (pc : G → ℂ) (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X) :
    Matrix ((G × strType q [true]) × (X × (G × strType q [false])))
      ((G × strType q [true]) × (X × (G × strType q [false]))) ℂ :=
  (legMs sort pc ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ legHs K sort pc)) *
    ((balanceWith sort (adjRight F sort (K.strCarrier [true])) B.l ⊗ₖ
        (1 : Matrix (G × strType q [false]) _ ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm) *
    ((1 : Matrix (G × strType q [true]) _ ℂ) ⊗ₖ balanceWith sort B.r (adjLeft F sort))

/-- **The padding `f⁺ = 1 ⊗ f ⊗ 1`** of a map of bimodule wires. -/
def bimodPadMap (pc : G → ℂ) (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X)
    (B' : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X') (f : Matrix X' X ℂ) :
    Matrix ((G × strType q [true]) × (X' × (G × strType q [false])))
      ((G × strType q [true]) × (X × (G × strType q [false]))) ℂ :=
  bimodPadProj K sort pc B' * ((1 : Matrix (G × strType q [true]) _ ℂ) ⊗ₖ
    (f ⊗ₖ (1 : Matrix (G × strType q [false]) _ ℂ))) * bimodPadProj K sort pc B

/-- A map commutes with the two actions of bimodule wires. -/
def BimodHom (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X)
    (B' : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X') (f : Matrix X' X ℂ) : Prop :=
  ∀ η, f * B.l η = B'.l η * f ∧ f * B.r η = B'.r η * f

/-! ### The lift and its passage through a string -/

/-- **The lift `X^♮` at the place** (Lemma 15.43(iv)) of an object `X` (a wire `Xo`) with its passages
`cX T : X ⊗ T⁺ → T⁺ ⊗ X` through the padded strings: a bimodule wire `L` over `𝒩` with an
isomorphism `φ : X ⊗ M → M ⊗_𝒩 X^♮` that carries the right action of `𝒩` on `M` to that on `X^♮`, an
isomorphism `ψ : X^♮ ⊗_𝒩 H → H ⊗ X` that carries the left action of `𝒩` on `X^♮` to that on `H`, and
whose composite `X ⊗ M ⊗_𝒩 H → M ⊗_𝒩 X^♮ ⊗_𝒩 H → M ⊗_𝒩 H ⊗ X`, read in the host
`E = M ⊗_𝒩 H = T⁺` of the empty string, is the passage of `X` through the host. -/
structure LiftAt (pc : G → ℂ) (Xo : Type) [Fintype Xo] [DecidableEq Xo]
    (cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ) where
  L : Type
  [fin : Fintype L]
  [dec : DecidableEq L]
  bim : BimoduleWire (F.frameMul sort) (F.frameUnit sort) L
  φ : Matrix ((G × strType q [true]) × L) (Xo × (G × strType q [true])) ℂ
  φ_source : φᴴ * φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs sort pc
  φ_range : φ * φᴴ = (legMs sort pc ⊗ₖ (1 : Matrix L L ℂ)) *
    balanceWith sort (adjRight F sort (K.strCarrier [true])) bim.l
  φ_right : ∀ η, φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight F sort (K.strCarrier [true]) η) =
    ((1 : Matrix (G × strType q [true]) _ ℂ) ⊗ₖ bim.r η) * φ
  ψ : Matrix ((G × strType q [false]) × Xo) (L × (G × strType q [false])) ℂ
  ψ_source : ψᴴ * ψ = balanceWith sort bim.r (adjLeft F sort) * ((1 : Matrix L L ℂ) ⊗ₖ legHs K sort pc)
  ψ_range : ψ * ψᴴ = legHs K sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)
  ψ_left : ∀ η, ψ * (bim.l η ⊗ₖ (1 : Matrix (G × strType q [false]) _ ℂ)) =
    (adjLeft F sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ
  /-- Through `M ⊗_𝒩 X^♮ ⊗_𝒩 H`, `φ` followed by `ψ` is the passage of `X` through the host. -/
  host : (strConcatTo K sort [true] [false] (padded []) rfl ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ ψ).submatrix
        (Equiv.prodAssoc (G × strType q [true]) (G × strType q [false]) Xo) id) *
      ((φ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
        (Equiv.prodAssoc (G × strType q [true]) L (G × strType q [false])).symm
        (Equiv.prodAssoc Xo (G × strType q [true]) (G × strType q [false])).symm) =
    cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ strConcatTo K sort [true] [false] (padded []) rfl)
  /-- The Morita clause: `ψ` followed by `φ`, applied to `l ⊗ ev^*(1)`, is `φ φ^*` applied to
  `ev^*(1) ⊗ l`. -/
  morita : ∀ l : L → ℂ, (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ φ) *
      ((ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
        (Equiv.prodAssoc (G × strType q [false]) Xo (G × strType q [true])).symm
        (Equiv.prodAssoc L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
      (fun p : L × ((G × strType q [false]) × (G × strType q [true])) =>
        l p.1 * ((legCap K sort pc)ᴴ *ᵥ F.frameUnit sort) p.2) =
    ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (φ * φᴴ)) *ᵥ
      (fun p : (G × strType q [false]) × ((G × strType q [true]) × L) =>
        ((legCap K sort pc)ᴴ *ᵥ F.frameUnit sort) (p.1, p.2.1) * l p.2.2)

attribute [instance] LiftAt.fin LiftAt.dec

variable {K sort}

/-- **The passage of `X` through the string `T`** (Lemma 15.43(iv)): a unitary
`R : X^♮ ⊗_𝒩 (𝒩 ⊗ T) → (𝒩 ⊗ T) ⊗_𝒩 X^♮` that commutes with the two actions of `𝒩` and whose padding,
read through `φ`, `ψ` and the concatenation onto `T⁺`, is the passage `c_{X, T⁺}`. -/
def IsLiftPassage {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Λ : LiftAt K sort pc Xo cX) (T : List Bool)
    (Rm : Matrix ((G × strType q T) × Λ.L) (Λ.L × (G × strType q T)) ℂ) : Prop :=
  Rmᴴ * Rm = balanceWith sort Λ.bim.r (adjLeft F sort) ∧
  Rm * Rmᴴ = balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l ∧
  (∀ η, Rm * (Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ)) =
    (adjLeft F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm) ∧
  (∀ η, Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier T) η) =
    ((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ Λ.bim.r η) * Rm) ∧
  -- the padding: `X ⊗ M ⊗ (𝒩 ⊗ T) ⊗ H → M ⊗ X^♮ ⊗ (𝒩 ⊗ T) ⊗ H → M ⊗ (𝒩 ⊗ T) ⊗ X^♮ ⊗ H
  --   → M ⊗ (𝒩 ⊗ T) ⊗ H ⊗ X → T⁺ ⊗ X` is `c_{X, T⁺} (1 ⊗ concatenation)`
  (padConc K sort T ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Λ.ψ)).submatrix
        ((Equiv.prodAssoc ((G × strType q [true]) × (G × strType q T)) (G × strType q [false]) Xo).trans
          (Equiv.prodAssoc (G × strType q [true]) (G × strType q T) ((G × strType q [false]) × Xo)))
        id) *
      ((((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Rm) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
        ((Equiv.prodCongr (Equiv.refl (G × strType q [true]))
            (Equiv.prodAssoc (G × strType q T) Λ.L (G × strType q [false]))).symm.trans
          (Equiv.prodAssoc (G × strType q [true]) ((G × strType q T) × Λ.L) (G × strType q [false])).symm)
        (Equiv.prodCongr (Equiv.prodAssoc (G × strType q [true]) Λ.L (G × strType q T))
          (Equiv.refl (G × strType q [false])))) *
      (((Λ.φ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix id
        ((Equiv.prodAssoc Xo ((G × strType q [true]) × (G × strType q T)) (G × strType q [false])).symm.trans
          (Equiv.prodCongr (Equiv.prodAssoc Xo (G × strType q [true]) (G × strType q T)).symm
            (Equiv.refl (G × strType q [false]))))) =
    cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc K sort T)

/-- **Lemma 15.43(iv), the passage of `X` through a string**: for every string `T` of legs there is
exactly one unitary `R_{X,T}` that commutes with the two actions and whose padding is the passage of
`X` through `T⁺`. -/
def liftPassage_statement {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Λ : LiftAt K sort pc Xo cX) : Prop :=
  ∀ T : List Bool, ∃! Rm, IsLiftPassage Λ T Rm

end SymPlGH.Paper.Section15Steps
