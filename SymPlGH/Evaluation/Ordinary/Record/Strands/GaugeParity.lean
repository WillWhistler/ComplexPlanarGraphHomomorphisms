module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterTrivialGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableFibreAlg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.JointPoly
public import SymPlGH.Algebra.SuperStar.MatrixChartTrivial
public import SymPlGH.Evaluation.Ordinary.FibreStarAction

/-!
# The grading of a regular fibre in a gauge

Lemma 17.16 (the grading of the fermionic fibre over the pairs: every generated
map is even and the tensor maps multiply the signs), Lemma 17.26. A grading of the
coordinates of a regular fibre whose generated maps are even and whose tensor maps multiply the signs moves to a gauge
along unitaries that carry it to a second grading: the generated maps of the gauged fibre are even for the second
grading (`gauge_parMap`) and its tensor maps multiply the signs (`gauge_parJ`). The word gauge carries every such
grading to the grading transported through the chosen bijections of the coordinates of the tensor words
(`RegularFibre.wordPar`, `RegularFibre.wordU_par`), since the tensor maps are even for the product grading
(`J_mul_gradingOp`). An operator law with an operator at the head of the output moves to a gauge trivial on the
letters (`shapeAt_edge_gauge_letter`), and on the tables of the word gauge transferred to other values with the same
Gram values every generated map stays even (`tableFibre_parMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn sgn_add sgn_zero sgn_one sgn_mul_self)
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open scoped Matrix Kronecker

section Grading

variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- The parity operator determines the grading. -/
theorem gradingOp_injective {p p' : n → ZMod 2} (h : gradingOp p = gradingOp p') : p = p' := by
  funext i
  have e := congrFun (congrFun h i) i
  simp only [gradingOp, diagonal_apply_eq] at e
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 (p i) with h1 | h1 <;> rcases h2 (p' i) with h1' | h1' <;> rw [h1, h1'] at e ⊢
  · exact absurd e (by norm_num [sgn_zero, sgn_one])
  · exact absurd e (by norm_num [sgn_zero, sgn_one])

omit [Fintype n] in
/-- The entries of a parity operator are algebraic. -/
theorem gradingOp_algebraic (p : n → ZMod 2) (i j : n) : IsAlgebraic ℚ (gradingOp p i j) := by
  simp only [gradingOp, diagonal_apply]
  split_ifs
  · unfold sgn
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_one.neg
  · exact isAlgebraic_zero

/-- The signs are algebraic. -/
theorem sgn_algebraic (e : ZMod 2) : IsAlgebraic ℚ (sgn e) := by
  unfold sgn
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_one.neg

variable {m : Type} [Fintype m] [DecidableEq m]

/-- **The adjoint of a unitary carrying a grading to a second grading carries the second back.** -/
theorem gradingOp_conj_adj {U : Matrix n m ℂ} (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) {p : m → ZMod 2}
    {p' : n → ZMod 2} (hU : U * gradingOp p = gradingOp p' * U) :
    Uᴴ * gradingOp p' = gradingOp p * Uᴴ := by
  calc Uᴴ * gradingOp p' = Uᴴ * (gradingOp p' * (U * Uᴴ)) := by rw [hU₂, Matrix.mul_one]
    _ = Uᴴ * (U * gradingOp p) * Uᴴ := by rw [hU]; simp only [Matrix.mul_assoc]
    _ = gradingOp p * Uᴴ := by rw [← Matrix.mul_assoc, hU₁, Matrix.one_mul]

omit [Fintype n] [Fintype m] in
/-- The product grading of two sets of coordinates reads as the parity operators of the two factors. -/
theorem gradingOp_kron (p : n → ZMod 2) (q : m → ZMod 2) :
    gradingOp p ⊗ₖ gradingOp q = gradingOp (fun t : n × m => p t.1 + q t.2) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [kroneckerMap_apply, gradingOp, diagonal_apply, Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, sgn_add]

/-- A permutation matrix carries a grading to the grading transported along its bijection. -/
theorem ofEquiv_mul_gradingOp {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (p : X → ZMod 2) : ofEquiv e * gradingOp p = gradingOp (fun y => p (e.symm y)) * ofEquiv e := by
  ext y x
  simp only [gradingOp, Matrix.mul_diagonal, Matrix.diagonal_mul, ofEquiv_apply]
  split_ifs with h
  · subst h
    rw [e.symm_apply_apply, one_mul, mul_one]
  · rw [mul_zero, zero_mul]

end Grading

section Regular

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

/-- **The product grading of the relative tensor product of two words**, the sum of the gradings of the factors. -/
def sumPar (par : ∀ (W : Word L) (a b : Lab), R.Idx W a b → ZMod 2) (X Y : Word L) (a c : Lab) :
    (Σ b : Lab, R.Idx X a b × R.Idx Y b c) → ZMod 2 :=
  fun t => par X a t.1 t.2.1 + par Y t.1 c t.2.2

/-- The product parity operator is blockwise the Kronecker product of the parity operators of the factors. -/
theorem gradingOp_sumPar (par : ∀ (W : Word L) (a b : Lab), R.Idx W a b → ZMod 2) (X Y : Word L) (a c : Lab) :
    gradingOp (sumPar R par X Y a c) =
      blockDiagonal' fun b => gradingOp (par X a b) ⊗ₖ gradingOp (par Y b c) := by
  simp only [gradingOp_kron]
  ext ⟨b, i, j⟩ ⟨b', i', j'⟩
  by_cases hb : b = b'
  · subst hb
    simp only [blockDiagonal'_apply_eq, gradingOp, diagonal_apply, sumPar, Sigma.mk.injEq, heq_eq_eq,
      true_and, Prod.mk.injEq]
  · rw [blockDiagonal'_apply_ne _ _ _ hb]
    simp only [gradingOp, diagonal_apply, sumPar]
    split_ifs with h
    · exact absurd (congrArg Sigma.fst h) hb
    · rfl

/-- Two matrices agreeing on the basis vectors are equal. -/
theorem matrix_eq_of_mulVec_single {m n : Type} [Fintype n] [DecidableEq n] {A B : Matrix m n ℂ}
    (h : ∀ j, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B := by
  ext i j
  have e := congrFun (h j) i
  simpa only [mulVec_single_one, Matrix.col_apply] using e

variable {R}

/-- **The tensor maps of a grading multiplying the signs are even for the product grading.** -/
theorem J_mul_gradingOp (par : ∀ (W : Word L) (a b : Lab), R.Idx W a b → ZMod 2)
    (hpj : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
      gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
        gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
          (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
    (X Y : Word L) (a c : Lab) :
    R.J X Y a c * gradingOp (sumPar R par X Y a c) = gradingOp (par (.tensor X Y) a c) * R.J X Y a c := by
  refine matrix_eq_of_mulVec_single fun ⟨b, i, j⟩ => ?_
  have e := hpj X Y a c b (Pi.single i 1) (Pi.single j 1) _ _ (RegularFibre.gradingOp_mulVec_single _ i)
    (RegularFibre.gradingOp_mulVec_single _ j)
  rw [regRelTensorVec_single R b i j] at e
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, RegularFibre.gradingOp_mulVec_single, Matrix.mulVec_smul,
    show sumPar R par X Y a c ⟨b, (i, j)⟩ = par X a b i + par Y b c j from rfl, sgn_add]

/-- **The grading of the coordinates transported to the word gauge**: the grading on the letters and the empty word,
on a tensor word the sum of the transported gradings of the factors at the pair of coordinates of the chosen
bijection (`RegularFibre.tensorEquiv`). -/
def RegularFibre.wordPar (R : RegularFibre F Lab) (par : ∀ (W : Word L) (a b : Lab), R.Idx W a b → ZMod 2) :
    ∀ (W : Word L) (a b : Lab), R.Idx W a b → ZMod 2
  | .empty, a, b => par .empty a b
  | .letter y, a, b => par (.letter y) a b
  | .tensor X Y, a, c => fun s =>
      R.wordPar par X a ((R.tensorEquiv X Y a c).symm s).1 ((R.tensorEquiv X Y a c).symm s).2.1 +
        R.wordPar par Y ((R.tensorEquiv X Y a c).symm s).1 c ((R.tensorEquiv X Y a c).symm s).2.2

/-- **The word gauge carries a grading whose tensor maps multiply the signs to the transported grading.** -/
theorem RegularFibre.wordU_par (par : ∀ (W : Word L) (a b : Lab), R.Idx W a b → ZMod 2)
    (hJ : ∀ (X Y : Word L) (a c : Lab),
      R.J X Y a c * gradingOp (sumPar R par X Y a c) = gradingOp (par (.tensor X Y) a c) * R.J X Y a c) :
    ∀ (W : Word L) (a b : Lab), R.wordU W a b * gradingOp (par W a b) = gradingOp (R.wordPar par W a b) * R.wordU W a b
  | .empty, _, _ => by
    change (1 : Matrix _ _ ℂ) * _ = _ * 1
    rw [Matrix.one_mul, Matrix.mul_one]; rfl
  | .letter _, _, _ => by
    change (1 : Matrix _ _ ℂ) * _ = _ * 1
    rw [Matrix.one_mul, Matrix.mul_one]; rfl
  | .tensor X Y, a, c => by
    have hX := fun b => RegularFibre.wordU_par par hJ X a b
    have hY := fun b => RegularFibre.wordU_par par hJ Y b c
    have hJu := R.j_unitary X Y a c
    -- the inverse tensor map is even for the product grading
    have hJa : (R.J X Y a c)ᴴ * gradingOp (par (.tensor X Y) a c) = gradingOp (sumPar R par X Y a c) * (R.J X Y a c)ᴴ :=
      gradingOp_conj_adj hJu.1 hJu.2 (hJ X Y a c)
    -- the gauges of the factors carry the product gradings
    have hB : (blockDiagonal' fun b => R.wordU X a b ⊗ₖ R.wordU Y b c) * gradingOp (sumPar R par X Y a c) =
        gradingOp (sumPar R (R.wordPar par) X Y a c) * blockDiagonal' fun b => R.wordU X a b ⊗ₖ R.wordU Y b c := by
      rw [gradingOp_sumPar, gradingOp_sumPar, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
      congr 1
      funext b
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, hX b, hY b]
    have hP := ofEquiv_mul_gradingOp (R.tensorEquiv X Y a c) (sumPar R (R.wordPar par) X Y a c)
    change ofEquiv (R.tensorEquiv X Y a c) * blockDiagonal' (fun b => R.wordU X a b ⊗ₖ R.wordU Y b c) *
        (R.J X Y a c)ᴴ * gradingOp (par (.tensor X Y) a c) =
      gradingOp (fun s => sumPar R (R.wordPar par) X Y a c ((R.tensorEquiv X Y a c).symm s)) *
        (ofEquiv (R.tensorEquiv X Y a c) * blockDiagonal' (fun b => R.wordU X a b ⊗ₖ R.wordU Y b c) *
          (R.J X Y a c)ᴴ)
    rw [Matrix.mul_assoc, hJa, ← Matrix.mul_assoc, Matrix.mul_assoc (ofEquiv _), hB, ← Matrix.mul_assoc, hP]
    simp only [Matrix.mul_assoc]

/-- **The word gauge carries a grading whose tensor maps multiply the signs to the transported grading**, from the
law of the tensor maps on vectors. -/
theorem RegularFibre.wordGauge_par (par : ∀ (W : Word L) (a b : Lab), R.Idx W a b → ZMod 2)
    (hpj : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
      gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
        gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
          (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
    (W : Word L) (a b : Lab) :
    R.wordGauge.U W a b * gradingOp (par W a b) = gradingOp (R.wordPar par W a b) * R.wordGauge.U W a b :=
  R.wordU_par par (J_mul_gradingOp par hpj) W a b

variable (g : FibreGauge R) (par par' : ∀ (W : Word L) (a b : Lab), R.Idx W a b → ZMod 2)
  (hg : ∀ W a b, g.U W a b * gradingOp (par W a b) = gradingOp (par' W a b) * g.U W a b)

include hg in
/-- **The generated maps of a gauged fibre are even for the carried grading.** -/
theorem gauge_parMap
    (hpm : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
      R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
    {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) :
    (R.gauge g).map f a b * gradingOp (par' X a b) = gradingOp (par' Y a b) * (R.gauge g).map f a b := by
  have hXa := gradingOp_conj_adj (g.U_unitary X a b).1 (g.U_unitary X a b).2 (hg X a b)
  change g.U Y a b * R.map f a b * (g.U X a b)ᴴ * gradingOp (par' X a b) =
    gradingOp (par' Y a b) * (g.U Y a b * R.map f a b * (g.U X a b)ᴴ)
  rw [Matrix.mul_assoc, hXa, ← Matrix.mul_assoc, Matrix.mul_assoc (g.U Y a b), hpm, ← Matrix.mul_assoc, hg]
  simp only [Matrix.mul_assoc]

include hg in
/-- **The tensor maps of a gauged fibre multiply the signs of the carried grading.** -/
theorem gauge_parJ
    (hpj : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
      gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
        gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
          (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
    (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ)
    (hx : gradingOp (par' X a b) *ᵥ x = s • x) (hy : gradingOp (par' Y b c) *ᵥ y = t • y) :
    gradingOp (par' (.tensor X Y) a c) *ᵥ ((R.gauge g).J X Y a c *ᵥ relTensorVec b x y) =
      (s * t) • ((R.gauge g).J X Y a c *ᵥ relTensorVec b x y) := by
  have hXa := gradingOp_conj_adj (g.U_unitary X a b).1 (g.U_unitary X a b).2 (hg X a b)
  have hYa := gradingOp_conj_adj (g.U_unitary Y b c).1 (g.U_unitary Y b c).2 (hg Y b c)
  have hx' : gradingOp (par X a b) *ᵥ ((g.U X a b)ᴴ *ᵥ x) = s • ((g.U X a b)ᴴ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hXa, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]
  have hy' : gradingOp (par Y b c) *ᵥ ((g.U Y b c)ᴴ *ᵥ y) = t • ((g.U Y b c)ᴴ *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, ← hYa, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  have e := hpj X Y a c b _ _ s t hx' hy'
  change gradingOp (par' (.tensor X Y) a c) *ᵥ
      ((g.U (.tensor X Y) a c * R.J X Y a c * (g.sum X Y a c)ᴴ) *ᵥ relTensorVec b x y) =
    (s * t) • ((g.U (.tensor X Y) a c * R.J X Y a c * (g.sum X Y a c)ᴴ) *ᵥ relTensorVec b x y)
  have key : ∀ v, gradingOp (par' (.tensor X Y) a c) *ᵥ (g.U (.tensor X Y) a c *ᵥ v) =
      g.U (.tensor X Y) a c *ᵥ (gradingOp (par (.tensor X Y) a c) *ᵥ v) := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg]
  simp only [← Matrix.mulVec_mulVec]
  rw [g.sum_inv_mulVec, key, e, Matrix.mulVec_smul]

include hg in
/-- A gauge trivial on the letters carries the grading of every letter to itself. -/
theorem par_letter_of_gauge (hL : g.LetterTrivial) (y : L) (a b : Lab) :
    par' (.letter y) a b = par (.letter y) a b := by
  have e := hg (.letter y) a b
  rw [hL.U_letter, Matrix.one_mul, Matrix.mul_one] at e
  exact (gradingOp_injective e).symm

end Regular

namespace TypedRecord

namespace Ribbon

section Palette

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) {g : FibreGauge R}
  {n : ℕ} (σ : Fin n → L)

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

/-- **An operator law with an operator on the output moves to a gauge trivial on the letters**: a fibre map taking
an operator at a position of its input to a multiple of an operator at a position of its output followed by an operator
at the head of its output does so in the gauge, after its conjugation by the unitaries of its words. -/
theorem shapeAt_edge_gauge_letter (hL : g.LetterTrivial) {wo wi : List (Fin n)} (a c : J₀)
    (H H' HΓ : ∀ x : Fin n, ∀ a b : J₀, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (Ψ : Matrix (R.Idx (ofList σ wo) a c) (R.Idx (ofList σ wi) a c) ℂ) (m m' : ℕ) (k : ℂ)
    (h : Ψ * shapeAt P.fibre σ H' wi m' a c =
      k • (shapeAt P.fibre σ H wo m a c * shapeAt P.fibre σ HΓ wo 0 a c * Ψ)) :
    (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) * shapeAt (P.gauge g).fibre σ H' wi m' a c =
      k • (shapeAt (P.gauge g).fibre σ H wo m a c * shapeAt (P.gauge g).fibre σ HΓ wo 0 a c *
        (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ)) := by
  rw [shapeAt_gauge_letter P σ hL, shapeAt_gauge_letter P σ hL, shapeAt_gauge_letter P σ hL]
  have hUo := g.U_unitary (ofList σ wo) a c
  have hUi := g.U_unitary (ofList σ wi) a c
  calc g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ *
        (g.U (ofList σ wi) a c * shapeAt P.fibre σ H' wi m' a c * (g.U (ofList σ wi) a c)ᴴ) =
      g.U (ofList σ wo) a c * (Ψ * shapeAt P.fibre σ H' wi m' a c) * (g.U (ofList σ wi) a c)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (g.U (ofList σ wi) a c)ᴴ, hUi.1, Matrix.one_mul]
    _ = _ := by
        rw [h, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (g.U (ofList σ wo) a c)ᴴ (g.U (ofList σ wo) a c), hUo.1, Matrix.one_mul,
          ← Matrix.mul_assoc (g.U (ofList σ wo) a c)ᴴ (g.U (ofList σ wo) a c), hUo.1, Matrix.one_mul]

end Palette

end Ribbon

end TypedRecord

section Tables

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (R₀ : RegularFibre F Lab) (B : FiniteGens F) {σ : Type} (za : σ → ℂ)
  (t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ) (wa : σ → ℂ) (ht : SameGram (R₀.gauge R₀.wordGauge) B t)

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

/-- **On transferred tables every generated map stays even** for a grading of the coordinates for which the maps of
the word gauge are even, when every algebraic polynomial vanishing at the tables of the word gauge vanishes at the new
tables. -/
theorem tableFibre_parMap
    (htr : ∀ P : (TabVar (R₀.gauge R₀.wordGauge) B ⊕ σ → ℂ) → ℂ, AlgPoly P →
      P (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) = 0 → P (Sum.elim t wa) = 0)
    (par : ∀ (W : Word L) (a b : Lab), R₀.Idx W a b → ZMod 2)
    (hpm : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
      (R₀.gauge R₀.wordGauge).map f a b * gradingOp (par X a b) =
        gradingOp (par Y a b) * (R₀.gauge R₀.wordGauge).map f a b)
    {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) :
    (tableFibre (R₀.gauge R₀.wordGauge) B t ht).map f a b *
        gradingOp (n := (tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx X a b) (par X a b) =
      gradingOp (n := (tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx Y a b) (par Y a b) *
        (tableFibre (R₀.gauge R₀.wordGauge) B t ht).map f a b := by
  -- every diagram of the generators reads as an even map on the new tables
  have hd : ∀ d : Diagram B.G X Y, symb (R₀.gauge R₀.wordGauge) B t d a b * gradingOp (par X a b) =
      gradingOp (par Y a b) * symb (R₀.gauge R₀.wordGauge) B t d a b := fun d => by
    have js : JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa)
        ((R₀.gauge R₀.wordGauge).map (B.dmap d) a b) (symb (R₀.gauge R₀.wordGauge) B t d a b) := by
      refine ⟨fun x => symb (R₀.gauge R₀.wordGauge) B (fun v => x (Sum.inl v)) d a b,
        symb_algPolyMat (wordGauge_algCoherent R₀) B Sum.inl d a b, ?_, rfl⟩
      exact symb_tables (R₀.gauge R₀.wordGauge) B d a b
    exact JMat.eq_of htr (js.mul (JMat.const (gradingOp_algebraic _)))
      ((JMat.const (gradingOp_algebraic _)).mul js) (hpm (B.dmap d) a b)
  obtain ⟨cf, hcf⟩ := B.exists_finsupp_of_mem (B.span X Y f.2)
  have e : (tableFibre (R₀.gauge R₀.wordGauge) B t ht).map f a b =
      cf.sum fun d r => r • symb (R₀.gauge R₀.wordGauge) B t d a b := by
    rw [tableFibre_map, ← hcf, tableMat_finsupp ht]
  have key : (∑ d ∈ cf.support, cf d • symb (R₀.gauge R₀.wordGauge) B t d a b) * gradingOp (par X a b) =
      gradingOp (par Y a b) * ∑ d ∈ cf.support, cf d • symb (R₀.gauge R₀.wordGauge) B t d a b := by
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hd d]
  rw [e]
  exact key

end Tables

end SymPlGH.Evaluation.Ordinary
