module

public import SymPlGH.Hardness.Ordinary.ChartExpansion
public import SymPlGH.Hardness.Ordinary.DiamondPump
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The data of the graded chart

Sections 38 and 34 and Theorems 35.1, 36.5 and 37.6 and.

The proof of `ChartTraceExpansion` passes through four statements at a
nonhard lift with normalized diagonal and its selected pump `X`:

* `SeparatedChart P L X` (Theorem 35.1): the
  saturated codes, the separated chart of the gauged core and the block
  form of the pump;
* `MomentForm C` Theorem 37.6: the supported form of
  every nonzero moment in the coordinates of the chart;
* `CompilerFactorization L C M` (Lemma 38.3 and Theorem 38.8): the
  selected pump, read in a number field, is `c₀ Σ_a T_a` with
  `T_a = E_{j(a)} (R_a ⊗ G_a) E_{i(a)}ᵀ`;
* `ChartUnits` (Lemma 38.5, Section 38, Theorem 36.5): nonzero
  residual traces of matching words and nonzero active traces of words are
  units of one finitely generated ring, and the trace tables have torsion
  ratios along partial sums.

`chartAssembly` Theorem 38.8 derives the trace expansion from the last two.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators Matrix ComplexOrder

/-- The cube `F₂^e` of active labels. -/
abbrev Cube (e : ℕ) := Fin e → ZMod 2

/-- Hamming weight of a cube label. -/
def hamming {e : ℕ} (x : Cube e) : ℕ := (Finset.univ.filter fun c => x c ≠ 0).card

/-- A proper `ℤ/4` quadratic phase `i^{l(x)} (-1)^{Q(x)}` on `F₂^e`
(Theorem 35.1: the group `Q_e`). -/
def IsQuadPhase {e : ℕ} (f : Cube e → ℂ) : Prop :=
  ∃ (l : Fin e → ZMod 4) (Q : Fin e → Fin e → ZMod 2), ∀ x,
    f x = Complex.I ^ (∑ c, (l c * ((x c).val : ZMod 4))).val *
      (-1) ^ (∑ c, ∑ d, Q c d * x c * x d).val

/-- The bilinear pairing `xᵀ P y` of a coordinate permutation. -/
def permPairing {e : ℕ} (π : Equiv.Perm (Fin e)) (x y : Cube e) : ZMod 2 :=
  ∑ c, x c * y (π c)

/-- **The separated chart** (Theorem 35.1). Labels `(i, p, x, a) ∈ O × [s] × F₂^e × [h]` of the classes, with
`O = [h]`; a sign gauge `γ`; residual Hadamard matrices `A_ij`; endpoint
phases `α_ij`; coordinate permutations `P_ij`; abelian groups `(O, *_i)`
with character tables `U_i` whose column `i` is the column of ones; the
gauged core is
`γ_u γ_v S(u, v) = A_ij(p, r) α_ij(x) α_ji(y) (-1)^{xᵀ P_ij y} U_i(a, j) U_j(b, i)`;
the fusion cocycles lie in `Q_e`; and the selected pump is, up to a
positive scalar, `⊕_i I_s ⊗ T_i ⊗ J_h` with `T_i` the Ising product
`⊗_c W(ρ_{i,c})`, `0 < ρ_{i,c} < 1`; the twin relation of the diamond
`Δ(X)` in entry form (its entries equal to the constant diagonal) is
sameness of the outer and active labels (Lemma 34.3: `twins Δ(N) = D(F)`). -/
structure SeparatedChart {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (X : Matrix (Fin L.order) (Fin L.order) ℝ) where
  h : ℕ
  s : ℕ
  e : ℕ
  two_le_h : 2 ≤ h
  one_le_e : 1 ≤ e
  s_pos : 0 < s
  order_eq : L.order = h * h * s * 2 ^ e
  label : Fin L.order ≃ Fin h × Fin s × Cube e × Fin h
  gauge : Fin L.order → ℂ
  gauge_sign : ∀ u, gauge u = 1 ∨ gauge u = -1
  A : Fin h → Fin h → Matrix (Fin s) (Fin s) ℂ
  A_hadamard : ∀ i j, A i j * (A i j).conjTranspose = (s : ℂ) • 1
  A_unimodular : ∀ i j p r, star (A i j p r) * A i j p r = 1
  A_transpose : ∀ i j, A j i = (A i j).transpose
  A_diag : ∀ i p, A i i p p = 1
  A_algebraic : ∀ i j p r, IsAlgebraic ℚ (A i j p r)
  α : Fin h → Fin h → Cube e → ℂ
  α_unimodular : ∀ i j x, star (α i j x) * α i j x = 1
  α_zero : ∀ i j, α i j 0 = 1
  α_diag : ∀ i x, α i i x = Complex.I ^ hamming x
  perm : Fin h → Fin h → Equiv.Perm (Fin e)
  perm_diag : ∀ i, perm i i = 1
  mul : Fin h → Fin h → Fin h → Fin h
  mul_assoc : ∀ i j k l, mul i (mul i j k) l = mul i j (mul i k l)
  mul_comm : ∀ i j k, mul i j k = mul i k j
  mul_one : ∀ i j, mul i j i = j
  mul_inv : ∀ i j, ∃ k, mul i j k = i
  U : Fin h → Matrix (Fin h) (Fin h) ℂ
  U_one : ∀ i a, U i a i = 1
  U_mul : ∀ i a j k, U i a (mul i j k) = U i a j * U i a k
  U_orth : ∀ i, U i * (U i).conjTranspose = (h : ℂ) • 1
  fusion : ∀ i j k, IsQuadPhase fun x => α i j x * α i k x / α i (mul i j k) x
  separated : ∀ u v, gauge u * gauge v * L.core u v =
    A (label u).1 (label v).1 (label u).2.1 (label v).2.1 *
      α (label u).1 (label v).1 (label u).2.2.1 * α (label v).1 (label u).1 (label v).2.2.1 *
      (-1) ^ (permPairing (perm (label u).1 (label v).1) (label u).2.2.1 (label v).2.2.1).val *
      U (label u).1 (label u).2.2.2 (label v).1 * U (label v).1 (label v).2.2.2 (label u).1
  ρ : Fin h → Fin e → ℝ
  ρ_pos : ∀ i c, 0 < ρ i c
  ρ_lt_one : ∀ i c, ρ i c < 1
  scale : ℝ
  scale_pos : 0 < scale
  pump_form : ∀ u v, X u v = scale *
    (if (label u).1 = (label v).1 ∧ (label u).2.1 = (label v).2.1 then
      ∏ c, (if (label u).2.2.1 c = (label v).2.2.1 c then 1 else ρ (label u).1 c) else 0)
  diam_entry : ∀ u v, realDiam L.core X u v = realDiam L.core X u u ↔
    (label u).1 = (label v).1 ∧ (label u).2.2.1 = (label v).2.2.1

/-- The moment `W(n)` on a class: the sum of the `n`-th powers of the
phases of its colours (Section 6). -/
def classMoment {q : ℕ} {P : Presentation q} (L : OrdLift P) (n : ℕ) (c : Fin L.order) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => L.rowClass x = c), L.rowPhase x ^ n

/-- **The supported form of the moments** (Theorem 37.6):
every gauged moment `γ^n W(n)` that is not identically zero is
`√λ_n Σ_k ρ_n(i, p, k) α_ik(x) q_{n,i,k}(x) U_i(a, k)`, with `λ_n > 0`,
`ρ_n` zero or unimodular and `q_{n,i,k} ∈ Q_e` with `q_{n,i,k}(0) = 1`. -/
def MomentForm {q : ℕ} {P : Presentation q} {L : OrdLift P}
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X) : Prop :=
  ∀ n : ℕ, (∃ c, classMoment L n c ≠ 0) →
    ∃ (lam : ℝ) (ρn : Fin C.h → Fin C.s → Fin C.h → ℂ) (qn : Fin C.h → Fin C.h → Cube C.e → ℂ),
      0 < lam ∧ IsAlgebraic ℚ (Real.sqrt lam : ℂ) ∧ (∀ i p k, IsAlgebraic ℚ (ρn i p k)) ∧
      (∀ i p k, ρn i p k = 0 ∨ star (ρn i p k) * ρn i p k = 1) ∧
      (∀ i k, IsQuadPhase (qn i k) ∧ qn i k 0 = 1) ∧
      ∀ u, C.gauge u ^ n * classMoment L n u = (Real.sqrt lam : ℂ) *
        ∑ k, ρn (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
          qn (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k

/-- The `0/1` inclusion of the fibre of an outer label `i` of the
`E`-code: colour `u` against residual and active labels `(p, x)`. -/
def fibreInclusion {K : Type} [Field K] {n h s e : ℕ}
    (label : Fin n ≃ Fin h × Fin s × Cube e × Fin h) (i : Fin h) :
    Matrix (Fin n) (Fin s × Cube e) K :=
  fun u px => if (label u).1 = i ∧ (label u).2.1 = px.1 ∧ (label u).2.2.1 = px.2 then 1 else 0

/-- **The compiler factorization** (Lemma 38.3 and Theorem 38.8), at
a number field `K'` extending the field of the presentation: the reading
`M` of the selected pump is `c₀ Σ_a T_a` over a finite set of tag tuples,
`T_a = E_{j(a)} (R_a ⊗ G_a) E_{i(a)}ᵀ` with residual matrices `R_a` of
order `s` and active matrices `G_a` on the cube. -/
structure CompilerFactorization {q : ℕ} {P : Presentation q} {L : OrdLift P}
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)
    (M : Matrix (Fin L.order) (Fin L.order) P.field.K) where
  K' : Type
  [field : Field K']
  [numberField : NumberField K']
  j : P.field.K →+* K'
  φ : K' →+* ℂ
  compat : φ.comp j = P.field.complexEmbedding
  Tag : Type
  [fintype : Fintype Tag]
  c0 : K'
  c0_ne_zero : c0 ≠ 0
  inLabel : Tag → Fin C.h
  outLabel : Tag → Fin C.h
  R : Tag → Matrix (Fin C.s) (Fin C.s) K'
  G : Tag → Matrix (Cube C.e) (Cube C.e) K'
  factor : M.map j = c0 • ∑ a, (fibreInclusion (K := K') C.label (outLabel a) *
    Matrix.kroneckerMap (· * ·) (R a) (G a)) * (fibreInclusion (K := K') C.label (inLabel a)).transpose

attribute [instance] CompilerFactorization.field CompilerFactorization.numberField
  CompilerFactorization.fintype

namespace CompilerFactorization

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K}
  (F : CompilerFactorization C M)

/-- A word of tags is matching when the outer label entering each factor is
the one leaving the next, cyclically. -/
def Matching {k : ℕ} (w : Fin k → F.Tag) : Prop :=
  ∀ t : Fin k, ∀ t' : Fin k, t'.val = (t.val + 1) % k → F.inLabel (w t) = F.outLabel (w t')

/-- The product of a word of matrices, in the order of the word. -/
def wordProd {ι n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R]
    (T : ι → Matrix n n R) : (k : ℕ) → (Fin k → ι) → Matrix n n R
  | 0, _ => 1
  | k + 1, w => wordProd T k (fun t => w (Fin.castSucc t)) * T (w (Fin.last k))

/-- The tag table of Theorem 38.8: the trace of the word of the `T_a`. -/
def traceTable (k : ℕ) (w : Fin k → F.Tag) : F.K' :=
  Matrix.trace (wordProd (fun a => (fibreInclusion (K := F.K') C.label (F.outLabel a) *
    Matrix.kroneckerMap (· * ·) (F.R a) (F.G a)) *
      (fibreInclusion (K := F.K') C.label (F.inLabel a)).transpose) k w)

end CompilerFactorization

/-- **The units of the chart** (for Lemma 38.5): one finitely generated ring of `K'` in which every nonzero
residual trace of a matching word and every nonzero active trace of a word
is a unit, and the tag tables have torsion ratios along successive partial
sums. -/
def ChartUnits {q : ℕ} {P : Presentation q} {L : OrdLift P}
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} {C : SeparatedChart P L X}
    {M : Matrix (Fin L.order) (Fin L.order) P.field.K} (F : CompilerFactorization C M) : Prop :=
  ∃ T1 : Finset F.K',
    (∀ k (w : Fin k → F.Tag), F.Matching w →
      Matrix.trace (CompilerFactorization.wordProd F.R k w) ≠ 0 →
        IsRingUnit (Subring.closure (T1 : Set F.K')) (Matrix.trace (CompilerFactorization.wordProd F.R k w))) ∧
    (∀ k (w : Fin k → F.Tag), Matrix.trace (CompilerFactorization.wordProd F.G k w) ≠ 0 →
        IsRingUnit (Subring.closure (T1 : Set F.K')) (Matrix.trace (CompilerFactorization.wordProd F.G k w))) ∧
    ∀ k, ChainTorsion k (F.traceTable k)

/-- **S1** (Theorem 35.1): at a nonhard lift with normalized diagonal
and order at least two, the selected pump has a separated chart. -/
def SeparatedChartTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → Nonempty (SeparatedChart P L X)

/-- **S3** (Theorem 37.6): every separated chart of the selected pump
has the supported form of the moments. -/
def MomentFormTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ C : SeparatedChart P L X, MomentForm C

/-- **S4 and S5** (Lemmas 38.1, 38.3 and 38.6, Sections 34 and 38, with the
residual finite type of Theorem 36.5): from the separated chart and the moment
form, every positive reading of the selected pump has a compiler
factorization with its units. -/
def CompilerTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ C : SeparatedChart P L X, MomentForm C →
      ∀ (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ), 0 < r →
        M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom →
          ∃ F : CompilerFactorization C M, ChartUnits F

/-- **S6** (for Theorem 38.8): a compiler factorization with its units gives the
trace expansion of the reading in `K'`. -/
def ChartAssembly : Prop :=
  ∀ {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K}
    (F : CompilerFactorization C M), ChartUnits F → TraceExpansion (M.map F.j)

/-- **(for Theorem 30.1)**: the trace expansion from S1, S3, the compiler and the
assembly. -/
theorem chartTraceExpansion_of (s1 : SeparatedChartTheorem) (s3 : MomentFormTheorem)
    (s45 : CompilerTheorem) (s6 : ChartAssembly) : ChartTraceExpansion := by
  intro q P L hdiag hord nh X hX M r hr hM
  obtain ⟨C⟩ := s1 P L hdiag hord nh X hX
  obtain ⟨F, hF⟩ := s45 P L hdiag hord nh X hX C (s3 P L hdiag hord nh X hX C) M r hr hM
  exact ⟨F.K', F.field, F.numberField, F.j, F.φ, F.compat, s6 F hF⟩

end SymPlGH.Hardness.Ordinary
