module

public import SymPlGH.Even.Direct.Table.TableFolds
public import SymPlGH.Even.Direct.Regions

/-!
# The candidates of the completion of a detached tree

Lemma 14.22 (the retirement completes a detached tree), with
Lemma 14.20 (the chart `j_M` of a current), Lemmas 14.20 and 14.22 (the reader of a transparent state). A vacuum
`ω` of the bank of the shore `s` (`ω ∈ T.vacua s`; `s = false` for `Bank_L`, `s = true` for `Bank_R`) is a
coupon on the dual `[(n, true)]` of the letter `n = vacLetter ω` (`ReplayTable.FoldedExtraction`), the letter of the
current `M` containing the individual range of the island state; the dual letter carries the inverse current
`N = M^v` (Section 14), its coordinate `t` being an element `T_t` of `N`, and the map of the owner reads it
(its input word is `[(n, true)]`), so the own and opposite passages of the current are read on `(n, true)`. `Y` is the boundary word of an
island (old letters, based at the source one), `ψ` its filled state on `Y` and
`h^Y_(z x) = wordBlock T.q (T.pass s) Y z x` the blocks of the own passage of the strand `A_s` through `Y`.

The chart coupon carries the strand legs in the plane order of the owner recipe: the strand leaves the chart at
one strand port, crosses `Y` once in the strip and returns at the other; the arch bounds a disc containing `ψ`, so
the port `A_s^v` carries the input colour of the passage `p : A_s ⊗ Y → Y ⊗ A_s` and the port `A_s` its output
colour, and `chart_t(x, z) = T_t(x, z)` for the element `T_t` of the current `N`.

* `islandCandidate`: `J_M(e_t) = d_Q^(-1/2) ∑_(x, z) chart_t(z, x) h^Y_(x z) ψ` (Section 14);
  `islandCandidate_text` writes it as the text's sum `∑_(x, z) T_t(x, z) h^Y_(z x) ψ`.
* `IslandRangeConj`: the individual range of `ψ` lies in the current `M = N^*` containing it: every matrix
  `(x, z) ↦ (h^Y_(x z) ψ)(y)` is fixed by the projection onto the span of the conjugate charts.
* `islandKappa`, `ChartOpposite`: the coefficients with which the opposite strand moves past an own block of a
  state natural for it (from the source cube `s_1 → s_1`), and the chart carrying them to the opposite passage of
  its current.
* `ReplayTable.IslandCompletion s`: the charts of the currents of the vacua (charts of the table), the scale
  `d_Q^(-1/2)` (a unit of the table field: `d_Q^(1/2)` need not lie in the field of the datum), the orthonormal
  coordinates of the chart, its constant row sums and the vacuum as the scale inverse times them (Section 14), the
  column law and the own blocks of the current in the chart (Section 14), the chart carrying the opposite
  coefficients (Section 14), and the unnormalised chart `chartRaw`, the orthonormal chart times the scale.
  The completion law (the candidate returns `ψ` at the vacuum and is natural for both strands) is derived from
  these fields (`IslandCompletion.reconstruct`, `IslandCompletion.completes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : T.FoldedExtraction)

/-- The type of the chart coupon of the current of a vacuum of the shore `s`: the current, then the doubled
strand `A_s^v A_s`. -/
def chartWord (s : Bool) (ω : ℕ) : Word := [(X.vacLetter ω, false), (T.L.strand s, true), (T.L.strand s, false)]

/-- **The candidate of the completion** (Lemma 14.22): `J_M(e_t) = d_Q^(-1/2) ∑_(x, z) chart_t(z, x) h^Y_(x z) ψ`,
at the index `y` of `Y`: the first strand port of the chart is the input colour of the passage. -/
def islandCandidate (s : Bool) (chart : ℕ → ℕ) (scale : K) (ω : ℕ) (Y : Word) (ψ : List ℕ → K) (t : ℕ)
    (y : List ℕ) : K :=
  scale * ∑ x : Fin T.q, ∑ z : Fin T.q,
    T.old.coupon (chart ω) [] (chartWord T X s ω) [t, z.val, x.val] [] *
      sumOver T.old.dim Y (fun y' => wordBlock T.q (T.pass s) Y x.val z.val y y' * ψ y')

/-- **The individual range of `ψ` lies in the current containing it** (for Lemma 14.13): every matrix
`(x, z) ↦ (h^Y_(x z) ψ)(y)` is fixed by the projection onto the span of the conjugate charts `star chart_t`,
which is `N^* = M` for the charts `chart_t(x, z) = T_t(x, z)` of the elements of `N`, read on the transposed
strand ports. -/
def IslandRangeConj (s : Bool) (chart : ℕ → ℕ) (ω : ℕ) (Y : Word) (ψ : List ℕ → K) : Prop :=
  ∀ y, Valid T.old.dim Y y → ∀ x z, x < T.q → z < T.q →
    ∑ t : Fin (T.old.dim (X.vacLetter ω)),
        star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t.val, z, x] []) *
          ∑ x' : Fin T.q, ∑ z' : Fin T.q,
            T.old.coupon (chart ω) [] (chartWord T X s ω) [t.val, z'.val, x'.val] [] *
            sumOver T.old.dim Y (fun y' => wordBlock T.q (T.pass s) Y x'.val z'.val y y' * ψ y') =
      sumOver T.old.dim Y (fun y' => wordBlock T.q (T.pass s) Y x z y y' * ψ y')

/-- The coefficients with which the opposite strand moves past an own block of the shore `s` (for
Lemma 14.13), for the crossings `σa`, `σb` of the two ends of the cube. -/
def islandKappa {q : ℕ} (σa σb : ℕ → ℕ → ℕ → ℕ → K) (s : Bool) (i j x z a b : ℕ) : K :=
  if s then ∑ x₀ : Fin q, star (σa i z b x₀.val) * σb j x a x₀.val
  else ∑ w : Fin q, star (σb a w j x) * σa b w i z

/-- **The chart carries the coefficients to the opposite passage of its current** (for Lemma 14.13), read on the
dual letter. -/
def ChartOpposite (s : Bool) (chart : ℕ → ℕ) (ω : ℕ) (κ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K) : Prop :=
  ∀ i j a b t, i < T.q → j < T.q → a < T.q → b < T.q → t < T.old.dim (X.vacLetter ω) →
    ∑ t' : Fin (T.old.dim (X.vacLetter ω)),
        T.old.coupon (chart ω) [] (chartWord T X s ω) [t'.val, b, a] [] * T.pass (!s) (X.vacLetter ω, true) j i t'.val t =
      ∑ x : Fin T.q, ∑ z : Fin T.q, T.old.coupon (chart ω) [] (chartWord T X s ω) [t, z.val, x.val] [] * κ i j x.val z.val a b

/-- **The candidates of the completion of a detached tree on the shore `s`** (for Lemma 14.13):
the chart of the current of every vacuum of the bank of the shore `s`, a chart coupon of the table on `chartWord`
with orthonormal coordinates (the inclusion `j_M` of Lemma 14.20), the scale `d_Q^(-1/2)` in the table field, the
constant row sums of the conjugate charts with the vacuum equal to the inverse scale times them (Lemma 14.13), the
column law and the own blocks of the current in the chart (Lemma 14.13), the chart carrying the opposite
coefficients of the crossing `s_1` (Lemmas 14.13 and 14.20), and the unnormalised chart. -/
structure ReplayTable.IslandCompletion (s : Bool) where
  chart : ℕ → ℕ
  chartMem : ∀ ω ∈ T.vacua s, chart ω ∈ T.charts s
  candidateScale : ℕ → Kˣ
  chartIsometry : ∀ ω ∈ T.vacua s, ∀ t t', t < T.old.dim (X.vacLetter ω) → t' < T.old.dim (X.vacLetter ω) →
    ∑ x : Fin T.q, ∑ z : Fin T.q,
        star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t, x.val, z.val] []) *
          T.old.coupon (chart ω) [] (chartWord T X s ω) [t', x.val, z.val] [] =
      if t = t' then 1 else 0
  /-- The row sums of the conjugate charts (Lemma 14.13: every element of `M` maps `η` to a multiple of `η`). -/
  rowSum : ℕ → ℕ → K
  rows : ∀ ω ∈ T.vacua s, ∀ t, t < T.old.dim (X.vacLetter ω) → ∀ x, x < T.q →
    ∑ z : Fin T.q, star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t, z.val, x] []) = rowSum ω t
  /-- The vacuum in the chart (for Lemma 14.13): `ω(t) = d_Q^(1/2) r_t`. -/
  vac : ∀ ω ∈ T.vacua s, ∀ t, t < T.old.dim (X.vacLetter ω) →
    T.old.coupon ω [] [(X.vacLetter ω, true)] [t] [] = (candidateScale ω : K)⁻¹ * rowSum ω t
  /-- The columns of the chart are orthonormal up to `q` (Lemma 14.13: the charts `q^(1/2) δ_x Y_h` are orthonormal). -/
  columns : ∀ ω ∈ T.vacua s, ∀ t t', t < T.old.dim (X.vacLetter ω) → t' < T.old.dim (X.vacLetter ω) → ∀ i, i < T.q →
    (T.q : K) * ∑ x : Fin T.q, T.old.coupon (chart ω) [] (chartWord T X s ω) [t, i, x.val] [] *
      star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t', i, x.val] []) = if t = t' then 1 else 0
  /-- The own blocks of the current in the chart (for Lemma 14.13), read on the dual letter:
  `S_(j i)(t', t) = q conj(chart_t'(i, j)) chart_t(i, j)`. -/
  own : ∀ ω ∈ T.vacua s, ∀ j i t' t, j < T.q → i < T.q → t' < T.old.dim (X.vacLetter ω) →
    t < T.old.dim (X.vacLetter ω) →
    T.pass s (X.vacLetter ω, true) j i t' t =
      (T.q : K) * star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t', i, j] []) *
        T.old.coupon (chart ω) [] (chartWord T X s ω) [t, i, j] []
  /-- The chart carries the coefficients of the crossing `s_1` to the opposite passage of its
  current (for Lemma 14.13). -/
  opposite : ∀ ω ∈ T.vacua s,
    ChartOpposite T X s chart ω (islandKappa (q := T.q) (crossingEntry T.H) (crossingEntry T.H) s)
  /-- The unnormalised chart coupon `d_Q^(-1/2) j_M` of the current of every vacuum (for Lemma 14.13): the
  orthonormal chart times the candidate scale, so that an island owner built on it has the value `J_M` with
  scale `1`. -/
  chartRaw : ℕ → ℕ
  chartRawMem : ∀ ω ∈ T.vacua s, chartRaw ω ∈ T.charts s
  chartRawScale : ∀ ω ∈ T.vacua s, ∀ t x z,
    T.old.coupon (chartRaw ω) [] (chartWord T X s ω) [t, x, z] [] =
      (candidateScale ω : K) * T.old.coupon (chart ω) [] (chartWord T X s ω) [t, x, z] []

variable {T X}

/-- **The grammar of the map part of an island owner on the shore `s`** (Lemmas 14.22 and 14.37): the chart coupon
of the vacuum `ω` (orthonormal or unnormalised), the strip of the strand of the shore `s`, the decoders of that shore,
COPY, old coupons, the island labels of the shore (the coupons of the enlarged recipe), identities, cups and caps, on
words of old letters and of the strand of the shore `s` only (no host, no corner). -/
def IslandGrammar {s : Bool} (I : T.IslandCompletion X s) (ω : ℕ) (ws : WordProgram) (J : Expr) : Prop :=
  (∀ l ∈ J.labels, l = I.chart ω ∨ l = I.chartRaw ω ∨ l = T.strip s ∨ l ∈ T.decoders s ∨ l = T.L.copy ∨
      l ∈ T.oldLabels ∨ l ∈ T.islandLabels s) ∧
    ∀ w ∈ J.addresses, ∀ a ∈ ws.word w, a.1 ∈ T.oldLetters ∨ a.1 = T.L.strand s

/-- The vacuum factors of an island owner of the shore `s` in the order of the owner normal form
(Lemma 14.23): the vacuum of `Bank_R` first, that of `Bank_L` second, the empty identity in the other place. -/
def islandVacua (s : Bool) (e : ℕ) (vac : Expr) : Expr :=
  if s then .tensor vac (.identity e) else .tensor (.identity e) vac

/-- **The shape of an island owner on the shore `s`** (Lemma 14.22: the island is replaced by the owner `J_M` fed
by the vacuum `omega_N`): a recipe `J ∘ (ω ⊗ 1)` (shore R) or `J ∘ (1 ⊗ ω)` (shore L) with `ω` a vacuum of the
bank of the shore `s` on the one-letter word of the dual of its current, and `J` in the grammar of an island
(`IslandGrammar`). -/
def IslandOwner {s : Bool} (I : T.IslandCompletion X s) (ws : WordProgram) (recipe : Expr) : Prop :=
  ∃ e ω src tgt J, recipe = .comp (islandVacua s e (.coupon ω src tgt)) J ∧ ws.word e = [] ∧
    ω ∈ T.vacua s ∧ ws.word src = [] ∧ ws.word tgt = [(X.vacLetter ω, true)] ∧ IslandGrammar I ω ws J

end SymPlGH.Record.Direct
