module

public import SymPlGH.Hardness.Ordinary.Chart.ChartTop
public import SymPlGH.Hardness.Ordinary.Chart.ChartInputsProof
public import SymPlGH.Hardness.Ordinary.Chart.KroneckerFrame
public import SymPlGH.Hardness.Ordinary.Chart.LimitRows
public import SymPlGH.Hardness.Ordinary.Chart.AssembleClosed
public import SymPlGH.Hardness.Ordinary.ResidualCompare
public import SymPlGH.Hardness.Ordinary.OrdinaryNecessityClosed

/-!
# The extremal pump: limits, saturation, nesting and the grid (Lemmas 34.2–34.4, Theorem 34.5)

Lemmas 34.2, 34.3, 34.4 and Theorem 34.5 of the paper, at a host whose problem is not `#P`-hard,
for an extremal pump `N` with row classes `R = twinSetoid N` and components `C`, the equivalence
of the nonzero entries of `N`. The annihilator `ann(·)` is `hadamardColumnDual` of the core.

* `limitRows_card_le`, `limit_card_le`: Lemma 34.2.
* `saturated`: Lemma 34.3.
* `exists_components`: the nonzero entries of an extremal pump form an equivalence.
* `nesting`: Lemma 34.4, `R ≤ ann C` and `C ≤ ann R`.
* `grid`: Theorem 34.5, `C ⊓ ann C = R`, `C ⊔ ann C = ann R`, `m = h² r 2^e` with `h ≥ 2`,
  `e ≥ 1`, `r ≥ 1`, and for every numbering by `F₂^e` of the parts of `ann C` inside each part of
  `ann R` a bijection of the indices with the quadruples `(g, p, s, k)` that reads the four
  partitions and the given numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ExtremalPump

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Core SymPlGH.TwoSorted
open Filter Topology
open scoped Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Lemma 34.2**, on the rows of the limit Gram matrix of the pump. -/
theorem limitRows_card_le (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {N : Matrix (Fin L.order) (Fin L.order) ℝ} (hN : IsExtremalPump P L N)
    (E : NonnegEndpoint N) (S : Finset (Fin L.order))
    (hpos : ∀ u ∈ S, ∀ v ∈ S, 0 < limitGram L.core N u v)
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → limitGram L.core N u ≠ limitGram L.core N v) :
    S.card ≤ 2 ^ E.e :=
  card_le_of_limitRows actual_nonnegative_class_theorem hdiag nh hN E S hpos hdist

/-- **Lemma 34.2** (limits): let `Y_j` be even gadget values that are real, have nonnegative
entries, are positive semidefinite and have no zero row, tending to `Y`. If `Y(a₀, a) > 0` for
all `a ∈ S` and the rows of `Y` at distinct elements of `S` are distinct, then `S` has at most
`2^e` elements. -/
theorem limit_card_le_core (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X)
    (Dj : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ) (D : Matrix (Fin L.order) (Fin L.order) ℝ)
    (act : ∀ j, ClassActual P L (Dj j)) (nn : ∀ j u v, 0 ≤ Dj j u v)
    (psd : ∀ j, (Dj j).PosSemidef) (full : ∀ j, FullRow (Dj j))
    (lim : ∀ u v, Tendsto (fun j => Dj j u v) atTop (𝓝 (D u v)))
    (x : Fin L.order) (S : Finset (Fin L.order)) (hpos : ∀ y ∈ S, 0 < D x y)
    (hdist : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → D y ≠ D y') :
    S.card ≤ 2 ^ C.e :=
  NoPump.card_le_of_limit actual_nonnegative_class_theorem hdiag nh hX C Dj D act nn psd full lim x S
    hpos hdist

/-- **Lemma 34.3** (saturated): the row classes and the components of an extremal pump are
saturated, the row classes of its diamond are the parts of `ann C`, its components are the parts
of `ann R`, and the diamond has `e` bits (`SelectedSaturation`). -/
theorem saturated (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {N : Matrix (Fin L.order) (Fin L.order) ℝ} (hN : IsExtremalPump P L N) :
    Nonempty (SelectedSaturation L.core core_isHadamard N) :=
  selectedSaturation actual_nonnegative_class_theorem hdiag nh hN

/-- The support relation of a nonnegative endpoint is the equivalence of the nonzero entries. -/
theorem supp_eq {n : Type} [Fintype n] [DecidableEq n] {N : Matrix n n ℝ} (E : NonnegEndpoint N)
    {F : Setoid n} (hF : ∀ a b, N a b ≠ 0 ↔ F.r a b) : E.supp = F :=
  Setoid.ext fun a b => (E.supp_iff a b).symm.trans (hF a b)

/-- The components of an extremal pump: its nonzero entries form an equivalence. -/
theorem exists_components (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {N : Matrix (Fin L.order) (Fin L.order) ℝ} (hN : IsExtremalPump P L N) :
    ∃ F : Setoid (Fin L.order), ∀ a b, N a b ≠ 0 ↔ F.r a b := by
  obtain ⟨S⟩ := saturated hdiag nh hN
  exact ⟨S.endN.supp, S.endN.supp_iff⟩

/-- **Lemma 34.4** (nesting): the row classes `R` of an extremal pump refine `ann C`, and its
components `C` refine `ann R`. -/
theorem nesting (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {N : Matrix (Fin L.order) (Fin L.order) ℝ} (hN : IsExtremalPump P L N)
    {F : Setoid (Fin L.order)} (hF : ∀ a b, N a b ≠ 0 ↔ F.r a b) :
    twinSetoid N ≤ hadamardColumnDual L.core core_isHadamard F ∧
      F ≤ hadamardColumnDual L.core core_isHadamard (twinSetoid N) := by
  obtain ⟨S⟩ := saturated hdiag nh hN
  obtain ⟨l1, l2, -⟩ := chart_lattice_widths nh hN S
  have h := secondaryMaximum actual_nonnegative_class_theorem hdiag nh hN S l1 l2
  rw [supp_eq S.endN hF] at h
  exact h

/-- **Theorem 34.5** (grid): let `N` be an extremal pump with row classes `R` of `h` indices,
components `C` and `e` bits (`pumpRatio N = 2^e`). Then `C ⊓ ann C = R` and `C ⊔ ann C = ann R`;
there is `r ≥ 1` with `m = h² r 2^e`, `h ≥ 2` and `e ≥ 1`; and for every numbering `φ` by `F₂^e`
of the parts of `ann C` inside each part of `ann R` there is a bijection of the indices with the
quadruples `(g, p, s, k)` in which two indices lie in one part of `ann R` iff they have the same
`g`, of `C` iff they have the same `g` and `p`, of `ann C` iff they have the same `g` and `s`, and
then `s` is the given number, and of `R` iff they have the same `g`, `p` and `s`. -/
theorem grid (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {N : Matrix (Fin L.order) (Fin L.order) ℝ} (hN : IsExtremalPump P L N)
    {F : Setoid (Fin L.order)} (hF : ∀ a b, N a b ≠ 0 ↔ F.r a b)
    {h e : ℕ} (hh : ∀ a, Nat.card {b // N a = N b} = h) (he : pumpRatio N = 2 ^ e) :
    F ⊓ hadamardColumnDual L.core core_isHadamard F = twinSetoid N ∧
    F ⊔ hadamardColumnDual L.core core_isHadamard F =
      hadamardColumnDual L.core core_isHadamard (twinSetoid N) ∧
    ∃ r : ℕ, 1 ≤ r ∧ L.order = h * h * r * 2 ^ e ∧ 2 ≤ h ∧ 1 ≤ e ∧
      ∀ φ : Fin L.order → Cube e,
        (∀ c d, (hadamardColumnDual L.core core_isHadamard F).r c d → φ c = φ d) →
        (∀ c d, (hadamardColumnDual L.core core_isHadamard (twinSetoid N)).r c d → φ c = φ d →
          (hadamardColumnDual L.core core_isHadamard F).r c d) →
        ∃ label : Fin L.order ≃ Fin h × Fin r × Cube e × Fin h, ∀ c d,
          ((hadamardColumnDual L.core core_isHadamard (twinSetoid N)).r c d ↔
            (label c).1 = (label d).1) ∧
          (F.r c d ↔ (label c).1 = (label d).1 ∧ (label c).2.1 = (label d).2.1) ∧
          ((hadamardColumnDual L.core core_isHadamard F).r c d ↔
            (label c).1 = (label d).1 ∧ (label c).2.2.1 = (label d).2.2.1) ∧
          ((twinSetoid N).r c d ↔ (label c).1 = (label d).1 ∧ (label c).2.1 = (label d).2.1 ∧
            (label c).2.2.1 = (label d).2.2.1) ∧
          (label c).2.2.1 = φ c := by
  obtain ⟨S⟩ := saturated hdiag nh hN
  have hSF : S.endN.supp = F := supp_eq S.endN hF
  subst hSF
  obtain ⟨latE, latD, latF, latFD, nested, -⟩ :=
    chartInputs_of crossedTestsStatement (kroneckerInputs actual_nonnegative_class_theorem) P L hdiag
      nh N hN S
  have hne : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  obtain ⟨hle1, hle2⟩ := secondaryMaximum actual_nonnegative_class_theorem hdiag nh hN S latE latD
  have hmeet := meet_eq_twin_of_endpoints L.core core_isHadamard S hle1 nested
  have hjoin := sup_eq_dual_of_meet L.core core_isHadamard core_symm_apply S hmeet latF latFD
  -- `h` and `e` are the twin width and the bits of the endpoint
  have ht_eq : S.endN.t = h := by
    rw [← hh ⟨0, L.order_pos⟩]
    exact (S.endN.twin_width ⟨0, L.order_pos⟩).symm
  have he_eq : S.endN.e = e := by
    have h2 : ((2 ^ S.endN.e : ℕ) : ℚ) = ((2 ^ e : ℕ) : ℚ) := by
      push_cast
      rw [← S.endN.ratio, he]
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast h2)
  subst ht_eq
  subst he_eq
  refine ⟨hmeet, hjoin, ?_⟩
  set E := twinSetoid N
  set F := S.endN.supp
  set DF := hadamardColumnDual L.core core_isHadamard F
  set DE := hadamardColumnDual L.core core_isHadamard E
  set t := S.endN.t
  set e := S.endN.e
  have ht : 0 < t := S.endN.t_pos
  have wE : ClassAverageWidth E t := S.twin_sat.1
  have wF : ClassAverageWidth F (t * 2 ^ e) := S.supp_sat.1
  have hsizes : (t * 2 ^ e) * S.endD.t = Fintype.card (Fin L.order) := by
    rw [mul_comm]; exact S.sizes
  have hpow : 0 < t * 2 ^ e := by positivity
  have wDF : ClassAverageWidth DF S.endD.t := fun i =>
    Nat.eq_of_mul_eq_mul_right hpow ((S.supp_sat.2 i).trans (by rw [← hsizes]; ring))
  let i₀ : Fin L.order := ⟨0, L.order_pos⟩
  set s := (repsIn E DF i₀).card
  have hsD : s * t = S.endD.t := card_repsIn_mul hle1 wE wDF i₀
  have hn : L.order = t * t * s * 2 ^ e := by
    have := hsizes; rw [Fintype.card_fin] at this; rw [← this, ← hsD]; ring
  have wO : ClassAverageWidth DE (t * s * 2 ^ e) := fun i => by
    have h1 := S.twin_sat.2 i
    rw [Fintype.card_fin] at h1
    apply Nat.eq_of_mul_eq_mul_right ht
    rw [h1, hn]; ring
  have hs0 : 0 < s := by
    have := S.endD.t_pos; rw [← hsD] at this; exact Nat.pos_of_mul_pos_right this
  have nnX := hN.1.1.1
  have psdX := hN.1.1.2.1
  have hh2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    have := S.endN.rank_mul
    change N.rank * t = Fintype.card (Fin L.order) at this
    rw [ht1, mul_one, Fintype.card_fin] at this
    exact absurd this (classActualPump_rank_lt hdiag nh hN.1).ne
  have he1 : 1 ≤ e := S.endN.one_le_e nnX psdX hN.1.1
  refine ⟨s, hs0, hn, hh2, he1, fun φ hφG hφinj => ?_⟩
  have hE' : E = F ⊓ DF := hmeet.symm
  have hDFO : DF ≤ DE := by rw [← hjoin]; exact le_sup_right
  exact exists_gridLabel E F DF DE hE' hle2 hDFO wE wF wO hn ht hs0 φ hφG hφinj

end SymPlGH.Paper.ExtremalPump
