module

public import SymPlGH.Paper.FiniteType.NormalForm

/-!
# Lemma 3.4: the edge and two bundles, at one common multiple of the orders

Let `M` be a symmetric complex matrix with connected support and at least two colours. Let
the value of the edge be torsion, let `l ≥ 2` be a common multiple of the orders of the
quotients of the nonzero entries of `M`, and let the values of the path of two bundles of
`1` and `l - 1` edges and of the path of two bundles of `l` and `l` edges be torsion. Then
`M` is a zero-free ordinary periodic lift (a nonbipartite block that is a twinned Hadamard
matrix), or `M` has complete bipartite support and its rectangular block is a periodic lift
(a twinned Hadamard matrix of the bipartite kind) for every numbering of the two sides
(Lemma 3.4, `fourGadgets_oneMultiple`).

The path of `1` and `l - 1` edges is `c^l` times the Gram matrix of the rows of `M / c`,
for a nonzero entry `c`, and the path of `l` and `l` edges is `c^{2l}` times the matrix of
the numbers of common neighbours in the support. The normal form `NormalFormLemma`, with
torsion of the paths of two bundles of any lengths, follows (`normalFormLemma_of_fourGadgets`).
-/

@[expose] public section

namespace SymPlGH.Paper.FiniteType

open Matrix Complex SymPlGH.Assembly

/-- **Lemma 3.4** (the edge and two bundles). A symmetric complex matrix `M` on at least two
colours with connected support, whose edge has a torsion value, with `l ≥ 2` a common multiple
of the orders of the quotients of its nonzero entries, such that the path of two bundles of `1`
and `l - 1` edges and the path of two bundles of `l` and `l` edges have torsion values, is
either a zero-free ordinary periodic lift, or has complete bipartite support with sides `side`
and its rectangular block is a periodic lift for every numbering of the two sides. -/
def FourGadgetsOneMultiple : Prop :=
  ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ), M.IsSymm → 2 ≤ k → (supportGraph M).Connected →
    Flat M → ∀ l : ℕ, 2 ≤ l →
      (∀ i j i' j', M i j ≠ 0 → M i' j' ≠ 0 → orderOf (M i j / M i' j') ∣ l) →
      Flat (pathValue M 1 (l - 1)) → Flat (pathValue M l l) →
      ((∀ i j, M i j ≠ 0) ∧ Nonempty (OrdinaryLift fun i j => M i j)) ∨
      ∃ side : Fin k → Bool, (∀ i j, M i j = 0 ↔ side i = side j) ∧
        ∀ {l r : ℕ} (eL : Fin l ≃ {i // side i = false}) (eR : Fin r ≃ {i // side i = true}),
          Nonempty (PeriodicLift fun x y => M (eL x) (eR y))

/-- **Lemma 3.4** (the edge and two bundles). -/
theorem fourGadgets_oneMultiple : FourGadgetsOneMultiple := by
  intro k M hsymm hk hconn hflat h hh2 hmult hgram hcommon
  have hs : ∀ i j, M i j = M j i := fun i j => hsymm.apply j i
  have hadj : ∀ a b, (supportGraph M).Adj a b → M a b ≠ 0 := by
    intro a b hab
    rw [supportGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · exact h
    · rwa [hs]
  -- a nonzero entry
  obtain ⟨x₀, y₀, h0⟩ : ∃ x₀ y₀, M x₀ y₀ ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    obtain ⟨p⟩ := hconn.preconnected a b
    have hb := mem_of_adj_closed (fun v => v = a)
      (fun u w huw _ => absurd (hcon u w) (hadj u w huw)) p rfl
    have : (1 : ℕ) = 0 := congrArg Fin.val hb
    omega
  set c := M x₀ y₀ with hcdef
  have hh : 0 < h := by omega
  have hroot : ∀ x y, M x y ≠ 0 → (M x y / c) ^ h = 1 := fun x y hxy =>
    orderOf_dvd_iff_pow_eq_one.mp (hmult x y x₀ y₀ hxy h0)
  -- the support from the path of two bundles of `h` edges
  have hS : FlatMatrix fun x y => (commonCount M x y : ℂ) := by
    have hp := flatMatrix_of_flat (hcommon)
    have hC : c ^ h * c ^ h ≠ 0 := mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0)
    rw [← flatMatrix_smul_iff hC]
    intro x y x' y' h1 h2
    have := hp x y x' y'
    rw [pathValue_eq_commonCount hs hh hroot h0, pathValue_eq_commonCount hs hh hroot h0] at this
    exact this h1 h2
  -- the Gram gadget
  have hG : FlatMatrix (gram M c) := by
    have hp := flatMatrix_of_flat (hgram)
    refine (flatMatrix_smul_iff (T := gram M c) (pow_ne_zero h h0)).1 fun x y x' y' h1 h2 => ?_
    have := hp x y x' y'
    rw [pathValue_eq_gram hs hh2 hroot h0, pathValue_eq_gram hs hh2 hroot h0] at this
    exact this h1 h2
  have hsame : ∀ a a', (∃ v, M a v ≠ 0 ∧ M a' v ≠ 0) → ∀ v, (M a v ≠ 0 ↔ M a' v ≠ 0) :=
    fun a a' haa v => ⟨nbhd_mono_of_flat hS haa v,
      nbhd_mono_of_flat hS (let ⟨w, hw⟩ := haa; ⟨w, hw.2, hw.1⟩) v⟩
  -- the two shores `X = N(y₀)` and `Y = N(x₀)`
  have hXY : ∀ a, M y₀ a ≠ 0 → ∀ v, (M a v ≠ 0 ↔ M x₀ v ≠ 0) := fun a ha =>
    hsame a x₀ ⟨y₀, by rwa [hs], h0⟩
  have hYX : ∀ a, M x₀ a ≠ 0 → ∀ v, (M a v ≠ 0 ↔ M y₀ v ≠ 0) := fun a ha =>
    hsame a y₀ ⟨x₀, by rwa [hs], by rwa [hs]⟩
  have hcov : ∀ z, M y₀ z ≠ 0 ∨ M x₀ z ≠ 0 := by
    intro z
    obtain ⟨p⟩ := hconn.preconnected x₀ z
    refine mem_of_adj_closed (fun z => M y₀ z ≠ 0 ∨ M x₀ z ≠ 0) (fun a b hab hT => ?_) p
      (Or.inl (by rwa [hs]))
    rcases hT with ha | ha
    · exact Or.inr ((hXY a ha b).1 (hadj a b hab))
    · exact Or.inl ((hYX a ha b).1 (hadj a b hab))
  have hnz : ∀ a, ∃ v, M a v ≠ 0 := by
    intro a
    rcases hcov a with ha | ha
    · exact ⟨y₀, (hXY a ha y₀).2 h0⟩
    · exact ⟨x₀, (hYX a ha x₀).2 (by rwa [hs])⟩
  have hu : ∀ {x y}, M x y ≠ 0 → IsRootOfUnity (normalised M c x y) :=
    fun hxy => normalised_root hh hroot hxy
  by_cases hloop : ∃ z, M y₀ z ≠ 0 ∧ M x₀ z ≠ 0
  · -- a complete looped block
    obtain ⟨z, hzX, hzY⟩ := hloop
    have hall : ∀ w, M x₀ w ≠ 0 := by
      intro w
      rcases hcov w with hw | hw
      · exact (hYX z hzY w).2 hw |> (hXY z hzX w).1
      · exact hw
    have hfree : ∀ i j, M i j ≠ 0 := by
      intro i j
      rcases hcov i with hi | hi
      · exact (hXY i hi j).2 (hall j)
      · exact (hYX i hi j).2 ((hXY z hzX j).2 (hall j) |> (hYX z hzY j).1)
    refine Or.inl ⟨hfree, ?_⟩
    have e : (fun i j => M i j) = fun i j => c * normalised M c i j :=
      funext fun i => funext fun j => (mul_normalised h0 i j).symm
    rw [e]
    refine ordinaryLift_of_gram (fun i j => hu (hfree i j)) (normalised_symm hs c) (by omega)
      (fun i i' => ?_) c h0
    have hcard : ((Finset.univ.filter fun v => M i v ≠ 0).card : ℝ) = k := by
      rw [Finset.filter_true_of_mem fun v _ => hfree i v, Finset.card_univ, Fintype.card_fin]
    rw [← hcard]
    exact gram_zero_or_norm hh hroot h0 hG (hnz i) i'
  · -- a complete bipartite block
    simp only [not_exists, not_and] at hloop
    refine Or.inr ⟨fun z => decide (M x₀ z ≠ 0), ?_, ?_⟩
    · intro i j
      rcases hcov i with hi | hi
      · have hiY : ¬ M x₀ i ≠ 0 := hloop i hi
        rw [← not_iff_not, ← ne_eq, hXY i hi j]
        rcases hcov j with hj | hj
        · simp [hiY, hloop j hj]
        · simp [hiY, hj]
      · have hiX : ¬ M y₀ i ≠ 0 := fun hX => hloop i hX hi
        rw [← not_iff_not, ← ne_eq, hYX i hi j]
        rcases hcov j with hj | hj
        · simp [hi, hj, hloop j hj]
        · simp only [ne_eq, decide_not, hi, hj, decide_false, Bool.not_false]
          exact ⟨fun h' => absurd h' (fun hX => hloop j hX hj), fun h' => absurd h' (by simp)⟩
    · intro l r eL eR
      have hX : ∀ v, M y₀ v ≠ 0 ↔ ¬ M x₀ v ≠ 0 := fun v =>
        ⟨fun hv hY => hloop v hv hY, fun hv => (hcov v).resolve_right hv⟩
      have hXi : ∀ x, M y₀ (eL x) ≠ 0 := fun x =>
        (hX _).2 (of_decide_eq_false (eL x).2)
      have hYj : ∀ y, M x₀ (eR y) ≠ 0 := fun y => of_decide_eq_true (eR y).2
      have e : (fun x y => M (eL x) (eR y)) = fun x y => c * normalised M c (eL x) (eR y) :=
        funext fun x => funext fun y => (mul_normalised h0 _ _).symm
      rw [e]
      have hx₀ : decide (M x₀ x₀ ≠ 0) = false := decide_eq_false ((hX x₀).1 (by rwa [hs]))
      have hy₀ : decide (M x₀ y₀ ≠ 0) = true := decide_eq_true h0
      have hl : 0 < l := Nat.pos_of_ne_zero fun hl0 => by
        subst hl0
        exact (eL.symm ⟨x₀, hx₀⟩).elim0
      have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
        subst hr0
        exact (eR.symm ⟨y₀, hy₀⟩).elim0
      refine periodicLift_of_gram (B := fun x y => normalised M c (eL x) (eR y))
        (fun x y => hu ((hXY _ (hXi x) _).2 (hYj y))) hl hr (fun i i' => ?_) (fun j j' => ?_) c h0
      · have hsum : ∑ j, normalised M c (eL i) (eR j) * (starRingEnd ℂ)
          (normalised M c (eL i') (eR j))
            = gram M c (eL i) (eL i') := by
          rw [sum_shore eR (fun v => normalised M c (eL i) v * (starRingEnd ℂ)
            (normalised M c (eL i') v))
            (fun v hv => ?_)]
          · rfl
          · have h1 : normalised M c (eL i) v ≠ 0 := left_ne_zero_of_mul hv
            rw [ne_eq, normalised_eq_zero_iff h0] at h1
            exact decide_eq_true ((hXY _ (hXi i) v).1 h1)
        have hcard : ((Finset.univ.filter fun v => M (eL i) v ≠ 0).card : ℝ) = r := by
          rw [Finset.filter_congr (q := fun v => decide (M x₀ v ≠ 0) = true)
            (fun v _ => by rw [hXY _ (hXi i) v, decide_eq_true_iff]), card_shore eR]
        rw [hsum, ← hcard]
        exact gram_zero_or_norm hh hroot h0 hG (hnz _) _
      · have hsum : ∑ i, normalised M c (eL i) (eR j) * (starRingEnd ℂ)
          (normalised M c (eL i) (eR j'))
            = gram M c (eR j) (eR j') := by
          simp only [normalised_symm hs c (eL _)]
          rw [sum_shore eL (fun v => normalised M c (eR j) v * (starRingEnd ℂ)
            (normalised M c (eR j') v))
            (fun v hv => ?_)]
          · rfl
          · have h1 : normalised M c (eR j) v ≠ 0 := left_ne_zero_of_mul hv
            rw [ne_eq, normalised_eq_zero_iff h0] at h1
            exact decide_eq_false ((hX v).1 ((hYX _ (hYj j) v).1 h1))
        have hcard : ((Finset.univ.filter fun v => M (eR j) v ≠ 0).card : ℝ) = l := by
          rw [Finset.filter_congr (q := fun v => decide (M x₀ v ≠ 0) = false)
            (fun v _ => by rw [hYX _ (hYj j) v, hX v, decide_eq_false_iff_not]), card_shore eL]
        rw [hsum, ← hcard]
        exact gram_zero_or_norm hh hroot h0 hG (hnz _) _


/-- The normal form from Lemma 3.4: torsion of the edge gives a common even multiple `l ≥ 2`
of the orders of the quotients of the nonzero entries, and the paths of two bundles of `1` and
`l - 1` and of `l` and `l` edges are among the paths of two bundles of any lengths. -/
theorem normalFormLemma_of_fourGadgets : NormalFormLemma := by
  intro k M hsymm hk hconn hflat hpath
  have hs : ∀ i j, M i j = M j i := fun i j => hsymm.apply j i
  have hadj : ∀ a b, (supportGraph M).Adj a b → M a b ≠ 0 := by
    intro a b hab
    rw [supportGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · exact h
    · rwa [hs]
  obtain ⟨x₀, y₀, h0⟩ : ∃ x₀ y₀, M x₀ y₀ ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    obtain ⟨p⟩ := hconn.preconnected a b
    have hb := mem_of_adj_closed (fun v => v = a)
      (fun u w huw _ => absurd (hcon u w) (hadj u w huw)) p rfl
    have : (1 : ℕ) = 0 := congrArg Fin.val hb
    omega
  obtain ⟨h, hh, hev, hroot⟩ := (flatMatrix_of_flat hflat).exists_common_order h0
  have hh2 : 2 ≤ h := by
    obtain ⟨m, rfl⟩ := hev
    omega
  refine fourGadgets_oneMultiple M hsymm hk hconn hflat h hh2 (fun i j i' j' hij hij' => ?_)
    (hpath 1 (h - 1) one_pos (by omega)) (hpath h h hh hh)
  rw [orderOf_dvd_iff_pow_eq_one]
  have e : M i j / M i' j' = (M i j / M x₀ y₀) / (M i' j' / M x₀ y₀) := by
    field_simp
  rw [e, div_pow, hroot i j hij, hroot i' j' hij', div_one]

end SymPlGH.Paper.FiniteType
