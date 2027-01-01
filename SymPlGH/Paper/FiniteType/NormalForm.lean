module

public import SymPlGH.Paper.FiniteType.NormalFormStatement
public import SymPlGH.Paper.FiniteType.NormalFormBlock

/-!
# The Normal form lemma

Proof of `NormalFormLemma`. Write `M = c M'` with `c` a nonzero entry and the
nonzero entries of `M'` roots of unity of a common even order `h` (flatness of
the single edge). Then `h` parallel edges give `c^h S` with `S` the support
matrix, and the path of two such bundles has value `c^{2h} S²`, whose entries
count common neighbours: flatness makes all degrees equal to one number and
makes two neighbourhoods equal or disjoint. With a connected support this
gives a complete looped block or a complete bipartite block. The path of one
edge and `h - 1` parallel edges has value `c^h M' M'*`: flatness makes two
rows of `M'` proportional or orthogonal, and the block is a periodic lift by
`periodicLift_of_gram` and `ordinaryLift_of_gram`.
-/

@[expose] public section

namespace SymPlGH.Paper.FiniteType

open Matrix Complex SymPlGH.Assembly

theorem flatMatrix_of_flat {n : Type*} {A : Matrix n n ℂ} (h : Flat A) : FlatMatrix A := by
  intro x y x' y' h1 h2
  exact isOfFinOrder_iff_pow_eq_one.1 (h (x, y) (x', y') h1 h2)

/-- A set of vertices closed under adjacency contains every vertex reachable from it. -/
theorem mem_of_adj_closed {V : Type*} {G : SimpleGraph V} (T : V → Prop)
    (hT : ∀ a b, G.Adj a b → T a → T b) {u v : V} (p : G.Walk u v) (hu : T u) : T v := by
  induction p with
  | nil => exact hu
  | cons h _ ih => exact ih (hT _ _ h hu)

variable {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}

/-- The number of common neighbours of two colours in the support. -/
noncomputable def commonCount (M : Matrix (Fin k) (Fin k) ℂ) (x y : Fin k) : ℕ :=
  (Finset.univ.filter fun v => M x v ≠ 0 ∧ M y v ≠ 0).card

/-- The bundle of `h` parallel edges is `c^h` times the support. -/
theorem pow_eq_ite {c : ℂ} {h : ℕ} (hh : 0 < h) (hM : ∀ x y, M x y ≠ 0 → (M x y / c) ^ h = 1)
    (hc : c ≠ 0) (x y : Fin k) : M x y ^ h = if M x y ≠ 0 then c ^ h else 0 := by
  split_ifs with hxy
  · have := hM x y hxy
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hc)] at this
    exact this
  · rw [ne_eq, not_not] at hxy
    rw [hxy, zero_pow hh.ne']

/-- The path of two bundles of `h` parallel edges counts common neighbours. -/
theorem pathValue_eq_commonCount (hs : ∀ i j, M i j = M j i) {c : ℂ} {h : ℕ} (hh : 0 < h)
    (hM : ∀ x y, M x y ≠ 0 → (M x y / c) ^ h = 1) (hc : c ≠ 0) (x y : Fin k) :
    pathValue M h h x y = (c ^ h * c ^ h) * (commonCount M x y : ℂ) := by
  simp only [pathValue, Matrix.of_apply]
  rw [Finset.sum_congr rfl (g := fun v => if (M x v ≠ 0 ∧ M y v ≠ 0) then c ^ h * c ^ h else 0)
    (fun v _ => by
      rw [pow_eq_ite hh hM hc, hs v y, pow_eq_ite hh hM hc]
      split_ifs <;> simp_all)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, commonCount, mul_comm]

/-- The normalised matrix `M' = M / c`. -/
noncomputable def normalised (M : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun x y => M x y / c

/-- The Gram matrix `M' M'*` of the normalised matrix. -/
noncomputable def gram (M : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun x y => ∑ v, normalised M c x v * (starRingEnd ℂ) (normalised M c y v)

theorem normalised_root {c : ℂ} {h : ℕ} (hh : 0 < h) (hM : ∀ x y, M x y ≠ 0 → (M x y / c) ^ h = 1)
    {x y : Fin k} (hxy : M x y ≠ 0) : IsRootOfUnity (normalised M c x y) :=
  ⟨h, hh, hM x y hxy⟩

/-- The bundle of `h - 1` parallel edges is `c^(h-1)` times the conjugate of `M'`. -/
theorem pow_pred_eq_conj {c : ℂ} {h : ℕ} (hh : 2 ≤ h) (hM : ∀ x y, M x y ≠ 0 → (M x y / c) ^ h = 1)
    (hc : c ≠ 0) (x y : Fin k) :
    M x y ^ (h - 1) = c ^ (h - 1) * (starRingEnd ℂ) (normalised M c x y) := by
  by_cases hxy : M x y = 0
  · rw [hxy, zero_pow (by omega)]
    simp [normalised, hxy]
  · have hu := normalised_root (by omega) hM hxy
    have hM' : M x y = c * normalised M c x y := by
      simp only [normalised, Matrix.of_apply]
      field_simp
    rw [hu.conj_eq_inv, hM', mul_pow]
    congr 1
    have h1 : normalised M c x y ^ (h - 1) * normalised M c x y = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      exact hM x y hxy
    exact eq_inv_of_mul_eq_one_left h1

/-- The path of one edge and `h - 1` parallel edges is `c^h` times the Gram matrix of `M'`. -/
theorem pathValue_eq_gram (hs : ∀ i j, M i j = M j i) {c : ℂ} {h : ℕ} (hh : 2 ≤ h)
    (hM : ∀ x y, M x y ≠ 0 → (M x y / c) ^ h = 1) (hc : c ≠ 0) (x y : Fin k) :
    pathValue M 1 (h - 1) x y = c ^ h * gram M c x y := by
  simp only [pathValue, gram, Matrix.of_apply, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hs v y, pow_pred_eq_conj hh hM hc]
  have hM' : M x v = c * normalised M c x v := by
    simp only [normalised, Matrix.of_apply]
    field_simp
  rw [hM']
  have : c ^ h = c * c ^ (h - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [this]
  ring

theorem normalised_eq_zero_iff {c : ℂ} (hc : c ≠ 0) (x y : Fin k) :
    normalised M c x y = 0 ↔ M x y = 0 := by
  simp [normalised, hc]

/-- The diagonal of the Gram matrix is the degree. -/
theorem gram_diag {c : ℂ} {h : ℕ} (hh : 0 < h) (hM : ∀ x y, M x y ≠ 0 → (M x y / c) ^ h = 1)
    (hc : c ≠ 0) (x : Fin k) :
    gram M c x x = (((Finset.univ.filter fun v => M x v ≠ 0).card : ℝ) : ℂ) := by
  simp only [gram, Matrix.of_apply]
  rw [Finset.sum_congr rfl (g := fun v => if M x v ≠ 0 then (1 : ℂ) else 0) (fun v _ => by
    split_ifs with hv
    · exact mul_conj_self_of_norm_eq_one (normalised_root hh hM hv).norm_eq_one
    · rw [ne_eq, not_not] at hv
      rw [(normalised_eq_zero_iff hc x v).2 hv, zero_mul])]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp

/-- Flatness of the common-neighbour counts: two colours with a common neighbour have the same
neighbourhood. -/
theorem nbhd_mono_of_flat (hS : FlatMatrix fun x y => (commonCount M x y : ℂ)) {a a' : Fin k}
    (h : ∃ v, M a v ≠ 0 ∧ M a' v ≠ 0) (v : Fin k) (hv : M a v ≠ 0) : M a' v ≠ 0 := by
  obtain ⟨w, hw⟩ := h
  have h1 : commonCount M a a' ≠ 0 := by
    rw [commonCount]
    exact (Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩).ne'
  have h2 : commonCount M a a ≠ 0 := by
    rw [commonCount]
    exact (Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw.1, hw.1⟩⟩).ne'
  have heq := hS.nat_eq (T := commonCount M) h1 h2
  have hsub : (Finset.univ.filter fun v => M a v ≠ 0 ∧ M a' v ≠ 0) ⊆
      (Finset.univ.filter fun v => M a v ≠ 0 ∧ M a v ≠ 0) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1, hz.2.1⟩
  have hset := Finset.eq_of_subset_of_card_le hsub (by rw [← commonCount, ← commonCount, heq])
  have hmem : v ∈ Finset.univ.filter fun v => M a v ≠ 0 ∧ M a v ≠ 0 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hv⟩
  rw [← hset, Finset.mem_filter] at hmem
  exact hmem.2.2

/-- Flatness of the Gram gadget: every Gram entry at a non-isolated colour is zero or has norm the
degree. -/
theorem gram_zero_or_norm {c : ℂ} {h : ℕ} (hh : 0 < h)
    (hM : ∀ x y, M x y ≠ 0 → (M x y / c) ^ h = 1) (hc : c ≠ 0) (hG : FlatMatrix (gram M c))
    {a : Fin k} (ha : ∃ v, M a v ≠ 0) (a' : Fin k) :
    gram M c a a' = 0 ∨ ‖gram M c a a'‖ = ((Finset.univ.filter fun v => M a v ≠ 0).card : ℝ) := by
  by_cases h0 : gram M c a a' = 0
  · exact Or.inl h0
  · obtain ⟨w, hw⟩ := ha
    have hpos : (0 : ℝ) < (Finset.univ.filter fun v => M a v ≠ 0).card := by
      exact_mod_cast Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩
    exact Or.inr (hG.norm_eq hpos (gram_diag hh hM hc a) h0)

/-- A sum over a numbering of one shore of a function supported on that shore. -/
theorem sum_shore {side : Fin k → Bool} {b : Bool} {n : ℕ} (e : Fin n ≃ {i // side i = b})
    (f : Fin k → ℂ) (hf : ∀ v, f v ≠ 0 → side v = b) : ∑ j, f (e j) = ∑ v, f v := by
  rw [Equiv.sum_comp e (fun w => f w.1)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun v => side v = b) (by simp) f]
  exact Finset.sum_filter_of_ne fun v _ hv => hf v hv

theorem card_shore {side : Fin k → Bool} {b : Bool} {n : ℕ} (e : Fin n ≃ {i // side i = b}) :
    (Finset.univ.filter fun v => side v = b).card = n := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]

theorem normalised_symm (hs : ∀ i j, M i j = M j i) (c : ℂ) (i j : Fin k) :
    normalised M c i j = normalised M c j i := by
  simp only [normalised, Matrix.of_apply, hs i j]

theorem mul_normalised {c : ℂ} (hc : c ≠ 0) (i j : Fin k) : c * normalised M c i j = M i j := by
  simp only [normalised, Matrix.of_apply]
  field_simp

/-- **Normal form lemma.** A symmetric complex matrix on at least two colours with connected
support, whose single edge and whose paths of two bundles of parallel edges have flat values, is
either a zero-free ordinary periodic lift or a complete bipartite block whose rectangular block is
a periodic lift. -/
theorem normalFormLemma : NormalFormLemma := by
  intro k M hsymm hk hconn hflat hpath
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
  obtain ⟨h, hh, hev, hroot⟩ := (flatMatrix_of_flat hflat).exists_common_order h0
  have hh2 : 2 ≤ h := by
    obtain ⟨m, rfl⟩ := hev
    omega
  -- the support from the path of two bundles of `h` edges
  have hS : FlatMatrix fun x y => (commonCount M x y : ℂ) := by
    have hp := flatMatrix_of_flat (hpath h h hh hh)
    have hC : c ^ h * c ^ h ≠ 0 := mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0)
    rw [← flatMatrix_smul_iff hC]
    intro x y x' y' h1 h2
    have := hp x y x' y'
    rw [pathValue_eq_commonCount hs hh hroot h0, pathValue_eq_commonCount hs hh hroot h0] at this
    exact this h1 h2
  -- the Gram gadget
  have hG : FlatMatrix (gram M c) := by
    have hp := flatMatrix_of_flat (hpath 1 (h - 1) one_pos (by omega))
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

end SymPlGH.Paper.FiniteType
