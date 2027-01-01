module

public import SymPlGH.Paper.FiniteType.FlatGadgets
public import SymPlGH.FiniteType.OrdinaryConnect

/-!
# Finite type at one and two terminals; the moment test

Let `D` have finite type.

* Every gadget of `D` with one terminal has a torsion value, in the
  nonbipartite kind (`ordinary_oneTerminal_torsion`) and in the bipartite
  kind on either side (`sorted_oneTerminal_torsion`); in the nonbipartite
  kind every gadget with two terminals has a torsion value
  (`ordinary_twoTerminal_torsion`). Thickening: `k` copies of a gadget with
  one terminal, side by side and with their terminals identified, or `k`
  copies of a gadget with two terminals in `k` strips between the two
  terminals, have the value `F^{∘k}`; finitely many lines of these powers
  make `F` torsion (`hasTorsionRatios_of_finite_powerRays`).
* In the nonbipartite kind, for each degree `d` the nonzero moments
  `μ_a(d) = ∑_{x in class a} θ_x^d` of a presentation differ by roots of
  unity (`ordinary_moments_torsion`). A new vertex joined to a terminal by
  `d` equality paths, their conjugate edges at the terminal, gives at a
  colour `x` of class `a` the value `κ^d θ_x^{(ℓ-1)d} μ_a(d)`, `κ ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OpeningTorsion

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped Classical

section Ordinary

variable {C K : Type} [Fintype C] [Field K]

/-- Pointwise products of one-terminal ordered graph values are ordered graph
values over the same labels: the two gadgets side by side, their terminals
identified. -/
theorem mul_mem_orderedBoundaryGraphValues_one (tables : Set (Matrix C C K))
    {f g : (Fin 1 → C) → K} (hf : f ∈ orderedBoundaryGraphValues tables 1)
    (hg : g ∈ orderedBoundaryGraphValues tables 1) :
    (fun x => f x * g x) ∈ orderedBoundaryGraphValues tables 1 := by
  have h1 : juxtaposeBoundaryTensors f g ∈ orderedBoundaryGraphValues tables (0 + (1 + 1)) :=
    juxtaposeBoundaryTensors_actual tables hf hg
  have h2 := copyGatherTensor_actual (a := 0) (b := 1) tables h1
  convert h2 using 1
  funext x
  simp only [juxtaposeBoundaryTensors]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- Positive pointwise powers of a one-terminal ordered graph value. -/
theorem pow_mem_orderedBoundaryGraphValues_one (tables : Set (Matrix C C K))
    {f : (Fin 1 → C) → K} (hf : f ∈ orderedBoundaryGraphValues tables 1) :
    ∀ j : ℕ, (fun x => f x ^ (j + 1)) ∈ orderedBoundaryGraphValues tables 1
  | 0 => by simpa using hf
  | j + 1 => by
    have := mul_mem_orderedBoundaryGraphValues_one tables
      (pow_mem_orderedBoundaryGraphValues_one tables hf j) hf
    simpa only [← pow_succ] using this

/-- **Finite type gives torsion at one terminal, nonbipartite kind.** -/
theorem ordinary_oneTerminal_torsion (M : Matrix C C K) (hM : OrdinaryFRT M) :
    ∀ f ∈ ordinaryMarkedTensors M 1, HasTorsionRatios f := by
  intro f hf
  apply hasTorsionRatios_of_finite_powerRays
  apply ((ordinaryFRT_iff_distinct M).mp hM 1).subset
  rintro r ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨_, pow_mem_orderedBoundaryGraphValues_one _ hf j, rfl⟩

/-- **Finite type gives torsion at two terminals, nonbipartite kind.** -/
theorem ordinary_twoTerminal_torsion (M : Matrix C C K) (hM : OrdinaryFRT M) :
    ∀ f ∈ ordinaryMarkedTensors M 2, HasTorsionRatios f := by
  intro f hf
  apply hasTorsionRatios_of_finite_powerRays
  apply ((ordinaryFRT_iff_distinct M).mp hM 2).subset
  rintro r ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨_, pow_mem_orderedBoundaryGraphValues_two _ hf j, rfl⟩

end Ordinary

section Sorted

variable {L R K : Type} [Fintype L] [Fintype R] [Field K]

/-- Sorted tensors with every terminal on the side `s`. -/
abbrev sideTensors (B : Matrix L R K) (s : Fin 2) (n : ℕ) : Set ((Fin n → L ⊕ R) → K) :=
  sortedMarkedTensors B (fun _ : Fin n => s)

theorem sideTensors_portMap (B : Matrix L R K) (s : Fin 2) {n m : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (G' : MultiGraph (Fin m ⊕ V) E)
    (hG' : Nonempty (OrderedBoundaryDrawing G')) (π : Fin n → Fin m) (hπ : Function.Surjective π)
    (hsrc : ∀ e, G'.src e = Sum.map π id (G.src e))
    (hdst : ∀ e, G'.dst e = Sum.map π id (G.dst e)) (sort : V → Fin 2) :
    (fun y => typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
      (Sum.elim (fun _ => s) sort) (y ∘ π)) ∈ sideTensors B s m :=
  ⟨V, E, inferInstance, inferInstance, G', hG', sort,
    funext fun y => (typedBoundaryGraphValue_portMap G G' π hπ hsrc hdst
      (fun _ => doubleTable B) shoreOf (fun _ => s) sort y).symm⟩

theorem sideTensors_gather (B : Matrix L R K) (s : Fin 2) {a b : ℕ}
    {f : (Fin (a + (b + 1)) → L ⊕ R) → K} (hf : f ∈ sideTensors B s (a + (b + 1))) :
    (fun pins : Fin (a + 1) → L ⊕ R => f (copyGatherPins (b := b) pins)) ∈
      sideTensors B s (a + 1) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  let π : Fin (a + (b + 1)) → Fin (a + 1) := Fin.addCases (Fin.castAdd 1) (fun _ => Fin.last a)
  have hmap (v : Fin (a + (b + 1)) ⊕ V) : copyGatherVertex v = Sum.map π id v := by
    rcases v with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [copyGatherVertex_kept, Sum.map_inl, π, Fin.addCases_left]
      · simp only [copyGatherVertex_merged, Sum.map_inl, π, Fin.addCases_right]
    · rfl
  have hπ : Function.Surjective π := by
    intro k
    refine Fin.lastCases ⟨Fin.natAdd a 0, by simp [π]⟩ (fun j => ⟨Fin.castAdd (b + 1) j, ?_⟩) k
    simp only [π, Fin.addCases_left]
    rfl
  have hpins (pins : Fin (a + 1) → L ⊕ R) : copyGatherPins (b := b) pins = pins ∘ π := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [copyGatherPins, π]
    · simp [copyGatherPins, π]
  have := sideTensors_portMap B s G (copyGatherGraph G) ⟨D.gatherCopyTail⟩ π hπ
    (fun e => hmap _) (fun e => hmap _) sort
  simpa only [hpins] using this

/-- Two pieces with all terminals on the side `s`, side by side, the second
read in reverse. -/
theorem sideTensors_juxtaposeRev (B : Matrix L R K) (s : Fin 2) {a c : ℕ}
    {f : (Fin a → L ⊕ R) → K} {g : (Fin c → L ⊕ R) → K} (hf : f ∈ sideTensors B s a)
    (hg : g ∈ sideTensors B s c) :
    (fun pins : Fin (a + c) → L ⊕ R =>
      f (fun i => pins (Fin.castAdd c i)) * g (fun j => pins (Fin.natAdd a j.rev))) ∈
        sideTensors B s (a + c) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sG, rfl⟩ := hf
  obtain ⟨W, F, _, _, H, ⟨T⟩, sH, rfl⟩ := hg
  let Ls := Sum.elim (fun _ : Fin (a + 0) => s) sG ∘ splitBoundaryVertexEquiv
  let Rs := Sum.elim (fun _ : Fin (c + 0) => s) sH ∘ splitBoundaryVertexEquiv
  let S := boundarySeamGraph (splitBoundaryGraph (a := a) (b := 0) G)
    (splitBoundaryGraph (a := c) (b := 0) H)
  have hsort : boundarySeamSort Ls Rs =
      Sum.elim (fun _ => s) (fun v => boundarySeamSort Ls Rs (.inr v)) := by
    funext u
    rcases u with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [boundarySeamSort, Ls, Fin.addCases_left, Function.comp_apply]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
      · simp only [boundarySeamSort, Rs, Fin.addCases_right, Function.comp_apply]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
    · rfl
  refine ⟨Fin 0 ⊕ (V ⊕ W), E ⊕ F, inferInstance, inferInstance, S,
    ⟨SplitBoundaryDrawing.joinOrderedSeam D T⟩, fun v => boundarySeamSort Ls Rs (.inr v), ?_⟩
  funext pins
  let x (i : Fin a) := pins (Fin.castAdd c i)
  let y (j : Fin c) := pins (Fin.natAdd a j.rev)
  have order : Fin.append x (y ∘ Fin.rev) = pins := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply, x, y, Fin.rev_rev]
  have read := typedBoundaryGraphValue_boundarySeam_all Ls Rs
    (splitBoundaryGraph (a := a) (b := 0) G) (splitBoundaryGraph (a := c) (b := 0) H)
    (fun _ => doubleTable B) (fun _ => doubleTable B) shoreOf (fun j => Fin.elim0 j) x y
  rw [order, hsort] at read
  have labels : (Sum.elim (fun _ : E => doubleTable B) (fun _ : F => doubleTable B)) =
      fun _ => doubleTable B := funext fun e => by rcases e with e | e <;> rfl
  rw [labels] at read
  rw [read, Fintype.sum_unique, splitTypedSeamValue_splitBoundaryGraph,
    splitTypedSeamValue_splitBoundaryGraph]
  congr 1 <;> congr 1 <;> funext i <;> rw [Fin.append_right_nil _ _ rfl] <;> rfl

/-- Pointwise products of one-terminal values on the side `s`. -/
theorem sideTensors_mul_one (B : Matrix L R K) (s : Fin 2) {f g : (Fin 1 → L ⊕ R) → K}
    (hf : f ∈ sideTensors B s 1) (hg : g ∈ sideTensors B s 1) :
    (fun x => f x * g x) ∈ sideTensors B s 1 := by
  have h1 := sideTensors_juxtaposeRev (a := 1) (c := 1) B s hf hg
  have h2 := sideTensors_gather (a := 0) (b := 1) B s h1
  convert h2 using 1
  funext x
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem sideTensors_pow_one (B : Matrix L R K) (s : Fin 2) {f : (Fin 1 → L ⊕ R) → K}
    (hf : f ∈ sideTensors B s 1) : ∀ j : ℕ, (fun x => f x ^ (j + 1)) ∈ sideTensors B s 1
  | 0 => by simpa using hf
  | j + 1 => by
    have := sideTensors_mul_one B s (sideTensors_pow_one B s hf j) hf
    simpa only [← pow_succ] using this

/-- **Finite type gives torsion at one terminal, bipartite kind**, the
terminal on either side. -/
theorem sorted_oneTerminal_torsion (B : Matrix L R K) (hB : SortedFRT B) (s : Fin 2) :
    ∀ f ∈ sortedMarkedTensors B (fun _ : Fin 1 => s), HasTorsionRatios f := by
  intro f hf
  apply hasTorsionRatios_of_finite_powerRays
  apply ((sortedFRT_iff_distinct B).mp hB 1 (fun _ => s)).subset
  rintro r ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨_, sideTensors_pow_one B s hf j, rfl⟩

end Sorted

section Moments

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The moment** `μ_a(d)` of a presentation: the `d`-th power sum of the
phases of the twins of the class `a`. -/
def moment (a : Fin L.order) (d : ℕ) : ℂ :=
  ∑ x, if L.rowClass x = a then L.rowPhase x ^ d else 0

/-- The gadget of the moment test: a new vertex joined to the second terminal
by `d` equality paths, each with one edge at the new vertex and `ℓ - 1` at the
terminal; the first terminal is isolated. -/
def momentGad (h d : ℕ) : Gad := (Gad.edges 0).series ((pathGad h).rep (d - 1))

theorem momentGad_value {d : ℕ} (hd : 0 < d) (y x : Fin q) :
    ι ((momentGad L.period d).sig M y x) =
      (L.scale ^ L.period * (L.colSize * L.order : ℂ)) ^ d *
        (L.rowPhase x ^ (L.period - 1)) ^ d * moment L (L.rowClass x) d := by
  simp only [momentGad, Gad.sig_series, Gad.sig_edges, pow_zero, one_mul, Gad.sig_rep,
    Nat.sub_add_cancel hd, map_sum, map_pow]
  have hp : ∀ x', (pathGad L.period).sig M x' x = ∑ m, M x' m * M m x ^ (L.period - 1) := by
    intro x'
    simp only [pathGad, Gad.sig_series, Gad.sig_edges, pow_one]
  simp only [hp, L.path_value, moment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases h : L.rowClass x' = L.rowClass x
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_pow hd.ne', mul_zero]

/-- **The moment test.** If an ordinary sheet has finite type, then for each
degree `d` the nonzero moments `μ_a(d)` of a presentation differ by roots of
unity. -/
theorem ordinary_moments_torsion (hM : OrdinaryFRT M) (d : ℕ) :
    HasTorsionRatios fun a => moment L a d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hc : ∀ a, moment L a 0 = L.rowSize := by
      intro a
      simp only [moment, pow_zero]
      rw [Finset.sum_boole]
      have h := L.row_card a
      rw [Fintype.card_subtype] at h
      exact_mod_cast h
    intro a b _ _
    show IsOfFinOrder (moment L a 0 / moment L b 0)
    rw [hc, hc, div_self (by exact_mod_cast L.rowSize_pos.ne')]
    exact IsOfFinOrder.one
  have ht := SymPlGH.Paper.FiniteType.hasTorsionRatios_map
    (SymPlGH.Paper.FiniteType.hasTorsionRatios_sig_of_ordinaryFRT M hM (momentGad L.period d)) ι
  have hp := L.period_pos
  set κ : ℂ := L.scale ^ L.period * (L.colSize * L.order : ℂ)
  have hκ : κ ≠ 0 := by
    have h1 : (L.colSize : ℂ) ≠ 0 := by exact_mod_cast L.colSize_pos.ne'
    have h2 : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    exact mul_ne_zero (pow_ne_zero _ L.scale_ne_zero) (mul_ne_zero h1 h2)
  have rep : ∀ a : Fin L.order, ∃ x, L.rowClass x = a := by
    intro a
    have hc : 0 < Fintype.card {x // L.rowClass x = a} := (L.row_card a) ▸ L.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp hc
    exact ⟨x, hx⟩
  intro a b ha hb
  obtain ⟨x, rfl⟩ := rep a
  obtain ⟨y, rfl⟩ := rep b
  set w : ℂ := (L.rowPhase x ^ (L.period - 1)) ^ d
  set w' : ℂ := (L.rowPhase y ^ (L.period - 1)) ^ d
  have hw : w ^ L.period = 1 := by
    simp only [w, ← pow_mul]
    rw [show (L.period - 1) * d * L.period = L.period * ((L.period - 1) * d) by ring, pow_mul,
      L.rowPhase_torsion', one_pow]
  have hw' : w' ^ L.period = 1 := by
    simp only [w', ← pow_mul]
    rw [show (L.period - 1) * d * L.period = L.period * ((L.period - 1) * d) by ring, pow_mul,
      L.rowPhase_torsion', one_pow]
  have hw0 : w ≠ 0 := ne_zero_of_torsion hp hw
  have hw0' : w' ≠ 0 := ne_zero_of_torsion hp hw'
  have hvx := momentGad_value L hd x x
  have hvy := momentGad_value L hd x y
  have hfx : ι ((momentGad L.period d).sig M x x) ≠ 0 := by
    rw [hvx]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) hw0) ha
  have hfy : ι ((momentGad L.period d).sig M x y) ≠ 0 := by
    rw [hvy]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) hw0') hb
  have hr := ht (x, x) (x, y) hfx hfy
  simp only [hvx, hvy] at hr
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hr
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * L.period, Nat.mul_pos hn hp, ?_⟩
  have e : moment L (L.rowClass x) d / moment L (L.rowClass y) d =
      (κ ^ d * w * moment L (L.rowClass x) d / (κ ^ d * w' * moment L (L.rowClass y) d)) *
        (w' / w) := by
    field_simp
  rw [e, mul_pow, pow_mul, hpow, one_pow, one_mul, div_pow, pow_mul', pow_mul', hw, hw']
  simp

end Moments

end SymPlGH.Paper.OpeningTorsion
