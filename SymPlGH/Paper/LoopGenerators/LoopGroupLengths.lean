module

public import SymPlGH.Decision.Loops.Nbound
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

noncomputable section

/-!
# Section 44.6: two loops commute with a count, small coefficients, and loops with trivial image

A loop graph (`LoopGraph`) with `LoopGraph.Checks` is a graph of jumps whose list of relations is a set of
relations containing (G1) to (G3); `LoopGraph.StepLe b b N u v` says that `v` is obtained from `u` by at most `N`
steps, `LoopGraph.SpanTree g b` is a spanning tree of the part reached from the base vertex `b`.

* `cm`, `nrl`, `co`, `Lplus`, `der`: the functions `cm(s,t)`, `n_rl`, `co(L)`, `L⁺` and `der(L)` of Section 44.6,
  with `k = n_num`, `ℓ = ℓ_cut` and `a = k²`; they are the library's `loopCost`, `relBound`, `coefN`, and
  `relCost`/`Nbound` (`cm_eq_loopCost`, `relBound_eq_nrl`, `coefN_eq_co`, `Nbound_eq_der`).
* `LoopGraph.twoLoops_commute`: Lemma 44.5.
* `small_coefficients`, `small_coefficients_real`: Lemma 44.6.
* `LoopGraph.LoopGroup`: the loop group at a vertex, the loops there modulo derivations, with concatenation.
* `LoopGraph.SpanTree.NT`, `ct`, `rowLattice`: the arrows outside the tree in the part reached from the base
  vertex, the count `ct(μ) ∈ ℤ^{n_ret}` and the lattice `𝔩` of the rows.
* `LoopGraph.SpanTree.trivial_iff_ct_mem`, `LoopGraph.SpanTree.loopGroupEquiv`, `LoopGraph.SpanTree.loopGroup_iso`:
  Lemma 44.7(a); `LoopGraph.SpanTree.trivial_le_der`: Lemma 44.7(b).
-/

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

/-! ### The functions of Section 44.6 -/

/-- The number of steps `cm(s,t) = 1602 (s + t) + 3200 s t + 10` of Lemma 44.5. -/
def cm (s t : ℕ) : ℕ := 1602 * (s + t) + 3200 * s * t + 10

/-- `n_rl = (2a + 1)^(ℓ + 1)` with `a = k²`: a bound on the number of relations. -/
def nrl (k ℓ : ℕ) : ℕ := (2 * k ^ 2 + 1) ^ (ℓ + 1)

/-- `co(L) = ℓ^a (1 + L + n_rl ℓ^(a+1))` with `a = k²`: the bound on the coefficients. -/
def co (k ℓ L : ℕ) : ℕ := ℓ ^ (k ^ 2) * (1 + L + nrl k ℓ * ℓ ^ (k ^ 2 + 1))

/-- `L⁺ = L + n_rl co(L) (2k + ℓ)`: the length of a loop after relations have been inserted. -/
def Lplus (k ℓ L : ℕ) : ℕ := L + nrl k ℓ * co k ℓ L * (2 * k + ℓ)

/-- `der(L) = n_rl co(L) (k + 1) + k L⁺ + L⁺ (cm(2k L⁺, 2k) + 2k)`: the length of a derivation of a loop of
length `L` with trivial image. -/
def der (k ℓ L : ℕ) : ℕ :=
  nrl k ℓ * co k ℓ L * (k + 1) + k * Lplus k ℓ L + Lplus k ℓ L * (cm (2 * k * Lplus k ℓ L) (2 * k) + 2 * k)

theorem cm_eq_loopCost (s t : ℕ) : cm s t = LoopGraph.loopCost s t := rfl

theorem relBound_eq_nrl (k ℓ : ℕ) : LoopGraph.relBound k ℓ = nrl k ℓ := by
  unfold LoopGraph.relBound nrl; ring

theorem coefN_eq_co (k ℓ L : ℕ) : LoopGraph.coefN (LoopGraph.relBound k ℓ) (k * k) ℓ L = co k ℓ L := by
  unfold LoopGraph.coefN co
  rw [relBound_eq_nrl, ← sq, pow_succ]
  ring

/-- **The function `der` is the library's `Nbound`**, for a positive cutoff. -/
theorem Nbound_eq_der {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (L : ℕ) : LoopGraph.Nbound k ℓ L = der k ℓ L := by
  unfold LoopGraph.Nbound LoopGraph.SpanTree.relCost LoopGraph.SpanTree.cancelCost LoopGraph.SpanTree.cancelStep
  rw [max_eq_left hℓ, coefN_eq_co, relBound_eq_nrl]
  rfl

/-! ### Lemma 44.6 -/

/-- **Lemma 44.6 (small coefficients).** Let `N` integer vectors `v i` with `E` entries be given, the absolute
values of the entries of each having a sum at most `ℓ ≥ 1`, and let `u` be an integer combination of them. Then
`u = ∑ x_i v_i` with integers `x_i` of absolute value at most `ℓ^E (1 + ‖u‖ + N ℓ^(E+1))`, where `‖u‖` is the
sum of the absolute values of the entries of `u`. -/
theorem small_coefficients {N E : ℕ} (v : Fin N → Fin E → ℤ) {ℓ : ℤ} (hℓ : 1 ≤ ℓ)
    (hv : ∀ i, ∑ j, |v i j| ≤ ℓ) {u : Fin E → ℤ} (hu : ∃ y : Fin N → ℤ, u = ∑ i, y i • v i) :
    ∃ x : Fin N → ℤ, u = ∑ i, x i • v i ∧
      ∀ i, |x i| ≤ ℓ ^ E * (1 + ∑ j, |u j| + N * ℓ ^ (E + 1)) := by
  obtain ⟨y, rfl⟩ := hu
  obtain ⟨x, hx, hb⟩ := exists_small_coeffs v hℓ hv y
  refine ⟨x, funext fun j => ?_, fun i => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (hx j).symm
  · have e : ∀ j, (∑ i, y i • v i) j = ∑ i, y i * v i j := fun j => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [e]
    have := hb i
    unfold coefB at this
    rwa [pow_succ, ← mul_assoc]

/-- **Lemma 44.6 for a real bound `ℓ ≥ 1`.** -/
theorem small_coefficients_real {N E : ℕ} (v : Fin N → Fin E → ℤ) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hv : ∀ i, ((∑ j, |v i j| : ℤ) : ℝ) ≤ ℓ) {u : Fin E → ℤ} (hu : ∃ y : Fin N → ℤ, u = ∑ i, y i • v i) :
    ∃ x : Fin N → ℤ, u = ∑ i, x i • v i ∧
      ∀ i, ((|x i| : ℤ) : ℝ) ≤ ℓ ^ E * (1 + ((∑ j, |u j| : ℤ) : ℝ) + N * ℓ ^ (E + 1)) := by
  set m : ℤ := ⌊ℓ⌋ with hm
  have hm1 : 1 ≤ m := Int.le_floor.2 (by simpa using hℓ)
  have hmℓ : (m : ℝ) ≤ ℓ := Int.floor_le ℓ
  have hv' : ∀ i, ∑ j, |v i j| ≤ m := fun i => Int.le_floor.2 (hv i)
  obtain ⟨x, hx, hb⟩ := small_coefficients v hm1 hv' hu
  refine ⟨x, hx, fun i => ?_⟩
  have h1 : ((|x i| : ℤ) : ℝ) ≤ ((m ^ E * (1 + ∑ j, |u j| + N * m ^ (E + 1)) : ℤ) : ℝ) := by
    exact_mod_cast hb i
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) ≤ m by omega)
  have hu0 : (0 : ℝ) ≤ ((∑ j, |u j| : ℤ) : ℝ) := by
    exact_mod_cast Finset.sum_nonneg fun j _ => abs_nonneg (u j)
  push_cast at h1 hu0 ⊢
  refine h1.trans ?_
  gcongr

namespace LoopGraph

variable {g : LoopGraph}

/-! ### Lemma 44.5 -/

/-- **Lemma 44.5 (two loops commute, with a count).** For a graph of jumps with a set of relations that contains
(G1) to (G3), and any two loops `μ` and `τ` at one vertex, the loop `τ μ` is obtained from `μ τ` by at most
`cm(|μ|, |τ|)` steps. -/
theorem twoLoops_commute (hc : g.Checks) {b : Fin g.nv} {μ τ : List g.Letter} (hμ : g.Path b b μ)
    (hτ : g.Path b b τ) : g.StepLe b b (cm μ.length τ.length) (μ ++ τ) (τ ++ μ) :=
  StepLe.comm hc hμ hτ

/-! ### The loop group -/

/-- Two loops at `b` are equal in the loop group when a derivation leads from one to the other. -/
def loopSetoid (g : LoopGraph) (b : Fin g.nv) : Setoid {w : List g.Letter // g.Path b b w} where
  r w w' := ∃ N, g.StepIn b b N w.1 w'.1
  iseqv := ⟨fun w => ⟨0, StepIn.refl w.2⟩, fun ⟨N, h⟩ => ⟨N, h.symm⟩, fun ⟨N, h⟩ ⟨M, h'⟩ => ⟨N + M, h.trans h'⟩⟩

/-- **The loop group at a vertex `b`**: the loops at `b`, two loops being equal if a derivation leads from one
to the other; the product is the concatenation. -/
def LoopGroup (g : LoopGraph) (b : Fin g.nv) : Type := Quotient (loopSetoid g b)

namespace LoopGroup

variable {b : Fin g.nv}

/-- The class of a loop. -/
def mk (w : List g.Letter) (hw : g.Path b b w) : LoopGroup g b := Quotient.mk (loopSetoid g b) ⟨w, hw⟩

theorem inv_congr {w w' : List g.Letter} (hw : g.Path b b w) (hw' : g.Path b b w') {N : ℕ}
    (h : g.StepIn b b N w w') : ∃ M, g.StepIn b b M (g.inv w) (g.inv w') := by
  have h1 : g.StepLe b b w'.length (g.inv w) (g.inv w ++ (w' ++ g.inv w')) := by
    have := ((StepLe.mul_inv w' hw').symm).context (Path.inv hw) (Path.nil b)
    simpa using this
  have h2 : g.StepLe b b N (g.inv w ++ (w' ++ g.inv w')) (g.inv w ++ (w ++ g.inv w')) := by
    have := (h.le.symm).context (Path.inv hw) (Path.inv hw')
    simpa [List.append_assoc] using this
  have h3 : g.StepLe b b w.length (g.inv w ++ (w ++ g.inv w')) (g.inv w') := by
    have := (StepLe.inv_mul w hw).context (Path.nil b) (Path.inv hw')
    simpa [List.append_assoc] using this
  obtain ⟨M, -, hM⟩ := (h1.trans h2).trans h3
  exact ⟨M, hM⟩

instance : Mul (LoopGroup g b) :=
  ⟨Quotient.map₂ (fun w w' => ⟨w.1 ++ w'.1, Path.append w.2 w'.2⟩) (fun _ _ h _ _ h' => by
    obtain ⟨N, h⟩ := h
    obtain ⟨M, h'⟩ := h'
    obtain ⟨K, -, hK⟩ := StepLe.append h.le h'.le
    exact ⟨K, hK⟩)⟩

instance : One (LoopGroup g b) := ⟨mk [] (Path.nil b)⟩

instance : Inv (LoopGroup g b) :=
  ⟨Quotient.map (fun w => ⟨g.inv w.1, Path.inv w.2⟩) (fun w w' h => by
    obtain ⟨N, h⟩ := h
    exact inv_congr w.2 w'.2 h)⟩

theorem mk_mul (w w' : List g.Letter) (hw : g.Path b b w) (hw' : g.Path b b w') :
    mk w hw * mk w' hw' = mk (w ++ w') (Path.append hw hw') := rfl

theorem mk_inv (w : List g.Letter) (hw : g.Path b b w) : (mk w hw)⁻¹ = mk (g.inv w) (Path.inv hw) := rfl

theorem one_def : (1 : LoopGroup g b) = mk [] (Path.nil b) := rfl

theorem mk_eq_mk {w w' : List g.Letter} (hw : g.Path b b w) (hw' : g.Path b b w') :
    mk w hw = mk w' hw' ↔ ∃ N, g.StepIn b b N w w' := Quotient.eq (r := loopSetoid g b)

theorem ind {p : LoopGroup g b → Prop} (h : ∀ w (hw : g.Path b b w), p (mk w hw)) (x : LoopGroup g b) : p x :=
  Quotient.inductionOn x fun w => h w.1 w.2

instance : Group (LoopGroup g b) where
  mul_assoc x y z := by
    induction x using ind with | h u hu =>
    induction y using ind with | h v hv =>
    induction z using ind with | h w hw =>
    simp only [mk_mul, List.append_assoc]
  one_mul x := by
    induction x using ind with | h u hu =>
    rw [one_def, mk_mul]; rfl
  mul_one x := by
    induction x using ind with | h u hu =>
    rw [one_def, mk_mul]
    exact congrArg (Quotient.mk _) (Subtype.ext (List.append_nil u))
  inv_mul_cancel x := by
    induction x using ind with | h u hu =>
    rw [mk_inv, mk_mul, one_def, mk_eq_mk]
    exact ⟨u.length, StepIn.inv_mul u hu⟩

end LoopGroup

/-! ### Counts and the lattice of the rows -/

namespace SpanTree

variable {b : Fin g.nv} (T : SpanTree g b)

/-- The arrows outside the tree in the part reached from the base vertex: `(x, c)` is the arrow of the jump into
the place `c` at the vertex `x`. Their number is `n_ret`. -/
abbrev NT : Type := {e : Fin g.nv × g.Pos // e.1 ∈ T.R ∧ ¬ T.IsTree e}

noncomputable instance : Fintype T.NT := by
  classical
  unfold NT
  infer_instance

noncomputable instance : DecidableEq T.NT := Classical.decEq _

/-- **The count** `ct(μ) ∈ ℤ^{n_ret}`: at each arrow outside the tree, the number of its occurrences in `μ` less
the number of occurrences of its inverse. -/
def ct (w : List g.Letter) : T.NT → ℤ := fun e => cntE e.1 w

/-- **The lattice `𝔩` of the rows**: generated by the counts of the relations at the vertices of the part reached
from the base vertex. -/
def rowLattice : AddSubgroup (T.NT → ℤ) :=
  AddSubgroup.closure {v | ∃ r ∈ g.rels, ∃ x ∈ T.R, g.Path x x r ∧ v = T.ct r}

/-- `n_ret ≤ a`: there are at most `k²` arrows outside the tree. -/
theorem card_NT_le (hc : g.Checks) {k : ℕ} (hk : g.nv ≤ k) : Fintype.card T.NT ≤ k ^ 2 := by
  classical
  have h1 : Fintype.card T.NT ≤ Fintype.card (Fin g.nv × g.Pos) :=
    Fintype.card_le_of_injective (fun e : T.NT => e.1) fun _ _ h => Subtype.ext h
  rw [card_edge] at h1
  have h2 := Nat.mul_le_mul hk ((card_pos_le hc).trans hk)
  rw [sq]; omega

theorem ct_append (u v : List g.Letter) : T.ct (u ++ v) = T.ct u + T.ct v := by
  funext e; simp [ct, cntE_append]

theorem ct_nil : T.ct [] = 0 := by funext e; simp [ct]

theorem cnt_eq_ct (w : List g.Letter) (e : T.NT) : T.cnt w e.1 = T.ct w e := by
  unfold cnt ct; rw [ite_eq_right e.2.2]

theorem fst_mem_of_path {s y : Fin g.nv} {w : List g.Letter} (h : g.Path s y w) (hs : s ∈ T.R) :
    ∀ a ∈ w, a.1 ∈ T.R := by
  intro a ha
  have h1 := T.src_mem h hs a ha
  obtain ⟨x, c, σ⟩ := a
  cases σ
  · have := T.closed _ h1
    simpa [tgt] using this
  · simpa [src] using h1

theorem cntE_eq_zero {s y : Fin g.nv} {w : List g.Letter} (h : g.Path s y w) (hs : s ∈ T.R)
    {e : Fin g.nv × g.Pos} (he : e.1 ∉ T.R) : cntE e w = 0 := by
  unfold cntE
  rw [List.map_congr_left (g := fun _ => (0 : ℤ)) (fun a ha => by
    have : edgeOf a ≠ e := fun h' => he (by rw [← h']; exact T.fst_mem_of_path h hs a ha)
    simp [this])]
  simp

open Classical in
/-- The extension by zero of a vector on the arrows outside the tree. -/
noncomputable def ext (u : T.NT → ℤ) (e : Fin g.nv × g.Pos) : ℤ :=
  if h : e.1 ∈ T.R ∧ ¬ T.IsTree e then u ⟨e, h⟩ else 0

theorem ext_ct_of_path {s y : Fin g.nv} {w : List g.Letter} (h : g.Path s y w) (hs : s ∈ T.R)
    (e : Fin g.nv × g.Pos) : T.ext (T.ct w) e = T.cnt w e := by
  unfold ext
  split_ifs with he
  · rw [← T.cnt_eq_ct w ⟨e, he⟩]
  · unfold cnt
    split_ifs with ht
    · rfl
    · have : e.1 ∉ T.R := fun h' => he ⟨h', ht⟩
      rw [T.cntE_eq_zero h hs this]

theorem InL_ext_of_mem {u : T.NT → ℤ} (hu : u ∈ T.rowLattice) : T.InL (T.ext u) := by
  induction hu using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨r, hr, x, hx, hp, rfl⟩ := hv
    refine (InL.row T hr ⟨x, hx, hp⟩).congr fun e => ?_
    rw [T.ext_ct_of_path hp hx]
  | zero => exact (InL.zero T).congr fun e => by unfold ext; split_ifs <;> rfl
  | add v v' _ _ h h' =>
    refine (h.add h').congr fun e => ?_
    unfold ext; split_ifs <;> simp
  | neg v _ h =>
    refine h.neg.congr fun e => ?_
    unfold ext; split_ifs <;> simp

theorem mem_of_InL {v : Fin g.nv × g.Pos → ℤ} (hv : T.InL v) : (fun e : T.NT => v e.1) ∈ T.rowLattice := by
  classical
  obtain ⟨c, hc⟩ := hv
  have : (fun e : T.NT => v e.1) = ∑ i, c i • fun e : T.NT => T.row (g.rels.dedup.get i) e.1 := by
    funext e; simp [hc, Finset.sum_apply]
  rw [this]
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
  unfold row
  by_cases hR : T.Reach (g.rels.dedup.get i)
  · obtain ⟨x, hx, hp⟩ := hR
    refine AddSubgroup.subset_closure ⟨_, List.mem_dedup.1 (List.get_mem _ _), x, hx, hp, ?_⟩
    funext e
    rw [ite_eq_left ⟨x, hx, hp⟩, T.cnt_eq_ct]
  · simp only [hR, ite_false]
    exact AddSubgroup.zero_mem _

/-- The count of a loop at the base vertex lies in `𝔩` exactly when its count vector of the library does. -/
theorem InL_cnt_iff {w : List g.Letter} (hw : g.Path b b w) : T.InL (T.cnt w) ↔ T.ct w ∈ T.rowLattice := by
  constructor
  · intro h
    have := T.mem_of_InL h
    simpa only [T.cnt_eq_ct] using this
  · intro h
    exact (T.InL_ext_of_mem h).congr fun e => T.ext_ct_of_path hw T.b_mem e

/-! ### Lemma 44.7 -/

/-- **Lemma 44.7(a), first half.** A loop at the base vertex is brought to the empty word by a derivation iff its
count lies in the lattice `𝔩` of the rows. -/
theorem trivial_iff_ct_mem (hc : g.Checks) {w : List g.Letter} (hw : g.Path b b w) :
    (∃ N, g.StepIn b b N w []) ↔ T.ct w ∈ T.rowLattice := by
  rw [T.trivial_iff hc hw, T.InL_cnt_iff hw]

theorem ct_inv (w : List g.Letter) : T.ct (g.inv w) = -T.ct w := by
  funext e; simp [ct, cntE_inv]

/-- The count as a homomorphism of the loop group into `ℤ^{n_ret}/𝔩`. -/
noncomputable def ctHom (hc : g.Checks) : LoopGroup g b →* Multiplicative ((T.NT → ℤ) ⧸ T.rowLattice) where
  toFun := Quotient.lift (fun w => Multiplicative.ofAdd (QuotientAddGroup.mk (T.ct w.1) : (T.NT → ℤ) ⧸ T.rowLattice))
    (fun w w' h => by
      obtain ⟨N, h⟩ := h
      simp only [EmbeddingLike.apply_eq_iff_eq]
      rw [QuotientAddGroup.eq]
      have h1 := T.mem_of_InL (InL.step_in T hc h)
      have e : (fun e : T.NT => T.cnt w'.1 e.1 - T.cnt w.1 e.1) = -T.ct w.1 + T.ct w'.1 := by
        funext e; simp only [T.cnt_eq_ct, Pi.add_apply, Pi.neg_apply]; ring
      rwa [e] at h1)
  map_one' := by
    rw [LoopGroup.one_def]
    show Multiplicative.ofAdd (QuotientAddGroup.mk (T.ct []) : (T.NT → ℤ) ⧸ T.rowLattice) = 1
    rw [T.ct_nil]; rfl
  map_mul' x y := by
    induction x using LoopGroup.ind with | h u hu =>
    induction y using LoopGroup.ind with | h v hv =>
    rw [LoopGroup.mk_mul]
    show Multiplicative.ofAdd (QuotientAddGroup.mk (T.ct (u ++ v)) : (T.NT → ℤ) ⧸ T.rowLattice) = _
    rw [T.ct_append]; rfl

theorem ctHom_mk (hc : g.Checks) (w : List g.Letter) (hw : g.Path b b w) :
    T.ctHom hc (LoopGroup.mk w hw) = Multiplicative.ofAdd (QuotientAddGroup.mk (T.ct w)) := rfl

theorem ctHom_injective (hc : g.Checks) : Function.Injective (T.ctHom hc) := by
  intro x y hxy
  induction x using LoopGroup.ind with | h u hu =>
  induction y using LoopGroup.ind with | h v hv =>
  rw [ctHom_mk, ctHom_mk, EmbeddingLike.apply_eq_iff_eq, QuotientAddGroup.eq] at hxy
  have hz : g.Path b b (u ++ g.inv v) := Path.append hu (Path.inv hv)
  have hm : T.ct (u ++ g.inv v) ∈ T.rowLattice := by
    have := T.rowLattice.neg_mem hxy
    rw [T.ct_append, T.ct_inv]
    convert this using 1
    abel
  obtain ⟨N, hN⟩ := (T.trivial_iff_ct_mem hc hz).2 hm
  rw [LoopGroup.mk_eq_mk]
  -- `u ~ u v⁻¹ v ~ v`
  have h1 : g.StepLe b b v.length u (u ++ (g.inv v ++ v)) := by
    have := ((StepLe.inv_mul v hv).symm).context hu (Path.nil b)
    simpa using this
  have h2 : g.StepLe b b N (u ++ g.inv v ++ v) v := by
    have := hN.le.context (Path.nil b) hv
    simpa using this
  obtain ⟨M, -, hM⟩ := h1.trans (by simpa [List.append_assoc] using h2)
  exact ⟨M, hM⟩

/-- The return of the arrow `(x, c)`, a loop at the base vertex. -/
def retArrow (e : T.NT) : List g.Letter := T.ret (e.1.1, e.1.2, true)

theorem path_retArrow (e : T.NT) : g.Path b b (T.retArrow e) := T.path_ret (by simpa [src] using e.2.1)

/-- The count of the return of an arrow outside the tree is the unit vector at that arrow. -/
theorem ct_retArrow (e : T.NT) : T.ct (T.retArrow e) = fun e' => if e = e' then 1 else 0 := by
  funext e'
  rw [← T.cnt_eq_ct, retArrow, T.cnt_ret (by simpa [src] using e.2.1), T.cnt_eq_ct]
  simp only [ct, cntE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, edgeOf, sgn,
    ite_true]
  by_cases h : e = e'
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    exact h (Subtype.ext h')

theorem ctHom_surjective (hc : g.Checks) : Function.Surjective (T.ctHom hc) := by
  classical
  let S : AddSubgroup (T.NT → ℤ) :=
    { carrier := {u | ∃ x, T.ctHom hc x = Multiplicative.ofAdd (QuotientAddGroup.mk u)}
      add_mem' := by
        rintro u u' ⟨x, hx⟩ ⟨x', hx'⟩
        exact ⟨x * x', by rw [map_mul, hx, hx']; rfl⟩
      zero_mem' := ⟨1, by rw [map_one]; rfl⟩
      neg_mem' := by
        rintro u ⟨x, hx⟩
        exact ⟨x⁻¹, by rw [map_inv, hx]; rfl⟩ }
  have hS : ∀ u, u ∈ S := by
    intro u
    rw [pi_eq_sum_univ u]
    refine AddSubgroup.sum_mem _ fun e _ => AddSubgroup.zsmul_mem _ ?_ _
    exact ⟨LoopGroup.mk _ (T.path_retArrow e), by rw [ctHom_mk, T.ct_retArrow]⟩
  intro y
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
  obtain ⟨x, hx⟩ := hS u
  exact ⟨x, by rw [hx, hu]; rfl⟩

/-- **The isomorphism of Lemma 44.7(a)**: the count induces an isomorphism of the loop group at the base vertex
onto `ℤ^{n_ret}/𝔩`. -/
noncomputable def loopGroupEquiv (hc : g.Checks) : LoopGroup g b ≃* Multiplicative ((T.NT → ℤ) ⧸ T.rowLattice) :=
  MulEquiv.ofBijective (T.ctHom hc) ⟨T.ctHom_injective hc, T.ctHom_surjective hc⟩

theorem loopGroupEquiv_mk (hc : g.Checks) (w : List g.Letter) (hw : g.Path b b w) :
    T.loopGroupEquiv hc (LoopGroup.mk w hw) = Multiplicative.ofAdd (QuotientAddGroup.mk (T.ct w)) := rfl

/-- **Lemma 44.7(a) (loops with trivial image).** For a graph of jumps with a set of relations that contains (G1)
to (G3), a base vertex `b` and a spanning tree of the part reached from it: a loop at `b` is brought to the empty
word by a derivation iff its count lies in the lattice `𝔩` of the rows, and the count induces an isomorphism of the
loop group at `b` onto `ℤ^{n_ret}/𝔩`, where `n_ret` is the number of arrows outside the tree in that part. -/
theorem loopGroup_iso (hc : g.Checks) :
    (∀ w : List g.Letter, g.Path b b w → ((∃ N, g.StepIn b b N w []) ↔ T.ct w ∈ T.rowLattice)) ∧
    ∃ φ : LoopGroup g b ≃* Multiplicative ((T.NT → ℤ) ⧸ T.rowLattice),
      ∀ (w : List g.Letter) (hw : g.Path b b w),
        φ (LoopGroup.mk w hw) = Multiplicative.ofAdd (QuotientAddGroup.mk (T.ct w)) :=
  ⟨fun _ hw => T.trivial_iff_ct_mem hc hw, T.loopGroupEquiv hc, T.loopGroupEquiv_mk hc⟩

/-- **Lemma 44.7(b).** For a graph of jumps with at most `k` vertices and a set of relations of length at most
`ℓ ≥ 1` that contains (G1) to (G3), a loop of length `L` at the base vertex whose count lies in `𝔩` is brought to
the empty word by at most `der(L)` steps. -/
theorem trivial_le_der (hc : g.Checks) {k ℓ : ℕ} (hk : g.nv ≤ k) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) {w : List g.Letter} (hw : g.Path b b w) (hin : T.ct w ∈ T.rowLattice) :
    g.StepLe b b (der k ℓ w.length) w [] := by
  rw [← Nbound_eq_der hℓ1]
  exact StepLe.nbound T hc hk hℓ hw ((T.InL_cnt_iff hw).2 hin)

end SpanTree

end LoopGraph

end SymPlGH.Decision.Loops
