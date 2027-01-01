module

public import SymPlGH.Paper.Walk.Invariant

/-!
# The walk on the plane map: the start

The zigzag of the gadget is `ThreadWalk.tauP`, `w ↦ α (σ⁻¹ (α (σ w)))`;
its iterates from `d₀` are the entering darts of the walk as long as no
step changes the map. `nRet G` is the number of transitions of the zigzag
from `d₀` to the first of `d₀`, `d₂` after it; these transitions form the
future of the walk at the start.

Before the first step the future contains a transition that is not a pass
(`exists_nonpass`): otherwise every column vertex at `x₁` would have one
edge, the darts of `x₁` and of these column vertices would form a component
of the map, and the gadget would not be connected.

`start_runInv`: the invariant of the walk holds at the start, with the
vertex labels of the gadget, one trunk per column vertex, and the future
`tauPath T d₀ (nRet G)`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Source SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf xOf nd StageHyp)
open SymPlGH.Hardness.Sorted.ThreadWalk (pairs zOf weight expandAll ins newRow newO tauP tauPath)
open SymPlGH.Hardness.Sorted.ThreadParts (newK newSg newVc newRowIdx edgeOf)

variable (G : Gadget)

/-! ### The return of the zigzag -/

theorem exists_return : ∃ i, 1 ≤ i ∧ ((tauP G.T ^ i) G.d0 = G.d0 ∨ (tauP G.T ^ i) G.d0 = G.d2) :=
  ⟨Fintype.card (Equiv.Perm G.D), Fintype.card_pos, .inl (by rw [pow_card_eq_one]; rfl)⟩

open Classical in
/-- The number of transitions of the zigzag from `d₀` to the first of `d₀`,
`d₂` after it. -/
def nRet : ℕ := Nat.find (exists_return G)

theorem one_le_nRet : 1 ≤ nRet G := by
  classical
  exact (Nat.find_spec (exists_return G)).1

theorem nRet_spec : (tauP G.T ^ nRet G) G.d0 = G.d0 ∨ (tauP G.T ^ nRet G) G.d0 = G.d2 := by
  classical
  exact (Nat.find_spec (exists_return G)).2

theorem nRet_min {i : ℕ} (h1 : 1 ≤ i) (h2 : i < nRet G) :
    (tauP G.T ^ i) G.d0 ≠ G.d0 ∧ (tauP G.T ^ i) G.d0 ≠ G.d2 := by
  classical
  have := Nat.find_min (exists_return G) h2
  push Not at this
  exact this h1

/-! ### A step before the return -/

theorem sameCycle_pow (σ : Equiv.Perm G.D) (i : ℕ) (z : G.D) : σ.SameCycle ((σ ^ i) z) z :=
  ⟨-(i : ℤ), by rw [zpow_neg, zpow_natCast]; simp⟩

theorem pow_succ_apply' {γ : Type} (σ : Equiv.Perm γ) (k : ℕ) (z : γ) : σ ((σ ^ k) z) = (σ ^ (k + 1)) z := by
  rw [pow_succ', Equiv.Perm.mul_apply]

/-- **Before the first step, the future contains a transition that is not a
pass.** -/
theorem exists_nonpass :
    ∃ p ∈ pairs (G.d0 :: tauPath G.T G.d0 (nRet G)), G.T.right p.2 ≠ zOf G.T p.1 := by
  by_contra hall
  push Not at hall
  set n := nRet G with hn
  have hn1 : 1 ≤ n := one_le_nRet G
  set τ := tauP G.T
  set σ := G.T.left
  -- the transitions from `d₀`
  have hpair : ∀ i < n, ((τ ^ i) G.d0, (τ ^ (i + 1)) G.d0) ∈ pairs (G.d0 :: tauPath G.T G.d0 n) := by
    intro i hi
    have key : ∀ m, ∀ i < m, ((τ ^ i) G.d0, (τ ^ (i + 1)) G.d0) ∈
        pairs (G.d0 :: tauPath G.T G.d0 m) := by
      intro m
      induction m with
      | zero => intro i hi; omega
      | succ m ih =>
        intro i hi
        have e : G.d0 :: tauPath G.T G.d0 (m + 1) =
            (G.d0 :: tauPath G.T G.d0 m) ++ [(τ ^ (m + 1)) G.d0] := by
          simp [tauPath, List.range_succ, τ]
        rw [e]
        rcases Nat.lt_or_ge i m with h | h
        · obtain ⟨l, hl⟩ : ∃ l, G.d0 :: tauPath G.T G.d0 m = l ++ [(τ ^ m) G.d0] := by
            cases m with
            | zero => exact ⟨[], by simp [tauPath]⟩
            | succ m => exact ⟨G.d0 :: tauPath G.T G.d0 m, by simp [tauPath, List.range_succ, τ]⟩
          rw [hl, List.append_assoc, List.singleton_append, ThreadWalk.pairs_append, ← hl]
          exact List.mem_append_left _ (ih i h)
        · have him : i = m := by omega
          subst him
          obtain ⟨l, hl⟩ : ∃ l, G.d0 :: tauPath G.T G.d0 i = l ++ [(τ ^ i) G.d0] := by
            cases i with
            | zero => exact ⟨[], by simp [tauPath]⟩
            | succ m => exact ⟨G.d0 :: tauPath G.T G.d0 m, by simp [tauPath, List.range_succ, τ]⟩
          rw [hl, List.append_assoc, List.singleton_append, ThreadWalk.pairs_append]
          exact List.mem_append_right _ (by simp)
    exact key n i hi
  -- every transition is a pass
  have hstep : ∀ i < n, (τ ^ (i + 1)) G.d0 = σ ((τ ^ i) G.d0) ∧
      σ (G.T.right (σ ((τ ^ i) G.d0))) = G.T.right (σ ((τ ^ i) G.d0)) := by
    intro i hi
    have h1 := hall _ (hpair i hi)
    simp only at h1
    have htr : ThreadWalk.Trans G.T ((τ ^ i) G.d0) ((τ ^ (i + 1)) G.d0) := by
      rw [pow_succ', Equiv.Perm.mul_apply]; exact ThreadWalk.trans_tauP G.inv _
    have h2 : (τ ^ (i + 1)) G.d0 = σ ((τ ^ i) G.d0) := by
      have := congrArg G.T.right h1
      rw [G.inv, show zOf G.T ((τ ^ i) G.d0) = G.T.right (σ ((τ ^ i) G.d0)) from rfl, G.inv] at this
      exact this
    refine ⟨h2, ?_⟩
    have := htr
    unfold ThreadWalk.Trans at this
    rw [h1] at this
    exact this
  have hpow : ∀ i ≤ n, (τ ^ i) G.d0 = (σ ^ i) G.d0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [(hstep i (by omega)).1, ih (by omega), pow_succ', Equiv.Perm.mul_apply]
  have hret : (σ ^ n) G.d0 = G.d0 := by
    rcases nRet_spec G with h | h
    · rw [← hpow n le_rfl]; exact h
    · exfalso; apply G.hx
      rw [hpow n le_rfl] at h
      rw [← h]; exact (sameCycle_pow G σ n G.d0).symm
  have hfix : ∀ i < n, σ (G.T.right ((σ ^ i) G.d0)) = G.T.right ((σ ^ i) G.d0) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have := (hstep (n - 1) (by omega)).2
      rw [hpow (n - 1) (by omega), pow_succ_apply', show n - 1 + 1 = n by omega, hret] at this
      simpa using this
    · have := (hstep (i - 1) (by omega)).2
      rw [hpow (i - 1) (by omega), pow_succ_apply', show i - 1 + 1 = i by omega] at this
      exact this
  -- the component of `x₁`
  let S : G.D → Prop := fun z => (∃ i < n, z = (σ ^ i) G.d0) ∨ (∃ i < n, z = G.T.right ((σ ^ i) G.d0))
  have hσ : ∀ z, S z → S (σ z) := by
    rintro z (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · left
      rcases Nat.lt_or_ge (i + 1) n with h | h
      · exact ⟨i + 1, h, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
      · refine ⟨0, by omega, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show i + 1 = n by omega, hret]; rfl
    · right; exact ⟨i, hi, hfix i hi⟩
  have hσi : ∀ z, S z → S (σ.symm z) := by
    rintro z (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · left
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        refine ⟨n - 1, by omega, ?_⟩
        rw [Equiv.symm_apply_eq, ← Equiv.Perm.mul_apply, ← pow_succ', show n - 1 + 1 = n by omega,
          hret]; rfl
      · refine ⟨i - 1, by omega, ?_⟩
        rw [Equiv.symm_apply_eq, ← Equiv.Perm.mul_apply, ← pow_succ', show i - 1 + 1 = i by omega]
    · right; refine ⟨i, hi, ?_⟩
      rw [Equiv.symm_apply_eq]; exact (hfix i hi).symm
  have hα : ∀ z, S z → S (G.T.right z) := by
    rintro z (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · right; exact ⟨i, hi, rfl⟩
    · left; exact ⟨i, hi, G.inv _⟩
  have hconn : ∀ a b, G.T.Connected a b → (S a ↔ S b) := by
    intro a b h
    induction h with
    | rel x y hxy =>
      rcases hxy with hxy | hxy
      · have e : σ x = y := hxy
        subst e
        exact ⟨hσ x, fun h => by simpa using hσi _ h⟩
      · have e : G.T.right x = y := hxy
        subst e
        exact ⟨hα x, fun h => by simpa [G.inv x] using hα _ h⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hS2 : S G.d2 := (hconn _ _ (G.conn G.d0 G.d2)).mp (.inl ⟨0, by omega, rfl⟩)
  rcases hS2 with ⟨i, _, e⟩ | ⟨i, _, e⟩
  · exact G.hx (e ▸ (sameCycle_pow G σ i G.d0).symm)
  · have h1 := G.hd2
    rw [e, G.hbip] at h1
    have h2 : G.row ((σ ^ i) G.d0) = true := by
      have := ThreadWalk.row_of_sameCycle G.hrow (sameCycle_pow G σ i G.d0)
      rw [this]; exact G.hd0
    rw [h2] at h1; exact Bool.noConfusion h1

/-! ### The bookkeeping at the start -/

open Classical in
/-- The vertex labels of the gadget: the index of the cycle of the rotation. -/
def vlab (z : G.D) : ℕ :=
  (Fintype.equivFin (Quotient (Equiv.Perm.SameCycle.setoid G.T.left)) (Quotient.mk _ z) : ℕ)

open Classical in
/-- The number of vertices of the gadget. -/
def nV : ℕ := Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid G.T.left))

theorem vlab_lt (z : G.D) : vlab G z < nV G := by
  classical
  unfold vlab nV; exact Fin.isLt _

theorem vlab_eq_iff (a b : G.D) : G.T.left.SameCycle a b ↔ vlab G a = vlab G b := by
  classical
  unfold vlab
  rw [Fin.val_inj, (Fintype.equivFin _).injective.eq_iff]
  exact (Quotient.eq (r := Equiv.Perm.SameCycle.setoid G.T.left)).symm

open Classical in
/-- The darts of the vertex of a dart. -/
def vdarts (z : G.D) : List G.D := (Finset.univ.filter fun y => vlab G y = vlab G z).toList

open Classical in
/-- One trunk for every column vertex of the gadget, with the edges of its darts. -/
def trunks : List (G.D × Thread.Part Unit ℕ) :=
  ((Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid G.T.left))).toList.filter
    fun q => G.row q.out = false).map fun q =>
      (q.out, .trunk (vlab G q.out) (fun _ => 0) ((vdarts G q.out).map (edgeOf G.T (vlab G) G.sg)))

theorem start_parts :
    ThreadParts.PInv G.T G.row (id : G.D → G.D) (vlab G) (nV G) (fun _ => true) G.sg (vlab G) (trunks G)
      G.d0 (tauPath G.T G.d0 (nRet G)) := by
  classical
  have mem_tr : ∀ q ∈ trunks G, ∃ c : Quotient (Equiv.Perm.SameCycle.setoid G.T.left),
      G.row c.out = false ∧
      q = (c.out, .trunk (vlab G c.out) (fun _ => 0) ((vdarts G c.out).map (edgeOf G.T (vlab G) G.sg))) := by
    intro q hq
    unfold trunks at hq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    exact ⟨c, by simpa using (List.mem_filter.mp hc).2, rfl⟩
  refine ⟨vlab_eq_iff G, vlab_lt G, fun _ => rfl, fun z _ => G.hbip z, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨c, hc, rfl⟩ := mem_tr q hq
    exact hc
  · unfold trunks
    rw [List.pairwise_map]
    refine ((Finset.nodup_toList _).filter _).imp ?_
    intro a b hab e
    apply hab
    have := (vlab_eq_iff G a.out b.out).mpr e
    rw [← Quotient.out_eq a, ← Quotient.out_eq b]
    exact Quotient.sound this
  · intro z _ hz
    let c : Quotient (Equiv.Perm.SameCycle.setoid G.T.left) := Quotient.mk _ z
    have hcz : G.T.left.SameCycle c.out z := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid G.T.left) z
    refine ⟨(c.out, .trunk (vlab G c.out) (fun _ => 0) ((vdarts G c.out).map (edgeOf G.T (vlab G) G.sg))),
      ?_, (vlab_eq_iff G _ _).mp hcz⟩
    unfold trunks
    refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩, rfl⟩
    have := ThreadWalk.row_of_sameCycle G.hrow hcz
    simpa [this] using hz
  · intro q hq
    obtain ⟨c, _, rfl⟩ := mem_tr q hq
    refine ⟨vdarts G c.out, Finset.nodup_toList _, fun z => ?_, List.Perm.refl _⟩
    simp [vdarts]
  · intro _ _ _ z z' _ _ _ _ e; exact e
  · intro q hq col fz e₁ e₂ e₃ e₄ he
    obtain ⟨c, _, rfl⟩ := mem_tr q hq
    simp at he
  · intro p _ q hq ⟨col, fz, e₁, e₂, e₃, e₄, he⟩
    obtain ⟨c, _, rfl⟩ := mem_tr q hq
    simp at he

/-- **The invariant of the walk at the start.** -/
theorem start_runInv :
    RunInv (start G) (nV G) (vlab G G.d0)
      (vlab G ((G.d0 :: tauPath G.T G.d0 (nRet G)).getLast (List.cons_ne_nil _ _))) (nV G)
      (vlab G) (vlab G) (trunks G) (tauPath G.T G.d0 (nRet G)) (fun _ => (trunks G).map Prod.snd)
      (fun _ => (0, true)) (fun _ => (0, true)) [] := by
  have hn1 := one_le_nRet G
  have I0 : ThreadWalk.Inv G.T G.row (id : G.D → G.D) none G.d0 (tauPath G.T G.d0 (nRet G)) :=
    ThreadWalk.inv_start G.T G.plane G.inv G.fix G.row G.hrow G.hbip id Function.injective_id G.hd0
      fun i hi hin => (nRet_min G hi hin).1
  have hlast := ThreadStart.getLast_tauPath G.T G.d0 hn1
  refine ⟨⟨I0, start_parts G, fun z _ => ((vlab_eq_iff G _ _).mp (sameCycle_pow G _ 1 z)),
    fun z _ => .inl (vlab_lt G z), fun _ h => absurd h (by simp [start]), fun _ => ⟨rfl, rfl⟩,
    fun h => absurd h (by simp [start]), fun h => absurd h (by simp [start]), rfl,
    fun k hk => absurd hk (by simp [start]), rfl, fun k h1 h2 => absurd h2 (by simp [start]),
    fun k hk => absurd hk (by simp [start]), vlab_lt G _⟩, ?_, ?_, fun _ => exists_nonpass G,
    fun h => absurd h (by simp [start]), ?_, List.nodup_nil, fun u hu _ => absurd hu List.not_mem_nil,
    fun _ => List.not_mem_nil, fun _ h => by simp [start] at h, rfl, fun z _ h => by simp [start] at h,
    fun a ha => by simp at ha, fun u hu => absurd hu List.not_mem_nil, List.not_mem_nil,
    ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 (by simp [start])⟩,
    fun h => absurd h (by simp [start]), ⟨G.hd0, G.hd2⟩⟩
  · show (G.d0 :: tauPath G.T G.d0 (nRet G)).getLast (List.cons_ne_nil _ _) = G.d0 ∨
      (G.d0 :: tauPath G.T G.d0 (nRet G)).getLast (List.cons_ne_nil _ _) = G.d2
    rw [hlast]; exact nRet_spec G
  · intro u hu
    have hu' : u ∈ (G.d0 :: tauPath G.T G.d0 (nRet G)).dropLast := RunInv.dropLast_sub hu
    rcases ThreadStart.mem_dropLast_tauPath G.T G.d0 hu' with rfl | ⟨i, hi1, hin, rfl⟩
    · exact absurd hu I0.head
    · exact nRet_min G hi1 hin
  · intro _
    refine ⟨Equiv.Perm.SameCycle.refl _ _, by simp [start], by simp [start], rfl, rfl, rfl, G.hx⟩

end SymPlGH.Paper.Walk
