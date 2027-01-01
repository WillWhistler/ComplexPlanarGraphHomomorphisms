module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma44AdjacentFreeBasis

/-!
# Five-port rank-three affine free bases

Cai–Fu Lemma 4.5: with five nonconstant physical coordinates and
three free parameters, some cyclic triple of ports is a free basis.
The finite middle case is checked over `ZMod 2`; linear equivalences
transport the test to an arbitrary three-dimensional chart dual.
-/

@[expose] public section

namespace SymPlGH.Bridge

open Submodule

private def lemma45Det (a b c : Fin 3 → ZMod 2) : ZMod 2 :=
  Matrix.det (fun i j : Fin 3 => ![a, b, c] i j)

private def lemma45e0 : Fin 3 → ZMod 2 := Pi.single 0 1
private def lemma45e1 : Fin 3 → ZMod 2 := Pi.single 1 1
private def lemma45e2 : Fin 3 → ZMod 2 := Pi.single 2 1

set_option maxRecDepth 2048

/-- The only nontrivial case in the published five-port exchange:
ports 0,1,3 are a basis, while ports 2 and 4 lie in the 0,1 plane.
If both are nonzero, one of 1,2,3; 2,3,4; or 3,4,0 is a basis. -/
private theorem lemma45_normalizedMiddle
    (p q : Fin 3 → ZMod 2)
    (hp2 : p 2 = 0) (hq2 : q 2 = 0)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    lemma45Det lemma45e1 p lemma45e2 ≠ 0 ∨
      lemma45Det p lemma45e2 q ≠ 0 ∨
      lemma45Det lemma45e2 q lemma45e0 ≠ 0 := by
  exact (by decide : ∀ p q : Fin 3 → ZMod 2,
    p 2 = 0 → q 2 = 0 → p ≠ 0 → q ≠ 0 →
    lemma45Det lemma45e1 p lemma45e2 ≠ 0 ∨
      lemma45Det p lemma45e2 q ≠ 0 ∨
      lemma45Det lemma45e2 q lemma45e0 ≠ 0) p q hp2 hq2 hp hq

private theorem lemma45_independent_of_det
    {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (b : Module.Basis (Fin 3) (ZMod 2) W)
    (a c d : W)
    (hdet : lemma45Det (b.equivFun a) (b.equivFun c)
      (b.equivFun d) ≠ 0) :
    LinearIndependent (ZMod 2) ![a, c, d] := by
  have hm : LinearIndependent (ZMod 2)
      ![b.equivFun a, b.equivFun c, b.equivFun d] := by
    exact Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hfun : ![b.equivFun a, b.equivFun c, b.equivFun d] =
      b.equivFun ∘ ![a, c, d] := by
    funext i
    fin_cases i <;> rfl
  rw [hfun] at hm
  exact LinearIndependent.of_comp b.equivFun.toLinearMap hm

private theorem lemma45_middle_case
    {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (b : Module.Basis (Fin 3) (ZMod 2) W)
    (p q : W)
    (hp : p ∈ span (ZMod 2) ({b 0, b 1} : Set W))
    (hq : q ∈ span (ZMod 2) ({b 0, b 1} : Set W))
    (hpne : p ≠ 0) (hqne : q ≠ 0) :
    LinearIndependent (ZMod 2) ![b 1, p, b 2] ∨
      LinearIndependent (ZMod 2) ![p, b 2, q] ∨
      LinearIndependent (ZMod 2) ![b 2, q, b 0] := by
  classical
  let pcoord := b.equivFun p
  let qcoord := b.equivFun q
  have hp2 : pcoord 2 = 0 := by
    obtain ⟨a, c, heq⟩ := Submodule.mem_span_pair.mp hp
    change (b.equivFun p) 2 = 0
    rw [← heq]
    simp [map_add, map_smul]
  have hq2 : qcoord 2 = 0 := by
    obtain ⟨a, c, heq⟩ := Submodule.mem_span_pair.mp hq
    change (b.equivFun q) 2 = 0
    rw [← heq]
    simp [map_add, map_smul]
  have hpcoord : pcoord ≠ 0 := by
    intro hz
    exact hpne (b.equivFun.injective (by simpa [pcoord] using hz))
  have hqcoord : qcoord ≠ 0 := by
    intro hz
    exact hqne (b.equivFun.injective (by simpa [qcoord] using hz))
  have hbase (i : Fin 3) : b.equivFun (b i) = Pi.single i 1 := by
    funext j
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rcases lemma45_normalizedMiddle pcoord qcoord hp2 hq2 hpcoord hqcoord with
    hfirst | hmiddle | hlast
  · left
    apply lemma45_independent_of_det b
    simpa [pcoord, lemma45e1, lemma45e2, hbase] using hfirst
  · right; left
    apply lemma45_independent_of_det b
    simpa [pcoord, qcoord, lemma45e2, hbase] using hmiddle
  · right; right
    apply lemma45_independent_of_det b
    simpa [qcoord, lemma45e2, lemma45e0, hbase] using hlast

/-- The published five-port exchange, after a cyclic cut places an
independent neighboring pair at ports zero and one. -/
private theorem lemma45_afterCut
    {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W]
    (v : Fin 5 → W)
    (hdim : Module.finrank (ZMod 2) W = 3)
    (hnonzero : ∀ i, v i ≠ 0)
    (hpair : LinearIndependent (ZMod 2) ![v 0, v 1])
    (houtside : ∃ j : Fin 5,
      v j ∉ span (ZMod 2) ({v 0, v 1} : Set W)) :
    ∃ i : Fin 5, LinearIndependent (ZMod 2)
      ![v i, v (i + 1), v (i + 2)] := by
  classical
  let plane : Submodule (ZMod 2) W :=
    span (ZMod 2) ({v 0, v 1} : Set W)
  have hpairRange : Set.range ![v 0, v 1] = ({v 0, v 1} : Set W) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hsnoc (x : W) (hx : x ∉ plane) :
      LinearIndependent (ZMod 2) ![v 0, v 1, x] := by
    have h := hpair.finSnoc (by simpa only [hpairRange] using hx)
    have heq : Fin.snoc ![v 0, v 1] x = ![v 0, v 1, x] := by
      funext i
      fin_cases i <;> rfl
    rwa [heq] at h
  by_cases h2 : v 2 ∈ plane
  · by_cases h4 : v 4 ∈ plane
    · have h3 : v 3 ∉ plane := by
        obtain ⟨j, hj⟩ := houtside
        fin_cases j
        · exact False.elim (hj (Submodule.subset_span (by simp)))
        · exact False.elim (hj (Submodule.subset_span (by simp)))
        · exact False.elim (hj h2)
        · exact hj
        · exact False.elim (hj h4)
      have h013 := hsnoc (v 3) h3
      let b : Module.Basis (Fin 3) (ZMod 2) W :=
        basisOfLinearIndependentOfCardEqFinrank h013 (by simpa using hdim.symm)
      have hb (j : Fin 3) : b j = ![v 0, v 1, v 3] j := by
        exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
          h013 (by simpa using hdim.symm)) j
      have hb0 : b 0 = v 0 := by simpa using hb 0
      have hb1 : b 1 = v 1 := by simpa using hb 1
      have hb2 : b 2 = v 3 := by simpa using hb 2
      have hp : v 2 ∈ span (ZMod 2) ({b 0, b 1} : Set W) := by
        simpa only [hb0, hb1] using h2
      have hq : v 4 ∈ span (ZMod 2) ({b 0, b 1} : Set W) := by
        simpa only [hb0, hb1] using h4
      rcases lemma45_middle_case b (v 2) (v 4) hp hq
          (hnonzero 2) (hnonzero 4) with h123 | h234 | h340
      · refine ⟨1, ?_⟩
        simpa [hb1, hb2] using h123
      · refine ⟨2, ?_⟩
        simpa [hb2] using h234
      · refine ⟨3, ?_⟩
        simpa [hb2, hb0] using h340
    · have h401 : LinearIndependent (ZMod 2) ![v 4, v 0, v 1] := by
        have h := hpair.finCons (by simpa only [hpairRange] using h4)
        simpa using h
      refine ⟨4, ?_⟩
      simpa using h401
  · refine ⟨0, ?_⟩
    simpa using hsnoc (v 2) h2

/-- A spanning family in rank three cannot lie in the plane of two
chosen coordinate forms. -/
private theorem lemma45_exists_outside
    {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W]
    (v : Fin 5 → W)
    (hdim : Module.finrank (ZMod 2) W = 3)
    (hspan : span (ZMod 2) (Set.range v) = ⊤)
    (a b : Fin 5) :
    ∃ j : Fin 5,
      v j ∉ span (ZMod 2) ({v a, v b} : Set W) := by
  classical
  by_contra h
  have hall (j : Fin 5) :
      v j ∈ span (ZMod 2) ({v a, v b} : Set W) :=
    not_not.mp (not_exists.mp h j)
  have htop : (⊤ : Submodule (ZMod 2) W) ≤
      span (ZMod 2) ({v a, v b} : Set W) := by
    rw [← hspan]
    apply span_le.mpr
    rintro x ⟨j, rfl⟩
    exact hall j
  have hcard : ({v a, v b} : Finset W).card ≤ 2 := by
    calc
      ({v a, v b} : Finset W).card ≤ ({v b} : Finset W).card + 1 :=
        Finset.card_insert_le _ _
      _ = 2 := by simp
  have hrank : Module.finrank (ZMod 2) W ≤ 2 := by
    have hm := Submodule.finrank_mono htop
    rw [finrank_top] at hm
    have hspanrank : Module.finrank (ZMod 2)
        (span (ZMod 2) ({v a, v b} : Set W)) ≤
        ({v a, v b} : Finset W).card := by
      have hset : (({v a, v b} : Finset W) : Set W) =
          ({v a, v b} : Set W) := by
        ext x
        simp
      have h := finrank_span_finset_le_card (R := ZMod 2) (M := W)
        ({v a, v b} : Finset W)
      rw [Set.finrank, hset] at h
      exact h
    exact hm.trans (hspanrank.trans hcard)
  omega

/-- Five nonzero coordinate forms spanning a rank-three Boolean dual
space have a cyclic consecutive independent triple. -/
theorem caiFuLemma45_exists_cyclicFreeTriple
    {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W]
    (v : Fin 5 → W)
    (hnonzero : ∀ i, v i ≠ 0)
    (hspan : span (ZMod 2) (Set.range v) = ⊤)
    (hdim : Module.finrank (ZMod 2) W = 3) :
    ∃ i : Fin 5, LinearIndependent (ZMod 2)
      ![v i, v (i + 1), v (i + 2)] := by
  classical
  obtain ⟨i, hne⟩ := caiFuLemma44_exists_adjacent_distinct v
    hnonzero hspan (by omega)
  let base : Fin 5 := Fin.castSucc i
  let w : Fin 5 → W := fun j => v (j + base)
  have hsucc : (1 : Fin 5) + base = i.succ := by
    fin_cases i <;> decide
  have hwzero : ∀ j, w j ≠ 0 := fun j => hnonzero (j + base)
  have hwpair : LinearIndependent (ZMod 2) ![w 0, w 1] := by
    apply (LinearIndependent.pair_iff' (hwzero 0)).mpr
    intro a
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with rfl | rfl
    · simpa only [zero_smul] using (hwzero 1).symm
    · simpa only [one_smul, w, zero_add, hsucc] using hne
  have hrange : Set.range w = Set.range v := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j + base, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨j - base, ?_⟩
      simp [w]
  have hwspan : span (ZMod 2) (Set.range w) = ⊤ := by
    rw [hrange]
    exact hspan
  obtain ⟨j, hj⟩ := lemma45_afterCut w hdim hwzero hwpair
    (lemma45_exists_outside w hdim hwspan 0 1)
  refine ⟨j + base, ?_⟩
  simpa only [w, add_assoc, add_comm, add_left_comm] using hj

/-- A five-port rank-three basis is terminal. With at least six ports,
if the selected free basis contains ports zero and one, some neighboring
pair is outside the basis. Only its possible third port matters. -/
theorem caiFuLemma45_adjacentDependent_afterCut
    {n : ℕ} (freePorts : Set (Fin (n + 6)))
    (third : Fin (n + 6))
    (hsubset : freePorts ⊆ ({0, 1, third} : Set (Fin (n + 6)))) :
    ∃ cut : Fin (n + 6),
      cut ∉ freePorts ∧ cut + 1 ∉ freePorts := by
  have h20 : (2 : Fin (n + 6)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 2 < n + 6 by omega)] at hv
  have h21 : (2 : Fin (n + 6)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 2 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 1 < n + 6 by omega)] at hv
  have h30 : (3 : Fin (n + 6)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 3 < n + 6 by omega)] at hv
  have h31 : (3 : Fin (n + 6)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 3 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 1 < n + 6 by omega)] at hv
  have h32 : (3 : Fin (n + 6)) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 3 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 2 < n + 6 by omega)] at hv
  have h40 : (4 : Fin (n + 6)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 4 < n + 6 by omega)] at hv
  have h41 : (4 : Fin (n + 6)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 4 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 1 < n + 6 by omega)] at hv
  have h42 : (4 : Fin (n + 6)) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 4 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 2 < n + 6 by omega)] at hv
  have h43 : (4 : Fin (n + 6)) ≠ 3 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 4 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 3 < n + 6 by omega)] at hv
  have h50 : (5 : Fin (n + 6)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 5 < n + 6 by omega)] at hv
  have h51 : (5 : Fin (n + 6)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 5 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 1 < n + 6 by omega)] at hv
  have h52 : (5 : Fin (n + 6)) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 5 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 2 < n + 6 by omega)] at hv
  have h53 : (5 : Fin (n + 6)) ≠ 3 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 5 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 3 < n + 6 by omega)] at hv
  have h23 : (2 : Fin (n + 6)) + 1 = 3 := by
    apply Fin.ext
    simp [Fin.val_add,
      Nat.mod_eq_of_lt (show 3 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 2 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 1 < n + 6 by omega)]
  have h34 : (3 : Fin (n + 6)) + 1 = 4 := by
    apply Fin.ext
    simp [Fin.val_add,
      Nat.mod_eq_of_lt (show 4 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 3 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 1 < n + 6 by omega)]
  have h45 : (4 : Fin (n + 6)) + 1 = 5 := by
    apply Fin.ext
    simp [Fin.val_add,
      Nat.mod_eq_of_lt (show 5 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 4 < n + 6 by omega),
      Nat.mod_eq_of_lt (show 1 < n + 6 by omega)]
  by_cases h2 : (2 : Fin (n + 6)) ∈ freePorts
  · have hthird : third = 2 := by
      rcases hsubset h2 with h | h | h
      · exact False.elim (h20 h)
      · exact False.elim (h21 h)
      · exact h.symm
    refine ⟨3, ?_, ?_⟩
    · intro h3
      rcases hsubset h3 with h | h | h
      · exact h30 h
      · exact h31 h
      · exact h32 (hthird ▸ h)
    · rw [h34]
      intro h4
      rcases hsubset h4 with h | h | h
      · exact h40 h
      · exact h41 h
      · exact h42 (hthird ▸ h)
  · by_cases h3 : (3 : Fin (n + 6)) ∈ freePorts
    · have hthird : third = 3 := by
        rcases hsubset h3 with h | h | h
        · exact False.elim (h30 h)
        · exact False.elim (h31 h)
        · exact h.symm
      refine ⟨4, ?_, ?_⟩
      · intro h4
        rcases hsubset h4 with h | h | h
        · exact h40 h
        · exact h41 h
        · exact h43 (hthird ▸ h)
      · rw [h45]
        intro h5
        rcases hsubset h5 with h | h | h
        · exact h50 h
        · exact h51 h
        · exact h53 (hthird ▸ h)
    · exact ⟨2, h2, by simpa only [h23] using h3⟩

/-- The gap count in the original cyclic order. A three-port free set
containing a consecutive pair leaves two neighboring dependent ports
as soon as there are at least six physical ports. -/
theorem caiFuLemma45_adjacentDependent_cyclic
    {n : ℕ} (freePorts : Set (Fin (n + 6)))
    (first third : Fin (n + 6))
    (hsubset : freePorts ⊆
      ({first, first + 1, third} : Set (Fin (n + 6)))) :
    ∃ cut : Fin (n + 6),
      cut ∉ freePorts ∧ cut + 1 ∉ freePorts := by
  let rotated : Set (Fin (n + 6)) :=
    {j | j + first ∈ freePorts}
  have hrotated : rotated ⊆
      ({0, 1, third - first} : Set (Fin (n + 6))) := by
    intro j hj
    rcases hsubset hj with h | h | h
    · have hj0 : j = 0 := by
        calc
          j = (j + first) - first := (add_sub_cancel_right j first).symm
          _ = first - first := congrArg (· - first) h
          _ = 0 := sub_self first
      simp [hj0]
    · have hj1 : j = 1 := by
        calc
          j = (j + first) - first := (add_sub_cancel_right j first).symm
          _ = (first + 1) - first := congrArg (· - first) h
          _ = 1 := by simp
      simp [hj1]
    · have hjthird : j = third - first := by
        calc
          j = (j + first) - first := (add_sub_cancel_right j first).symm
          _ = third - first := congrArg (· - first) h
      simp [hjthird]
  obtain ⟨cut, hcut, hnext⟩ :=
    caiFuLemma45_adjacentDependent_afterCut rotated
      (third - first) hrotated
  refine ⟨cut + first, ?_, ?_⟩
  · exact hcut
  · have hposition : (cut + first) + 1 = (cut + 1) + first := by
      ac_rfl
    rw [hposition]
    exact hnext

/-- A cyclic rotation places the two dependent ports at positions zero
and one while every selected free port avoids both positions. This is
the literal cut predicate consumed by the actual parity merge. -/
theorem caiFuLemma45_adjacentDependent_cut
    {n : ℕ} (freePorts : Set (Fin (n + 6)))
    (first third : Fin (n + 6))
    (hsubset : freePorts ⊆
      ({first, first + 1, third} : Set (Fin (n + 6)))) :
    ∃ cut : Fin (n + 6),
      ∀ port ∈ freePorts,
        finCycle cut port ≠ 0 ∧ finCycle cut port ≠ 1 := by
  obtain ⟨dependent, hdep, hnext⟩ :=
    caiFuLemma45_adjacentDependent_cyclic freePorts first third hsubset
  refine ⟨-dependent, ?_⟩
  intro port hfree
  have hport : port ≠ dependent := by
    intro heq
    exact hdep (heq ▸ hfree)
  have hportNext : port ≠ dependent + 1 := by
    intro heq
    exact hnext (heq ▸ hfree)
  constructor
  · intro heq
    have hs := congrArg (fun x : Fin (n + 6) => x + dependent) heq
    have hsame : port = dependent := by
      simpa only [finCycle_apply, add_assoc, neg_add_cancel,
        add_zero, zero_add] using hs
    exact hport hsame
  · intro heq
    have hsame : port = dependent + 1 := by
      calc
        port = (port + -dependent) + dependent := by abel
        _ = 1 + dependent := congrArg (· + dependent) heq
        _ = dependent + 1 := add_comm _ _
    exact hportNext hsame

/-- Direct `Fin 3` free-port roster form of the cut. It avoids any
set cardinality conversion at the physical chart boundary. -/
theorem caiFuLemma45_adjacentDependent_basisCut
    {n : ℕ} (ports : Fin 3 → Fin (n + 6))
    (hneighbor : ports 1 = ports 0 + 1) :
    ∃ cut : Fin (n + 6),
      ∀ i : Fin 3,
        finCycle cut (ports i) ≠ 0 ∧
          finCycle cut (ports i) ≠ 1 := by
  have hsubset : Set.range ports ⊆
      ({ports 0, ports 0 + 1, ports 2} : Set (Fin (n + 6))) := by
    rintro x ⟨i, rfl⟩
    fin_cases i
    · simp
    · simp [hneighbor]
    · simp
  obtain ⟨cut, hcut⟩ := caiFuLemma45_adjacentDependent_cut
    (Set.range ports) (ports 0) (ports 2) hsubset
  exact ⟨cut, fun i => hcut (ports i) (Set.mem_range_self i)⟩

end SymPlGH.Bridge
