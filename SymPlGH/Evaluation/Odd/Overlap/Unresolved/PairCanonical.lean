module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.KeyedReorder
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairCycle

/-!
# The canonical form of an overlap of pair products

See Lemma 10.8.

Given the alternating cycles `cs` of the two matchings, each listed `c_0, c_1, …` with `c_1` the
partner of `c_0` in the first list, `c_2` the partner of `c_1` in the second list, and so on
(`CycleLists`), the positions are relabelled by the concatenation of the cycles, every block is
read in the direction of its cycle (reversed spinors), and the blocks are reordered to the
concatenation of canonical cycles. The overlap is the sign of the two reorderings times the
product of the overlaps of the canonical cycles (`overlap_canonical`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- Flip a block when the new index of its first position has the parity `r`. -/
def flipBy {m : ℕ} (order : List ℕ) (r : ℕ) (β : Block m) : Bool :=
  decide (order.idxOf (β.2.headD 0) % 2 = r)

/-- The reversed-list index of the block containing `p`, read in the direction of its cycle. -/
def cycleIdx {m : ℕ} (bl : List (Block m)) (order : List ℕ) (r : ℕ) (d : Fin (m + m)) (p : ℕ) :
    Fin (m + m) :=
  match blockOf bl p with
  | some β => (flipBlock (flipBy order r β) β).1
  | none => d

/-- The cycle lists: the concatenation is a permutation of the positions, every cycle has even
positive length, and consecutive entries are partners in the two lists alternately. -/
structure CycleLists {m : ℕ} (A B : List (Block m)) (N : ℕ) (cs : List (List ℕ)) : Prop where
  perm : cs.flatten.Perm (List.range N)
  even : ∀ c ∈ cs, 0 < c.length ∧ c.length % 2 = 0
  partnerA : ∀ c ∈ cs, ∀ j, 2 * j + 1 < c.length → partner A (c.getD (2 * j) 0) = c.getD (2 * j + 1) 0
  partnerB : ∀ c ∈ cs, ∀ j, 2 * j + 1 < c.length →
    partner B (c.getD (2 * j + 1) 0) = c.getD ((2 * j + 2) % c.length) 0

/-- The canonical first list: the canonical cycles, shifted to their offsets. -/
def canonA {m : ℕ} (A : List (Block m)) (order : List ℕ) (d : Fin (m + m)) :
    ℕ → List (List ℕ) → List (Block (m + m))
  | _, [] => []
  | o, c :: cs => shiftBlocks o (cycleA (k := c.length / 2)
      fun j => cycleIdx A order 1 d (c.getD (2 * j) 0)) ++ canonA A order d (o + c.length) cs

/-- The canonical second list. -/
def canonB {m : ℕ} (B : List (Block m)) (order : List ℕ) (d : Fin (m + m)) :
    ℕ → List (List ℕ) → List (Block (m + m))
  | _, [] => []
  | o, c :: cs => shiftBlocks o (cycleB (k := c.length / 2)
      fun j => cycleIdx B order 0 d (c.getD (2 * j + 1) 0)) ++ canonB B order d (o + c.length) cs

/-- In a duplicate-free list `pre ++ c ++ rest`, the `t`-th element of `c` has index `pre.length +
    t`. -/
theorem idxOf_mid {order pre c rest : List ℕ} (h : order = pre ++ c ++ rest) (nd : order.Nodup)
    {t : ℕ} (ht : t < c.length) : order.idxOf (c.getD t 0) = pre.length + t := by
  have hi : pre.length + t < order.length := by rw [h]; simp; omega
  have he : order[pre.length + t] = c.getD t 0 := by
    subst h
    rw [List.getD_eq_getElem _ _ ht, List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
    simp
  rw [← he]
  exact nd.idxOf_getElem _ _

/-- The block of a position of a pair cover, with its two positions. -/
theorem blockOf_pair {m : ℕ} {bl : List (Block m)} (nd : (positions bl).Nodup)
    (two : ∀ β ∈ bl, β.2.length = 2) {p : ℕ} (hp : p ∈ positions bl) :
    ∃ β ∈ bl, blockOf bl p = some β ∧ (β.2 = [p, partner bl p] ∨ β.2 = [partner bl p, p]) := by
  obtain ⟨β, hβ, a, b, hab, hpab⟩ := exists_pair_block two hp
  obtain ⟨h1, h2⟩ := partner_of_mem nd hβ hab
  refine ⟨β, hβ, blockOf_eq nd hβ (by rw [hab]; rcases hpab with rfl | rfl <;> simp), ?_⟩
  rcases hpab with rfl | rfl
  · exact Or.inl (by rw [hab, h1])
  · exact Or.inr (by rw [hab, h2])

/-- A pair block read in the direction of its cycle: the position whose new index does not have
the parity `r` comes first. -/
theorem relabel_flip_pair {m : ℕ} (order : List ℕ) (r : ℕ) (β : Block m) {p q : ℕ}
    (hβ : β.2 = [p, q] ∨ β.2 = [q, p]) (hp : order.idxOf p % 2 ≠ r) (hq : order.idxOf q % 2 = r) :
    (relabelBlocks order [flipBlock (flipBy order r β) β]) =
      [((flipBlock (flipBy order r β) β).1, [order.idxOf p, order.idxOf q])] := by
  rcases hβ with h | h
  · have hf : flipBy order r β = false := by simp [flipBy, h, hp]
    simp [relabelBlocks, flipBlock, hf, h]
  · have hf : flipBy order r β = true := by simp [flipBy, h, hq]
    simp [relabelBlocks, flipBlock, hf, h]

/-- The flipped and relabelled first list. -/
def relabelFlip {m : ℕ} (bl : List (Block m)) (order : List ℕ) (r : ℕ) : List (Block (m + m)) :=
  relabelBlocks order (bl.map fun β => flipBlock (flipBy order r β) β)

/-- A relabelled flipped block lies in the relabelled flip list. -/
theorem mem_relabelFlip {m : ℕ} {bl : List (Block m)} {order : List ℕ} {r : ℕ} {β : Block m}
    (hβ : β ∈ bl) {γ : Block (m + m)} (h : relabelBlocks order [flipBlock (flipBy order r β) β] = [γ]) :
    γ ∈ relabelFlip bl order r := by
  unfold relabelFlip relabelBlocks at *
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  rw [List.map_map]
  exact List.mem_map.mpr ⟨β, hβ, h⟩

/-- Every block of the canonical first list is a flipped relabelled block of `A`. -/
theorem canonA_mem {m : ℕ} {A : List (Block m)} (ndA : (positions A).Nodup)
    (twoA : ∀ β ∈ A, β.2.length = 2) {order : List ℕ} (d : Fin (m + m)) (hnd : order.Nodup) :
    ∀ (cs : List (List ℕ)) (pre : List ℕ), order = pre ++ cs.flatten → pre.length % 2 = 0 →
      (∀ c ∈ cs, c.length % 2 = 0) →
      (∀ c ∈ cs, ∀ j, 2 * j + 1 < c.length → partner A (c.getD (2 * j) 0) = c.getD (2 * j + 1) 0) →
      (∀ p ∈ cs.flatten, p ∈ positions A) →
      ∀ β ∈ canonA A order d pre.length cs, β ∈ relabelFlip A order 1
  | [], _, _, _, _, _, _, β, hβ => by simp [canonA] at hβ
  | c :: cs, pre, hord, hpre, hev, hloc, hpos, β, hβ => by
    rw [canonA, List.mem_append] at hβ
    rcases hβ with hβ | hβ
    · unfold shiftBlocks cycleA at hβ
      rw [List.map_ofFn] at hβ
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hβ
      have hc := hev c (by simp)
      have hj : 2 * j.val + 1 < c.length := by have := j.isLt; omega
      have hpmem : c.getD (2 * j.val) 0 ∈ c := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hp : c.getD (2 * j.val) 0 ∈ positions A := hpos _ (List.mem_flatten.mpr ⟨c, by simp, hpmem⟩)
      obtain ⟨α, hα, hbo, hα2⟩ := blockOf_pair ndA twoA hp
      have hpp := hloc c (by simp) j.val hj
      have hord' : order = pre ++ c ++ cs.flatten := by rw [hord]; simp
      have i1 := idxOf_mid hord' hnd (t := 2 * j.val) (by omega)
      have i2 := idxOf_mid hord' hnd (t := 2 * j.val + 1) hj
      rw [← hpp] at i2
      have key := relabel_flip_pair order 1 α hα2 (by rw [i1]; omega) (by rw [i2]; omega)
      rw [i1, i2] at key
      apply mem_relabelFlip hα
      rw [key]
      simp only [Function.comp_apply, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine Prod.ext ?_ ?_
      · simp only [cycleIdx, hbo]
      · simp only [List.cons.injEq, and_true]
        omega
    · have hord' : order = (pre ++ c) ++ cs.flatten := by rw [hord]; simp
      have := canonA_mem ndA twoA d hnd cs (pre ++ c) hord' (by
          have := (hev c (by simp)); simp; omega)
        (fun c' hc' => hev c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hloc c' (List.mem_cons_of_mem _ hc'))
        (fun p hp => hpos p (by simp only [List.flatten_cons, List.mem_append]; exact Or.inr hp)) β
      rw [List.length_append] at this
      exact this hβ

/-- Every block of the canonical second list is a flipped relabelled block of `B`. -/
theorem canonB_mem {m : ℕ} {B : List (Block m)} (ndB : (positions B).Nodup)
    (twoB : ∀ β ∈ B, β.2.length = 2) {order : List ℕ} (d : Fin (m + m)) (hnd : order.Nodup) :
    ∀ (cs : List (List ℕ)) (pre : List ℕ), order = pre ++ cs.flatten → pre.length % 2 = 0 →
      (∀ c ∈ cs, c.length % 2 = 0) →
      (∀ c ∈ cs, ∀ j, 2 * j + 1 < c.length →
        partner B (c.getD (2 * j + 1) 0) = c.getD ((2 * j + 2) % c.length) 0) →
      (∀ p ∈ cs.flatten, p ∈ positions B) →
      ∀ β ∈ canonB B order d pre.length cs, β ∈ relabelFlip B order 0
  | [], _, _, _, _, _, _, β, hβ => by simp [canonB] at hβ
  | c :: cs, pre, hord, hpre, hev, hloc, hpos, β, hβ => by
    rw [canonB, List.mem_append] at hβ
    rcases hβ with hβ | hβ
    · unfold shiftBlocks cycleB at hβ
      rw [List.map_ofFn] at hβ
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hβ
      have hc := hev c (by simp)
      have hj : 2 * j.val + 1 < c.length := by have := j.isLt; omega
      have h2k : 2 * (c.length / 2) = c.length := by omega
      have hpmem : c.getD (2 * j.val + 1) 0 ∈ c := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
      have hp : c.getD (2 * j.val + 1) 0 ∈ positions B := hpos _ (List.mem_flatten.mpr ⟨c, by simp, hpmem⟩)
      obtain ⟨α, hα, hbo, hα2⟩ := blockOf_pair ndB twoB hp
      have hpp := hloc c (by simp) j.val hj
      have hord' : order = pre ++ c ++ cs.flatten := by rw [hord]; simp
      have hcpos : 0 < c.length := by omega
      have i1 := idxOf_mid hord' hnd (t := 2 * j.val + 1) hj
      have i2 := idxOf_mid hord' hnd (t := (2 * j.val + 2) % c.length) (Nat.mod_lt _ hcpos)
      rw [← hpp] at i2
      have hmod : ((2 * j.val + 2) % c.length) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (by omega : 2 ∣ c.length)]; omega
      have key := relabel_flip_pair order 0 α hα2 (by rw [i1]; omega) (by rw [i2]; omega)
      rw [i1, i2] at key
      apply mem_relabelFlip hα
      rw [key]
      simp only [Function.comp_apply, List.map_cons, List.map_nil, List.cons.injEq, and_true, h2k]
      refine Prod.ext ?_ ?_
      · simp only [cycleIdx, hbo]
      · simp only [List.cons.injEq, and_true]
        omega
    · have hord' : order = (pre ++ c) ++ cs.flatten := by rw [hord]; simp
      have := canonB_mem ndB twoB d hnd cs (pre ++ c) hord' (by
          have := (hev c (by simp)); simp; omega)
        (fun c' hc' => hev c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hloc c' (List.mem_cons_of_mem _ hc'))
        (fun p hp => hpos p (by simp only [List.flatten_cons, List.mem_append]; exact Or.inr hp)) β
      rw [List.length_append] at this
      exact this hβ

/-- Shifting blocks by zero does nothing. -/
theorem shiftBlocks_zero {m : ℕ} (bl : List (Block m)) : shiftBlocks 0 bl = bl := by
  simp [shiftBlocks]

/-- Two shifts of blocks compose to one shift. -/
theorem shiftBlocks_shiftBlocks {m : ℕ} (a b : ℕ) (bl : List (Block m)) :
    shiftBlocks a (shiftBlocks b bl) = shiftBlocks (b + a) bl := by
  simp [shiftBlocks, List.map_map, Function.comp_def, Nat.add_assoc]

/-- Shifting blocks distributes over concatenation. -/
theorem shiftBlocks_append {m : ℕ} (a : ℕ) (X Y : List (Block m)) :
    shiftBlocks a (X ++ Y) = shiftBlocks a X ++ shiftBlocks a Y := by
  simp [shiftBlocks]

/-- Shifting a range from zero by `o` gives the range from `o`. -/
theorem map_add_range'_zero (o n : ℕ) : (List.range' 0 n).map (· + o) = List.range' o n := by
  rw [show (fun x => x + o) = (fun x => o + x) from funext fun x => Nat.add_comm x o,
    List.map_add_range']
  simp

/-- The canonical ket blocks at offset `o` are the shifted canonical blocks at offset zero. -/
theorem canonA_shift {m : ℕ} (A : List (Block m)) (order : List ℕ) (d : Fin (m + m)) :
    ∀ (cs : List (List ℕ)) (o : ℕ), canonA A order d o cs = shiftBlocks o (canonA A order d 0 cs)
  | [], o => by simp [canonA, shiftBlocks]
  | c :: cs, o => by
    rw [canonA, canonA, canonA_shift A order d cs (o + c.length),
      canonA_shift A order d cs (0 + c.length), shiftBlocks_append, shiftBlocks_shiftBlocks,
      shiftBlocks_shiftBlocks, Nat.zero_add, Nat.zero_add, Nat.add_comm c.length o]

/-- The canonical bra blocks at offset `o` are the shifted canonical blocks at offset zero. -/
theorem canonB_shift {m : ℕ} (B : List (Block m)) (order : List ℕ) (d : Fin (m + m)) :
    ∀ (cs : List (List ℕ)) (o : ℕ), canonB B order d o cs = shiftBlocks o (canonB B order d 0 cs)
  | [], o => by simp [canonB, shiftBlocks]
  | c :: cs, o => by
    rw [canonB, canonB, canonB_shift B order d cs (o + c.length),
      canonB_shift B order d cs (0 + c.length), shiftBlocks_append, shiftBlocks_shiftBlocks,
      shiftBlocks_shiftBlocks, Nat.zero_add, Nat.zero_add, Nat.add_comm c.length o]

/-- The positions of the canonical `A` blocks are consecutive. -/
theorem positions_canonA {m : ℕ} (A : List (Block m)) (order : List ℕ) (d : Fin (m + m)) :
    ∀ (cs : List (List ℕ)) (o : ℕ), (∀ c ∈ cs, c.length % 2 = 0) →
      positions (canonA A order d o cs) = List.range' o cs.flatten.length
  | [], o, _ => by simp [canonA, positions]
  | c :: cs, o, hev => by
    have hc := hev c (by simp)
    rw [canonA, show positions (shiftBlocks o (cycleA (k := c.length / 2)
        fun j => cycleIdx A order 1 d (c.getD (2 * j) 0)) ++ canonA A order d (o + c.length) cs) =
      positions (shiftBlocks o (cycleA (k := c.length / 2)
        fun j => cycleIdx A order 1 d (c.getD (2 * j) 0))) ++
      positions (canonA A order d (o + c.length) cs) by simp [positions],
      positions_shiftBlocks, positions_cycleA,
      positions_canonA A order d cs (o + c.length) (fun c' h => hev c' (List.mem_cons_of_mem _ h))]
    rw [show 2 * (c.length / 2) = c.length by omega, List.flatten_cons, List.length_append,
      ← List.range'_append, List.range_eq_range', map_add_range'_zero, Nat.one_mul]

/-- The positions of the canonical `B` blocks are a permutation of consecutive positions. -/
theorem positions_canonB {m : ℕ} (B : List (Block m)) (order : List ℕ) (d : Fin (m + m)) :
    ∀ (cs : List (List ℕ)) (o : ℕ), (∀ c ∈ cs, 0 < c.length ∧ c.length % 2 = 0) →
      (positions (canonB B order d o cs)).Perm (List.range' o cs.flatten.length)
  | [], o, _ => by simp [canonB, positions]
  | c :: cs, o, hev => by
    have hc := hev c (by simp)
    have hk : 0 < c.length / 2 := by omega
    rw [canonB, show positions (shiftBlocks o (cycleB (k := c.length / 2)
        fun j => cycleIdx B order 0 d (c.getD (2 * j + 1) 0)) ++ canonB B order d (o + c.length) cs) =
      positions (shiftBlocks o (cycleB (k := c.length / 2)
        fun j => cycleIdx B order 0 d (c.getD (2 * j + 1) 0))) ++
      positions (canonB B order d (o + c.length) cs) by simp [positions],
      positions_shiftBlocks, positions_cycleB _ hk, List.flatten_cons, List.length_append,
      ← List.range'_append, Nat.one_mul]
    refine List.Perm.append ?_ (positions_canonB B order d cs (o + c.length)
      (fun c' h => hev c' (List.mem_cons_of_mem _ h)))
    rw [show 2 * (c.length / 2) = c.length by omega]
    have : (List.range' 1 (c.length - 1) ++ [0]).Perm (List.range c.length) := by
      rw [List.range_eq_range']
      obtain ⟨n, hn⟩ : ∃ n, c.length = n + 1 := ⟨c.length - 1, by omega⟩
      rw [hn, show n + 1 - 1 = n by omega, List.range'_succ]
      exact List.perm_append_singleton _ _
    have h2 := this.map (· + o)
    rw [List.range_eq_range', map_add_range'_zero] at h2
    exact h2

/-- Blocks with distinct nonempty positions are distinct. -/
theorem blocks_nodup_of_positions {m : ℕ} {X : List (Block m)} (nd : (positions X).Nodup)
    (ne : ∀ β ∈ X, β.2 ≠ []) : X.Nodup := by
  unfold positions at nd
  obtain ⟨-, pw⟩ := List.nodup_flatMap.mp nd
  refine List.Pairwise.imp_of_mem ?_ pw
  intro a b ha _ hd hab
  subst hab
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (ne a ha)
  exact hd hx hx

/-- Pair blocks have twice as many positions as blocks. -/
theorem length_positions_two {m : ℕ} (X : List (Block m)) (two : ∀ β ∈ X, β.2.length = 2) :
    (positions X).length = 2 * X.length := by
  induction X with
  | nil => rfl
  | cons β X ih =>
    simp only [positions, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih fun γ h => two γ (List.mem_cons_of_mem _ h), two β (by simp)]
    ring

/-- Every canonical `A` block is a pair. -/
theorem canonA_two {m : ℕ} (A : List (Block m)) (order : List ℕ) (d : Fin (m + m)) :
    ∀ (cs : List (List ℕ)) (o : ℕ), ∀ β ∈ canonA A order d o cs, β.2.length = 2
  | [], _, β, h => by simp [canonA] at h
  | c :: cs, o, β, h => by
    rw [canonA, List.mem_append] at h
    rcases h with h | h
    · unfold shiftBlocks cycleA at h
      rw [List.map_ofFn] at h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      simp
    · exact canonA_two A order d cs _ β h

/-- Every canonical `B` block is a pair. -/
theorem canonB_two {m : ℕ} (B : List (Block m)) (order : List ℕ) (d : Fin (m + m)) :
    ∀ (cs : List (List ℕ)) (o : ℕ), ∀ β ∈ canonB B order d o cs, β.2.length = 2
  | [], _, β, h => by simp [canonB] at h
  | c :: cs, o, β, h => by
    rw [canonB, List.mem_append] at h
    rcases h with h | h
    · unfold shiftBlocks cycleB at h
      rw [List.map_ofFn] at h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      simp
    · exact canonB_two B order d cs _ β h

/-- **The canonical first list is a reordering of the flipped relabelled first list.** -/
theorem canonA_perm {m : ℕ} {A B : List (Block m)} {N : ℕ} (ndA : (positions A).Nodup)
    (twoA : ∀ β ∈ A, β.2.length = 2) (covA : ∀ p, p ∈ positions A ↔ p < N)
    {cs : List (List ℕ)} (hcs : CycleLists A B N cs) (d : Fin (m + m)) :
    (canonA A cs.flatten d 0 cs).Perm (relabelFlip A cs.flatten 1) := by
  have hev : ∀ c ∈ cs, c.length % 2 = 0 := fun c h => (hcs.even c h).2
  have hlenf : cs.flatten.length = N := by rw [hcs.perm.length_eq, List.length_range]
  have hpos := positions_canonA A cs.flatten d cs 0 hev
  have hnd : (canonA A cs.flatten d 0 cs).Nodup := by
    refine blocks_nodup_of_positions (by rw [hpos]; exact List.nodup_range') ?_
    intro β hβ h0
    have := canonA_two A cs.flatten d cs 0 β hβ
    rw [h0] at this
    simp at this
  have hsub : ∀ β ∈ canonA A cs.flatten d 0 cs, β ∈ relabelFlip A cs.flatten 1 := by
    have := canonA_mem (A := A) ndA twoA d (hcs.perm.nodup_iff.mpr List.nodup_range) cs [] rfl rfl hev
      hcs.partnerA (fun p hp => (covA p).mpr (List.mem_range.mp (hcs.perm.subset hp)))
    simpa using this
  refine (List.subperm_of_subset hnd hsub).perm_of_length_le ?_
  have h1 := length_positions_two _ (canonA_two A cs.flatten d cs 0)
  rw [hpos, List.length_range', hlenf] at h1
  have h2 := length_positions_two A twoA
  have h3 : (positions A).length = N := by
    have : (positions A).Perm (List.range N) := by
      rw [List.perm_ext_iff_of_nodup ndA List.nodup_range]
      intro p; rw [covA, List.mem_range]
    rw [this.length_eq, List.length_range]
  unfold relabelFlip relabelBlocks
  simp only [List.length_map]
  omega

/-- **The canonical second list is a reordering of the flipped relabelled second list.** -/
theorem canonB_perm {m : ℕ} {A B : List (Block m)} {N : ℕ} (ndB : (positions B).Nodup)
    (twoB : ∀ β ∈ B, β.2.length = 2) (covB : ∀ p, p ∈ positions B ↔ p < N)
    {cs : List (List ℕ)} (hcs : CycleLists A B N cs) (d : Fin (m + m)) :
    (canonB B cs.flatten d 0 cs).Perm (relabelFlip B cs.flatten 0) := by
  have hev : ∀ c ∈ cs, c.length % 2 = 0 := fun c h => (hcs.even c h).2
  have hlenf : cs.flatten.length = N := by rw [hcs.perm.length_eq, List.length_range]
  have hpos := positions_canonB B cs.flatten d cs 0 hcs.even
  have hnd : (canonB B cs.flatten d 0 cs).Nodup := by
    refine blocks_nodup_of_positions (hpos.nodup_iff.mpr List.nodup_range') ?_
    intro β hβ h0
    have := canonB_two B cs.flatten d cs 0 β hβ
    rw [h0] at this
    simp at this
  have hsub : ∀ β ∈ canonB B cs.flatten d 0 cs, β ∈ relabelFlip B cs.flatten 0 := by
    have := canonB_mem (B := B) ndB twoB d (hcs.perm.nodup_iff.mpr List.nodup_range) cs [] rfl rfl hev
      hcs.partnerB (fun p hp => (covB p).mpr (List.mem_range.mp (hcs.perm.subset hp)))
    simpa using this
  refine (List.subperm_of_subset hnd hsub).perm_of_length_le ?_
  have h1 := length_positions_two _ (canonB_two B cs.flatten d cs 0)
  rw [hpos.length_eq, List.length_range', hlenf] at h1
  have h2 := length_positions_two B twoB
  have h3 : (positions B).length = N := by
    have : (positions B).Perm (List.range N) := by
      rw [List.perm_ext_iff_of_nodup ndB List.nodup_range]
      intro p; rw [covB, List.mem_range]
    rw [this.length_eq, List.length_range]
  unfold relabelFlip relabelBlocks
  simp only [List.length_map]
  omega

/-- The keys of the shifted `A` cycle are the even positions shifted by `o`. -/
theorem keys_cycleA {m k : ℕ} (o : ℕ) (as : Fin k → Fin m) :
    (shiftBlocks o (cycleA as)).map blockKey = List.ofFn fun j : Fin k => 2 * j.val + o := by
  simp [shiftBlocks, cycleA, blockKey, List.map_ofFn, Function.comp_def]

/-- The keys of the shifted `B` cycle are the odd positions shifted by `o`. -/
theorem keys_cycleB {m k : ℕ} (o : ℕ) (bs : Fin k → Fin m) :
    (shiftBlocks o (cycleB bs)).map blockKey = List.ofFn fun j : Fin k => 2 * j.val + 1 + o := by
  simp [shiftBlocks, cycleB, blockKey, List.map_ofFn, Function.comp_def]

/-- The list `2j + r + o` is strictly increasing. -/
theorem ofFn_affine_sorted {k : ℕ} (r o : ℕ) :
    (List.ofFn fun j : Fin k => 2 * j.val + r + o).Pairwise (· < ·) := by
  rw [List.pairwise_ofFn]
  intro i j h
  have : i.val < j.val := h
  omega

/-- The keys of the canonical ket blocks are increasing and at least the offset. -/
theorem canonA_keys_sorted {m : ℕ} (A : List (Block m)) (order : List ℕ) (d : Fin (m + m)) :
    ∀ (cs : List (List ℕ)) (o : ℕ), (∀ c ∈ cs, c.length % 2 = 0) →
      ((canonA A order d o cs).map blockKey).Pairwise (· < ·) ∧
        ∀ k ∈ (canonA A order d o cs).map blockKey, o ≤ k
  | [], o, _ => by simp [canonA]
  | c :: cs, o, hev => by
    have hc := hev c (by simp)
    obtain ⟨ih1, ih2⟩ := canonA_keys_sorted A order d cs (o + c.length)
      (fun c' h => hev c' (List.mem_cons_of_mem _ h))
    rw [canonA, List.map_append, keys_cycleA, List.pairwise_append]
    refine ⟨⟨ofFn_affine_sorted (k := c.length / 2) 0 o, ih1, ?_⟩, ?_⟩
    · intro a ha b hb
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have := ih2 b hb
      have hj := j.isLt
      omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        omega
      · have := ih2 x hx
        omega

/-- The keys of the canonical bra blocks are increasing and at least the offset. -/
theorem canonB_keys_sorted {m : ℕ} (B : List (Block m)) (order : List ℕ) (d : Fin (m + m)) :
    ∀ (cs : List (List ℕ)) (o : ℕ), (∀ c ∈ cs, c.length % 2 = 0) →
      ((canonB B order d o cs).map blockKey).Pairwise (· < ·) ∧
        ∀ k ∈ (canonB B order d o cs).map blockKey, o ≤ k
  | [], o, _ => by simp [canonB]
  | c :: cs, o, hev => by
    have hc := hev c (by simp)
    obtain ⟨ih1, ih2⟩ := canonB_keys_sorted B order d cs (o + c.length)
      (fun c' h => hev c' (List.mem_cons_of_mem _ h))
    rw [canonB, List.map_append, keys_cycleB, List.pairwise_append]
    refine ⟨⟨ofFn_affine_sorted (k := c.length / 2) 1 o, ih1, ?_⟩, ?_⟩
    · intro a ha b hb
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have := ih2 b hb
      have hj := j.isLt
      omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        omega
      · have := ih2 x hx
        omega

section Validity

variable {L : ExactFieldPresentation} {S : SiteAlphabet} (spinors : SpinorList L S)

/-- Flipped pair blocks cover the word for the reversed spinors. -/
theorem cover_flip {u : List (Fin S.types)} {A : List (Block spinors.size)}
    (cov : BlocksCover spinors u A) (f : Block spinors.size → Bool) :
    BlocksCover (reversedSpinors spinors) u (A.map fun β => flipBlock (f β) β) := by
  have hperm : (positions (A.map fun β => flipBlock (f β) β)).Perm (positions A) := by
    unfold positions
    rw [List.flatMap_map]
    apply List.Perm.flatMap_left
    intro γ _
    unfold flipBlock; split_ifs
    · exact List.reverse_perm _
    · exact List.Perm.refl _
  refine ⟨⟨hperm.nodup_iff.mpr cov.1.1, ?_⟩, fun p => by rw [hperm.mem_iff, cov.2 p]⟩
  intro β hβ
  obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hβ
  have hfit := cov.1.2 α hα
  unfold flipBlock
  split_ifs
  · simp only [Fin.addCases_right, List.map_reverse]
    rw [hfit]
  · simp only [Fin.addCases_left]
    exact hfit

/-- Relabelled blocks cover the relabelled word. -/
theorem cover_relabel {order : List ℕ} {u : List (Fin S.types)}
    (hord : order.Perm (List.range u.length)) {X : List (Block spinors.size)}
    (cov : BlocksCover spinors u X) :
    BlocksCover spinors (relabelWord order u) (relabelBlocks order X) := by
  have hlt : ∀ p ∈ positions X, p < u.length := fun p hp => (cov.2 p).mp hp
  have hpos : positions (relabelBlocks order X) = (positions X).map order.idxOf := by
    simp [positions, relabelBlocks, List.map_flatMap, List.flatMap_map]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hpos]
    refine List.Nodup.map_on ?_ cov.1.1
    intro a ha b hb h
    rw [← getElem_idxOf hord (hlt a ha), ← getElem_idxOf hord (hlt b hb)]
    simp only [h]
  · intro β hβ
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hβ
    rw [← cov.1.2 α hα, List.map_map]
    apply List.map_congr_left
    intro p hp
    exact relabelWord_idxOf hord (hlt p (List.mem_flatMap.mpr ⟨α, hα, hp⟩))
  · intro q
    rw [hpos, length_relabelWord hord]
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact idxOf_lt hord (hlt p hp)
    · intro hq
      have hqo : q < order.length := by rw [hord.length_eq, List.length_range]; exact hq
      have hp : order[q] < u.length := (mem_order hord).mp (List.getElem_mem hqo)
      refine List.mem_map.mpr ⟨order[q], (cov.2 _).mpr hp, ?_⟩
      exact (hord.nodup_iff.mpr List.nodup_range).idxOf_getElem _ _

/-- The parity table of the reversed spinors. -/
theorem parityTable_reversed {par : Fin spinors.size → ZMod 2} (hpar : ParityTable spinors par) :
    ParityTable (reversedSpinors spinors) (Fin.addCases par par) := by
  intro k ℓ hℓ hne
  induction k using Fin.addCases with
  | left k =>
    simp only [Fin.addCases_left] at hℓ hne ⊢
    exact hpar k ℓ hℓ hne
  | right k =>
    simp only [Fin.addCases_right] at hℓ hne ⊢
    have hne' : spinors.coeff k ℓ.reverse ≠ 0 := fun h => hne (by rw [h, mul_zero])
    obtain ⟨hl, hlt⟩ := (Factor.mem_validLists _ ℓ).mp hℓ
    simp only [List.length_reverse] at hl
    have hmem : ℓ.reverse ∈ Factor.validLists (spinors.sites k) := by
      rw [Factor.mem_validLists]
      refine ⟨by simpa using hl, fun j hj ht => ?_⟩
      have hj' : ℓ.length - 1 - j < ℓ.length := by simp at hj; omega
      have := hlt (ℓ.length - 1 - j) hj' (by simp; omega)
      rw [List.getElem_reverse]
      rw [List.getElem_reverse] at this
      convert this using 3
      omega
    rw [← hpar k _ hmem hne']
    unfold letterParities
    rw [← List.sum_reverse, List.reverse_zipWith (by simpa using hl.symm), List.reverse_reverse]

end Validity

end SymPlGH.Evaluation.Odd.Overlap
