module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain

/-!
# The fold of the templates of three parts per node (Lemma 14.36)

The keys of a node come in three parts (of its disc, of the discs and legs of its construction, of the local tensor in
its port). Written as templates (`Seg`: fixed tokens and references), the part `c` of the node `k` is the entry `3k + c`
of the fold of the templates (`assembleStep`), and a template of the node `k` refers to the parts of the nodes `R k`
it reads.

* `foldl_assembleStep_parts`: where every template of a marked node gives the wanted part from the wanted parts of the
  nodes it reads, the fold gives the wanted parts of every marked node;
* `assembleFold_parts_bound`: where the templates of a node refer only to the parts of the nodes it reads, at most one
  part of each, and every node is read at most once and only by later nodes, every state of the fold is at most
  `8 · (s + 1) ^ 2`, `s` the size of the input of the fold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB)
open scoped BigOperators

variable (T : List (Option (List Seg))) (n : ℕ) (R : ℕ → List ℕ) (M : ℕ → Prop)

theorem accAt_full_getD (hT : T.length = 3 * n) {q : ℕ} (hq : q < 3 * n) :
    (T.foldl assembleStep []).getD q none =
      assemble (T.getD q none) (fun j => (accAt T q).getD j none) := by
  have hfull : T.foldl assembleStep [] = accAt T (3 * n) := by rw [accAt, ← hT, List.take_length]
  rw [hfull, accAt_getD T (3 * n) (q + 1) q (by omega) (by omega) (by omega), accAt_succ T q (by omega),
    List.getD_append_right _ _ _ _ (by rw [length_accAt T q (by omega)])]
  simp [length_accAt T q (by omega)]

theorem accAt_eq_full_getD (hT : T.length = 3 * n) {q j : ℕ} (hq : q ≤ 3 * n) (hj : j < q) :
    (accAt T q).getD j none = (T.foldl assembleStep []).getD j none := by
  have hfull : T.foldl assembleStep [] = accAt T (3 * n) := by rw [accAt, ← hT, List.take_length]
  rw [hfull, accAt_getD T (3 * n) q j hq (by omega) hj]

/-- **The fold gives the wanted parts of every marked node**, where every template of a marked node gives its part
from the wanted parts of the nodes it reads, which are earlier and marked. -/
theorem foldl_assembleStep_parts (G : ℕ → Option (List CToken)) (hT : T.length = 3 * n)
    (hR : ∀ k < n, M k → ∀ a ∈ R k, a < k ∧ M a)
    (htm : ∀ k < n, M k → ∀ c < 3, ∀ acc : List (Option (List CToken)),
      (∀ a ∈ R k, ∀ c' < 3, acc.getD (3 * a + c') none = G (3 * a + c')) →
        assemble (T.getD (3 * k + c) none) (fun j => acc.getD j none) = G (3 * k + c)) :
    ∀ k < n, M k → ∀ c < 3, (T.foldl assembleStep []).getD (3 * k + c) none = G (3 * k + c) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hm c hc
    rw [accAt_full_getD T n hT (by omega)]
    apply htm k hk hm c hc
    intro a ha c' hc'
    obtain ⟨hak, hma⟩ := hR k hk hm a ha
    rw [accAt_eq_full_getD T n hT (by omega) (by omega)]
    exact ih a hak (by omega) hma c' hc'

theorem sum_range_three (L : ℕ → ℕ) : ∀ n : ℕ,
    ∑ i ∈ Finset.range n, (L (3 * i) + L (3 * i + 1) + L (3 * i + 2)) = ∑ q ∈ Finset.range (3 * n), L q
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_three L m, show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      ring

/-- The largest size of the three parts of a node. -/
def partsMax (μ : ℕ → ℕ) (a : ℕ) : ℕ := max (μ (3 * a)) (max (μ (3 * a + 1)) (μ (3 * a + 2)))

theorem le_partsMax (μ : ℕ → ℕ) (a c : ℕ) (hc : c < 3) : μ (3 * a + c) ≤ partsMax μ a := by
  unfold partsMax
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem partsMax_le (μ : ℕ → ℕ) (a B : ℕ) (h : ∀ c < 3, μ (3 * a + c) ≤ B) : partsMax μ a ≤ B := by
  unfold partsMax
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  simp only [Nat.add_zero] at h0
  omega

/-- **Every state of the fold of the templates of three parts per node is at most `8 · (s + 1) ^ 2`**, where the
templates of a node refer only to earlier entries and to at most one part of each node it reads, and every node is
read at most once and only by later nodes. -/
theorem assembleFold_parts_bound (hT : T.length = 3 * n)
    (hlt : ∀ k < n, ∀ c < 3, ∀ q ∈ segRefs (T.getD (3 * k + c) none), q < 3 * k)
    (hsum : ∀ k < n, ∀ c < 3, ∀ μ : ℕ → ℕ,
      ((segRefs (T.getD (3 * k + c) none)).map μ).sum ≤ ((R k).map (partsMax μ)).sum)
    (hlin : ∀ j, ((readBy R n).count j) ≤ 1) (hback : ∀ k < n, ∀ a ∈ R k, a < k) :
    ∀ consumed remaining, T = consumed ++ remaining →
      AccB.size (consumed.foldl assembleStep []) ≤
        8 * ((prodBitEncoding AccB (listBitEncoding TmB)).size ([], T) + 1) ^ 2 := by
  intro consumed remaining hsplit
  have hm : consumed.length ≤ T.length := by rw [hsplit]; simp
  have hc : consumed = T.take consumed.length := by rw [hsplit]; simp
  have hF : consumed.foldl assembleStep [] = accAt T consumed.length := by rw [accAt, ← hc]
  rw [hF]
  set μ : ℕ → ℕ := fun j => OTB.size ((T.foldl assembleStep []).getD j none)
  set L : ℕ → ℕ := fun q => TmB.size (T.getD q none) + 3
  set L' : ℕ → ℕ := fun k => L (3 * k) + L (3 * k + 1) + L (3 * k + 2)
  have hent : ∀ k < n, ∀ c < 3, μ (3 * k + c) ≤ L' k + ((R k).map (partsMax μ)).sum := by
    intro k hk c hc
    have he := accAt_full_getD T n hT (q := 3 * k + c) (by omega)
    have hs := assemble_size (T.getD (3 * k + c) none) (accAt T (3 * k + c))
    have heq : ((segRefs (T.getD (3 * k + c) none)).map fun a => OTB.size ((accAt T (3 * k + c)).getD a none)).sum =
        ((segRefs (T.getD (3 * k + c) none)).map μ).sum := by
      congr 1
      apply List.map_congr_left
      intro a ha
      simp only [μ]
      rw [accAt_eq_full_getD T n hT (by omega) (by have := hlt k hk c hc a ha; omega)]
    have h2 := hsum k hk c hc μ
    have hL : L (3 * k + c) ≤ L' k := by
      simp only [L']
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> (try simp only [Nat.add_zero]) <;> omega
    have hμk : μ (3 * k + c) =
        OTB.size (assemble (T.getD (3 * k + c) none) (fun j => (accAt T (3 * k + c)).getD j none)) := by
      simp only [μ]; rw [he]
    rw [hμk]
    simp only [L] at hL
    omega
  have hstep : ∀ k < n, partsMax μ k ≤ L' k + ((R k).map (partsMax μ)).sum :=
    fun k hk => partsMax_le μ k _ (fun c hc => hent k hk c hc)
  obtain ⟨-, hμ⟩ := linear_size_le (partsMax μ) R L' n hstep hlin hback n le_rfl
  have hL : ∑ i ∈ Finset.range n, L' i ≤ 2 * (listBitEncoding TmB).size T := by
    rw [sum_range_three L n, ← hT, sum_range_getD (fun o => TmB.size o + 3) none T, tmb_list_size]
    have h3 : (T.map fun o => TmB.size o + 3).sum ≤ 3 * (T.map fun o => TmB.size o + 1).sum := by
      rw [← List.sum_map_mul_left]
      apply List.sum_le_sum
      intro o _
      omega
    omega
  have hlen : T.length ≤ (listBitEncoding TmB).size T := by
    rw [tmb_list_size]
    have : T.length ≤ (T.map fun o => TmB.size o + 1).sum := by
      have := List.length_le_sum_of_one_le (T.map fun o => TmB.size o + 1) (by simp)
      simpa using this
    omega
  have hel : ∀ x ∈ (accAt T consumed.length).map (fun o => OTB.size o + 1),
      x ≤ 2 * (listBitEncoding TmB).size T + 1 := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
    rw [length_accAt T _ hm] at hj
    have hg : (accAt T consumed.length)[j] = (T.foldl assembleStep []).getD j none := by
      rw [← accAt_eq_full_getD T n hT (by omega) hj,
        List.getD_eq_getElem _ _ (by rw [length_accAt T _ hm]; exact hj)]
    rw [hg]
    have hj3 : j = 3 * (j / 3) + j % 3 := (Nat.div_add_mod j 3).symm
    have h1 : μ j ≤ partsMax μ (j / 3) := by
      have := le_partsMax μ (j / 3) (j % 3) (Nat.mod_lt _ (by omega))
      rw [← hj3] at this
      exact this
    have h2 := hμ (j / 3) (by omega)
    change μ j + 1 ≤ _
    omega
  have hsum := List.sum_le_length_nsmul _ _ hel
  rw [List.length_map, length_accAt T _ hm, smul_eq_mul] at hsum
  have hmT := le_trans hm hlen
  rw [accB_size, prodBitEncoding_size]
  generalize (listBitEncoding TmB).size T = S at *
  generalize ((accAt T consumed.length).map fun o => OTB.size o + 1).sum = Sm at hsum ⊢
  generalize consumed.length = mm at hsum hmT
  have h1 : Sm ≤ S * (2 * S + 1) := le_trans hsum (Nat.mul_le_mul_right _ hmT)
  have hX := Nat.pow_le_pow_left (show S + 2 ≤ 2 * AccB.size [] + 1 + S + 1 by omega) 2
  have h3 : 2 * (S * (2 * S + 1) + 1) ≤ 8 * (S + 2) ^ 2 := by ring_nf; nlinarith
  calc 2 * (Sm + 1) ≤ 2 * (S * (2 * S + 1) + 1) := by omega
    _ ≤ 8 * (S + 2) ^ 2 := h3
    _ ≤ 8 * (2 * AccB.size [] + 1 + S + 1) ^ 2 := Nat.mul_le_mul_left 8 hX

end SymPlGH.Paper.Section14Record
