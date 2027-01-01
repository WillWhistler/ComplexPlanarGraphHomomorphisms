module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceSignedTrace
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceSharedLeaves

/-!
# The leaves read by the legs of the boxes of the entrance, with their orientations

The boxes of the sector `k` of a vertex, with the leg of the box of its edge, read the leaves `secA m o k` forwards
and the leaves `secB m o k` through a dual (`dartSBases_eq`). Over the entrance every leaf is read forwards at most
once and through a dual at most once, and the leaf of a readout never through a dual (`count_ewf_sbases_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-- **The leaves read by the boxes of the sector `k`** and the leg of the edge box on its wire, with their
orientations. -/
def secS (m o k : ℕ) : List (ℕ × Bool) :=
  if m = 1 then [(o + 1, false), (o + 1, true), (o, false)]
  else if k = 0 then [(o + 1, false)]
  else if k + 1 < m then [(o + 2 * m + k, false), (o + k + 1, false), (o + 2 * m + k, true), (o + k, true)]
  else [(o + 3 * m - 1, false), (o + m, false), (o + 3 * m - 1, true), (o + m - 1, true), (o + m, true), (o, false)]

theorem count_secS (m o k ℓ : ℕ) (b : Bool) :
    (secS m o k).count (ℓ, b) = if b then (secB m o k).count ℓ else (secA m o k).count ℓ := by
  unfold secS secA secB
  by_cases h1 : m = 1
  · cases b <;> simp only [h1, if_true, List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq,
      Bool.false_eq_true, and_false, and_true, Bool.true_eq_false, if_false] <;> split_ifs <;> omega
  · by_cases h0 : k = 0
    · cases b <;> simp only [h1, h0, if_true, if_false, List.count_cons, List.count_nil, beq_iff_eq,
        Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, Bool.true_eq_false] <;> split_ifs <;> omega
    · by_cases h2 : k + 1 < m
      · cases b <;> simp only [h1, h0, h2, if_true, if_false, List.count_cons, List.count_nil, beq_iff_eq,
          Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, Bool.true_eq_false] <;> split_ifs <;> omega
      · cases b <;> simp only [h1, h0, h2, if_true, if_false, List.count_cons, List.count_nil, beq_iff_eq,
          Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, Bool.true_eq_false] <;> split_ifs <;> omega

theorem table_secA (m o ℓ : ℕ) (hm : 1 ≤ m) : ((List.range m).map fun k => (secA m o k).count ℓ).sum ≤ 1 := by
  have hA := List.nodup_iff_count_le_one.mp (nodup_secA m o hm) ℓ
  rw [List.count_flatMap] at hA
  simpa [Function.comp_def] using hA

theorem table_secB (m o ℓ : ℕ) (hm : 1 ≤ m) :
    ((List.range m).map fun k => (secB m o k).count ℓ).sum + (if ℓ = o then 1 else 0) ≤ 1 := by
  have hB := List.nodup_iff_count_le_one.mp (nodup_secB m o hm) ℓ
  rw [List.count_append, List.count_flatMap, List.count_singleton] at hB
  simp only [Function.comp_def] at hB
  by_cases h : ℓ = o
  · subst h; simp at hB ⊢; omega
  · have : (o == ℓ) = false := by simp; omega
    simp [h, this] at hB ⊢; omega

theorem mem_secA_range {m o k y : ℕ} (hm : 1 ≤ m) (hk : k < m) (h : y ∈ secA m o k) :
    o ≤ y ∧ y < o + nodesPerSite m := by
  unfold secA at h; unfold nodesPerSite; split_ifs at h <;> simp at h <;> omega

theorem mem_secB_range {m o k y : ℕ} (hm : 1 ≤ m) (hk : k < m) (h : y ∈ secB m o k) :
    o ≤ y ∧ y < o + nodesPerSite m := by
  unfold secB at h; unfold nodesPerSite; split_ifs at h <;> simp at h <;> omega

section Instance

variable {P : PlusData} {Cat : PlusCatalogue P}
variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- The leaves read by the boxes of the sector of a dart and the leg of the box of its edge, with orientations. -/
def dartSBases (d : Fin (board D x).dartCount) : List (ℕ × Bool) :=
  sgnN (entranceBase C x wt K banks).program (dartKeep x d) ::
    (dartGs x d).flatMap (List.map (sgnN (entranceBase C x wt K banks).program))

theorem count_pairsGsS (L : ℕ × Bool) : ∀ l : List (Fin (board D x).dartCount),
    ((pairsGs x l).flatMap (List.map (sgnN (entranceBase C x wt K banks).program))).count L ≤
      (l.map fun d => (dartSBases C x wt banks (K := K) d).count L).sum
  | dR :: dL :: l => by
    have ih := count_pairsGsS L l
    simp only [pairsGs, List.flatMap_cons, List.flatMap_append, List.map_cons, List.sum_cons, List.count_append,
      dartSBases, List.count_cons, List.map_nil, List.count_nil] at ih ⊢
    omega
  | [] => by simp [pairsGs]
  | [_] => by simp [pairsGs]

theorem count_faceGsS (L : ℕ × Bool) (d : Fin (board D x).dartCount) :
    ((faceGs x d).flatMap (List.map (sgnN (entranceBase C x wt K banks).program))).count L ≤
      ((faceWalk x d).map fun e => (dartSBases C x wt banks (K := K) e).count L).sum := by
  unfold faceGs
  rw [← List.sum_reverse, ← List.map_reverse]
  cases (faceWalk x d).reverse with
  | nil => simp
  | cons dR l =>
    cases l with
    | nil => simp
    | cons dL l => exact count_pairsGsS C x wt banks L _

theorem count_ewf_sbases (L : ℕ × Bool) :
    ((boxGs (entranceWithForms C x wt ops B banks).exprs).flatMap
      (List.map (sgnN (entranceBase C x wt K banks).program))).count L ≤
      (((faceStarts x).flatMap (faceWalk x)).map fun e => (dartSBases C x wt banks (K := K) e).count L).sum := by
  rw [ewf_boxGs, List.flatMap_assoc, List.count_flatMap, List.map_flatMap, sum_flatMap']
  apply List.sum_le_sum
  intro d _
  simpa [Function.comp_def, List.count_flatMap] using count_faceGsS C x wt banks L d

/-- **The leaves read at an unshaded dart, with their orientations.** -/
theorem dartSBases_eq (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    dartSBases C x wt banks (K := K) d =
      secS (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d) := by
  set v := dartSite x d
  set m := halfDegree x v
  set o := siteOffset x v
  set k := sectorIndex x d
  have hk : k < m := ef_sectorIndex_lt x d hd
  have hm := halfDegree_pos x v
  have hlet : ∀ j, j < nodesPerSite m → (j = 0 ∨ (1 ≤ j ∧ j ≤ m) ∨ (2 * m < j ∧ j < 3 * m)) →
      sgnN (entranceBase C x wt K banks).program (o + j) = (o + j, false) := by
    intro j hj hc
    have hg := baseGetD_site (K := K) C x wt banks v j hj
    unfold siteNode at hg
    split_ifs at hg
    all_goals first | exact Prod.ext (rootN_letter hg) (parN_letter hg) | omega
  have hcd : ∀ j, 1 ≤ j → j ≤ m → sgnN (entranceBase C x wt K banks).program (o + (m + j)) = (o + j, true) := by
    intro j h1 h2
    have hd' := baseGetD_classDual (K := K) C x wt banks v h1 h2
    have := hlet j (by unfold nodesPerSite; omega) (Or.inr (Or.inl ⟨h1, h2⟩))
    simp only [sgnN, Prod.mk.injEq] at this ⊢
    rw [rootN_dual hd' (by omega), parN_dual hd' (by omega), this.1, this.2]
    simp
  have hkn : sgnN (entranceBase C x wt K banks).program (keepNode m o k) = (keepNode m o k, false) := by
    unfold keepNode
    split_ifs with h0
    · exact hlet 1 (by unfold nodesPerSite; omega) (Or.inr (Or.inl ⟨le_rfl, hm⟩))
    · rw [show o + 2 * m + k = o + (2 * m + k) by omega]
      exact hlet _ (by unfold nodesPerSite; omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hkd : sgnN (entranceBase C x wt K banks).program (keepDual m o k) = (keepNode m o k, true) := by
    have hd' := baseGetD_keepDual (K := K) C x wt banks v hk
    have hlt : keepNode m o k < keepDual m o k := by unfold keepDual keepNode; split_ifs <;> omega
    simp only [sgnN, Prod.mk.injEq] at hkn ⊢
    rw [rootN_dual hd' hlt, parN_dual hd' hlt, hkn.1, hkn.2]
    simp
  have ho : sgnN (entranceBase C x wt K banks).program o = (o, false) := by
    simpa using hlet 0 (by unfold nodesPerSite; omega) (Or.inl rfl)
  unfold dartSBases dartGs
  change sgnN _ (keepNode m o k) :: (secGs m o k).flatMap _ = secS m o k
  rw [hkn]
  unfold secGs secS
  by_cases h1 : m = 1
  · have hk0 : k = 0 := by omega
    simp only [h1, if_true, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil]
    rw [ho, show o + 2 = o + (m + 1) by omega, hcd 1 le_rfl (by omega)]
    simp [keepNode, hk0]
  · by_cases h0 : k = 0
    · simp [h1, h0, keepNode]
    · by_cases h2 : k + 1 < m
      · simp only [h1, h0, h2, if_false, if_true, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil]
        rw [hkd, show o + k + 1 = o + (k + 1) by omega, hlet (k + 1) (by unfold nodesPerSite; omega)
          (Or.inr (Or.inl ⟨by omega, by omega⟩)), show o + m + k = o + (m + k) by omega, hcd k (by omega) (by omega)]
        simp only [keepNode, h0, if_false, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
        all_goals omega
      · simp only [h1, h0, h2, if_false, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil, List.cons_append, List.nil_append]
        rw [hkd, hlet m (by unfold nodesPerSite; omega) (Or.inr (Or.inl ⟨by omega, le_rfl⟩)),
          show o + 2 * m - 1 = o + (m + (m - 1)) by omega, hcd (m - 1) (by omega) (by omega),
          show o + 2 * m = o + (m + m) by omega, hcd m (by omega) le_rfl, ho]
        simp only [keepNode, h0, if_false, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
        all_goals omega

/-- **A table of the leaves of each sector, summed over the unshaded darts.** -/
theorem count_darts_table (T : ℕ → ℕ → ℕ → List ℕ) (c ℓ : ℕ)
    (hT : ∀ m o k y, 1 ≤ m → k < m → y ∈ T m o k → o ≤ y ∧ y < o + nodesPerSite m)
    (htab : ∀ m o, 1 ≤ m → ((List.range m).map fun k => (T m o k).count ℓ).sum + (if ℓ = o then c else 0) ≤ 1) :
    (((faceStarts x).flatMap (faceWalk x)).map fun e =>
      (T (halfDegree x (dartSite x e)) (siteOffset x (dartSite x e)) (sectorIndex x e)).count ℓ).sum +
      (if ∃ v, ℓ = siteOffset x v then c else 0) ≤ 1 := by
  set l := (faceStarts x).flatMap (faceWalk x)
  have hnd : l.Nodup := nodup_flatten_faceWalks x
  have hcol : ∀ e ∈ l, icol x e = false := fun e he => unshaded_of_mem_walks x he
  by_cases hv : ∃ v, siteOffset x v ≤ ℓ ∧ ℓ < siteOffset x v + nodesPerSite (halfDegree x v)
  · obtain ⟨v, hv1, hv2⟩ := hv
    have hzero : ∀ e ∈ l, dartSite x e ≠ v →
        (T (halfDegree x (dartSite x e)) (siteOffset x (dartSite x e)) (sectorIndex x e)).count ℓ = 0 := by
      intro e he hne
      rw [List.count_eq_zero]
      intro hm
      have := hT _ _ _ _ (halfDegree_pos x _) (secIdx_lt x e (hcol e he)) hm
      rcases ef_siteOffset_disjoint x hne with h | h <;> omega
    have hsplit : (l.map fun e => (T (halfDegree x (dartSite x e)) (siteOffset x (dartSite x e))
        (sectorIndex x e)).count ℓ).sum =
        ((l.filter fun e => dartSite x e = v).map ((fun k => (T (halfDegree x v) (siteOffset x v) k).count ℓ) ∘
          sectorIndex x)).sum := by
      rw [sum_filter_of_zero (fun e => decide (dartSite x e = v)) _ l (fun e he hp => hzero e he (by simpa using hp))]
      congr 1
      apply List.map_congr_left
      intro e he
      simp only [List.mem_filter, decide_eq_true_eq] at he
      simp [he.2]
    rw [hsplit]
    have hle := sum_le_of_inj (l.filter fun e => dartSite x e = v) (hnd.filter _) (sectorIndex x) (halfDegree x v)
      (fun e he => by
        simp only [List.mem_filter, decide_eq_true_eq] at he
        have := ef_sectorIndex_lt x e (hcol e he.1); rw [ef_dartSite_eq] at he; rw [← he.2]; exact this)
      (fun a ha b hb h => by
        simp only [List.mem_filter, decide_eq_true_eq] at ha hb
        exact ef_sectorIndex_inj x (hcol a ha.1) (hcol b hb.1) (by rw [← ef_dartSite_eq, ← ef_dartSite_eq, ha.2, hb.2]) h)
      (fun k => (T (halfDegree x v) (siteOffset x v) k).count ℓ)
    have htv := htab (halfDegree x v) (siteOffset x v) (halfDegree_pos x v)
    have hr : (if ∃ w, ℓ = siteOffset x w then c else 0) ≤ (if ℓ = siteOffset x v then c else 0) := by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        obtain ⟨w, rfl⟩ := h1
        by_cases hw : w = v
        · exact h2 (by rw [hw])
        · have hw1 : 1 ≤ nodesPerSite (halfDegree x w) := by unfold nodesPerSite; omega
          rcases ef_siteOffset_disjoint x hw with h | h <;> omega
      · exact Nat.zero_le _
      · exact le_rfl
    omega
  · push_neg at hv
    have h0 : ∀ e ∈ l, (T (halfDegree x (dartSite x e)) (siteOffset x (dartSite x e))
        (sectorIndex x e)).count ℓ = 0 := by
      intro e he
      rw [List.count_eq_zero]
      intro hm
      have hb := hT _ _ _ _ (halfDegree_pos x _) (secIdx_lt x e (hcol e he)) hm
      have hb2 := hv (dartSite x e) hb.1
      omega
    rw [List.sum_eq_zero (fun c hc => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact h0 e he)]
    split_ifs with h1
    · obtain ⟨w, rfl⟩ := h1
      exfalso
      have := hv w le_rfl
      unfold nodesPerSite at this
      omega
    · exact Nat.zero_le _

/-- **Every leaf is read forwards at most once and through a dual at most once by the legs of the boxes of the
entrance, and the leaf of a readout never through a dual.** -/
theorem count_ewf_sbases_le (ℓ : ℕ) (b : Bool) :
    ((boxGs (entranceWithForms C x wt ops B banks).exprs).flatMap
      (List.map (sgnN (entranceBase C x wt K banks).program))).count (ℓ, b) +
      (if b ∧ ∃ v, ℓ = siteOffset x v then 1 else 0) ≤ 1 := by
  have h1 := count_ewf_sbases C x wt ops B banks (K := K) (ℓ, b)
  have hcol : ∀ e ∈ (faceStarts x).flatMap (faceWalk x), icol x e = false := fun e he => unshaded_of_mem_walks x he
  have heq : (((faceStarts x).flatMap (faceWalk x)).map fun e => (dartSBases C x wt banks (K := K) e).count (ℓ, b)) =
      ((faceStarts x).flatMap (faceWalk x)).map fun e => (if b then secB else secA) (halfDegree x (dartSite x e)) (siteOffset x (dartSite x e))
        (sectorIndex x e) |>.count ℓ := by
    apply List.map_congr_left
    intro e he
    rw [dartSBases_eq C x wt banks e (hcol e he), count_secS]
    cases b <;> rfl
  rw [heq] at h1
  cases b
  · have := count_darts_table x secA 0 ℓ (fun m o k y hm hk h => mem_secA_range hm hk h)
      (fun m o hm => by simpa using table_secA m o ℓ hm)
    simp only [Bool.false_eq_true, false_and, if_false] at this h1 ⊢
    omega
  · have := count_darts_table x secB 1 ℓ (fun m o k y hm hk h => mem_secB_range hm hk h)
      (fun m o hm => table_secB m o ℓ hm)
    simp only [true_and, if_true] at this h1 ⊢
    omega

end Instance

end SymPlGH.Paper.Section14Record
