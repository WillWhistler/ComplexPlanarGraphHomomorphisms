module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceBoxes
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLegTable
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceOccLabels

/-!
# Every leaf letter of the entrance is carried by at most two legs of boxes and readouts

The legs of a box on the nodes `g` carry the leaf letters of the nodes, each node of a program of leaves and duals of
leaves carrying each letter of the leaf below it once (`count_blockLabels`); so the legs of the boxes of the entrance
carry a leaf letter of the leaf `ℓ` at most as often as the boxes read `ℓ` (`count_boxLabels`). Darts after darts, the
boxes of a sector and the leg of the box of its edge read the leaves `secBases`; the walks of the faces take every
unshaded dart once and the sectors of a vertex are those of distinct darts, so every leaf letter is carried by at most
two legs, and by at most one leg when it is a letter of a readout (`ewf_leg_census`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P}

/-- The leaf below a node of a program of leaves and duals. -/
def rootN (ws : WordProgram) (n : ℕ) : ℕ :=
  match ws.getD n .empty with
  | .dual a => if a < n then rootN ws a else n
  | _ => n
termination_by n
decreasing_by omega

theorem rootN_dual {ws : WordProgram} {n a : ℕ} (h : ws.getD n .empty = .dual a) (ha : a < n) :
    rootN ws n = rootN ws a := by
  rw [rootN, h]; simp [ha]

theorem rootN_letter {ws : WordProgram} {n : ℕ} {c : ℕ} {o : Bool} (h : ws.getD n .empty = .letter c o) :
    rootN ws n = n := by
  rw [rootN, h]

variable (Cat) in
/-- **The leaf letters carried by the legs of a box** on the nodes `g`. -/
def blockLabels (ws : WordProgram) (g : List ℕ) : List (Option (ℕ × ℕ)) :=
  (List.range (Cat.flatW (legWord ws g)).length).map (Cat.traceList ws g)

section Block

variable {ws : WordProgram} (hP : ProgramOfLeaves ws)
include hP

theorem traceLeaf_root : ∀ n, n < ws.length → ∃ σ : ℕ → ℕ,
    (∀ k < Cat.flatLen ws n, Cat.traceLeaf ws (n + 1) n k = some (rootN ws n, σ k)) ∧
      ∀ k < Cat.flatLen ws n, ∀ k' < Cat.flatLen ws n, σ k = σ k' → k = k' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases hP n hn with ⟨c, o, hc⟩ | ⟨a, ha, hd⟩
    · have hg : ws.getD n .empty = .letter c o := by rw [List.getD_eq_getElem _ _ hn, hc]
      refine ⟨id, fun k _ => ?_, fun k _ k' _ h => h⟩
      rw [PlusCatalogue.traceLeaf, hg, rootN_letter hg]; rfl
    · have hg : ws.getD n .empty = .dual a := by rw [List.getD_eq_getElem _ _ hn, hd]
      obtain ⟨σa, hσa, hia⟩ := ih a ha (by omega)
      have hw : ws.word n = WordNode.dualWord (ws.word a) := efWord_dual ws n hn a ha hd
      have hla : Cat.flatLen ws n = Cat.flatLen ws a := by
        simp only [PlusCatalogue.flatLen]; rw [hw, length_flatW_dualWord]
      refine ⟨fun k => σa (Cat.flatLen ws a - 1 - k), fun k hk => ?_, fun k hk k' hk' h => ?_⟩
      · rw [PlusCatalogue.traceLeaf, hg]
        simp only [if_pos ha]
        rw [traceLeaf_fuel Cat ws a n (by omega), hσa _ (by omega), rootN_dual hg ha]
      · have := hia _ (by omega) _ (by omega) h
        omega

theorem count_traceLeaf (n : ℕ) (L : ℕ × ℕ) :
    ((List.range (Cat.flatLen ws n)).map (Cat.traceLeaf ws (n + 1) n)).count (some L) ≤
      if rootN ws n = L.1 then 1 else 0 := by
  by_cases hn : n < ws.length
  · have key := traceLeaf_root (Cat := Cat) hP n hn
    obtain ⟨σ, hσ, hinj⟩ := key
    have e : (List.range (Cat.flatLen ws n)).map (Cat.traceLeaf ws (n + 1) n) =
        (List.range (Cat.flatLen ws n)).map fun k => some (rootN ws n, σ k) :=
      List.map_congr_left fun k hk => hσ k (List.mem_range.mp hk)
    rw [e]
    split_ifs with hb
    · apply List.nodup_iff_count_le_one.mp
      refine List.Nodup.map_on (fun k hk k' hk' h => ?_) List.nodup_range
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
      exact hinj k (List.mem_range.mp hk) k' (List.mem_range.mp hk') h
    · rw [Nat.le_zero, List.count_eq_zero]
      intro hm
      obtain ⟨k, -, hk⟩ := List.mem_map.mp hm
      simp only [Option.some.injEq] at hk
      exact hb (by rw [← hk])
  · have hw : ws.word n = [] := by
      by_contra h; exact hn (lt_of_word_ne h)
    have h0 : Cat.flatLen ws n = 0 := by simp [PlusCatalogue.flatLen, hw, PlusCatalogue.flatW]
    rw [h0]; simp

/-- **The legs of a box carry each leaf letter at most as often as the box reads its leaf.** -/
theorem count_blockLabels (L : ℕ × ℕ) : ∀ g : List ℕ,
    (blockLabels Cat ws g).count (some L) ≤ (g.map (rootN ws)).count L.1
  | [] => by simp [blockLabels, legWord, PlusCatalogue.flatW]
  | n :: g => by
    have e : (Cat.flatW (legWord ws (n :: g))).length = Cat.flatLen ws n + (Cat.flatW (legWord ws g)).length := by
      simp [legWord, PlusCatalogue.flatW, PlusCatalogue.flatLen]
    have hsplit : blockLabels Cat ws (n :: g) =
        (List.range (Cat.flatLen ws n)).map (Cat.traceLeaf ws (n + 1) n) ++ blockLabels Cat ws g := by
      unfold blockLabels
      rw [e, List.range_add, List.map_append, List.map_map]
      congr 1
      · apply List.map_congr_left
        intro k hk
        simp [PlusCatalogue.traceList, List.mem_range.mp hk]
      · apply List.map_congr_left
        intro k _
        simp [PlusCatalogue.traceList]
    rw [hsplit, List.count_append, List.map_cons, List.count_cons]
    have h1 := count_traceLeaf (Cat := Cat) hP n L
    have h2 := count_blockLabels L g
    have e3 : (if (rootN ws n == L.1) = true then 1 else 0) = (if rootN ws n = L.1 then 1 else 0) := by simp
    rw [e3]
    split_ifs at h1 ⊢ <;> omega

end Block

/-! ## Counting over darts -/

theorem sum_flatMap' {α : Type} (f : α → List ℕ) : ∀ l : List α, (l.flatMap f).sum = (l.map fun a => (f a).sum).sum
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, List.sum_append, sum_flatMap' f l]

theorem sum_le_of_inj {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (σ : α → ℕ) (m : ℕ)
    (hσ : ∀ a ∈ l, σ a < m) (hinj : ∀ a ∈ l, ∀ b ∈ l, σ a = σ b → a = b) (F : ℕ → ℕ) :
    (l.map (F ∘ σ)).sum ≤ ((List.range m).map F).sum := by
  have hnd : (l.map σ).Nodup := List.Nodup.map_on (fun a ha b hb h => hinj a ha b hb h) hl
  have hsub : List.Subperm (l.map σ) (List.range m) :=
    hnd.subperm (fun k hk => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk; exact List.mem_range.mpr (hσ a ha))
  obtain ⟨l', hp, hs⟩ := hsub
  rw [← List.map_map, ← (hp.map F).sum_eq]
  exact List.Sublist.sum_le_sum (hs.map F) (fun _ _ => Nat.zero_le _)

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- The leaves read by the boxes of the sector of a dart and the leg of the box of its edge. -/
def dartBases (d : Fin (board D x).dartCount) : List ℕ :=
  rootN (entranceBase C x wt K banks).program (dartKeep x d) ::
    (dartGs x d).flatMap (List.map (rootN (entranceBase C x wt K banks).program))

theorem count_pairsGs (ℓ : ℕ) : ∀ l : List (Fin (board D x).dartCount),
    ((pairsGs x l).flatMap (List.map (rootN (entranceBase C x wt K banks).program))).count ℓ ≤
      (l.map fun d => (dartBases C x wt banks (K := K) d).count ℓ).sum
  | dR :: dL :: l => by
    have ih := count_pairsGs ℓ l
    simp only [pairsGs, List.flatMap_cons, List.flatMap_append, List.map_cons, List.sum_cons, List.count_append,
      dartBases, List.count_cons, List.map_nil, List.count_nil] at ih ⊢
    omega
  | [] => by simp [pairsGs]
  | [_] => by simp [pairsGs]

theorem count_faceGs (ℓ : ℕ) (d : Fin (board D x).dartCount) :
    ((faceGs x d).flatMap (List.map (rootN (entranceBase C x wt K banks).program))).count ℓ ≤
      ((faceWalk x d).map fun e => (dartBases C x wt banks (K := K) e).count ℓ).sum := by
  unfold faceGs
  rw [← List.sum_reverse, ← List.map_reverse]
  cases (faceWalk x d).reverse with
  | nil => simp
  | cons dR l =>
    cases l with
    | nil => simp
    | cons dL l => exact count_pairsGs C x wt banks ℓ _

/-- **The leaves read by the boxes of the entrance, dart after dart.** -/
theorem count_ewf_bases (ℓ : ℕ) :
    ((boxGs (entranceWithForms C x wt ops B banks).exprs).flatMap
      (List.map (rootN (entranceBase C x wt K banks).program))).count ℓ ≤
      (((faceStarts x).flatMap (faceWalk x)).map fun e => (dartBases C x wt banks (K := K) e).count ℓ).sum := by
  rw [ewf_boxGs, List.flatMap_assoc, List.count_flatMap, List.map_flatMap, sum_flatMap']
  apply List.sum_le_sum
  intro d _
  simpa [Function.comp_def, List.count_flatMap] using count_faceGs C x wt banks ℓ d

/-- **The leaves read at an unshaded dart.** -/
theorem dartBases_eq (hC : EntranceClassWires C) (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    dartBases C x wt banks (K := K) d =
      secBases (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d) := by
  set v := dartSite x d
  set m := halfDegree x v
  set o := siteOffset x v
  set k := sectorIndex x d
  have hk : k < m := ef_sectorIndex_lt x d hd
  have hm := halfDegree_pos x v
  have hlet : ∀ j, j < nodesPerSite m → (j = 0 ∨ (1 ≤ j ∧ j ≤ m) ∨ (2 * m < j ∧ j < 3 * m)) →
      rootN (entranceBase C x wt K banks).program (o + j) = o + j := by
    intro j hj hc
    have hg := baseGetD_site (K := K) C x wt banks v j hj
    unfold siteNode at hg
    split_ifs at hg
    all_goals first | exact rootN_letter hg | omega
  have hcd : ∀ j, 1 ≤ j → j ≤ m → rootN (entranceBase C x wt K banks).program (o + (m + j)) = o + j := by
    intro j h1 h2
    rw [rootN_dual (baseGetD_classDual (K := K) C x wt banks v h1 h2) (by omega)]
    exact hlet j (by unfold nodesPerSite; omega) (Or.inr (Or.inl ⟨h1, h2⟩))
  have hkn : rootN (entranceBase C x wt K banks).program (keepNode m o k) = keepNode m o k := by
    unfold keepNode
    split_ifs with h0
    · exact hlet 1 (by unfold nodesPerSite; omega) (Or.inr (Or.inl ⟨le_rfl, hm⟩))
    · rw [show o + 2 * m + k = o + (2 * m + k) by omega]
      exact hlet _ (by unfold nodesPerSite; omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hkd : rootN (entranceBase C x wt K banks).program (keepDual m o k) = keepNode m o k := by
    rw [rootN_dual (baseGetD_keepDual (K := K) C x wt banks v hk) (by unfold keepDual keepNode; split_ifs <;> omega),
      hkn]
  have ho : rootN (entranceBase C x wt K banks).program o = o := by
    simpa using hlet 0 (by unfold nodesPerSite; omega) (Or.inl rfl)
  unfold dartBases dartGs
  change rootN _ (keepNode m o k) :: (secGs m o k).flatMap _ = secBases m o k
  rw [hkn]
  unfold secGs secBases
  by_cases h1 : m = 1
  · have hk0 : k = 0 := by omega
    simp only [h1, if_true, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil]
    rw [ho, show o + 2 = o + (m + 1) by omega, hcd 1 le_rfl (by omega)]
    try simp [keepNode, hk0]
  · by_cases h0 : k = 0
    · simp [h1, h0, keepNode]
    · by_cases h2 : k + 1 < m
      · simp only [h1, h0, h2, if_false, if_true, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil]
        rw [hkd, show o + k + 1 = o + (k + 1) by omega, hlet (k + 1) (by unfold nodesPerSite; omega)
          (Or.inr (Or.inl ⟨by omega, by omega⟩)), show o + m + k = o + (m + k) by omega, hcd k (by omega) (by omega)]
        all_goals simp [keepNode, h0]
        all_goals omega
      · simp only [h1, h0, h2, if_false, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil, List.cons_append, List.nil_append]
        rw [hkd, hlet m (by unfold nodesPerSite; omega) (Or.inr (Or.inl ⟨by omega, le_rfl⟩)),
          show o + 2 * m - 1 = o + (m + (m - 1)) by omega, hcd (m - 1) (by omega) (by omega),
          show o + 2 * m = o + (m + m) by omega, hcd m (by omega) le_rfl, ho]
        all_goals simp [keepNode, h0]
        all_goals omega

theorem sum_filter_of_zero {α : Type} (p : α → Bool) (F : α → ℕ) : ∀ l : List α, (∀ e ∈ l, p e = false → F e = 0) →
    (l.map F).sum = ((l.filter p).map F).sum
  | [], _ => rfl
  | e :: l, h => by
    have ih := sum_filter_of_zero p F l (fun e' he' => h e' (by simp [he']))
    by_cases hp : p e = true
    · simp [List.filter_cons, hp, ih]
    · have : F e = 0 := h e (by simp) (by simpa using hp)
      simp [List.filter_cons, hp, ih, this]

theorem mem_secBases {m o k y : ℕ} (hm : 1 ≤ m) (hk : k < m) (h : y ∈ secBases m o k) :
    o ≤ y ∧ y < o + nodesPerSite m := by
  unfold secBases at h
  unfold nodesPerSite
  split_ifs at h <;> simp at h <;> omega

theorem secIdx_lt (e : Fin (board D x).dartCount) (he : icol x e = false) :
    sectorIndex x e < halfDegree x (dartSite x e) := ef_sectorIndex_lt x e he

variable (hC : EntranceClassWires C)
include hC

/-- **The leaves read by the boxes of the entrance, vertex by vertex.** -/
theorem count_darts_le (ℓ : ℕ) :
    (((faceStarts x).flatMap (faceWalk x)).map fun e => (dartBases C x wt banks (K := K) e).count ℓ).sum +
      (if ∃ v, ℓ = siteOffset x v then 1 else 0) ≤ 2 := by
  set l := (faceStarts x).flatMap (faceWalk x)
  have hnd : l.Nodup := nodup_flatten_faceWalks x
  have hcol : ∀ e ∈ l, icol x e = false := fun e he => unshaded_of_mem_walks x he
  have heq : ∀ e ∈ l, (dartBases C x wt banks (K := K) e).count ℓ =
      (secBases (halfDegree x (dartSite x e)) (siteOffset x (dartSite x e)) (sectorIndex x e)).count ℓ :=
    fun e he => by rw [dartBases_eq C x wt banks hC e (hcol e he)]
  rw [List.map_congr_left heq]
  by_cases hv : ∃ v, siteOffset x v ≤ ℓ ∧ ℓ < siteOffset x v + nodesPerSite (halfDegree x v)
  · obtain ⟨v, hv1, hv2⟩ := hv
    -- darts at other vertices read no leaf of `v`
    have hzero : ∀ e ∈ l, dartSite x e ≠ v →
        (secBases (halfDegree x (dartSite x e)) (siteOffset x (dartSite x e)) (sectorIndex x e)).count ℓ = 0 := by
      intro e he hne
      rw [List.count_eq_zero]
      intro hm
      have := mem_secBases (halfDegree_pos x _) (secIdx_lt x e (hcol e he)) hm
      rcases ef_siteOffset_disjoint x hne with h | h <;> omega
    have hsplit : (l.map fun e => (secBases (halfDegree x (dartSite x e)) (siteOffset x (dartSite x e))
        (sectorIndex x e)).count ℓ).sum =
        ((l.filter fun e => dartSite x e = v).map ((fun k => (secBases (halfDegree x v) (siteOffset x v) k).count ℓ) ∘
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
      (fun k => (secBases (halfDegree x v) (siteOffset x v) k).count ℓ)
    have htab := secBases_count (halfDegree x v) (siteOffset x v) ℓ (halfDegree_pos x v)
    have hr : (if ∃ w, ℓ = siteOffset x w then 1 else 0) ≤ (if ℓ = siteOffset x v then 1 else 0) := by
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
    have h0 : ∀ e ∈ l, (secBases (halfDegree x (dartSite x e)) (siteOffset x (dartSite x e))
        (sectorIndex x e)).count ℓ = 0 := by
      intro e he
      rw [List.count_eq_zero]
      intro hm
      have hb := mem_secBases (halfDegree_pos x _) (secIdx_lt x e (hcol e he)) hm
      have hb2 := hv (dartSite x e) hb.1
      omega
    rw [List.sum_eq_zero (fun c hc => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact h0 e he)]
    split_ifs with h1
    · omega
    · exact Nat.zero_le _

end Instance

end SymPlGH.Paper.Section14Record
