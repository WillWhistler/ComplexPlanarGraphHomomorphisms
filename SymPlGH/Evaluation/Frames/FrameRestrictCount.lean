module

public import SymPlGH.Evaluation.Frames.FrameRestrictPassage
public import SymPlGH.Core.Physical.PhysicalExchangeLocality

/-!
# Forgetting one slot of the regular frame: the count of free labels (Section 13)

Lemma 13.19 (the frame splits by the equality patterns, and the regular part `K = OA` consists of bijective
lists) and Lemma 15.17 (the old codes inside the regular opening of the extended family).

Let `sort` give the sorts of the slots `0, …, N`, let `Q'` and `Q` be the regular projections of the
frames on all slots and on the slots `1, …, N`, and let `H v = 1 ⊗ v` place an element of the frame
on the slots `1, …, N` as the element constant in slot `0` (`headMat`). Let `m` be the number of the
slots `1, …, N` of the sort of slot `0`.

* `fQ_succ_eq`: in the algebra of pair tests, the regular projection of all slots is the regular
  projection of the slots `1, …, N`, placed on them, times `1 − ∑_j e_{0j}`: the pair tests through
  slot `0` are orthogonal on regular lists of the slots `1, …, N`
  (`e_{0i} e_{0j} = e_{0i} e_{0j} e_{ij}`, `eqE_trans`).
* `regularProjectionOn_succ`: on the sector, `Q' = (1 ⊗ Q)(1 − ∑_j E_j)` with `E_j` the pair test
  between slot `0` and slot `j` read on the sector.
* `headMat_adj_pairTest_headMat`: `Hᴴ E_j H` is `1` when slot `j` has the sort of slot `0`, and `0`
  otherwise. In the fused code the summed slot `0` passes the exchanges of the other slots
  (`localize_mulHead`), and summing the coordinate equality test over its first label gives the
  identity.
* `regular_headMat_count`: hence `Q Hᴴ Q' H Q = (|X (sort 0)| − m) · Q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Finset SymPlGH.Evaluation.Odd.Opened Equiv
open scoped Kronecker

/-- **Orthogonal complements multiply to the complement of the sum.** -/
theorem mul_prod_one_sub_eq {A β : Type} [CommRing A] [DecidableEq β] (q : A) (x : β → A) (U : Finset β)
    (orth : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → q * (x i * x j) = 0) :
    q * ∏ j ∈ U, (1 - x j) = q * (1 - ∑ j ∈ U, x j) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have ih' := ih (fun i hi j hj hij => orth i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    have h0 : q * (x a * ∑ j ∈ U, x j) = 0 := by
      rw [mul_sum, mul_sum]
      exact sum_eq_zero fun j hj => orth a (mem_insert_self a U) j (mem_insert_of_mem hj)
        (fun e => ha (e ▸ hj))
    calc q * ((1 - x a) * ∏ j ∈ U, (1 - x j)) = (1 - x a) * (q * ∏ j ∈ U, (1 - x j)) := by ring
      _ = (1 - x a) * (q * (1 - ∑ j ∈ U, x j)) := by rw [ih']
      _ = q * (1 - (x a + ∑ j ∈ U, x j)) := by linear_combination h0

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **Elements of the algebra of pair tests commute with the sort projections.** -/
theorem eqAlg_commute_sortProjection (m : ℕ) (w : Fin (m + 2) → σ) (x : F.eqAlg m) :
    (x : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) * F.sortProjection w =
      F.sortProjection w * x := by
  have le : F.eqAlg m ≤ Subalgebra.centralizer ℂ {F.sortProjection w} := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact (F.fTest_sortProjection m i j w).symm
  have mem := le x.property
  rw [Subalgebra.mem_centralizer_iff] at mem
  exact (mem _ rfl).symm

/-- **The regular projection of a frame is idempotent.** -/
theorem regularProjectionOn_mul_self {m : ℕ} (w : Fin (m + 2) → σ) :
    F.regularProjectionOn w * F.regularProjectionOn w = F.regularProjectionOn w := by
  have hΛQ := F.fusedRegular_sortProjection m w
  have hJJ := F.sectorMat_range w
  have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
    rw [← hJJ, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
  change (F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w * ((F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w) =
    (F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w
  calc (F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w * ((F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w)
      = (F.sectorMat w)ᴴ * (F.fQ m * (F.sortProjection w * (F.fQ m * F.sectorMat w))) := by
        rw [← hJJ]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w)ᴴ * (F.fQ m * (F.fQ m * (F.sortProjection w * F.sectorMat w))) := by
        rw [← Matrix.mul_assoc (F.sortProjection w), ← hΛQ, Matrix.mul_assoc]
    _ = _ := by
        rw [hΛJ, ← Matrix.mul_assoc (F.fQ m), show F.fQ m * F.fQ m = F.fQ m from
          F.fused.regularProjection_idem () m]
        simp only [Matrix.mul_assoc]

/-- **The regular projection of a frame is self-adjoint.** -/
theorem regularProjectionOn_conjTranspose {m : ℕ} (w : Fin (m + 2) → σ) :
    (F.regularProjectionOn w)ᴴ = F.regularProjectionOn w := by
  change ((F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w)ᴴ = (F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    show (F.fQ m)ᴴ = F.fQ m from F.fused.regularProjection_adjoint () m, Matrix.mul_assoc]

/-- **A pair test kills the lists whose two labels have different sorts.** -/
theorem fTest_mul_sortsDiffer (m : ℕ) (i j : Fin (m + 2)) :
    F.fTest m i j * diagonal (fun z : Fin (m + 2) → F.Pt => if (z i).1 = (z j).1 then (0 : ℂ) else 1) = 0 := by
  have hdec : diagonal (fun z : Fin (m + 2) → F.Pt => if (z i).1 = (z j).1 then (0 : ℂ) else 1) =
      ∑ w ∈ univ.filter (fun w : Fin (m + 2) → σ => w i ≠ w j), F.sortProjection w := by
    ext z z'
    rw [Matrix.sum_apply, Finset.sum_filter]
    simp only [diagonal_apply, sortProjection]
    by_cases hz : z = z'
    · subst hz
      simp only [ite_true]
      rw [Finset.sum_eq_single (fun k => (z k).1)]
      · by_cases h : (z i).1 = (z j).1 <;> simp [h]
      · intro w _ hw
        have : ¬ ∀ k, (z k).1 = w k := fun h => hw (funext fun k => (h k).symm)
        simp [this]
      · simp
    · simp [hz]
  rw [hdec, Matrix.mul_sum]
  refine sum_eq_zero fun w hw => ?_
  simp only [mem_filter, mem_univ, true_and] at hw
  exact F.fTest_sortProjection_eq_zero m w hw

section Split

variable (n : ℕ)

/-- The pairs of distinct slots among the slots `1, …, N`, as pairs of all slots. -/
abbrev tailPairs : Finset (Fin ((n + 1) + 2) × Fin ((n + 1) + 2)) :=
  (univ.filter fun p : Fin (n + 2) × Fin (n + 2) => p.1 ≠ p.2).map
    ((Fin.succEmb (n + 2)).prodMap (Fin.succEmb (n + 2)))

/-- The pairs of distinct slots among the tail slots are pairs of distinct slots. -/
theorem tailPairs_subset :
    tailPairs n ⊆ univ.filter fun p : Fin ((n + 1) + 2) × Fin ((n + 1) + 2) => p.1 ≠ p.2 := by
  intro p hp
  simp only [tailPairs, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_prodMap] at hp ⊢
  obtain ⟨q, hq, rfl⟩ := hp
  simpa using hq

/-- The pairs `(0, j + 1)`. -/
def headLeft : Fin (n + 2) ↪ Fin ((n + 1) + 2) × Fin ((n + 1) + 2) :=
  ⟨fun j => (0, j.succ), fun _ _ h => Fin.succ_injective _ (Prod.mk.inj h).2⟩

/-- The pairs `(j + 1, 0)`. -/
def headRight : Fin (n + 2) ↪ Fin ((n + 1) + 2) × Fin ((n + 1) + 2) :=
  ⟨fun j => (j.succ, 0), fun _ _ h => Fin.succ_injective _ (Prod.mk.inj h).1⟩

/-- The pairs of distinct slots not among the tail pairs are those involving the head slot. -/
theorem headPairs_eq :
    (univ.filter fun p : Fin ((n + 1) + 2) × Fin ((n + 1) + 2) => p.1 ≠ p.2) \ tailPairs n =
      univ.map (headLeft n) ∪ univ.map (headRight n) := by
  ext ⟨a, b⟩
  simp only [tailPairs, mem_sdiff, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coe_prodMap,
    mem_union, not_exists, not_and, Prod.map, headLeft, headRight, Function.Embedding.coeFn_mk,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hne, hnot⟩
    by_cases ha : a = 0
    · subst ha
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Ne.symm hne)
      exact Or.inl ⟨j, rfl⟩
    · by_cases hb : b = 0
      · subst hb
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr ha
        exact Or.inr ⟨i, rfl⟩
      · exfalso
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr ha
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hb
        exact hnot (i, j) (fun e => hne (by simp only at e; rw [e])) rfl rfl
  · intro h
    rcases h with ⟨j, h⟩ | ⟨j, h⟩
    · change ((0 : Fin ((n + 1) + 2)), j.succ) = (a, b) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨fun e => Fin.succ_ne_zero j e.symm, fun x _ e _ => Fin.succ_ne_zero _ e⟩
    · change (j.succ, (0 : Fin ((n + 1) + 2))) = (a, b) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨fun e => Fin.succ_ne_zero j e, fun x _ _ e => Fin.succ_ne_zero _ e⟩

/-- **The regular projection of all slots splits off the slot `0`** (in the algebra of pair tests). -/
theorem fQ_succ_eq_prod :
    letI := F.eqRing (n + 1)
    (∏ p ∈ univ.filter (fun p : Fin ((n + 1) + 2) × Fin ((n + 1) + 2) => p.1 ≠ p.2),
        (1 - F.eqE (n + 1) p.1 p.2) : F.eqAlg (n + 1)) =
      (∏ p ∈ tailPairs n, (1 - F.eqE (n + 1) p.1 p.2)) *
        (1 - ∑ j : Fin (n + 2), F.eqE (n + 1) 0 j.succ) := by
  let _ := F.eqRing (n + 1)
  set q := ∏ p ∈ tailPairs n, (1 - F.eqE (n + 1) p.1 p.2)
  have hdisj : Disjoint (univ.map (headLeft n)) (univ.map (headRight n)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [mem_map, mem_univ, true_and, headLeft, headRight, Function.Embedding.coeFn_mk] at hp hp'
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, hj⟩ := hp'
    exact Fin.succ_ne_zero i (Prod.mk.inj hj).2.symm
  have hhead : ∏ p ∈ (univ.filter fun p : Fin ((n + 1) + 2) × Fin ((n + 1) + 2) => p.1 ≠ p.2) \ tailPairs n,
      (1 - F.eqE (n + 1) p.1 p.2) = ∏ j : Fin (n + 2), (1 - F.eqE (n + 1) 0 j.succ) := by
    rw [headPairs_eq, prod_union hdisj, prod_map, prod_map]
    have e : ∏ j : Fin (n + 2), (1 - F.eqE (n + 1) (headRight n j).1 (headRight n j).2) =
        ∏ j : Fin (n + 2), (1 - F.eqE (n + 1) 0 j.succ) :=
      Finset.prod_congr rfl fun j _ => by rw [F.eqE_symm]; rfl
    rw [e]
    exact prod_one_sub_sq _ (fun j => F.eqE_idem (n + 1) 0 j.succ)
  rw [← prod_sdiff (tailPairs_subset n), hhead, mul_comm]
  refine mul_prod_one_sub_eq q _ univ (fun i _ j _ hij => ?_)
  have hq : q * (1 - F.eqE (n + 1) i.succ j.succ) = q := by
    have hmem : ({(i.succ, j.succ)} : Finset (Fin ((n + 1) + 2) × Fin ((n + 1) + 2))) ⊆ tailPairs n := by
      intro p hp
      rw [mem_singleton] at hp
      subst hp
      simp only [tailPairs, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_prodMap]
      exact ⟨(i, j), hij, rfl⟩
    have := prod_mul_prod_of_subset hmem (fun p => 1 - F.eqE (n + 1) p.1 p.2)
      (fun p => by have := F.eqE_idem (n + 1) p.1 p.2; linear_combination this)
    rwa [prod_singleton] at this
  have ht := F.eqE_trans (n + 1) i.succ 0 j.succ
  rw [F.eqE_symm (n + 1) i.succ 0] at ht
  linear_combination (-(F.eqE (n + 1) 0 i.succ * F.eqE (n + 1) 0 j.succ)) * hq - q * ht

end Split

section Sector

variable {n : ℕ} (sort : Fin ((n + 1) + 2) → σ)

/-- The pair test between slot `0` and slot `j + 1`, read on the sector. -/
abbrev headTest (j : Fin (n + 2)) : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  (F.sectorMat sort)ᴴ * F.fTest (n + 1) 0 j.succ * F.sectorMat sort

/-- **On the sector, `Q' = (1 ⊗ Q)(1 − ∑_j E_j)`.** -/
theorem regularProjectionOn_succ :
    F.regularProjectionOn sort =
      F.headKron sort (F.regularProjectionOn (tailSort sort)) * (1 - ∑ j, F.headTest sort j) := by
  let _ := F.eqRing (n + 1)
  let _ := F.eqRing n
  have cons : PreservesConsecutivePorts (Fin.succEmb (n + 2)) := by intro i; simp
  set J := F.sectorMat sort
  set Λ := F.sortProjection sort
  set q : F.eqAlg (n + 1) := ∏ p ∈ tailPairs n, (1 - F.eqE (n + 1) p.1 p.2)
  set b : F.eqAlg (n + 1) := 1 - ∑ j : Fin (n + 2), F.eqE (n + 1) 0 j.succ
  have hq : (q : Matrix (Fin ((n + 1) + 2) → F.Pt) (Fin ((n + 1) + 2) → F.Pt) ℂ) =
      localizeMatrix (Fin.succEmb (n + 2)) (F.fQ n) := by
    have hloc := F.val_prod_localize (m := n) (M := n + 1) (Fin.succEmb (n + 2)) cons
      (univ.filter fun p : Fin (n + 2) × Fin (n + 2) => p.1 ≠ p.2)
    rw [F.fQ_eq_prod n, ← hloc]
    change ((∏ p ∈ tailPairs n, (1 - F.eqE (n + 1) p.1 p.2) : F.eqAlg (n + 1)) :
      Matrix (Fin ((n + 1) + 2) → F.Pt) (Fin ((n + 1) + 2) → F.Pt) ℂ) = _
    rw [prod_map]
    rfl
  have hb : (b : Matrix (Fin ((n + 1) + 2) → F.Pt) (Fin ((n + 1) + 2) → F.Pt) ℂ) =
      1 - ∑ j : Fin (n + 2), F.fTest (n + 1) 0 j.succ := by
    change 1 - ((∑ j : Fin (n + 2), F.eqE (n + 1) 0 j.succ : F.eqAlg (n + 1)) :
      Matrix (Fin ((n + 1) + 2) → F.Pt) (Fin ((n + 1) + 2) → F.Pt) ℂ) = _
    rw [F.coe_sum_eqAlg]
    rfl
  have hfQ : F.fQ (n + 1) = (q : Matrix _ _ ℂ) * (b : Matrix _ _ ℂ) := by
    rw [F.fQ_eq_prod (n + 1), F.fQ_succ_eq_prod n, F.coe_mul_eqAlg]
  have hJJ : J * Jᴴ = Λ := F.sectorMat_range sort
  have hJiso : Jᴴ * J = 1 := F.sectorMat_iso sort
  have hΛJ : Λ * J = J := by rw [← hJJ, Matrix.mul_assoc, hJiso, Matrix.mul_one]
  have hbΛ : (b : Matrix (Fin ((n + 1) + 2) → F.Pt) (Fin ((n + 1) + 2) → F.Pt) ℂ) * Λ =
      Λ * (b : Matrix (Fin ((n + 1) + 2) → F.Pt) (Fin ((n + 1) + 2) → F.Pt) ℂ) :=
    F.eqAlg_commute_sortProjection (n + 1) sort b
  have hbJ : (b : Matrix (Fin ((n + 1) + 2) → F.Pt) (Fin ((n + 1) + 2) → F.Pt) ℂ) * J =
      J * (Jᴴ * (b : Matrix (Fin ((n + 1) + 2) → F.Pt) (Fin ((n + 1) + 2) → F.Pt) ℂ) * J) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJJ, ← hbΛ, Matrix.mul_assoc, hΛJ]
  change Jᴴ * F.fQ (n + 1) * J = _
  rw [hfQ, Matrix.mul_assoc Jᴴ, Matrix.mul_assoc, hbJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hq,
    F.sector_localize_succ sort]
  congr 1
  rw [hb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hJiso, Matrix.mul_sum, Matrix.sum_mul]

/-- The elements constant in slot `0`, in the fused frame. -/
def fusedHead (N : ℕ) : Matrix (Fin (N + 1) → F.Pt) (Fin N → F.Pt) ℂ :=
  Matrix.of fun z v => if Fin.tail z = v then 1 else 0

/-- **The sector of the elements constant in slot `0`**: `J' H = Λ' H_f J`. -/
theorem sectorMat_mul_headMat :
    F.sectorMat sort * F.headMat sort =
      F.sortProjection sort * F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort) := by
  ext z v
  rw [Matrix.mul_assoc, sortProjection, diagonal_mul]
  have hR : (F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort)) z v =
      if Fin.tail z = F.sectorEmb (tailSort sort) v then 1 else 0 := by
    simp only [Matrix.mul_apply, fusedHead, sectorMat, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, sum_ite_eq',
      mem_univ, ite_true]
  rw [hR]
  simp only [Matrix.mul_apply, sectorMat, headMat, of_apply, ite_mul, one_mul, zero_mul]
  by_cases hz : ∀ i, (z i).1 = sort i
  · obtain ⟨x0, rfl⟩ := (F.inSector_iff sort z).1 hz
    rw [Finset.sum_eq_single x0 (fun x _ hx => by
      have : F.sectorEmb sort x0 ≠ F.sectorEmb sort x := fun e => hx (F.sectorEmb_injective sort e).symm
      simp [this]) (by simp)]
    have htail : Fin.tail (F.sectorEmb sort x0) = F.sectorEmb (tailSort sort) (Fin.tail x0) := rfl
    have hin : ∀ i, (F.sectorEmb sort x0 i).1 = sort i := fun i => rfl
    rw [htail]
    simp only [hin, implies_true, ite_true, one_mul, (F.sectorEmb_injective (tailSort sort)).eq_iff]
  · simp only [hz, ite_false, zero_mul]
    refine sum_eq_zero fun x _ => ?_
    have : z ≠ F.sectorEmb sort x := fun e => hz (by rw [e]; exact fun i => rfl)
    simp [this]

variable (N : ℕ)

/-- **A summed first slot passes operators on the other slots.** -/
theorem localize_mul_fusedHead (V : Matrix (Fin (N + 2) → F.Pt) (Fin (N + 2) → F.Pt) ℂ) :
    localizeMatrix (Fin.succEmb (N + 2)) V * F.fusedHead (N + 2) = F.fusedHead (N + 2) * V := by
  ext z v
  simp only [Matrix.mul_apply, fusedHead, of_apply, localizeMatrix_apply, equalOffPorts_succEmb, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [Finset.sum_eq_single (Fin.cons (z 0) v : Fin ((N + 1) + 2) → F.Pt)]
  · simp only [Fin.tail_cons, Fin.cons_zero, ite_true]
    rfl
  · intro x _ hx
    by_cases ht : Fin.tail x = v
    · by_cases h0 : z 0 = x 0
      · exfalso; apply hx; rw [← ht, h0]; exact (Fin.cons_self_tail x).symm
      · simp [ht, h0]
    · simp [ht]
  · simp

/-- The adjoint fused head map times the localized `V` is `V` times the adjoint fused head map. -/
theorem fusedHead_adj_mul_localize (V : Matrix (Fin (N + 2) → F.Pt) (Fin (N + 2) → F.Pt) ℂ) :
    (F.fusedHead (N + 2))ᴴ * localizeMatrix (Fin.succEmb (N + 2)) V = V * (F.fusedHead (N + 2))ᴴ := by
  ext v z
  simp only [Matrix.mul_apply, conjTranspose_apply, fusedHead, of_apply, apply_ite star, star_one, star_zero,
    localizeMatrix_apply, equalOffPorts_succEmb, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  rw [Finset.sum_eq_single (Fin.cons (z 0) v : Fin ((N + 1) + 2) → F.Pt)]
  · simp only [Fin.tail_cons, Fin.cons_zero, ite_true]
    rfl
  · intro x _ hx
    by_cases ht : Fin.tail x = v
    · by_cases h0 : x 0 = z 0
      · exfalso; apply hx; rw [← ht, ← h0]; exact (Fin.cons_self_tail x).symm
      · simp [ht, h0]
    · simp [ht]
  · simp

/-- **Summing the first label of the equality test of the first two slots gives the identity.** -/
theorem fusedHead_adj_eq_fusedHead :
    (F.fusedHead (N + 2))ᴴ * coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin ((N + 1) + 2)) 1 *
      F.fusedHead (N + 2) = 1 := by
  ext v v'
  simp only [Matrix.mul_apply, conjTranspose_apply, fusedHead, of_apply, apply_ite star, star_one, star_zero,
    coordinateEqualityProjection, diagonal_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.cons (v 0) v')]
  · by_cases h : v = v'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro x _ hx
    by_cases ht : Fin.tail x = v'
    · by_cases hv : Fin.tail x = v
      · by_cases h01 : x 0 = x 1
        · exfalso; apply hx
          rw [← ht, ← Fin.cons_self_tail x, h01]
          congr 1
          rw [← hv]; rfl
        · simp [h01]
      · simp [hv]
    · simp [ht]
  · simp

/-- **The fused pair test between slot `0` and slot `j + 1`, with slot `0` summed, is the identity.** -/
theorem fusedHead_adj_fTest_fusedHead (j : Fin (N + 2)) :
    (F.fusedHead (N + 2))ᴴ * F.fTest (N + 1) 0 j.succ * F.fusedHead (N + 2) = 1 := by
  have cons : PreservesConsecutivePorts (Fin.succEmb (N + 2)) := by intro i; simp
  have h0 : Perm.viaEmbeddingHom (Fin.succEmb (N + 2)) (Equiv.swap 0 j) (firstOfPair (N + 1)) = 0 := by
    change Perm.viaEmbedding (Equiv.swap 0 j) (Fin.succEmb (N + 2)) 0 = 0
    exact Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)
  have h1 : Perm.viaEmbeddingHom (Fin.succEmb (N + 2)) (Equiv.swap 0 j) (secondOfPair (N + 1)) = j.succ := by
    change Perm.viaEmbedding (Equiv.swap 0 j) (Fin.succEmb (N + 2)) ((Fin.succEmb (N + 2)) 0) = j.succ
    rw [Perm.viaEmbedding_apply]
    simp
  have cov := physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    (Perm.viaEmbeddingHom (Fin.succEmb (N + 2)) (Equiv.swap 0 j)) (firstOfPair (N + 1)) (secondOfPair (N + 1))
  rw [h0, h1, physicalCopyPairTest_first F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix,
    conjugateByPermutation, ← map_inv,
    physicalExchangeRepresentation_viaEmbedding F.fR F.fR_square F.fR_braid (Fin.succEmb (N + 2)) cons,
    physicalExchangeRepresentation_viaEmbedding F.fR F.fR_square F.fR_braid (Fin.succEmb (N + 2)) cons] at cov
  have e01 : coordinateEqualityProjection (C := F.Pt) (K := ℂ) (firstOfPair (N + 1)) (secondOfPair (N + 1)) =
      coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin ((N + 1) + 2)) 1 := rfl
  change (F.fusedHead (N + 2))ᴴ * physicalCopyPairTest F.fR F.fR_square F.fR_braid 0 j.succ *
    F.fusedHead (N + 2) = 1
  rw [← cov, e01, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.fusedHead_adj_mul_localize N, Matrix.mul_assoc,
    Matrix.mul_assoc, F.localize_mul_fusedHead N]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin ((N + 1) + 2)) 1)
      (F.fusedHead (N + 2)),
    ← Matrix.mul_assoc (F.fusedHead (N + 2))ᴴ, ← Matrix.mul_assoc (F.fusedHead (N + 2))ᴴ,
    F.fusedHead_adj_eq_fusedHead N, Matrix.one_mul, ← map_mul, mul_inv_cancel, map_one]

/-- On the elements constant in slot `0` placed in the fused frame, the sort projection is the test
of equal sorts at slot `0` and at a slot of the sort of slot `0`. -/
theorem one_sub_sortProjection_fusedHead (j : Fin (n + 2)) (hs : sort j.succ = sort 0) :
    (1 - F.sortProjection sort) * F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort) =
      diagonal (fun z : Fin ((n + 1) + 2) → F.Pt => if (z 0).1 = (z j.succ).1 then (0 : ℂ) else 1) *
        F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort) := by
  have hR : ∀ z v, (F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort)) z v =
      if Fin.tail z = F.sectorEmb (tailSort sort) v then 1 else 0 := by
    intro z v
    simp only [Matrix.mul_apply, fusedHead, sectorMat, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, sum_ite_eq',
      mem_univ, ite_true]
  ext z v
  rw [Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
    sortProjection, diagonal_mul, hR]
  by_cases ht : Fin.tail z = F.sectorEmb (tailSort sort) v
  · have hsj : (z j.succ).1 = sort 0 := by
      rw [← hs]
      exact congrArg Sigma.fst (congrFun ht j)
    have htail : ∀ i : Fin (n + 2), (z i.succ).1 = sort i.succ :=
      fun i => congrArg Sigma.fst (congrFun ht i)
    have hin : (∀ i, (z i).1 = sort i) ↔ (z 0).1 = sort 0 := by
      constructor
      · intro h; exact h 0
      · intro h i; exact Fin.cases h (fun i => htail i) i
    simp only [ht, ite_true, hin, hsj]
    by_cases h0 : (z 0).1 = sort 0 <;> simp [h0]
  · simp [ht]

/-- **`Hᴴ E_j H` is `1` when slot `j + 1` has the sort of slot `0`, and `0` otherwise.** -/
theorem headMat_adj_headTest_headMat (j : Fin (n + 2)) :
    (F.headMat sort)ᴴ * F.headTest sort j * F.headMat sort = if sort j.succ = sort 0 then 1 else 0 := by
  have hJH := F.sectorMat_mul_headMat sort
  have hTΛ := F.fTest_sortProjection (n + 1) 0 j.succ sort
  have hΛΛ := F.sortProjection_idem sort
  have hΛadj := F.sortProjection_adjoint sort
  have expand : (F.headMat sort)ᴴ * F.headTest sort j * F.headMat sort =
      (F.sectorMat (tailSort sort))ᴴ * ((F.fusedHead ((n + 1) + 1))ᴴ * (F.fTest (n + 1) 0 j.succ *
        (F.sortProjection sort * (F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort))))) := by
    calc (F.headMat sort)ᴴ * F.headTest sort j * F.headMat sort
        = (F.sectorMat sort * F.headMat sort)ᴴ * (F.fTest (n + 1) 0 j.succ *
            (F.sectorMat sort * F.headMat sort)) := by
          simp only [headTest, conjTranspose_mul, Matrix.mul_assoc]
      _ = (F.sectorMat (tailSort sort))ᴴ * ((F.fusedHead ((n + 1) + 1))ᴴ * (F.sortProjection sort *
            (F.fTest (n + 1) 0 j.succ * (F.sortProjection sort *
              (F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort)))))) := by
          rw [hJH]; simp only [conjTranspose_mul, hΛadj, Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_assoc (F.sortProjection sort) (F.fTest (n + 1) 0 j.succ), ← hTΛ, Matrix.mul_assoc,
            ← Matrix.mul_assoc (F.sortProjection sort) (F.sortProjection sort), hΛΛ]
  rw [expand]
  by_cases hs : sort j.succ = sort 0
  · simp only [hs, ite_true]
    have hkill : F.fTest (n + 1) 0 j.succ * (F.sortProjection sort *
        (F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort))) =
        F.fTest (n + 1) 0 j.succ * (F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort)) := by
      have hz := F.fTest_mul_sortsDiffer (n + 1) 0 j.succ
      have hd := F.one_sub_sortProjection_fusedHead sort j hs
      have e : F.fTest (n + 1) 0 j.succ * (F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort)) -
          F.fTest (n + 1) 0 j.succ * (F.sortProjection sort *
            (F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort))) = 0 := by
        rw [show F.fTest (n + 1) 0 j.succ * (F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort)) -
            F.fTest (n + 1) 0 j.succ * (F.sortProjection sort *
              (F.fusedHead ((n + 1) + 1) * F.sectorMat (tailSort sort))) =
            F.fTest (n + 1) 0 j.succ * ((1 - F.sortProjection sort) * F.fusedHead ((n + 1) + 1) *
              F.sectorMat (tailSort sort)) by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]; simp only [Matrix.mul_assoc],
          hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.zero_mul, Matrix.zero_mul]
      exact (sub_eq_zero.mp e).symm
    rw [hkill, ← Matrix.mul_assoc (F.fTest (n + 1) 0 j.succ) (F.fusedHead ((n + 1) + 1)),
      ← Matrix.mul_assoc (F.fusedHead ((n + 1) + 1))ᴴ (F.fTest (n + 1) 0 j.succ * F.fusedHead ((n + 1) + 1)),
      ← Matrix.mul_assoc (F.fusedHead ((n + 1) + 1))ᴴ (F.fTest (n + 1) 0 j.succ),
      show (F.fusedHead ((n + 1) + 1))ᴴ * F.fTest (n + 1) 0 j.succ * F.fusedHead ((n + 1) + 1) = 1 from
        F.fusedHead_adj_fTest_fusedHead n j, Matrix.one_mul, F.sectorMat_iso (tailSort sort)]
  · simp only [hs, ite_false]
    have hz := F.fTest_sortProjection_eq_zero (n + 1) sort (i := 0) (j := j.succ) (Ne.symm hs)
    rw [← Matrix.mul_assoc (F.fTest (n + 1) 0 j.succ), hz, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]

/-- The number of the slots `1, …, N` of the sort of slot `0`. -/
abbrev headCount : ℕ := (univ.filter fun j : Fin (n + 2) => sort j.succ = sort 0).card

/-- **The count of free labels**: `Q Hᴴ Q' H Q = (|X (sort 0)| − m) · Q`. -/
theorem regular_headMat_count :
    F.regularProjectionOn (tailSort sort) * (F.headMat sort)ᴴ * F.regularProjectionOn sort * F.headMat sort *
        F.regularProjectionOn (tailSort sort) =
      ((Fintype.card (F.X (sort 0)) : ℂ) - (headCount sort : ℂ)) • F.regularProjectionOn (tailSort sort) := by
  have hQQ := F.regularProjectionOn_mul_self (tailSort sort)
  have hQadj := F.regularProjectionOn_conjTranspose (tailSort sort)
  have hHk := F.headKron_mul_headMat sort (F.regularProjectionOn (tailSort sort))
  have hkH : (F.headMat sort)ᴴ * F.headKron sort (F.regularProjectionOn (tailSort sort)) =
      F.regularProjectionOn (tailSort sort) * (F.headMat sort)ᴴ := by
    have hk : (F.headKron sort (F.regularProjectionOn (tailSort sort)))ᴴ =
        F.headKron sort (F.regularProjectionOn (tailSort sort)) := by
      ext x y
      simp only [conjTranspose_apply, headKron, of_apply, apply_ite star, star_zero]
      by_cases h : x 0 = y 0
      · simp only [h, ite_true]
        rw [← conjTranspose_apply (F.regularProjectionOn (tailSort sort)), hQadj]
      · simp [h, Ne.symm h]
    have := congrArg conjTranspose hHk
    rw [conjTranspose_mul, conjTranspose_mul, hk, hQadj] at this
    exact this
  have hsum : (F.headMat sort)ᴴ * (∑ j, F.headTest sort j) * F.headMat sort = (headCount sort : ℂ) • 1 := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_congr rfl fun j _ => F.headMat_adj_headTest_headMat sort j]
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [F.regularProjectionOn_succ sort]
  calc F.regularProjectionOn (tailSort sort) * (F.headMat sort)ᴴ *
        (F.headKron sort (F.regularProjectionOn (tailSort sort)) * (1 - ∑ j, F.headTest sort j)) *
        F.headMat sort * F.regularProjectionOn (tailSort sort)
      = F.regularProjectionOn (tailSort sort) *
          ((F.headMat sort)ᴴ * F.headKron sort (F.regularProjectionOn (tailSort sort))) *
          (1 - ∑ j, F.headTest sort j) * F.headMat sort * F.regularProjectionOn (tailSort sort) := by
        simp only [Matrix.mul_assoc]
    _ = F.regularProjectionOn (tailSort sort) * F.regularProjectionOn (tailSort sort) *
          ((F.headMat sort)ᴴ * F.headMat sort - (F.headMat sort)ᴴ * (∑ j, F.headTest sort j) * F.headMat sort) *
          F.regularProjectionOn (tailSort sort) := by
        rw [hkH]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = ((Fintype.card (F.X (sort 0)) : ℂ) - (headCount sort : ℂ)) • F.regularProjectionOn (tailSort sort) := by
        rw [F.headMat_iso, hsum, hQQ, ← sub_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQQ]

end Sector

end SymPlGH.Evaluation.Frames.CodeFamily
