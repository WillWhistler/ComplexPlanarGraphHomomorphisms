module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.Descent
public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.ProjFactor

/-!
# Updating one block to the supports of its marginals

See Section 15.

For a compressed spinor `χ` (index `n`, a spinor `ψ_k` and corners `c_j`) the support `q_j` of its
marginal at the slot `j` gives the corner `c'_j` of `V_{c_j} q_j V_{c_j}^*` (`newCorner`). Then:

* the projection of `ψ_k` by the new corners is the projection by the old ones (`kerApply_newList`),
  because `χ` is fixed by every `q_j`;
* each new corner has dimension at most the old one, with equality only for the old corner
  (`newList_spin`);
* if no corner changes, `χ` has full one-site marginals (`full_of_newList`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Matrix Factor Compress ResCorners
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

section Block

variable (C : ActualCollection L S conj) (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)

/-- The support of the marginal of a compressed spinor at a slot. -/
def suppQ (n : Fin (chis C spinors).size) (j : Fin ((chis C spinors).sites n).length) :
    Matrix (Fin ((Kc C).S'.spin ((chis C spinors).sites n)[j]))
      (Fin ((Kc C).S'.spin ((chis C spinors).sites n)[j])) (Kc C).E.K :=
  Classical.choose (exists_support (Cc C) (chis C spinors) (compressed_actual C hsp) n j)

/-- The support projection of a block marginal fixes it, is actual, and the marginal is a multiple
    of it. -/
theorem suppQ_spec (n : Fin (chis C spinors).size) (j : Fin ((chis C spinors).sites n).length) :
    suppQ C spinors hsp n j * blockMarginal (chis C spinors) (Kc C).conjE n j
        ((Kc C).S'.spin ((chis C spinors).sites n)[j]) =
      blockMarginal (chis C spinors) (Kc C).conjE n j ((Kc C).S'.spin ((chis C spinors).sites n)[j]) ∧
    suppQ C spinors hsp n j * suppQ C spinors hsp n j = suppQ C spinors hsp n j ∧
    (∀ a b, suppQ C spinors hsp n j a b = (Kc C).conjE (suppQ C spinors hsp n j b a)) ∧
    siteVec (suppQ C spinors hsp n j) ∈
      (ActualCollection.withZero (Cc C)).actual [] [((chis C spinors).sites n)[j]] ∧
    ∃ lam : (Kc C).E.K, blockMarginal (chis C spinors) (Kc C).conjE n j
        ((Kc C).S'.spin ((chis C spinors).sites n)[j]) = lam • suppQ C spinors hsp n j :=
  Classical.choose_spec (exists_support (Cc C) (chis C spinors) (compressed_actual C hsp) n j)

/-- **The corner of the support** of the marginal of a compressed spinor at a slot. -/
def newCorner (n : Fin (chis C spinors).size) (j : Fin ((chis C spinors).sites n).length) :
    Fin (Kc C).S'.types :=
  Classical.choose (exists_supportCorner C ((chis C spinors).sites n)[j] (suppQ C spinors hsp n j)
    (suppQ_spec C spinors hsp n j).2.2.2.1 (suppQ_spec C spinors hsp n j).2.1
    (suppQ_spec C spinors hsp n j).2.2.1)

/-- The new corner at a site has the support projection as base and is unchanged when the support
    is full. -/
theorem newCorner_spec (n : Fin (chis C spinors).size) (j : Fin ((chis C spinors).sites n).length) :
    (Kc C).data.base (newCorner C spinors hsp n j) = (Kc C).data.base ((chis C spinors).sites n)[j] ∧
      (∀ (s s' : ℕ) (hs : s < S.spin ((Kc C).data.base ((chis C spinors).sites n)[j]))
        (hs' : s' < S.spin ((Kc C).data.base ((chis C spinors).sites n)[j])),
        ∑ a ∈ Finset.range ((Kc C).S'.spin (newCorner C spinors hsp n j)),
          Compress.Vn (Kc C).data (newCorner C spinors hsp n j) s a *
            (Kc C).conjE (Compress.Vn (Kc C).data (newCorner C spinors hsp n j) s' a) =
          cornerQ C ((chis C spinors).sites n)[j] (suppQ C spinors hsp n j) ⟨s, hs⟩ ⟨s', hs'⟩) ∧
      (∀ (s s' : ℕ), ¬ (s < S.spin ((Kc C).data.base ((chis C spinors).sites n)[j]) ∧
          s' < S.spin ((Kc C).data.base ((chis C spinors).sites n)[j])) →
        ∑ a ∈ Finset.range ((Kc C).S'.spin (newCorner C spinors hsp n j)),
          Compress.Vn (Kc C).data (newCorner C spinors hsp n j) s a *
            (Kc C).conjE (Compress.Vn (Kc C).data (newCorner C spinors hsp n j) s' a) = 0) ∧
      (Kc C).S'.spin (newCorner C spinors hsp n j) ≤ (Kc C).S'.spin ((chis C spinors).sites n)[j] ∧
      ((Kc C).S'.spin (newCorner C spinors hsp n j) = (Kc C).S'.spin ((chis C spinors).sites n)[j] →
        newCorner C spinors hsp n j = ((chis C spinors).sites n)[j]) ∧
      (newCorner C spinors hsp n j = ((chis C spinors).sites n)[j] → suppQ C spinors hsp n j = 1) :=
  Classical.choose_spec (exists_supportCorner C ((chis C spinors).sites n)[j] (suppQ C spinors hsp n j)
    (suppQ_spec C spinors hsp n j).2.2.2.1 (suppQ_spec C spinors hsp n j).2.1
    (suppQ_spec C spinors hsp n j).2.2.1)

/-- The corners of the supports at all slots of a compressed spinor. -/
def newList (n : Fin (chis C spinors).size) : List (Fin (Kc C).S'.types) :=
  List.ofFn (newCorner C spinors hsp n)

/-- The updated list of a block has its length. -/
theorem length_newList (n : Fin (chis C spinors).size) :
    (newList C spinors hsp n).length = ((chis C spinors).sites n).length :=
  List.length_ofFn

/-- The new corner list at `j` is the new corner at `j`. -/
theorem newList_getElem (n : Fin (chis C spinors).size) (j : ℕ) (h : j < (newList C spinors hsp n).length) :
    (newList C spinors hsp n)[j] = newCorner C spinors hsp n ⟨j, by simpa [newList] using h⟩ := by
  simp [newList]

/-- **The new corners lie over the same sites.** -/
theorem newList_base (n : Fin (chis C spinors).size) (j : ℕ) (h : j < (newList C spinors hsp n).length)
    (h' : j < ((chis C spinors).sites n).length) :
    (Kc C).data.base (newList C spinors hsp n)[j] = (Kc C).data.base ((chis C spinors).sites n)[j] := by
  rw [newList_getElem]
  exact (newCorner_spec C spinors hsp n ⟨j, h'⟩).1

/-- **The new corners are not larger, and equal in dimension only when unchanged.** -/
theorem newList_spin (n : Fin (chis C spinors).size) (j : ℕ) (h : j < (newList C spinors hsp n).length)
    (h' : j < ((chis C spinors).sites n).length) :
    (Kc C).S'.spin (newList C spinors hsp n)[j] ≤ (Kc C).S'.spin ((chis C spinors).sites n)[j] ∧
      ((Kc C).S'.spin (newList C spinors hsp n)[j] = (Kc C).S'.spin ((chis C spinors).sites n)[j] →
        (newList C spinors hsp n)[j] = ((chis C spinors).sites n)[j]) := by
  rw [newList_getElem]
  have hs := newCorner_spec C spinors hsp n ⟨j, h'⟩
  exact ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩

/-- **Unchanged corners give full marginals.** -/
theorem full_of_newList (n : Fin (chis C spinors).size)
    (h : newList C spinors hsp n = (chis C spinors).sites n) :
    ∀ j : Fin ((chis C spinors).sites n).length, ∃ c : (Kc C).E.K,
      blockMarginal (chis C spinors) (Kc C).conjE n j ((Kc C).S'.spin ((chis C spinors).sites n)[j]) = c • 1 := by
  intro j
  have hc : newCorner C spinors hsp n j = ((chis C spinors).sites n)[j] := by
    have := newList_getElem C spinors hsp n j.val (by rw [length_newList]; exact j.2)
    rw [← this]
    simp only [h]
    rfl
  have hq := (newCorner_spec C spinors hsp n j).2.2.2.2.2 hc
  obtain ⟨lam, hlam⟩ := (suppQ_spec C spinors hsp n j).2.2.2.2
  exact ⟨lam, by rw [hlam, hq]⟩

/-- The index of a compressed spinor: its spinor and its corners. -/
abbrev keyOf (n : Fin (chis C spinors).size) :=
  (Compress.cEnum (S' := (Kc C).S') (spinors.map (Kc C).ι)).symm n

/-- The sites of the updated block spinors are the chosen corner sites. -/
theorem sites_chis (n : Fin (chis C spinors).size) :
    (chis C spinors).sites n = List.ofFn (keyOf C spinors n).2 := rfl

/-- The compressed spinor has as many sites as the original. -/
theorem length_sites_chis (n : Fin (chis C spinors).size) :
    ((chis C spinors).sites n).length = (spinors.sites (keyOf C spinors n).1).length := by
  rw [sites_chis, List.length_ofFn]

/-- The sites of the compressed spinor are its key corners. -/
theorem getD_sites_chis (n : Fin (chis C spinors).size) (c0 : Fin (Kc C).S'.types) (i : ℕ)
    (h : i < (spinors.sites (keyOf C spinors n).1).length) :
    ((chis C spinors).sites n).getD i c0 = (keyOf C spinors n).2 ⟨i, h⟩ := by
  rw [sites_chis, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

/-- The compressed spinor is the compression kernel applied to the spinor. -/
theorem coeff_chis (n : Fin (chis C spinors).size)
    (hc : Compat (Kc C).data (spinors.map (Kc C).ι) (keyOf C spinors n).1 (keyOf C spinors n).2)
    (c0 : Fin (Kc C).S'.types) (ℓ' : List ℕ) :
    (chis C spinors).coeff n ℓ' = kerApply (spinors.sites (keyOf C spinors n).1)
      (fun i a s => (Kc C).conjE (Vn (Kc C).data (((chis C spinors).sites n).getD i c0) s a))
      (fun ℓ => (Kc C).ι (spinors.coeff (keyOf C spinors n).1 ℓ)) ℓ' := by
  classical
  change (if Compat (Kc C).data (spinors.map (Kc C).ι) (keyOf C spinors n).1 (keyOf C spinors n).2 then
    chi (Kc C).data (Kc C).conjE (spinors.map (Kc C).ι) (keyOf C spinors n).1 (keyOf C spinors n).2 ℓ' else 0) = _
  simp only [hc, ↓reduceIte]
  unfold chi kerApply
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [getD_sites_chis C spinors n c0 i.val i.2]

/-- The spin at a site of the compressed spinor is the spin of its corner. -/
theorem spinAt_sites_chis (n : Fin (chis C spinors).size) (c0 : Fin (Kc C).S'.types) (i : ℕ)
    (h : i < ((chis C spinors).sites n).length) :
    spinAt ((chis C spinors).sites n) i = (Kc C).S'.spin (((chis C spinors).sites n).getD i c0) := by
  rw [spinAt_eq _ _ h, List.getD_eq_getElem _ _ h]

/-- The support at the slot `i`, on natural indices. -/
def suppN (n : Fin (chis C spinors).size) (i a b : ℕ) : (Kc C).E.K :=
  if h : i < ((chis C spinors).sites n).length then
    (if hab : a < (Kc C).S'.spin ((chis C spinors).sites n)[i] ∧ b < (Kc C).S'.spin ((chis C spinors).sites n)[i]
      then suppQ C spinors hsp n ⟨i, h⟩ ⟨a, hab.1⟩ ⟨b, hab.2⟩ else 0)
  else 0

/-- **The compressed spinor is fixed by the supports of its marginals.** -/
theorem chis_fixed (n : Fin (chis C spinors).size) :
    ∀ ℓ ∈ validLists ((chis C spinors).sites n),
      kerApply ((chis C spinors).sites n) (suppN C spinors hsp n) ((chis C spinors).coeff n) ℓ =
        (chis C spinors).coeff n ℓ := by
  apply kerApply_fixed
  intro j hj
  apply kerApply_single_support (Kc C).conjE (Kc C).hconjE _ _ hj
  intro s hs x' hx'
  rw [spinAt_eq _ _ hj] at hs hx'
  have e := congrFun (congrFun (suppQ_spec C spinors hsp n ⟨j, hj⟩).1 ⟨s, hs⟩) ⟨x', hx'⟩
  rw [Matrix.mul_apply] at e
  simp only [blockMarginal_eq_margN] at e
  rw [spinAt_eq _ _ hj, Finset.sum_range, ← e]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [suppN, hj, ↓reduceDIte, hs, x.2, and_self]
  rfl

/-- **The projection by the new corners is the projection by the old ones.** -/
theorem kerApply_newList (n : Fin (chis C spinors).size)
    (hc : Compat (Kc C).data (spinors.map (Kc C).ι) (keyOf C spinors n).1 (keyOf C spinors n).2)
    (c0 : Fin (Kc C).S'.types) :
    ∀ ℓ ∈ validLists (spinors.sites (keyOf C spinors n).1),
      kerApply (spinors.sites (keyOf C spinors n).1)
          (fun j => Kn (Kc C).data (Kc C).conjE ((newList C spinors hsp n).getD j c0))
          (fun ℓ => (Kc C).ι (spinors.coeff (keyOf C spinors n).1 ℓ)) ℓ =
        kerApply (spinors.sites (keyOf C spinors n).1)
          (fun j => Kn (Kc C).data (Kc C).conjE (((chis C spinors).sites n).getD j c0))
          (fun ℓ => (Kc C).ι (spinors.coeff (keyOf C spinors n).1 ℓ)) ℓ := by
  intro ℓ hℓ
  have hlen := length_sites_chis C spinors n
  set Z := (chis C spinors).sites n with hZ
  set B := spinors.sites (keyOf C spinors n).1 with hB
  set ψ : List ℕ → (Kc C).E.K := fun ℓ => (Kc C).ι (spinors.coeff (keyOf C spinors n).1 ℓ)
  let Vk : ℕ → ℕ → ℕ → (Kc C).E.K := fun i s a => Vn (Kc C).data (Z.getD i c0) s a
  let Va : ℕ → ℕ → ℕ → (Kc C).E.K := fun i a s => (Kc C).conjE (Vn (Kc C).data (Z.getD i c0) s a)
  let H : ℕ → ℕ → ℕ → (Kc C).E.K := fun i x y =>
    ∑ u ∈ Finset.range (spinAt Z i), suppN C spinors hsp n i x u * Va i u y
  have hχ : ∀ m, (chis C spinors).coeff n m = kerApply B Va ψ m := coeff_chis C spinors n hc c0
  have hbaseZ : ∀ i (hi : i < Z.length), (Kc C).data.base Z[i] = B[i]'(by omega) := by
    intro i hi
    have hiB : i < B.length := by omega
    have := hc ⟨i, hiB⟩
    rw [← getD_sites_chis C spinors n c0 i (by omega), List.getD_eq_getElem _ _ hi] at this
    exact this
  have step1 : kerApply B (fun j => Kn (Kc C).data (Kc C).conjE ((newList C spinors hsp n).getD j c0)) ψ ℓ =
      kerApply B (fun i x y => ∑ u ∈ Finset.range (spinAt Z i), Vk i x u * H i u y) ψ ℓ := by
    apply kerApply_congr
    intro i hi y hy
    have hiZ : i < Z.length := by omega
    have hx := getD_lt_spinAt hℓ hi
    rw [spinAt_eq _ _ hi, ← hbaseZ i hiZ] at hx hy
    have hnew : (newList C spinors hsp n).getD i c0 = newCorner C spinors hsp n ⟨i, hiZ⟩ := by
      rw [List.getD_eq_getElem _ _ (by rw [length_newList]; exact hiZ), newList_getElem]
    rw [hnew]
    unfold Kn
    rw [(newCorner_spec C spinors hsp n ⟨i, hiZ⟩).2.1 _ _ hx hy, cornerQ_apply, spinAt_eq _ _ hiZ]
    simp only [Vk, H, Va, List.getD_eq_getElem _ _ hiZ, Finset.mul_sum]
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [spinAt_eq _ _ hiZ, Finset.sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ResCorners.Vn_of_lt _ _ _ _ hx a.2, ResCorners.Vn_of_lt _ _ _ _ hy b.2]
    have hiZ' : i < ((chis C spinors).sites n).length := hiZ
    unfold suppN
    simp only [hiZ', ↓reduceDIte]
    split_ifs with hab
    · exact mul_assoc _ _ _
    · exact absurd ⟨a.2, b.2⟩ hab
  have hcomp1 : ∀ m, kerApply B H ψ m = kerApply Z (suppN C spinors hsp n) (kerApply B Va ψ) m :=
    fun m => (kerApply_comp Z B hlen _ Va ψ m).symm
  have step2 : kerApply B (fun i x y => ∑ u ∈ Finset.range (spinAt Z i), Vk i x u * H i u y) ψ ℓ =
      kerApply Z Vk (kerApply Z (suppN C spinors hsp n) ((chis C spinors).coeff n)) ℓ := by
    rw [← kerApply_comp Z B hlen Vk H ψ ℓ]
    apply kerApply_congr_fun
    intro m _
    rw [hcomp1]
    apply kerApply_congr_fun
    intro m2 _
    rw [hχ]
  have step3 : kerApply Z Vk (kerApply Z (suppN C spinors hsp n) ((chis C spinors).coeff n)) ℓ =
      kerApply Z Vk ((chis C spinors).coeff n) ℓ :=
    kerApply_congr_fun Z Vk ℓ fun m hm => chis_fixed C spinors hsp n m hm
  have step4 : kerApply Z Vk ((chis C spinors).coeff n) ℓ =
      kerApply B (fun j => Kn (Kc C).data (Kc C).conjE (Z.getD j c0)) ψ ℓ := by
    rw [kerApply_congr_fun Z Vk ℓ (f' := kerApply B Va ψ) (fun m _ => hχ m),
      kerApply_comp Z B hlen Vk Va ψ ℓ]
    apply kerApply_congr
    intro i hi y _
    have hiZ : i < Z.length := by omega
    rw [spinAt_sites_chis C spinors n c0 i hiZ]
    rfl
  rw [step1, step2, step3, step4]

end Block

end Step1

end SymPlGH.Evaluation.Odd.Overlap
