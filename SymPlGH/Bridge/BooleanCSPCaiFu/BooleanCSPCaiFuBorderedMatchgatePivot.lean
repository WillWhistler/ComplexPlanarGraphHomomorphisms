module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBorderedMatchgateIdentity
public import SymPlGH.Algorithm.Pfaffian.IsolatedChordFamily
public import SymPlGH.Core.GaussianBorderedAuxiliaryDependence

/-!
# Bordered charts at a minimum occupied support

Allocate one auxiliary mode to each port in a minimum nonzero support.
Every occupied pivot port forces its own auxiliary. The residual
one-pair coefficients determine the entries of the physical and linear
blocks. The ordered identities determine the rest of the table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open scoped symmDiff

noncomputable section

variable {n : ℕ} {K : Type} [Field K] [CharZero K]

def pivotAuxIndex (pivot : Finset (Fin n)) (port : Fin n) (inPivot : port ∈ pivot) :
    Fin pivot.card :=
  (pivot.orderIsoOfFin rfl).symm ⟨port, inPivot⟩

@[simp] theorem pivotAuxIndex_readout (pivot : Finset (Fin n)) (port : Fin n)
    (inPivot : port ∈ pivot) :
    pivot.orderEmbOfFin rfl (pivotAuxIndex pivot port inPivot) = port := by
  exact congrArg Subtype.val
    ((pivot.orderIsoOfFin rfl).apply_symm_apply ⟨port, inPivot⟩)

@[simp] theorem pivotAuxIndex_at_rank (pivot : Finset (Fin n)) (aux : Fin pivot.card) :
    pivotAuxIndex pivot (pivot.orderEmbOfFin rfl aux) (pivot.orderEmbOfFin_mem rfl aux) = aux :=
  (pivot.orderIsoOfFin rfl).symm_apply_apply aux

private def pivotMate (pivot : Finset (Fin n)) :
    Fin (n + pivot.card) → Fin (n + pivot.card) :=
  Fin.addCases
    (fun port : Fin n => if h : port ∈ pivot then Fin.natAdd n (pivotAuxIndex pivot port h)
      else Fin.castAdd pivot.card port)
    (Fin.natAdd n)

private theorem pivotMate_physical (pivot : Finset (Fin n)) (port : Fin n)
    (inPivot : port ∈ pivot) :
    pivotMate pivot (Fin.castAdd pivot.card port) =
      Fin.natAdd n (pivotAuxIndex pivot port inPivot) := by
  simp [pivotMate, inPivot]

private def pivotSources (pivot support : Finset (Fin n)) : Finset (Fin (n + pivot.card)) :=
  (support ∩ pivot).map (borderedPhysicalOrder n pivot.card).toEmbedding

private theorem pivotSources_mem_physical (pivot support : Finset (Fin n)) (port : Fin n) :
    Fin.castAdd pivot.card port ∈ pivotSources pivot support ↔ port ∈ support ∧ port ∈ pivot :=
  (Finset.mem_map' (borderedPhysicalOrder n pivot.card).toEmbedding).trans Finset.mem_inter

private theorem castAdd_ne_natAdd (r : ℕ) (port : Fin n) (aux : Fin r) :
    Fin.castAdd r port ≠ Fin.natAdd n aux := by
  intro equal
  have values := congrArg Fin.val equal
  change port.val = n + aux.val at values
  omega

private theorem pivotSources_notMem_auxiliary (pivot support : Finset (Fin n))
    (aux : Fin pivot.card) : Fin.natAdd n aux ∉ pivotSources pivot support := by
  intro member
  obtain ⟨port, _, equal⟩ := Finset.mem_map.mp member
  exact castAdd_ne_natAdd pivot.card port aux equal

private theorem pivotMates_notMem_physical (pivot support : Finset (Fin n)) (port : Fin n) :
    Fin.castAdd pivot.card port ∉ (pivotSources pivot support).image (pivotMate pivot) := by
  intro member
  obtain ⟨source, hsource, equal⟩ := Finset.mem_image.mp member
  obtain ⟨other, hother, rfl⟩ := Finset.mem_map.mp hsource
  change pivotMate pivot (Fin.castAdd pivot.card other) = _ at equal
  rw [pivotMate_physical pivot other (Finset.mem_inter.mp hother).2] at equal
  exact castAdd_ne_natAdd pivot.card port _ equal.symm

private theorem pivotMates_mem_auxiliary (pivot support : Finset (Fin n)) (aux : Fin pivot.card) :
    Fin.natAdd n aux ∈ (pivotSources pivot support).image (pivotMate pivot) ↔
      pivot.orderEmbOfFin rfl aux ∈ support := by
  constructor
  · intro member
    obtain ⟨source, hsource, equal⟩ := Finset.mem_image.mp member
    obtain ⟨port, hport, rfl⟩ := Finset.mem_map.mp hsource
    obtain ⟨inSupport, inPivot⟩ := Finset.mem_inter.mp hport
    change pivotMate pivot (Fin.castAdd pivot.card port) = _ at equal
    rw [pivotMate_physical pivot port inPivot] at equal
    have idx : pivotAuxIndex pivot port inPivot = aux := (Fin.natAddEmb n).injective equal
    rwa [← idx, pivotAuxIndex_readout]
  · intro member
    let port := pivot.orderEmbOfFin rfl aux
    have inPivot : port ∈ pivot := pivot.orderEmbOfFin_mem rfl aux
    refine Finset.mem_image.mpr
      ⟨Fin.castAdd pivot.card port, (pivotSources_mem_physical pivot support port).mpr
        ⟨member, inPivot⟩, ?_⟩
    rw [pivotMate_physical pivot port inPivot]
    simp [port]

private def pivotResidual (pivot support : Finset (Fin n)) : Finset (Fin (n + pivot.card)) :=
  (support \ pivot).map (borderedPhysicalOrder n pivot.card).toEmbedding ∪
    (Finset.univ.filter fun aux : Fin pivot.card => pivot.orderEmbOfFin rfl aux ∉ support).map
      (Fin.natAddEmb n)

private theorem pivotResidual_eq (pivot support : Finset (Fin n)) :
    borderedPrincipalSupport pivot.card support \
        (pivotSources pivot support ∪ (pivotSources pivot support).image (pivotMate pivot)) =
      pivotResidual pivot support := by
  ext mode
  cases mode using Fin.addCases with
  | left port =>
      have physical : Fin.castAdd pivot.card port ∈
          (support \ pivot).map (borderedPhysicalOrder n pivot.card).toEmbedding ↔
          port ∈ support \ pivot := Finset.mem_map' _
      have auxiliary : Fin.castAdd pivot.card port ∉
          (Finset.univ.filter fun aux : Fin pivot.card => pivot.orderEmbOfFin rfl aux ∉ support).map
            (Fin.natAddEmb n) := by
        intro member
        obtain ⟨aux, _, equal⟩ := Finset.mem_map.mp member
        exact castAdd_ne_natAdd pivot.card port aux equal.symm
      simp only [Finset.mem_sdiff, Finset.mem_union, borderedPrincipalSupport_mem_physical,
        pivotSources_mem_physical, pivotMates_notMem_physical, or_false, pivotResidual,
        physical, auxiliary]
      tauto
  | right aux =>
      have physical : Fin.natAdd n aux ∉
          (support \ pivot).map (borderedPhysicalOrder n pivot.card).toEmbedding := by
        intro member
        obtain ⟨port, _, equal⟩ := Finset.mem_map.mp member
        exact castAdd_ne_natAdd pivot.card port aux equal
      have auxiliary : Fin.natAdd n aux ∈
          (Finset.univ.filter fun a : Fin pivot.card => pivot.orderEmbOfFin rfl a ∉ support).map
            (Fin.natAddEmb n) ↔ pivot.orderEmbOfFin rfl aux ∉ support := by
        change (Fin.natAddEmb n) aux ∈ _ ↔ _
        rw [Finset.mem_map']
        simp
      simp only [Finset.mem_sdiff, Finset.mem_union, borderedPrincipalSupport_mem_auxiliary,
        pivotSources_notMem_auxiliary, pivotMates_mem_auxiliary, false_or, true_and,
        pivotResidual, physical, auxiliary]

private theorem pivot_factor_exists (pivot support : Finset (Fin n))
    (even : Even (support.card + pivot.card)) :
    ∃ (factor : K), factor ≠ 0 ∧
      ∀ (quadratic : Matrix (Fin n) (Fin n) K)
        (linear : Fin n → Fin pivot.card → K)
        (_ : ∀ i j, quadratic j i = -quadratic i j)
        (_ : ∀ port ∈ pivot, ∀ other, quadratic port other = 0)
        (_ : ∀ port ∈ pivot, ∀ aux,
          linear port aux = if pivot.orderEmbOfFin rfl aux = port then 1 else 0)
        (scalar : K),
        borderedGaussianCoefficient scalar quadratic linear support =
          scalar * factor * pfaffianSet (fun i j => borderedQuadratic quadratic linear i j)
            (pivotResidual pivot support) := by
  let sources := pivotSources pivot support
  let full := borderedPrincipalSupport pivot.card support
  have source_mem : ∀ x ∈ sources, x ∈ full := by
    intro x hx
    obtain ⟨port, hport, rfl⟩ := Finset.mem_map.mp hx
    exact (borderedPrincipalSupport_mem_physical pivot.card support port).mpr
      (Finset.mem_inter.mp hport).1
  have mate_mem : ∀ x ∈ sources, pivotMate pivot x ∈ full := by
    intro x hx
    obtain ⟨port, hport, rfl⟩ := Finset.mem_map.mp hx
    change pivotMate pivot (Fin.castAdd pivot.card port) ∈ full
    rw [pivotMate_physical pivot port (Finset.mem_inter.mp hport).2]
    exact borderedPrincipalSupport_mem_auxiliary _ _ _
  have order : ∀ x ∈ sources, x < pivotMate pivot x := by
    intro x hx
    obtain ⟨port, hport, rfl⟩ := Finset.mem_map.mp hx
    change Fin.castAdd pivot.card port < pivotMate pivot (Fin.castAdd pivot.card port)
    rw [pivotMate_physical pivot port (Finset.mem_inter.mp hport).2]
    change port.val < n + (pivotAuxIndex pivot port (Finset.mem_inter.mp hport).2).val
    omega
  have separated : ∀ x ∈ sources, ∀ y ∈ sources, x ≠ pivotMate pivot y := by
    intro x hx y hy
    obtain ⟨port, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨other, hother, rfl⟩ := Finset.mem_map.mp hy
    change Fin.castAdd pivot.card port ≠ pivotMate pivot (Fin.castAdd pivot.card other)
    rw [pivotMate_physical pivot other (Finset.mem_inter.mp hother).2]
    exact castAdd_ne_natAdd _ _ _
  have injective : ∀ x ∈ sources, ∀ y ∈ sources, pivotMate pivot x = pivotMate pivot y → x = y := by
    intro x hx y hy equal
    obtain ⟨port, hport, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨other, hother, rfl⟩ := Finset.mem_map.mp hy
    change pivotMate pivot (Fin.castAdd pivot.card port) =
      pivotMate pivot (Fin.castAdd pivot.card other) at equal
    rw [pivotMate_physical pivot port (Finset.mem_inter.mp hport).2,
      pivotMate_physical pivot other (Finset.mem_inter.mp hother).2] at equal
    have same := (Fin.natAddEmb n).injective equal
    have ports := congrArg (pivot.orderEmbOfFin rfl) same
    simp only [pivotAuxIndex_readout] at ports
    rw [ports]
  have full_even : Even full.card := by
    unfold full
    rwa [borderedPrincipalSupport_card]
  obtain ⟨factor, nonzero, factor_eq⟩ := pfaffianSet_exists_isolatedChordFactor
    (K := K) sources full (pivotMate pivot) source_mem mate_mem order separated injective full_even
  refine ⟨factor, nonzero, ?_⟩
  intro quadratic linear skew zeroQ unitL scalar
  let matrix := borderedQuadratic quadratic linear
  have unit : ∀ x ∈ sources, matrix x (pivotMate pivot x) = 1 := by
    intro x hx
    obtain ⟨port, hport, rfl⟩ := Finset.mem_map.mp hx
    have inPivot := (Finset.mem_inter.mp hport).2
    change matrix (Fin.castAdd pivot.card port) (pivotMate pivot (Fin.castAdd pivot.card port)) = 1
    rw [pivotMate_physical pivot port inPivot]
    simp [matrix, borderedQuadratic, unitL port inPivot]
  have isolated : ∀ x ∈ sources, ∀ y ∈ full, y ≠ pivotMate pivot x → matrix x y = 0 := by
    intro x hx y _ unequal
    obtain ⟨port, hport, rfl⟩ := Finset.mem_map.mp hx
    have inPivot := (Finset.mem_inter.mp hport).2
    change y ≠ pivotMate pivot (Fin.castAdd pivot.card port) at unequal
    change matrix (Fin.castAdd pivot.card port) y = 0
    cases y using Fin.addCases with
    | left other => simpa [matrix, borderedQuadratic] using zeroQ port inPivot other
    | right aux =>
        have notRank : pivot.orderEmbOfFin rfl aux ≠ port := by
          intro rank
          apply unequal
          rw [pivotMate_physical pivot port inPivot]
          subst port
          rw [pivotAuxIndex_at_rank]
        simp [matrix, borderedQuadratic, unitL port inPivot, notRank]
  rw [borderedGaussianCoefficient_eq_liftedPfaffian,
    factor_eq (fun i j => matrix i j) (borderedQuadratic_skew quadratic linear skew) unit isolated]
  change scalar * (factor * pfaffianSet (fun i j => matrix i j)
    (borderedPrincipalSupport pivot.card support \ (sources ∪ sources.image (pivotMate pivot)))) = _
  rw [pivotResidual_eq, mul_assoc]

private def pivotFactor (K : Type) [Field K] [CharZero K]
    (pivot support : Finset (Fin n)) : K :=
  if even : Even (support.card + pivot.card) then
    (pivot_factor_exists (K := K) pivot support even).choose
  else 1

private theorem pivotFactor_ne (pivot support : Finset (Fin n)) :
    pivotFactor K pivot support ≠ 0 := by
  unfold pivotFactor
  split
  · exact (pivot_factor_exists pivot support ‹_›).choose_spec.1
  · exact one_ne_zero

private theorem pivotFactor_coefficient (pivot support : Finset (Fin n))
    (even : Even (support.card + pivot.card))
    (quadratic : Matrix (Fin n) (Fin n) K) (linear : Fin n → Fin pivot.card → K)
    (skew : ∀ i j, quadratic j i = -quadratic i j)
    (zeroQ : ∀ port ∈ pivot, ∀ other, quadratic port other = 0)
    (unitL : ∀ port ∈ pivot, ∀ aux,
      linear port aux = if pivot.orderEmbOfFin rfl aux = port then 1 else 0)
    (scalar : K) :
    borderedGaussianCoefficient scalar quadratic linear support =
      scalar * pivotFactor K pivot support *
        pfaffianSet (fun i j => borderedQuadratic quadratic linear i j)
          (pivotResidual pivot support) := by
  rw [pivotFactor, dite_eq_left even]
  exact (pivot_factor_exists pivot support even).choose_spec.2 quadratic linear skew zeroQ unitL scalar

private theorem pivotResidual_self (pivot : Finset (Fin n)) :
    pivotResidual pivot pivot = ∅ := by
  simp [pivotResidual, pivot.orderEmbOfFin_mem]

private theorem pivotResidual_add (pivot : Finset (Fin n)) (i j : Fin n)
    (hi : i ∉ pivot) (hj : j ∉ pivot) :
    pivotResidual pivot (insert i (insert j pivot)) =
      {Fin.castAdd pivot.card i, Fin.castAdd pivot.card j} := by
  have physical : insert i (insert j pivot) \ pivot = {i, j} := by
    ext port
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · simp [hi]
      · simp [hj]
  have auxiliary : (Finset.univ.filter fun aux : Fin pivot.card =>
      pivot.orderEmbOfFin rfl aux ∉ insert i (insert j pivot)) = ∅ := by
    ext aux
    simp
  first | rw [pivotResidual, physical, auxiliary] | (rw [pivotResidual, physical]; dsimp only; rw [auxiliary])
  simp only [Finset.map_insert, Finset.map_singleton, Finset.map_empty, Finset.union_empty]
  rfl

private theorem pivotResidual_replace (pivot : Finset (Fin n)) (removed added : Fin n)
    (hr : removed ∈ pivot) (ha : added ∉ pivot) :
    pivotResidual pivot (insert added (pivot.erase removed)) =
      {Fin.castAdd pivot.card added, Fin.natAdd n (pivotAuxIndex pivot removed hr)} := by
  have physical : insert added (pivot.erase removed) \ pivot = {added} := by
    ext port
    by_cases equal : port = added
    · subst port
      simp [ha]
    · simp [Finset.mem_sdiff, Finset.mem_erase, equal]
  have auxiliary : (Finset.univ.filter fun a : Fin pivot.card =>
      pivot.orderEmbOfFin rfl a ∉ insert added (pivot.erase removed)) =
        {pivotAuxIndex pivot removed hr} := by
    ext aux
    have ordered_mem := pivot.orderEmbOfFin_mem rfl aux
    have different : pivot.orderEmbOfFin rfl aux ≠ added := fun same => ha (same ▸ ordered_mem)
    have sameRank : pivot.orderEmbOfFin rfl aux = removed ↔
        aux = pivotAuxIndex pivot removed hr := by
      rw [← (pivot.orderEmbOfFin rfl).injective.eq_iff, pivotAuxIndex_readout]
    simp [different, sameRank]
  first | rw [pivotResidual, physical, auxiliary] | (rw [pivotResidual, physical]; dsimp only; rw [auxiliary])
  simp only [Finset.map_singleton]
  rfl

private theorem caiFuMatchgateIdentities_bordered_of_minimumPivot
    (table : Finset (Fin n) → K) (identity : CaiFuMatchgateIdentities table)
    (pivot : Finset (Fin n)) (nonzero : table pivot ≠ 0)
    (minimum : ∀ support, table support ≠ 0 → pivot.card ≤ support.card) :
    ∃ (scalar : K) (quadratic : Matrix (Fin n) (Fin n) K)
      (linear : Fin n → Fin pivot.card → K),
      (∀ i j, quadratic j i = -quadratic i j) ∧
      table = borderedGaussianCoefficient scalar quadratic linear := by
  let scalar := table pivot / pivotFactor K pivot pivot
  have scalar_ne : scalar ≠ 0 := div_ne_zero nonzero (pivotFactor_ne pivot pivot)
  let fit (support : Finset (Fin n)) := table support / (scalar * pivotFactor K pivot support)
  have fit_value (support : Finset (Fin n)) :
      scalar * pivotFactor K pivot support * fit support = table support := by
    dsimp only [fit]
    field_simp [scalar_ne, pivotFactor_ne pivot support]
  let quadratic : Matrix (Fin n) (Fin n) K := fun i j =>
    if i ∈ pivot ∨ j ∈ pivot then 0
    else if i < j then fit (insert i (insert j pivot))
    else if j < i then -fit (insert j (insert i pivot)) else 0
  have skew : ∀ i j, quadratic j i = -quadratic i j := by
    intro i j
    by_cases h : i ∈ pivot ∨ j ∈ pivot
    · simp [quadratic, h, h.symm]
    · have reverse : ¬(j ∈ pivot ∨ i ∈ pivot) := fun g => h g.symm
      by_cases ordered : i < j
      · simp [quadratic, h, reverse, ordered, not_lt_of_gt ordered]
      · by_cases reversed : j < i <;> simp [quadratic, h, reverse, ordered, reversed]
  have zeroQ : ∀ i ∈ pivot, ∀ j, quadratic i j = 0 := by
    intro i hi j
    simp [quadratic, hi]
  let linear : Fin n → Fin pivot.card → K := fun i aux =>
    if i ∈ pivot then (if pivot.orderEmbOfFin rfl aux = i then 1 else 0)
    else fit (insert i (pivot.erase (pivot.orderEmbOfFin rfl aux)))
  have unitL : ∀ i ∈ pivot, ∀ aux,
      linear i aux = if pivot.orderEmbOfFin rfl aux = i then 1 else 0 := by
    intro i hi aux
    simp [linear, hi]
  let coeff := borderedGaussianCoefficient scalar quadratic linear
  let matrix := borderedQuadratic quadratic linear
  have matrix_skew := borderedQuadratic_skew quadratic linear skew
  have evaluate (support : Finset (Fin n)) (even : Even (support.card + pivot.card)) :
      coeff support = scalar * pivotFactor K pivot support *
        pfaffianSet (fun i j => matrix i j) (pivotResidual pivot support) :=
    pivotFactor_coefficient pivot support even quadratic linear skew zeroQ unitL scalar
  have atPivot : table pivot = coeff pivot := by
    rw [evaluate pivot ⟨pivot.card, rfl⟩, pivotResidual_self,
      pfaffianSet_empty matrix, mul_one]
    exact (div_mul_cancel₀ _ (pivotFactor_ne pivot pivot)).symm
  have atAdd (i j : Fin n) (hi : i ∉ pivot) (hj : j ∉ pivot) (less : i < j) :
      table (insert i (insert j pivot)) = coeff (insert i (insert j pivot)) := by
    let support := insert i (insert j pivot)
    have outside : i ∉ insert j pivot := by simp [hi, ne_of_lt less]
    have size : support.card = pivot.card + 2 := by
      simp [support, Finset.card_insert_of_notMem outside, Finset.card_insert_of_notMem hj]
    have even : Even (support.card + pivot.card) := ⟨pivot.card + 1, by omega⟩
    change table support = coeff support
    rw [evaluate support even, pivotResidual_add pivot i j hi hj, pfaffianSet_pair matrix
      matrix_skew _ _ (show Fin.castAdd pivot.card i < Fin.castAdd pivot.card j from less)]
    simpa [matrix, borderedQuadratic, quadratic, hi, hj, less, support] using (fit_value support).symm
  have atReplace (removed added : Fin n) (hr : removed ∈ pivot) (ha : added ∉ pivot) :
      table (insert added (pivot.erase removed)) = coeff (insert added (pivot.erase removed)) := by
    let support := insert added (pivot.erase removed)
    let aux := pivotAuxIndex pivot removed hr
    have outside : added ∉ pivot.erase removed := fun mem => ha (Finset.mem_erase.mp mem).2
    have size : support.card = pivot.card := by
      simp [support, Finset.card_insert_of_notMem outside, Finset.card_erase_of_mem hr,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨removed, hr⟩)]
    have even : Even (support.card + pivot.card) := ⟨pivot.card, by omega⟩
    have order : Fin.castAdd pivot.card added < Fin.natAdd n aux := by
      change added.val < n + aux.val
      omega
    change table support = coeff support
    rw [evaluate support even, pivotResidual_replace pivot removed added hr ha,
      pfaffianSet_pair matrix matrix_skew _ _ order]
    simpa [matrix, borderedQuadratic, linear, ha, aux, support] using (fit_value support).symm
  have pairFlip (i j : Fin n) :
      (pivot ∆ {i}) ∆ {j} = (pivot ∆ {j}) ∆ {i} := by
    calc
      _ = pivot ∆ ({i} ∆ {j}) := symmDiff_assoc _ _ _
      _ = pivot ∆ ({j} ∆ {i}) := congrArg (pivot ∆ ·) (symmDiff_comm _ _)
      _ = _ := (symmDiff_assoc _ _ _).symm
  refine ⟨scalar, quadratic, linear, skew, caiFuMatchgateIdentities_eq_of_pivot
    table coeff identity (caiFuMatchgateIdentities_borderedGaussianCoefficient scalar
      quadratic linear skew) pivot nonzero atPivot ?_⟩
  intro i j distinct
  by_cases hi : i ∈ pivot <;> by_cases hj : j ∈ pivot
  · have retained : j ∈ pivot.erase i := Finset.mem_erase.mpr ⟨distinct.symm, hj⟩
    rw [symmDiff_singleton_eq_erase pivot i hi, symmDiff_singleton_eq_erase _ j retained]
    have smaller : ((pivot.erase i).erase j).card < pivot.card :=
      (Finset.card_erase_lt_of_mem retained).trans (Finset.card_erase_lt_of_mem hi)
    have zero : table ((pivot.erase i).erase j) = 0 := by
      by_contra nonzero
      exact (not_lt_of_ge (minimum _ nonzero)) smaller
    exact zero.trans (borderedGaussianCoefficient_zero_of_card_lt_auxiliaryCount
      scalar quadratic skew linear _ smaller).symm
  · rw [symmDiff_singleton_eq_erase pivot i hi, symmDiff_singleton_eq_insert _ j
      (fun mem => hj (Finset.mem_erase.mp mem).2)]
    exact atReplace i j hi hj
  · rw [pairFlip, symmDiff_singleton_eq_erase pivot j hj, symmDiff_singleton_eq_insert _ i
      (fun mem => hi (Finset.mem_erase.mp mem).2)]
    exact atReplace j i hj hi
  · rw [symmDiff_singleton_eq_insert pivot i hi, symmDiff_singleton_eq_insert _ j
      (by simp [hj, distinct.symm])]
    rcases lt_or_gt_of_ne distinct with order | order
    · rw [Finset.insert_comm j i]
      exact atAdd i j hi hj order
    · exact atAdd j i hj hi order

/-- The ordered identities characterize the bordered coefficients,
including the zero table and either supported parity. -/
theorem caiFuMatchgateIdentities_exists_borderedGaussianCoefficient
    (table : Finset (Fin n) → K) (identity : CaiFuMatchgateIdentities table) :
    ∃ (r : ℕ) (scalar : K) (quadratic : Matrix (Fin n) (Fin n) K) (linear : Fin n → Fin r → K),
      (∀ i j, quadratic j i = -quadratic i j) ∧
      table = borderedGaussianCoefficient scalar quadratic linear := by
  classical
  by_cases h : ∃ pivot, table pivot ≠ 0
  · have sizes : ∃ size, ∃ support : Finset (Fin n), support.card = size ∧ table support ≠ 0 := by
      obtain ⟨pivot, nonzero⟩ := h
      exact ⟨pivot.card, pivot, rfl, nonzero⟩
    obtain ⟨pivot, size, nonzero⟩ := Nat.find_spec sizes
    have minimum (support : Finset (Fin n)) (nonzero : table support ≠ 0) :
        pivot.card ≤ support.card := by
      rw [size]
      exact Nat.find_min' sizes ⟨support, rfl, nonzero⟩
    obtain ⟨scalar, quadratic, linear, skew, form⟩ :=
      caiFuMatchgateIdentities_bordered_of_minimumPivot table identity pivot nonzero minimum
    exact ⟨pivot.card, scalar, quadratic, linear, skew, form⟩
  · refine ⟨0, 0, 0, (fun _ _ => 0), by simp, ?_⟩
    funext support
    have zero : table support = 0 := not_ne_iff.mp (fun nonzero => h ⟨support, nonzero⟩)
    simp [zero, borderedGaussianCoefficient]

/-- A signature has an ordinary bordered matchgate chart exactly when it satisfies the matchgate
    identities. -/
theorem caiFuMatchgateChart_iff_MGI (P : Presentation 2)
    (signature : Statement.Signature P.K 2) :
    Nonempty (OrdinaryBorderedMatchgateChart P signature) ↔
      CaiFuMatchgateIdentities (caiFuMatchgateOccupiedTable P signature) := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  constructor
  · rintro ⟨chart⟩
    exact OrdinaryBorderedMatchgateChart.matchgate_identities chart
  · intro identity
    obtain ⟨r, scalar, quadratic, linear, skew, formula⟩ :=
      caiFuMatchgateIdentities_exists_borderedGaussianCoefficient _ identity
    refine ⟨{ auxiliaryCount := r
              scalar := scalar
              quadratic := quadratic
              skew := skew
              linear := linear
              coefficients := ?_ }⟩
    intro assignment
    rw [← caiFuMatchgateOccupiedTable_readout P signature assignment, formula]

end

end SymPlGH.Bridge
