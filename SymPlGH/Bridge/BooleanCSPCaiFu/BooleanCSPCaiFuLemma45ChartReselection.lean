module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma45FivePortFreeBasis
public import SymPlGH.Problem.Binary.BinaryAffineCoordinates

/-!
# Reselecting free physical ports in a Boolean affine chart

A linear coordinate change replaces a source support chart by one whose
free coordinates are any chosen full-rank physical-port readout. The
underlying support and source coefficient remain literal.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.GHStatement SymPlGH.Statement

noncomputable section

/-- One physical coordinate form for a linear support chart of any
arity, including even arities not presented as a successor index. -/
def caiFuPhysicalCoordinateForm {d m : ℕ}
    (linear : (Fin d → ZMod 2) →ₗ[ZMod 2]
      (Fin m → ZMod 2)) (port : Fin m) :
    Module.Dual (ZMod 2) (Fin d → ZMod 2) :=
  linear.dualMap ((Pi.basisFun (ZMod 2) (Fin m)).dualBasis port)

/-- The physical coordinate form of a linear map at a port is the port coordinate of its value. -/
@[simp] theorem caiFuPhysicalCoordinateForm_apply {d m : ℕ}
    (linear : (Fin d → ZMod 2) →ₗ[ZMod 2]
      (Fin m → ZMod 2)) (port : Fin m)
    (x : Fin d → ZMod 2) :
    caiFuPhysicalCoordinateForm linear port x = linear x port := by
  simp [caiFuPhysicalCoordinateForm, Pi.basisFun_repr]

/-- Reselect the free ports of an existing zero-offset affine support
chart. The linear equivalence reads the old chart at the new ports. -/
def _root_.SymPlGH.GHStatement.BinaryAffineCoordinateChart.reselect
    {K : Type} [Field K]
    {f : SymPlGH.Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f)
    (ports : Fin chart.dimension ↪ Fin f.arity)
    (read : (Fin chart.dimension → ZMod 2) ≃ₗ[ZMod 2]
      (Fin chart.dimension → ZMod 2))
    (hread : ∀ x i, read x i = chart.lift x (ports i)) :
    BinaryAffineCoordinateChart f where
  dimension := chart.dimension
  ports := ports
  lift := chart.lift.comp read.symm.toLinearMap
  selected := by
    intro x i
    change chart.lift (read.symm x) (ports i) = x i
    rw [← hread (read.symm x) i, read.apply_symm_apply]
  support_iff := by
    intro word
    constructor
    · intro h
      obtain ⟨x, hx⟩ := (chart.support_iff word).mp h
      refine ⟨read x, ?_⟩
      change chart.lift (read.symm (read x)) = binaryWordBits word
      rwa [read.symm_apply_apply]
    · rintro ⟨x, hx⟩
      apply (chart.support_iff word).mpr
      exact ⟨read.symm x, hx⟩

/-- The lift of a reselected affine chart is the original lift after the inverse reading map. -/
@[simp] theorem _root_.SymPlGH.GHStatement.BinaryAffineCoordinateChart.reselect_lift
    {K : Type} [Field K]
    {f : SymPlGH.Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f)
    (ports : Fin chart.dimension ↪ Fin f.arity)
    (read : (Fin chart.dimension → ZMod 2) ≃ₗ[ZMod 2]
      (Fin chart.dimension → ZMod 2))
    (hread : ∀ x i, read x i = chart.lift x (ports i))
    (x : Fin chart.dimension → ZMod 2) :
    (chart.reselect ports read hread).lift x = chart.lift (read.symm x) := rfl

/-- An independent full-size family of coordinate forms gives an exact
linear reader from free parameters to the selected physical values. -/
theorem caiFuAffineCoordinateRead_linearEquiv
    {d m : ℕ}
    (linear : (Fin d → ZMod 2) →ₗ[ZMod 2]
      (Fin m → ZMod 2))
    (ports : Fin d → Fin m)
    (hindependent : LinearIndependent (ZMod 2)
      (fun i => caiFuPhysicalCoordinateForm linear (ports i))) :
    ∃ read : (Fin d → ZMod 2) ≃ₗ[ZMod 2]
        (Fin d → ZMod 2),
      ∀ x i, read x i = linear x (ports i) := by
  classical
  let forms : Fin d → Module.Dual (ZMod 2) (Fin d → ZMod 2) :=
    fun i => caiFuPhysicalCoordinateForm linear (ports i)
  have hdim : Fintype.card (Fin d) = Module.finrank (ZMod 2)
      (Module.Dual (ZMod 2) (Fin d → ZMod 2)) := by
    simp only [Fintype.card_fin, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun]
  by_cases hd : d = 0
  · subst d
    let read : (Fin 0 → ZMod 2) ≃ₗ[ZMod 2]
        (Fin 0 → ZMod 2) := LinearEquiv.refl _ _
    exact ⟨read, fun x i => i.elim0⟩
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  let b : Module.Basis (Fin d) (ZMod 2)
      (Module.Dual (ZMod 2) (Fin d → ZMod 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hindependent hdim
  let read : (Fin d → ZMod 2) ≃ₗ[ZMod 2]
      (Fin d → ZMod 2) :=
    (Module.evalEquiv (ZMod 2) (Fin d → ZMod 2)).trans
      b.dualBasis.equivFun
  refine ⟨read, ?_⟩
  intro x i
  change b.dualBasis.equivFun
    (Module.Dual.eval (ZMod 2) (Fin d → ZMod 2) x) i = _
  rw [Module.Basis.dualBasis_equivFun]
  have hb : b i = forms i := by
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
      hindependent hdim) i
  rw [hb]
  exact caiFuPhysicalCoordinateForm_apply linear (ports i) x

/-- The old physical-coordinate chart is injective as a linear map:
its own selected ports recover every free input. -/
theorem _root_.SymPlGH.GHStatement.BinaryAffineCoordinateChart.lift_injective
    {K : Type} [Field K]
    {f : SymPlGH.Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f) :
    Function.Injective chart.lift := by
  intro x y hxy
  funext i
  have h := congrFun hxy (chart.ports i)
  simpa only [chart.selected] using h

/-- Varying the source coefficient at a physical port makes its
homogeneous coordinate form nonzero, even when the chart has a
nontrivial source table rather than an explicit coefficient matrix. -/
theorem _root_.SymPlGH.GHStatement.BinaryAffineCoordinateChart.coordinateForm_nonzero
    {K : Type} [Field K]
    {f : SymPlGH.Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f)
    (hnonconstant : ∀ port : Fin f.arity,
      ∃ x y : Fin f.arity → Fin 2,
        f.table x ≠ 0 ∧ f.table y ≠ 0 ∧ x port ≠ y port)
    (port : Fin f.arity) :
    caiFuPhysicalCoordinateForm chart.lift port ≠ 0 := by
  intro hzero
  obtain ⟨x, y, hx, hy, hxy⟩ := hnonconstant port
  obtain ⟨a, ha⟩ := (chart.support_iff x).mp hx
  obtain ⟨b, hb⟩ := (chart.support_iff y).mp hy
  have hbit (u v : Fin 2) :
      (if u = 1 then 1 else 0 : ZMod 2) =
        (if v = 1 then 1 else 0 : ZMod 2) → u = v := by
    fin_cases u <;> fin_cases v <;> decide
  apply hxy
  apply hbit
  have hformA := congrArg
    (fun form : Module.Dual (ZMod 2)
      (Fin chart.dimension → ZMod 2) => form a) hzero
  have hformB := congrArg
    (fun form : Module.Dual (ZMod 2)
      (Fin chart.dimension → ZMod 2) => form b) hzero
  have hcoordinate : chart.lift a port = chart.lift b port := by
    have ha0 : chart.lift a port = 0 := by
      simpa only [caiFuPhysicalCoordinateForm_apply, LinearMap.zero_apply] using hformA
    have hb0 : chart.lift b port = 0 := by
      simpa only [caiFuPhysicalCoordinateForm_apply, LinearMap.zero_apply] using hformB
    exact ha0.trans hb0.symm
  have hword := congrFun ha port
  have hword' := congrFun hb port
  simpa only [binaryWordBits] using hword.symm.trans (hcoordinate.trans hword')

/-- Injective chart lifts make all of their physical coordinate forms
span the complete free-parameter dual. -/
theorem _root_.SymPlGH.GHStatement.BinaryAffineCoordinateChart.coordinateForm_span
    {K : Type} [Field K]
    {f : SymPlGH.Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f) :
    Submodule.span (ZMod 2)
      (Set.range (caiFuPhysicalCoordinateForm chart.lift)) = ⊤ := by
  let outputBasis :=
    (Pi.basisFun (ZMod 2) (Fin f.arity)).dualBasis
  have hsurjective : Function.Surjective chart.lift.dualMap :=
    LinearMap.dualMap_surjective_of_injective chart.lift_injective
  calc
    Submodule.span (ZMod 2)
        (Set.range (caiFuPhysicalCoordinateForm chart.lift)) =
      Submodule.span (ZMod 2)
        (chart.lift.dualMap '' Set.range outputBasis) := by
          rw [← Set.range_comp]
          rfl
    _ = Submodule.map chart.lift.dualMap
        (Submodule.span (ZMod 2) (Set.range outputBasis)) := by
          rw [Submodule.map_span]
    _ = Submodule.map chart.lift.dualMap ⊤ := by
          rw [outputBasis.span_eq]
    _ = ⊤ := by
          rw [Submodule.map_top,
            LinearMap.range_eq_top.mpr hsurjective]

/-- The successor-index version of Lemma 4.4 yields literal adjacent
ports at any positive physical arity, without changing their indices. -/
theorem caiFuAffineCoordinate_exists_adjacent_distinct
    {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (coord : Fin m → W)
    (hnonzero : ∀ i, coord i ≠ 0)
    (hspan : Submodule.span (ZMod 2) (Set.range coord) = ⊤)
    (hdim : 2 ≤ Module.finrank (ZMod 2) W) :
    ∃ first : Fin m,
      coord first ≠ coord (first + 1) := by
  let n := m - 1
  have heq : n + 1 = m := by dsimp [n]; omega
  let smaller : Fin (n + 1) → W := fun i => coord (Fin.cast heq i)
  have hsmallzero : ∀ i, smaller i ≠ 0 := fun i => hnonzero (Fin.cast heq i)
  have hrange : Set.range smaller = Set.range coord := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast heq i, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨Fin.cast heq.symm i, ?_⟩
      simp [smaller]
  have hsmallspan : Submodule.span (ZMod 2) (Set.range smaller) = ⊤ := by
    rw [hrange]
    exact hspan
  obtain ⟨i, hne⟩ := caiFuLemma44_exists_adjacent_distinct
    smaller hsmallzero hsmallspan hdim
  let first : Fin m := Fin.cast heq i.castSucc
  have hnext : Fin.cast heq i.succ = first + 1 := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_succ,
      Fin.val_add]
    have hlt : i.val + 1 < m := by
      have := i.isLt
      omega
    have hfirstval : first.val = i.val := rfl
    have honeval : (1 : Fin m).val = 1 := by
      simp [
        Nat.mod_eq_of_lt (show 1 < m by omega)]
    rw [hfirstval, honeval]
    exact (Nat.mod_eq_of_lt hlt).symm
  refine ⟨first, ?_⟩
  simpa only [smaller, first, hnext] using hne

/-- At arity at least four, the complement of any adjacent two-port
free basis contains an adjacent pair, including across the seam. -/
theorem caiFuAffineCoordinate_twoBasisCut
    {m : ℕ} [NeZero m] (hm : 4 ≤ m) (first : Fin m) :
    ∃ cut : Fin m,
      ∀ i : Fin 2,
        finCycle cut (![first, first + 1] i) ≠ 0 ∧
          finCycle cut (![first, first + 1] i) ≠ 1 := by
  have h20 : (2 : Fin m) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 2 < m by omega)] at hv
  have h21 : (2 : Fin m) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 2 < m by omega),
      Nat.mod_eq_of_lt (show 1 < m by omega)] at hv
  have h30 : (3 : Fin m) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 3 < m by omega)] at hv
  have h31 : (3 : Fin m) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 3 < m by omega),
      Nat.mod_eq_of_lt (show 1 < m by omega)] at hv
  have h23 : (2 : Fin m) + 1 = 3 := by
    apply Fin.ext
    simp [Fin.val_add,
      Nat.mod_eq_of_lt (show 3 < m by omega),
      Nat.mod_eq_of_lt (show 2 < m by omega),
      Nat.mod_eq_of_lt (show 1 < m by omega)]
  let dependent : Fin m := first + 2
  have hdep (i : Fin 2) : ![first, first + 1] i ≠ dependent := by
    fin_cases i
    · intro h
      have h' : first + 0 = first + 2 := by simpa [dependent] using h
      exact h20 (add_left_cancel h').symm
    · intro h
      have h' : first + 1 = first + 2 := by simpa [dependent] using h
      exact h21 (add_left_cancel h').symm
  have hnext (i : Fin 2) : ![first, first + 1] i ≠ dependent + 1 := by
    have hdep3 : dependent + 1 = first + 3 := by
      simp only [dependent, add_assoc, h23]
    rw [hdep3]
    fin_cases i
    · intro h
      have h' : first + 0 = first + 3 := by simpa using h
      exact h30 (add_left_cancel h').symm
    · intro h
      have h' : first + 1 = first + 3 := by simpa using h
      exact h31 (add_left_cancel h').symm
  refine ⟨-dependent, ?_⟩
  intro i
  constructor
  · intro h
    have hsame : ![first, first + 1] i = dependent := by
      have hs := congrArg (· + dependent) h
      simpa only [finCycle_apply, add_assoc, neg_add_cancel,
        add_zero, zero_add] using hs
    exact hdep i hsame
  · intro h
    have hsame : ![first, first + 1] i = dependent + 1 := by
      calc
        ![first, first + 1] i =
            (![first, first + 1] i + -dependent) + dependent := by abel
        _ = 1 + dependent := congrArg (· + dependent) h
        _ = dependent + 1 := add_comm _ _
    exact hnext i hsame

/-- The six-port gap theorem at an arbitrary physical arity. -/
theorem caiFuAffineCoordinate_threeBasisCut
    {m : ℕ} [NeZero m] (hm : 6 ≤ m)
    (ports : Fin 3 → Fin m)
    (hneighbor : ports 1 = ports 0 + 1) :
    ∃ cut : Fin m,
      ∀ i : Fin 3,
        finCycle cut (ports i) ≠ 0 ∧
          finCycle cut (ports i) ≠ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  let hcomm : 6 + n = n + 6 := Nat.add_comm 6 n
  let p : Fin 3 → Fin (n + 6) := fun i => Fin.cast hcomm (ports i)
  have hcastAdd (x y : Fin (6 + n)) :
      Fin.cast hcomm (x + y) = Fin.cast hcomm x + Fin.cast hcomm y := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_add]
    rw [← hcomm]
  have hcastOne : Fin.cast hcomm (1 : Fin (6 + n)) = 1 := by
    apply Fin.ext
    simp [Fin.val_cast, Nat.mod_eq_of_lt (show 1 < 6 + n by omega),
      Nat.mod_eq_of_lt (show 1 < n + 6 by omega)]
  have hpneighbor : p 1 = p 0 + 1 := by
    change Fin.cast hcomm (ports 1) = Fin.cast hcomm (ports 0) + 1
    rw [hneighbor, hcastAdd, hcastOne]
  obtain ⟨cut', hcut'⟩ :=
    caiFuLemma45_adjacentDependent_basisCut (n := n) p hpneighbor
  let cut : Fin (6 + n) := Fin.cast hcomm.symm cut'
  have hcastCut : Fin.cast hcomm cut = cut' := by
    simp [cut]
  refine ⟨cut, ?_⟩
  intro i
  have hcycle : Fin.cast hcomm (finCycle cut (ports i)) =
      finCycle cut' (p i) := by
    rw [finCycle_apply, finCycle_apply, hcastAdd, hcastCut]
  constructor
  · intro hz
    have hz' := congrArg (Fin.cast hcomm) hz
    rw [hcycle] at hz'
    exact (hcut' i).1 (by simpa using hz')
  · intro ho
    have ho' := congrArg (Fin.cast hcomm) ho
    rw [hcycle] at ho'
    exact (hcut' i).2 (by simpa [hcastOne] using ho')

/-- Rank-two support charts of arity at least four can be reselected
to an adjacent free pair, with another adjacent pair available for the
actual parity compression. The new chart has the same support table. -/
theorem _root_.SymPlGH.GHStatement.BinaryAffineCoordinateChart.exists_adjacentPairCut
    {K : Type} [Field K]
    {f : SymPlGH.Statement.Signature K 2}
    [NeZero f.arity]
    (chart : BinaryAffineCoordinateChart f)
    (hdim : chart.dimension = 2)
    (hary : 4 ≤ f.arity)
    (hnonconstant : ∀ port : Fin f.arity,
      ∃ x y : Fin f.arity → Fin 2,
        f.table x ≠ 0 ∧ f.table y ≠ 0 ∧ x port ≠ y port) :
    ∃ (newChart : BinaryAffineCoordinateChart f)
        (_hnewdim : newChart.dimension = 2)
        (cut : Fin f.arity),
      ∀ i : Fin newChart.dimension,
        finCycle cut (newChart.ports i) ≠ 0 ∧
          finCycle cut (newChart.ports i) ≠ 1 := by
  let coord := caiFuPhysicalCoordinateForm chart.lift
  have hnonzero : ∀ port, coord port ≠ 0 :=
    chart.coordinateForm_nonzero hnonconstant
  have hspan : Submodule.span (ZMod 2) (Set.range coord) = ⊤ :=
    chart.coordinateForm_span
  have hdualDim : 2 ≤ Module.finrank (ZMod 2)
      (Module.Dual (ZMod 2) (Fin chart.dimension → ZMod 2)) := by
    simp only [Subspace.dual_finrank_eq,
      Module.finrank_fin_fun, hdim]
    omega
  obtain ⟨first, hne⟩ :=
    caiFuAffineCoordinate_exists_adjacent_distinct (by omega)
      coord hnonzero hspan hdualDim
  let port2 : Fin 2 → Fin f.arity := ![first, first + 1]
  have hpair : LinearIndependent (ZMod 2)
      (fun i : Fin 2 => coord (port2 i)) := by
    have hpair' : LinearIndependent (ZMod 2)
        ![coord first, coord (first + 1)] := by
      apply (LinearIndependent.pair_iff' (hnonzero first)).mpr
      intro a
      have ha : a = 0 ∨ a = 1 := by
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases ha with rfl | rfl
      · simpa only [zero_smul] using (hnonzero (first + 1)).symm
      · simpa only [one_smul] using hne
    have heq : (fun i : Fin 2 => coord (port2 i)) =
        ![coord first, coord (first + 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact hpair'
  let ports : Fin chart.dimension → Fin f.arity :=
    fun i => port2 (Fin.cast hdim i)
  have hindependent : LinearIndependent (ZMod 2)
      (fun i => coord (ports i)) := by
    exact hpair.comp (Fin.cast hdim) (Fin.cast_injective hdim)
  have hportInj : Function.Injective ports := by
    intro i j heq
    apply hindependent.injective
    change coord (ports i) = coord (ports j)
    rw [heq]
  obtain ⟨read, hread⟩ :=
    caiFuAffineCoordinateRead_linearEquiv chart.lift ports hindependent
  let newChart : BinaryAffineCoordinateChart f :=
    chart.reselect ⟨ports, hportInj⟩ read hread
  obtain ⟨cut, hcut⟩ := caiFuAffineCoordinate_twoBasisCut hary first
  refine ⟨newChart, hdim, cut, ?_⟩
  intro i
  exact hcut (Fin.cast hdim i)

private theorem caiFuAffineCoordinate_exists_outside_pair
    {m : ℕ} {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (coord : Fin m → W)
    (hspan : Submodule.span (ZMod 2) (Set.range coord) = ⊤)
    (hdim : Module.finrank (ZMod 2) W = 3)
    (first second : Fin m) :
    ∃ third : Fin m,
      coord third ∉ Submodule.span (ZMod 2)
        ({coord first, coord second} : Set W) := by
  classical
  by_contra h
  have hall (i : Fin m) : coord i ∈ Submodule.span (ZMod 2)
      ({coord first, coord second} : Set W) :=
    not_not.mp (not_exists.mp h i)
  have htop : (⊤ : Submodule (ZMod 2) W) ≤
      Submodule.span (ZMod 2)
        ({coord first, coord second} : Set W) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact hall i
  have hcard : ({coord first, coord second} : Finset W).card ≤ 2 := by
    calc
      ({coord first, coord second} : Finset W).card ≤
          ({coord second} : Finset W).card + 1 :=
        Finset.card_insert_le _ _
      _ = 2 := by simp
  have hset : (({coord first, coord second} : Finset W) : Set W) =
      ({coord first, coord second} : Set W) := by
    ext x
    simp
  have hspanrank : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2)
        ({coord first, coord second} : Set W)) ≤
        ({coord first, coord second} : Finset W).card := by
    have h := finrank_span_finset_le_card (R := ZMod 2) (M := W)
      ({coord first, coord second} : Finset W)
    rw [Set.finrank, hset] at h
    exact h
  have hrank : Module.finrank (ZMod 2) W ≤ 2 := by
    have hm := Submodule.finrank_mono htop
    rw [finrank_top] at hm
    exact hm.trans (hspanrank.trans hcard)
  omega

/-- A rank-three support chart with at least six ports can be
reselected to a free basis containing a physical neighboring pair.
The five-port rank-three case is terminal by Lemma 4.5; here the
complement has an adjacent dependent pair for Lemma 4.3. -/
theorem _root_.SymPlGH.GHStatement.BinaryAffineCoordinateChart.exists_adjacentTripleCut
    {K : Type} [Field K]
    {f : SymPlGH.Statement.Signature K 2}
    [NeZero f.arity]
    (chart : BinaryAffineCoordinateChart f)
    (hdim : chart.dimension = 3)
    (hary : 6 ≤ f.arity)
    (hnonconstant : ∀ port : Fin f.arity,
      ∃ x y : Fin f.arity → Fin 2,
        f.table x ≠ 0 ∧ f.table y ≠ 0 ∧ x port ≠ y port) :
    ∃ (newChart : BinaryAffineCoordinateChart f)
        (_hnewdim : newChart.dimension = 3)
        (cut : Fin f.arity),
      ∀ i : Fin newChart.dimension,
        finCycle cut (newChart.ports i) ≠ 0 ∧
          finCycle cut (newChart.ports i) ≠ 1 := by
  classical
  let coord := caiFuPhysicalCoordinateForm chart.lift
  have hnonzero : ∀ port, coord port ≠ 0 :=
    chart.coordinateForm_nonzero hnonconstant
  have hspan : Submodule.span (ZMod 2) (Set.range coord) = ⊤ :=
    chart.coordinateForm_span
  have hdualDim : Module.finrank (ZMod 2)
      (Module.Dual (ZMod 2) (Fin chart.dimension → ZMod 2)) = 3 := by
    simp only [Subspace.dual_finrank_eq,
      Module.finrank_fin_fun, hdim]
  obtain ⟨first, hne⟩ :=
    caiFuAffineCoordinate_exists_adjacent_distinct (by omega)
      coord hnonzero hspan (by omega)
  have hpair : LinearIndependent (ZMod 2)
      ![coord first, coord (first + 1)] := by
    apply (LinearIndependent.pair_iff' (hnonzero first)).mpr
    intro a
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with rfl | rfl
    · simpa only [zero_smul] using (hnonzero (first + 1)).symm
    · simpa only [one_smul] using hne
  obtain ⟨third, hthird⟩ :=
    caiFuAffineCoordinate_exists_outside_pair coord hspan hdualDim
      first (first + 1)
  have hpairRange : Set.range ![coord first, coord (first + 1)] =
      ({coord first, coord (first + 1)} : Set
        (Module.Dual (ZMod 2) (Fin chart.dimension → ZMod 2))) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have htriple : LinearIndependent (ZMod 2)
      ![coord first, coord (first + 1), coord third] := by
    have h := hpair.finSnoc (by simpa only [hpairRange] using hthird)
    have heq : Fin.snoc ![coord first, coord (first + 1)]
        (coord third) =
        ![coord first, coord (first + 1), coord third] := by
      funext i
      fin_cases i <;> rfl
    rwa [heq] at h
  let port3 : Fin 3 → Fin f.arity := ![first, first + 1, third]
  have hport3 : LinearIndependent (ZMod 2)
      (fun i : Fin 3 => coord (port3 i)) := by
    have heq : (fun i : Fin 3 => coord (port3 i)) =
        ![coord first, coord (first + 1), coord third] := by
      funext i
      fin_cases i <;> rfl
    rwa [heq]
  let ports : Fin chart.dimension → Fin f.arity :=
    fun i => port3 (Fin.cast hdim i)
  have hindependent : LinearIndependent (ZMod 2)
      (fun i => coord (ports i)) :=
    hport3.comp (Fin.cast hdim) (Fin.cast_injective hdim)
  have hportInj : Function.Injective ports := by
    intro i j heq
    apply hindependent.injective
    change coord (ports i) = coord (ports j)
    rw [heq]
  obtain ⟨read, hread⟩ :=
    caiFuAffineCoordinateRead_linearEquiv chart.lift ports hindependent
  let newChart : BinaryAffineCoordinateChart f :=
    chart.reselect ⟨ports, hportInj⟩ read hread
  obtain ⟨cut, hcut⟩ :=
    caiFuAffineCoordinate_threeBasisCut hary port3 (by rfl)
  refine ⟨newChart, hdim, cut, ?_⟩
  intro i
  exact hcut (Fin.cast hdim i)

/-- At five ports, a cyclic run of three free coordinates has the
other two ports as an adjacent dependent pair. -/
theorem caiFuAffineCoordinate_fiveBasisCut (start : Fin 5) :
    ∃ cut : Fin 5,
      ∀ i : Fin 3,
        finCycle cut (![start, start + 1, start + 2] i) ≠ 0 ∧
          finCycle cut (![start, start + 1, start + 2] i) ≠ 1 := by
  refine ⟨-(start + 3), ?_⟩
  exact (by decide : ∀ start : Fin 5, ∀ i : Fin 3,
    finCycle (-(start + 3)) (![start, start + 1, start + 2] i) ≠ 0 ∧
      finCycle (-(start + 3)) (![start, start + 1, start + 2] i) ≠ 1) start

/-- Lemma 4.5 supplies the adjacent dependent cut at the five-port
rank-three boundary. The new chart reads a cyclic consecutive triple
of actual physical ports and retains exactly the old support. -/
theorem _root_.SymPlGH.GHStatement.BinaryAffineCoordinateChart.exists_fivePortTripleCut
    {K : Type} [Field K]
    {f : SymPlGH.Statement.Signature K 2}
    [NeZero f.arity]
    (chart : BinaryAffineCoordinateChart f)
    (hdim : chart.dimension = 3)
    (hary : f.arity = 5)
    (hnonconstant : ∀ port : Fin f.arity,
      ∃ x y : Fin f.arity → Fin 2,
        f.table x ≠ 0 ∧ f.table y ≠ 0 ∧ x port ≠ y port) :
    ∃ (newChart : BinaryAffineCoordinateChart f)
        (_hnewdim : newChart.dimension = 3)
        (cut : Fin f.arity),
      ∀ i : Fin newChart.dimension,
        finCycle cut (newChart.ports i) ≠ 0 ∧
          finCycle cut (newChart.ports i) ≠ 1 := by
  cases f with
  | mk arity table =>
    cases hary
    classical
    let coord := caiFuPhysicalCoordinateForm chart.lift
    have hnonzero : ∀ port, coord port ≠ 0 :=
      chart.coordinateForm_nonzero hnonconstant
    have hspan : Submodule.span (ZMod 2) (Set.range coord) = ⊤ :=
      chart.coordinateForm_span
    have hdualDim : Module.finrank (ZMod 2)
        (Module.Dual (ZMod 2) (Fin chart.dimension → ZMod 2)) = 3 := by
      simp only [Subspace.dual_finrank_eq,
        Module.finrank_fin_fun, hdim]
    obtain ⟨start, htriple⟩ :=
      caiFuLemma45_exists_cyclicFreeTriple coord hnonzero hspan hdualDim
    let port3 : Fin 3 → Fin 5 := ![start, start + 1, start + 2]
    have hport3 : LinearIndependent (ZMod 2)
        (fun i : Fin 3 => coord (port3 i)) := by
      have heq : (fun i : Fin 3 => coord (port3 i)) =
          ![coord start, coord (start + 1), coord (start + 2)] := by
        funext i
        fin_cases i <;> rfl
      rwa [heq]
    let ports : Fin chart.dimension → Fin 5 :=
      fun i => port3 (Fin.cast hdim i)
    have hindependent : LinearIndependent (ZMod 2)
        (fun i => coord (ports i)) :=
      hport3.comp (Fin.cast hdim) (Fin.cast_injective hdim)
    have hportInj : Function.Injective ports := by
      intro i j heq
      apply hindependent.injective
      change coord (ports i) = coord (ports j)
      rw [heq]
    obtain ⟨read, hread⟩ :=
      caiFuAffineCoordinateRead_linearEquiv chart.lift ports hindependent
    let newChart : BinaryAffineCoordinateChart ⟨5, table⟩ :=
      chart.reselect ⟨ports, hportInj⟩ read hread
    obtain ⟨cut, hcut⟩ := caiFuAffineCoordinate_fiveBasisCut start
    refine ⟨newChart, hdim, cut, ?_⟩
    intro i
    exact hcut (Fin.cast hdim i)

/-- Uniform rank-three adjacent-dependent cut from the five-port
Lemma 4.5 boundary onward. -/
theorem _root_.SymPlGH.GHStatement.BinaryAffineCoordinateChart.exists_rankThreeCut
    {K : Type} [Field K]
    {f : SymPlGH.Statement.Signature K 2}
    [NeZero f.arity]
    (chart : BinaryAffineCoordinateChart f)
    (hdim : chart.dimension = 3)
    (hary : 5 ≤ f.arity)
    (hnonconstant : ∀ port : Fin f.arity,
      ∃ x y : Fin f.arity → Fin 2,
        f.table x ≠ 0 ∧ f.table y ≠ 0 ∧ x port ≠ y port) :
    ∃ (newChart : BinaryAffineCoordinateChart f)
        (_hnewdim : newChart.dimension = 3)
        (cut : Fin f.arity),
      ∀ i : Fin newChart.dimension,
        finCycle cut (newChart.ports i) ≠ 0 ∧
          finCycle cut (newChart.ports i) ≠ 1 := by
  by_cases hfive : f.arity = 5
  · exact chart.exists_fivePortTripleCut hdim hfive hnonconstant
  · exact chart.exists_adjacentTripleCut hdim (by omega) hnonconstant

end

end SymPlGH.Bridge
