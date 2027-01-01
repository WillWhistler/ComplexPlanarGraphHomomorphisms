module

public import SymPlGH.Structure.Rectangular.SheetBridge
public import SymPlGH.Problem.SymmetricUnaryPayment
public import SymPlGH.Problem.Original.OriginalProportionalUniformity

/-!
# The unary test of a nonhard ordinary sheet

Theorem 26.1, in ordinary mode, closed.

* `ordinaryMarked_rooted`: a one-mark ordered boundary value of the
  ordinary palette is `rootedSymmetricUnary` of a plane
  rooted graph.
* `PeriodicLift.rowClass_eq_of_proportional`: proportional rows of a
  periodic lift lie in one class (Hadamard core).
* `ordinary_unaryTest`: a nontorsion ratio of a one-mark unary gives,
  by the separating specialization of Section 18, a nonnegative paid
  unary with two distinct positive values that is constant on
  proportional rows;
  `paidZeroFreeBlock_uniformProportionalRowUnary` (Theorem 26.1 at a zero-free
  block, through Section 18 and the weighted classification of
  Theorem 2.4) excludes it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Rectangular

open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Tools
open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open scoped BigOperators ComplexConjugate Classical

/-- A one-mark ordered boundary value is a rooted plane unary. -/
theorem ordinaryMarked_rooted {q : ℕ} (P : Presentation q) {f : (Fin 1 → Fin q) → P.field.K}
    (hf : f ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 1) :
    ∃ (p e : ℕ) (G' : PlanarHom.MultiGraph (Unit ⊕ Fin p) (Fin e)), G'.Planar ∧
      ∀ x : Fin 1 → Fin q, f x = rootedSymmetricUnary P G' (x 0) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, A, hA, rfl⟩ := hf
  have tables : A = fun _ => Matrix.of P.interaction.table :=
    funext fun e => Set.mem_singleton_iff.mp (hA e)
  subst tables
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let vmap : Fin 1 ⊕ V ≃ Unit ⊕ Fin (Fintype.card V) := Equiv.sumCongr finOneEquiv eV
  refine ⟨_, _, G.reindex vmap eE, (MultiGraph.planar_reindex_iff G vmap eE).mpr ⟨D.drawing⟩,
    fun x => ?_⟩
  have elim (colour : V → Fin q) (v : Fin 1 ⊕ V) :
      Sum.elim (fun _ => x 0) (colour ∘ eV.symm) (vmap v) = Sum.elim x colour v := by
    rcases v with i | v
    · simp [vmap, Subsingleton.elim i 0]
    · simp [vmap]
  unfold SymPlGH.boundaryGraphValue rootedSymmetricUnary SymPlGH.TwoSorted.rootedDomainUnary
  refine Fintype.sum_equiv (Equiv.arrowCongr eV (Equiv.refl _)) _ _ fun colour => ?_
  have arrow : (Equiv.arrowCongr eV (Equiv.refl (Fin q))) colour = colour ∘ eV.symm := rfl
  rw [arrow]
  simp only [Finset.prod_const_one, one_mul, indicator, Set.mem_univ, ite_true]
  refine Fintype.prod_equiv eE _ _ fun e => ?_
  simp only [MultiGraph.reindex, Equiv.symm_apply_apply, elim, Matrix.of_apply]

/-- Proportional rows of a periodic lift lie in one class. -/
theorem _root_.SymPlGH.Assembly.PeriodicLift.rowClass_eq_of_proportional {l r : ℕ}
    {D : Fin l → Fin r → ℂ} (P : PeriodicLift D) {x x' : Fin l} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ y, D x y = c * D x' y) : P.rowClass x = P.rowClass x' := by
  by_contra different
  have gram := P.unit_gram x x'
  rw [ite_eq_right_iff.mpr (fun h => absurd h different)] at gram
  have : Nonempty (Fin r) := P.nonempty_cols
  have sum : (∑ y, P.unit x y * conj (P.unit x' y)) = c * (Fintype.card (Fin r) : ℂ) := by
    rw [Finset.card_univ.symm, Finset.cast_card, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy : P.unit x y = c * P.unit x' y := by
      simp only [PeriodicLift.unit, h y, mul_div_assoc]
    rw [hy, mul_assoc, unit_mul_conj (P.unit_norm x' y), mul_one]
  rw [sum, Complex.normSq_eq_zero] at gram
  exact mul_ne_zero hc (by exact_mod_cast Fintype.card_pos.ne') gram

/-- **Theorem 26.1, ordinary mode**: under nonhardness every one-mark
unary of an ordinary sheet has torsion ratios. -/
theorem ordinary_unaryTest {q : ℕ} (P : Presentation q)
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (notHard : ¬ IsTuringHard P) :
    ∀ f ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 1, SymPlGH.HasTorsionRatios f := by
  let : CharZero P.field.K := P.field.charZero
  let ι := P.field.complexEmbedding
  intro f hf i j hi hj
  by_contra free
  have : Nonempty (Fin q) := ⟨i 0⟩
  obtain ⟨p, e, G', plane, read⟩ := ordinaryMarked_rooted P hf
  let u := rootedSymmetricUnary P G'
  have readU (x : Fin 1 → Fin q) : f x = u (x 0) := read x
  -- twin covariance of `u`
  have twins (a a' : Fin q) (same : Lf.rowClass a = Lf.rowClass a') :
      (u a = 0 ↔ u a' = 0) ∧ (u a ≠ 0 → u a' ≠ 0 → IsOfFinOrder (u a / u a')) := by
    have hf' := hf
    obtain ⟨V, E, _, _, G, -, A, hA, hfA⟩ := hf'
    have tables : A = fun _ => Matrix.of P.interaction.table :=
      funext fun e => Set.mem_singleton_iff.mp (hA e)
    subst tables
    have tw := ordinary_twin (M := Matrix.of P.interaction.table) ι Lf G (fun _ => a) (fun _ => a')
      (fun _ => same)
    simp only [Fin.prod_univ_one] at tw
    have result := twin_torsion ι Lf.period_pos (Lf.rowPhase_torsion' a)
      (Lf.rowPhase_torsion' a') tw
    have fa : SymPlGH.boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1)
        (fun _ => a) = u a := by rw [← hfA]; exact readU _
    have fa' : SymPlGH.boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1)
        (fun _ => a') = u a' := by rw [← hfA]; exact readU _
    rwa [fa, fa'] at result
  have ui : u (i 0) ≠ 0 := by rw [← readU]; exact hi
  have uj : u (j 0) ≠ 0 := by rw [← readU]; exact hj
  have freeU : ¬ IsOfFinOrder (u (i 0) / u (j 0)) := by rw [← readU, ← readU]; exact free
  obtain ⟨v, nonneg, zeros, special, separated, torsion⟩ :=
    exists_separatingSpecialization u ui uj freeU
  -- the paid language with `u` and its specialization
  let Dm := symmetricFullDomain q
  let U := appendOne (Fin.elim0 : Fin 0 → Fin q → P.field.K) u
  let M := appendOne (fun _ : Fin 1 => P.interaction.table) (fun x _ => u x)
  let B := appendOne SymmetricPlacement (fun (x y : Fin 1) => x = 0 ∧ y = 0)
  let T := appendOne NoUnaryPlacement (fun (x : Fin 1) => x = 0)
  let : Nonempty (Dm 0) := ⟨⟨i 0, Set.mem_univ _⟩⟩
  have paid : DomainProductQuery P.field.planarHomBasis M U (fun _ => 1) Dm B T
      publicInputBits.toFinEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value P) :=
    SymPlGH.TwoSorted.rootedDomainUnaryAppendStructuredFiniteQuery P.field.planarHomBasis G'
      (fun _ => 0) (fun _ => 0) plane (fun _ : Fin 1 => P.interaction.table) Fin.elim0 Dm
      SymmetricPlacement NoUnaryPlacement 0 (by intros; trivial) (symmetricDomainProductQuery P)
  let mark : Fin 1 := Fin.last 0
  have markRead : U mark = u := appendOne_aux _ _
  have matrixRead : M 0 = P.interaction.table := appendOne_old _ _ (0 : Fin 1)
  let vK : Fin q → P.field.K := fun x => ((v x : ℚ) : P.field.K)
  have specialU : IsZeroPreservingSpecialization (U mark) vK := markRead ▸ special
  let append := domainUnaryAppendProductStructuredFiniteQuery P.field.planarHomBasis M U
    (fun _ => 1) Dm B T (T mark) vK mark (fun _ => id) specialU.1
    (hasProductMaps_of_specialization _ _ specialU)
  let U' := appendOne U vK
  let T' := appendOne T (T mark)
  let mark' : Fin 2 := Fin.last 1
  have markRead' : U' mark' = vK := appendOne_aux _ _
  have markAt (x : Fin q) : U' mark' x = vK x := congrFun markRead' x
  have available : DomainProductQuery P.field.planarHomBasis M U' (fun _ => 1) Dm B T'
      publicInputBits.toFinEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value P) := paid.comp append
  have markPlaced' : T' mark' 0 := by
    change appendOne T (T mark) (Fin.last 1) 0
    rw [appendOne_aux]
    change appendOne NoUnaryPlacement (fun (x : Fin 1) => x = 0) (Fin.last 0) 0
    rw [appendOne_aux]
  let S := {x : Fin q // x ∈ Dm 0 ∧ U' mark' x ≠ 0}
  let eS := (Fintype.equivFin S).symm
  let w (k : Fin (Fintype.card S)) : ℝ := (v (eS k).val : ℝ)
  have weight (k : Fin (Fintype.card S)) : ι (U' mark' (eS k).val) = (w k : ℂ) := by
    rw [markAt]
    simp only [vK, w, map_ratCast, Complex.ofReal_ratCast]
  have neutral (k k' : Fin (Fintype.card S)) (related : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : Dm 0,
      ι (M 0 (eS k).val a.val) = c * ι (M 0 (eS k').val a.val)) : w k = w k' := by
    obtain ⟨c, hc, rows⟩ := related
    have same : Lf.rowClass (eS k).val = Lf.rowClass (eS k').val :=
      Lf.toPeriodicLift.rowClass_eq_of_proportional hc fun y => by
        have := rows ⟨y, Set.mem_univ _⟩
        rwa [matrixRead] at this
    obtain ⟨zeroIff, ratio⟩ := twins _ _ same
    simp only [w]
    congr 1
    by_cases hz : u (eS k).val = 0
    · rw [(zeros _).mpr hz, (zeros _).mpr (zeroIff.mp hz)]
    · exact torsion _ _ hz (fun h0 => hz (zeroIff.mpr h0))
        (ratio hz (fun h0 => hz (zeroIff.mpr h0)))
  have zeroFree : ∀ (x : Dm 0) (y : Dm 0), M 0 x.val y.val ≠ 0 := by
    intro x y zero
    rw [matrixRead] at zero
    have := Lf.entry_ne_zero (M := Matrix.of P.interaction.table) x.val y.val
    exact this (by simp [Matrix.of_apply, zero])
  have constant := SymPlGH.TwoSorted.paidZeroFreeBlock_uniformProportionalRowUnary P P.field
    M U' Dm B T' 0 mark' 0 0 (by trivial) markPlaced' zeroFree eS w weight
    (fun k => by simp only [w]; exact_mod_cast nonneg _) neutral available notHard
  have live (a : Fin q) (h : u a ≠ 0) : U' mark' a ≠ 0 := by
    rw [markAt]
    simp only [vK]
    exact_mod_cast fun h0 => h ((zeros a).mp h0)
  let ki := eS.symm ⟨i 0, Set.mem_univ _, live _ ui⟩
  let kj := eS.symm ⟨j 0, Set.mem_univ _, live _ uj⟩
  have equal := constant ki kj
  simp only [w, ki, kj, Equiv.apply_symm_apply] at equal
  exact separated (by exact_mod_cast equal)

end SymPlGH.Structure.Rectangular
