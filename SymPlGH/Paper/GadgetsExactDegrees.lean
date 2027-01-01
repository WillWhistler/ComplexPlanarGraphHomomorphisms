module

public import SymPlGH.Paper.GadgetsUnitDiagonal
public import SymPlGH.Paper.GadgetsNewVertex
public import SymPlGH.Evaluation.Parity.OpenLeafGraph

/-!
# Exact degrees of the terminals are not determined by their parity

`classValuesAt_eq_of_parity` says that, in a presentation with unit diagonal,
the values on twin classes of the plane gadgets whose terminal degrees are
given modulo a period depend on those degrees modulo two only. With exact
degrees this fails: a terminal of degree zero meets no edge, so every value
on twin classes at one terminal of exact degree zero is constant
(`classValue_const_of_degree_zero`), while for the symmetric Hadamard matrix
`H = [[1, i], [i, 1]]` (unit diagonal) with one colour per class and phases
`1, i`, two pendant edges at one terminal give the value `0` at the first
class and `-4` at the second (`exact_degree_parity_fails`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar}

open scoped Classical in
/-- **A terminal of degree zero is not seen**: the value on twin classes of a
gadget does not depend on the index of a terminal that meets no edge. -/
theorem classValue_const_of_degree_zero (T : TwinnedHadamard M) {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (i : Fin n)
    (h : vertexDegree G (.inl i) = 0) (α α' : Fin n → Fin T.order)
    (same : ∀ j, j ≠ i → α j = α' j) : T.classValue G α = T.classValue G α' := by
  rw [vertexDegree_eq_sum, Finset.sum_eq_zero_iff] at h
  have avoid : ∀ (β : V → Fin T.order) (u : Fin n ⊕ V), u ≠ .inl i →
      Sum.elim α β u = Sum.elim α' β u := by
    rintro β (j | v) hu
    · exact same j fun hj => hu (by rw [hj])
    · rfl
  have hs : ∀ e, G.src e ≠ .inl i := fun e he => by
    have := h e (Finset.mem_univ e)
    rw [ite_eq_left he] at this
    omega
  have hd : ∀ e, G.dst e ≠ .inl i := fun e he => by
    have := h e (Finset.mem_univ e)
    rw [ite_eq_left he] at this
    omega
  unfold classValue
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [avoid β _ (hs e), avoid β _ (hd e)]

end TwinnedHadamard

/-! ### The example -/

/-- The phases `1, i`. -/
def examplePhase (ι : Qbar) : Fin 2 → Qbar := ![1, ι]

/-- The symmetric Hadamard matrix `[[1, i], [i, 1]]`. -/
def exampleCore (ι : Qbar) : Matrix (Fin 2) (Fin 2) Qbar := !![1, ι; ι, 1]

/-- The twinned Hadamard matrix with Hadamard factor `[[1, i], [i, 1]]`, one
colour per class and phases `1, i`. -/
def exampleMatrix (ι : Qbar) : Fin 2 → Fin 2 → Qbar :=
  fun x y => examplePhase ι x * examplePhase ι y * exampleCore ι x y

theorem root_of_sq_eq_neg_one {ι : Qbar} (hι : ι ^ 2 = -1) : IsRootOfUnity ι :=
  ⟨4, by norm_num, by rw [show 4 = 2 * 2 from rfl, pow_mul, hι]; norm_num⟩

theorem inv_of_sq_eq_neg_one {ι : Qbar} (hι : ι ^ 2 = -1) : ι⁻¹ = -ι :=
  (eq_inv_of_mul_eq_one_right (by linear_combination -hι : ι * (-ι) = 1)).symm

/-- The example as a twinned Hadamard matrix. -/
abbrev exampleTwinned (ι : Qbar) (hι : ι ^ 2 = -1) : TwinnedHadamard (exampleMatrix ι) where
  order := 2
  order_pos := two_pos
  core := exampleCore ι
  core_hadamard := by
    have hinv := inv_of_sq_eq_neg_one hι
    have root := root_of_sq_eq_neg_one hι
    have one : IsRootOfUnity (1 : Qbar) := ⟨1, one_pos, one_pow 1⟩
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · fin_cases a <;> fin_cases b <;> simpa [exampleCore] using (by assumption)
    · fin_cases a <;> fin_cases b <;>
        simp [exampleCore, Fin.sum_univ_two, hinv] <;>
        first | linear_combination hι | linear_combination -hι
  core_symmetric a b := by fin_cases a <;> fin_cases b <;> rfl
  twinClass := id
  twinSize := 1
  twinSize_pos := one_pos
  twinClass_card k := by simp
  scale := 1
  scale_ne_zero := one_ne_zero
  phase := examplePhase ι
  phase_root x := by
    fin_cases x
    · exact ⟨1, one_pos, by simp [examplePhase]⟩
    · simpa [examplePhase] using root_of_sq_eq_neg_one hι
  entry x y := by simp [exampleMatrix]

/-- The gadget with one terminal and nothing else. -/
def bareTerminal : MultiGraph (Fin 1 ⊕ Empty) Empty := ⟨Empty.elim, Empty.elim⟩

theorem bareTerminal_drawing : Nonempty (TerminalDrawing bareTerminal) :=
  ⟨{ drawing :=
      { point := fun _ => (0, 0)
        point_injective := by
          rintro (a | a) (b | b) _
          · exact congrArg Sum.inl (Subsingleton.elim a b)
          · exact b.elim
          · exact a.elim
          · exact a.elim
        curve := Empty.elim
        curve_zero := fun e => e.elim
        curve_one := fun e => e.elim
        interior_injective := fun e => e.elim
        interior_avoids := fun e => e.elim }
     terminal_axis := fun _ => rfl
     terminal_order := fun a b h => (h.ne (Subsingleton.elim a b)).elim
     inner_above := fun v => v.elim
     curve_above := fun e => e.elim }⟩

/-- A pendant edge, as a rooted graph. -/
def pendant : MultiGraph (PUnit.{1} ⊕ Fin 1) (Fin 1) :=
  ofLibGraph PlanarHom.RootedGraph.singlePendant

/-- Two pendant edges at one terminal: a gadget with one terminal of degree
two. -/
def twoPendants : MultiGraph (Fin 1 ⊕ ((Empty ⊕ Fin 1) ⊕ Fin 1)) ((Empty ⊕ Fin 1) ⊕ Fin 1) :=
  attachAt (attachAt bareTerminal (.inl 0) pendant) (.inl 0) pendant

theorem twoPendants_drawing : Nonempty (TerminalDrawing twoPendants) :=
  attachAt_drawing _ _ _ (attachAt_drawing _ _ _ bareTerminal_drawing
    ⟨SymPlGH.Evaluation.Parity.pendantPortDrawing⟩) ⟨SymPlGH.Evaluation.Parity.pendantPortDrawing⟩

open scoped Classical in
theorem vertexDegree_pendant_root : vertexDegree pendant (.inl PUnit.unit) = 1 := by
  simp [vertexDegree_eq_sum, pendant, ofLibGraph, PlanarHom.RootedGraph.singlePendant]

open scoped Classical in
theorem vertexDegree_pendant_leaf : vertexDegree pendant (.inr 0) = 1 := by
  simp [vertexDegree_eq_sum, pendant, ofLibGraph, PlanarHom.RootedGraph.singlePendant]

theorem vertexDegree_twoPendants : vertexDegree twoPendants (.inl 0) = 2 := by
  classical
  rw [twoPendants, vertexDegree_attachAt_terminal, vertexDegree_attachAt_terminal,
    vertexDegree_pendant_root]
  simp [vertexDegree_eq_sum, bareTerminal]

theorem sum_funUnique {X R : Type} [Fintype X] [AddCommMonoid R] {i : Fintype (Fin 1 → X)}
    (f : (Fin 1 → X) → R) : @Finset.sum _ _ _ (@Finset.univ _ i) f = ∑ x, f (fun _ => x) := by
  classical
  rw [show @Finset.univ _ i = Finset.univ from congrArg (@Finset.univ _) (Subsingleton.elim _ _)]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ fun γ => by
    congr 1
    funext k
    rw [Subsingleton.elim k default]
    rfl

open scoped Classical in
/-- The value of a pendant edge on twin classes, at the index `b` of its root. -/
theorem rootedClassValue_pendant {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M)
    (b : Fin T.order) : T.rootedClassValue pendant b = ∑ c, T.moment c 1 * T.core b c := by
  unfold TwinnedHadamard.rootedClassValue
  rw [sum_funUnique]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Fin.prod_univ_one, vertexDegree_pendant_leaf]
  rfl

open scoped Classical in
theorem classValue_twoPendants (ι : Qbar) (hι : ι ^ 2 = -1) (α : Fin 1 → Fin 2) :
    (exampleTwinned ι hι).classValue twoPendants α =
      (∑ c : Fin 2, examplePhase ι c * exampleCore ι (α 0) c) ^ 2 := by
  have hbase : (exampleTwinned ι hι).classValue bareTerminal α = 1 := by
    simp [TwinnedHadamard.classValue, bareTerminal]
  have hmom : ∀ c : Fin 2, (exampleTwinned ι hι).moment c 1 = examplePhase ι c := fun c => by
    simp [TwinnedHadamard.moment, Finset.filter_eq']
  rw [twoPendants, TwinnedHadamard.classValue_attachAt_terminal,
    TwinnedHadamard.classValue_attachAt_terminal, hbase, rootedClassValue_pendant]
  simp only [hmom]
  ring

/-- **With exact degrees the parity statement fails**: for the twinned
Hadamard matrix with Hadamard factor `[[1, i], [i, 1]]` (unit diagonal,
period four), one colour per class and phases `1, i`, the values on twin
classes of the plane gadgets with one terminal of exact degree zero and of
exact degree two are different sets, although `0` and `2` have one parity. -/
theorem exact_degree_parity_fails :
    ∃ (ι : Qbar) (hι : ι ^ 2 = -1),
      (exampleTwinned ι hι).IsPeriod 4 ∧ (∀ a, (exampleTwinned ι hι).core a a = 1) ∧
      {z | (exampleTwinned ι hι).RealisedAt 1 (fun _ => 0) z} ≠
        {z | (exampleTwinned ι hι).RealisedAt 1 (fun _ => 2) z} := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos
  have h4 : ι ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hι]; norm_num
  refine ⟨ι, hι, ⟨by norm_num, by decide, fun x => ?_, fun a b => ?_⟩, fun a => ?_, fun hset => ?_⟩
  · fin_cases x <;> simp [examplePhase, h4]
  · fin_cases a <;> fin_cases b <;> simp [exampleCore, h4]
  · fin_cases a <;> rfl
  have mem : (exampleTwinned ι hι).classValue twoPendants ∈
      {z | (exampleTwinned ι hι).RealisedAt 1 (fun _ => 2) z} :=
    ⟨_, _, _, _, twoPendants, twoPendants_drawing, fun i => by
      rw [Subsingleton.elim i 0]; exact vertexDegree_twoPendants, rfl⟩
  rw [← hset] at mem
  obtain ⟨V, E, _, _, G, -, hdeg, hz⟩ := mem
  have const := (exampleTwinned ι hι).classValue_const_of_degree_zero G 0 (hdeg 0)
    (fun _ => 0) (fun _ => 1) (fun j hj => absurd (Subsingleton.elim j 0) hj)
  have e0 : (∑ c : Fin 2, examplePhase ι c * exampleCore ι 0 c) = 0 := by
    simp [Fin.sum_univ_two, examplePhase, exampleCore]
    linear_combination hι
  have e1 : (∑ c : Fin 2, examplePhase ι c * exampleCore ι 1 c) = 2 * ι := by
    simp [Fin.sum_univ_two, examplePhase, exampleCore]
    ring
  rw [← hz] at const
  simp only [classValue_twoPendants] at const
  rw [e0, e1] at const
  have : (0 : Qbar) = -4 := by linear_combination const + 4 * hι
  norm_num at this
