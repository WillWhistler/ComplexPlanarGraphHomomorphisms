module

public import SymPlGH.Hardness.Ordinary.ScalarTheorem
public import SymPlGH.Structure.Rectangular.OrdinaryUnaryTest
public import SymPlGH.Problem.Source.SourceDomainProductWord
public import SymPlGH.Problem.Ordered.OrderedMixedBinary
public import PlanarHom.PlanarFaces

/-!
# Column sums of a specialized actual binary

Theorem 26.1 with Section 18 and the cap of
Lemma 6.5: at a nonhard ordinary presentation, a positive
zero-preserving specialization `B` of a zero-free two-mark tensor `t`
that is constant on the row classes of a lift in its second argument has
constant column sums.

* `twoMark_coloredDomainInteraction`: a two-mark ordered boundary value
  is the interaction of an outer-cofacial two-terminal gadget on the full
  symmetric domain.
* `twoMarkAppendQuery`: the paid symmetric language with `t` appended.
* `capGraph`, `capGraph_planar`: one edge from a private vertex to the
  root; with label `B` its rooted unary is the column sum.
* `p96Binary`: the proposition `P96Binary` of `ScalarTheorem`. The
  column-sum unary is appended after `t` and its specialization, and
  `paidZeroFreeBlock_uniformProportionalRowUnary` (Theorem 26.1 at a
  zero-free block) makes it constant. The hypothesis that `B` is
  constant on classes in its first argument is not used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Rectangular

open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Tools SymPlGH.Hardness.Ordinary
open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases PlanarHom.TypedGadgetAppend
open scoped BigOperators Classical

/-- A two-mark ordered boundary value of the ordinary palette is the
interaction of a numbered outer-cofacial two-terminal gadget on the full
symmetric domain. -/
theorem twoMark_coloredDomainInteraction {q : ℕ} (P : Presentation q)
    {t : (Fin 2 → Fin q) → P.field.K}
    (ht : t ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 2) :
    ∃ (p e : ℕ) (H : TwoTerminal (Fin p) (Fin e)), TwoTerminal.PlanarEdgeGadget H ∧
      ∀ x y, coloredDomainInteraction H (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1))
        (fun _ : Fin 1 => P.interaction.table) (symmetricFullDomain q) x y = t ![x, y] := by
  obtain ⟨V, E, _, _, G, ⟨d⟩, A, hA, rfl⟩ := ht
  have tables : A = fun _ => Matrix.of P.interaction.table :=
    funext fun e => Set.mem_singleton_iff.mp (hA e)
  subst tables
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  let H : TwoTerminal (Fin (Fintype.card V)) (Fin (Fintype.card E)) :=
    G.reindex (finTwoEquiv.sumCongr v) e
  let reindexed := G.reindexEquiv (finTwoEquiv.sumCongr v) e
  have outer := d.drawing.outerCofacial_of_upperHalfPlane d.support_upperHalfPlane (.inl 0)
    (.inl 1) (d.boundaryAxis 0) (d.boundaryAxis 1)
  refine ⟨_, _, H, ⟨d.drawing.transport reindexed,
    (d.drawing.outerCofacial_transport_iff reindexed (.inl 0) (.inl 1)).mpr outer⟩,
    fun x y => ?_⟩
  unfold coloredDomainInteraction SymPlGH.boundaryGraphValue
  apply Fintype.sum_equiv (v.symm.arrowCongr (Equiv.refl (Fin q)))
  intro η
  have pin (w : Fin 2 ⊕ V) :
      TwoTerminal.extend x y η ((finTwoEquiv.sumCongr v) w) = Sum.elim ![x, y] (η ∘ v) w := by
    rcases w with i | j
    · fin_cases i <;> rfl
    · rfl
  have arrow : (v.symm.arrowCongr (Equiv.refl (Fin q))) η = η ∘ v := by
    funext j
    simp [Equiv.arrowCongr_apply]
  rw [arrow]
  simp only [indicator, Set.mem_univ, ite_true, Finset.prod_const_one, one_mul]
  apply Fintype.prod_equiv e.symm
  intro i
  change P.interaction.table
      (TwoTerminal.extend x y η ((finTwoEquiv.sumCongr v) (G.src (e.symm i))))
      (TwoTerminal.extend x y η ((finTwoEquiv.sumCongr v) (G.dst (e.symm i)))) = _
  rw [pin, pin]
  rfl

/-- The paid symmetric language of `P` with an ordinary two-mark tensor
appended as a binary label (Section 18, actual plane gadget). -/
theorem twoMarkAppendQuery {q : ℕ} (P : Presentation q)
    {t : (Fin 2 → Fin q) → P.field.K}
    (ht : t ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 2) :
    Nonempty (DomainProductQuery P.field.planarHomBasis
      (appendOne (fun _ : Fin 1 => P.interaction.table) (fun x y => t ![x, y]))
      (Fin.elim0 : Fin 0 → Fin q → P.field.K) (fun _ => 1) (symmetricFullDomain q)
      (appendOne SymmetricPlacement (fun _ _ => True)) NoUnaryPlacement
      publicInputBits.toFinEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value P)) := by
  obtain ⟨p, e, H, plane, read⟩ := twoMark_coloredDomainInteraction P ht
  exact ⟨(symmetricDomainProductQuery P).comp
    (coloredAppendStructuredFiniteQuery_on_domains P.field.planarHomBasis H (fun _ => 0)
      (fun _ => 0) plane (fun _ : Fin 1 => P.interaction.table) Fin.elim0
      (symmetricFullDomain q) SymmetricPlacement NoUnaryPlacement (fun _ _ => True) 0
      (by intros; trivial) (fun x y => t ![x, y]) (fun _ _ _ x _ y _ => read x y))⟩

/-- One edge from a private vertex to the root. -/
def capGraph : PlanarHom.MultiGraph (Unit ⊕ Fin 1) (Fin 1) where
  src _ := .inr 0
  dst _ := .inl ()

private def capVertex : Bool ⊕ Empty ≃ Unit ⊕ Fin 1 where
  toFun
    | .inl false => .inr 0
    | .inl true => .inl ()
    | .inr v => v.elim
  invFun
    | .inl _ => .inl true
    | .inr _ => .inl false
  left_inv := by
    rintro ((_ | _) | v)
    · rfl
    · rfl
    · exact v.elim
  right_inv := by
    rintro (_ | i)
    · rfl
    · rw [Subsingleton.elim i 0]

/-- The cap graph is planar. -/
theorem capGraph_planar : capGraph.Planar := by
  let iso : MultiGraph.IncidenceEquiv (TwoTerminal.singleEdge : TwoTerminal Empty PUnit.{1}) capGraph :=
    { vertex := capVertex
      edge := Equiv.ofUnique _ _
      src_eq := fun _ => rfl
      dst_eq := fun _ => rfl }
  exact iso.planar_iff.mp TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget.planar

/-- The rooted unary of the cap with label `N` is the column sum of `N`. -/
theorem rootedDomainUnary_capGraph {K : Type} [Field K] {q bt : ℕ}
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (label : Fin bt) (y : Fin q) :
    SymPlGH.TwoSorted.rootedDomainUnary capGraph (fun _ => label) (fun _ => (0 : Fin 1)) M
      (symmetricFullDomain q) y = ∑ x, M label x y := by
  unfold SymPlGH.TwoSorted.rootedDomainUnary
  simp only [indicator, Set.mem_univ, ite_true, Finset.prod_const_one, one_mul]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)) _ _ fun η => by
    simp [capGraph, Equiv.funUnique]

/-- **Lemma 19.3 for the column sums of a specialized actual binary**
(with Section 18 and the cap of Lemma 6.5). -/
theorem p96Binary : P96Binary := by
  intro q P L notHard t ht tfree B Bpos special _ colConst y y'
  let : CharZero P.field.K := P.field.charZero
  let ι := P.field.complexEmbedding
  have : Nonempty (Fin q) := ⟨y⟩
  let Dm := symmetricFullDomain q
  let : Nonempty (Dm 0) := ⟨⟨y, Set.mem_univ _⟩⟩
  let M0 : Fin 1 → Matrix (Fin q) (Fin q) P.field.K := fun _ => P.interaction.table
  let tM : Matrix (Fin q) (Fin q) P.field.K := fun x z => t ![x, z]
  let M1 := appendOne M0 tM
  let B1 := appendOne SymmetricPlacement (fun (_ _ : Fin 1) => True)
  obtain ⟨q1⟩ := twoMarkAppendQuery P ht
  let N : Fin 1 → Matrix (Fin q) (Fin q) P.field.K := fun _ x z => (B (x, z) : P.field.K)
  have tLast : M1 (Fin.last 1) = tM := appendOne_aux _ _
  let q2 := domainAppendSpecializedProductStructuredFiniteQuery P.field.planarHomBasis M1
    (Fin.elim0 : Fin 0 → Fin q → P.field.K) (fun _ => 1) Dm B1 NoUnaryPlacement N
    (fun _ => Fin.last 1) (fun _ _ => True)
    (fun _ x z _ => by
      change appendOne SymmetricPlacement (fun (_ _ : Fin 1) => True) (Fin.last 1) x z
      rw [appendOne_aux]; trivial)
    (fun _ x z zero => absurd (by rw [tLast] at zero; exact zero) (tfree ![x, z]))
    (fun _ => by
      rw [tLast]
      exact hasProductMaps_of_specialization _ _ special)
    q1
  let bM : Matrix (Fin q) (Fin q) P.field.K := fun x z => (B (x, z) : P.field.K)
  have prodOne : (fun x z => ∏ i : Fin 1, N i x z) = bM := by
    funext x z
    simp [N, bM]
  rw [prodOne] at q2
  let M2 := appendOne M1 bM
  let B2 := appendOne B1 (fun (_ _ : Fin 1) => True)
  have bLast : M2 (Fin.last 2) = bM := appendOne_aux _ _
  let q3 := SymPlGH.TwoSorted.rootedDomainUnaryAppendStructuredFiniteQuery
    P.field.planarHomBasis capGraph (fun _ => Fin.last 2) (fun _ => 0) capGraph_planar M2
    (Fin.elim0 : Fin 0 → Fin q → P.field.K) Dm B2 NoUnaryPlacement 0
    (fun _ => by
      change appendOne B1 (fun (_ _ : Fin 1) => True) (Fin.last 2) 0 0
      rw [appendOne_aux]; trivial)
    q2
  let u := SymPlGH.TwoSorted.rootedDomainUnary capGraph (fun _ => Fin.last 2) (fun _ => 0) M2 Dm
  have uRead (z : Fin q) : u z = ((∑ x, B (x, z) : ℚ) : P.field.K) := by
    change SymPlGH.TwoSorted.rootedDomainUnary capGraph (fun _ => Fin.last 2) (fun _ => 0) M2
      (symmetricFullDomain q) z = _
    rw [rootedDomainUnary_capGraph, bLast]
    push_cast
    rfl
  let M3 := appendOne M2 (fun (x : Fin q) (_ : Fin q) => u x)
  let U3 := appendOne (Fin.elim0 : Fin 0 → Fin q → P.field.K) u
  let B3 := appendOne B2 (fun x y : Fin 1 => x = 0 ∧ y = 0)
  let T3 := appendOne NoUnaryPlacement (· = (0 : Fin 1))
  let original : Fin 4 := Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (0 : Fin 1)))
  have origRead : M3 original = P.interaction.table := by
    exact (appendOne_old (α := Matrix (Fin q) (Fin q) P.field.K) _ _ _).trans
      ((appendOne_old (α := Matrix (Fin q) (Fin q) P.field.K) _ _ _).trans
        (appendOne_old (α := Matrix (Fin q) (Fin q) P.field.K) _ _ _))
  have origPlaced : B3 original 0 0 := by
    change appendOne (appendOne (appendOne SymmetricPlacement _) _) _
      (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (0 : Fin 1)))) 0 0
    rw [appendOne_old, appendOne_old, appendOne_old]
    trivial
  let mark : Fin 1 := Fin.last 0
  have markRead : U3 mark = u := appendOne_aux _ _
  have markPlaced : T3 mark 0 := by
    change appendOne NoUnaryPlacement (· = (0 : Fin 1)) (Fin.last 0) 0
    rw [appendOne_aux]
  have uPos (z : Fin q) : (0 : ℚ) < ∑ x, B (x, z) :=
    Finset.sum_pos (fun x _ => Bpos _) Finset.univ_nonempty
  let S := {x : Fin q // x ∈ Dm 0 ∧ U3 mark x ≠ 0}
  let eS := (Fintype.equivFin S).symm
  let w (k : Fin (Fintype.card S)) : ℝ := ((∑ x, B (x, (eS k).val) : ℚ) : ℝ)
  have weight (k : Fin (Fintype.card S)) : ι (U3 mark (eS k).val) = (w k : ℂ) := by
    rw [show U3 mark (eS k).val = u (eS k).val from congrFun markRead _, uRead]
    simp only [w, map_ratCast, Complex.ofReal_ratCast]
  have zeroFree : ∀ (x : Dm 0) (z : Dm 0), M3 original x.val z.val ≠ 0 := by
    intro x z zero
    rw [origRead] at zero
    exact L.entry_ne_zero (M := Matrix.of P.interaction.table) x.val z.val
      (by simp [Matrix.of_apply, zero])
  have neutral (k k' : Fin (Fintype.card S)) (related : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : Dm 0,
      ι (M3 original (eS k).val a.val) = c * ι (M3 original (eS k').val a.val)) : w k = w k' := by
    obtain ⟨c, hc, rows⟩ := related
    have same : L.rowClass (eS k).val = L.rowClass (eS k').val :=
      L.toPeriodicLift.rowClass_eq_of_proportional hc fun z => by
        have := rows ⟨z, Set.mem_univ _⟩
        rwa [origRead] at this
    simp only [w]
    rw [Finset.sum_congr rfl fun x _ => colConst x _ _ same]
  have constant := SymPlGH.TwoSorted.paidZeroFreeBlock_uniformProportionalRowUnary P P.field
    M3 U3 Dm B3 T3 original mark 0 0 origPlaced markPlaced zeroFree eS w weight
    (fun k => by simp only [w]; exact_mod_cast (uPos _).le) neutral q3 notHard
  have live (z : Fin q) : U3 mark z ≠ 0 := by
    rw [markRead, uRead]
    exact_mod_cast (uPos z).ne'
  let ky := eS.symm ⟨y, Set.mem_univ _, live y⟩
  let ky' := eS.symm ⟨y', Set.mem_univ _, live y'⟩
  have equal := constant ky ky'
  simp only [w, ky, ky', Equiv.apply_symm_apply] at equal
  exact_mod_cast equal

end SymPlGH.Structure.Rectangular
