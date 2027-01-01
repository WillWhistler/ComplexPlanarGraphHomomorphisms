module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerSpan
public import SymPlGH.Evaluation.Odd.Record.PairingCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner tables from a spanning family of right-linear maps

Lemma 15.24 (for a compressed basis matrix `B` an operator stored by matrix elements `F = B^*TB` has the action
matrix `G^{-1}F`; inner products are linear in the second variable; a basis of `D_I T_I` is kept).

A family `f` of maps `R → F(T)` whose span contains the corner `𝔇 = atUnit (act D)` applied to every right-linear map
gives row and column families of `𝔇` (`cols_of_family`: the columns `f_k(·, t)`; with `𝔇` self-adjoint the rows are
their conjugates), so the pairing chart of Lemma 15.24 is a chart of the corner tables
(`cornerTablesAtL_of_family`). Its
entries are the `R`-valued pairings `(f_i^* X f_k)(t, t')` (`pairingChart_family_apply`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RightLinVec
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws}

/-- The index of a column of a member of a family: the member and the column. -/
def famIdx (n : ℕ) (R : RecordDatum L) : Fin n × R.Reg ≃ Fin (n * Fintype.card R.Reg) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin R.Reg)).trans finProdFinEquiv

/-- The columns of the members of a family. -/
def famCols {w : List (Fin R.letters)} {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    Fin (n * Fintype.card R.Reg) → R.Reg × WordIdx R.letterDim w → L.K :=
  fun k x => f ((famIdx n R).symm k).1 x (((famIdx n R).symm k).2, ())

/-- The conjugated columns of the members of a family. -/
def famRows {w : List (Fin R.letters)} {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    Fin (n * Fintype.card R.Reg) → R.Reg × WordIdx R.letterDim w → L.K :=
  fun k x => R.conj (famCols f k x)

/-- **The columns of the corner lie in the span of the columns of a spanning family.** -/
theorem cols_of_family {w : List (Fin R.letters)} {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (Pm : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hf : ∀ X, R.RightLinVec laws X → Pm * X ∈ Submodule.span L.K (Set.range f))
    (y : R.Reg × WordIdx R.letterDim w) :
    (fun v => Pm v y) ∈ Submodule.span L.K (Set.range (famCols f)) := by
  classical
  set P := wordPassage (R.refPassage laws) w
  set Y := extend laws P (Pi.single y 1)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp (hf Y (rightLin_extend laws P _))
  have hcol : (fun v => Pm v y) = ∑ t, R.unit t • fun v => (Pm * Y : Matrix _ _ L.K) v (t, ()) := by
    funext v
    have hv := congrFun (value_extend laws P (Pi.single y 1))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
    calc Pm v y = ∑ z, Pm v z * (Pi.single y (1 : L.K) : _ → L.K) z := by simp [Pi.single_apply]
      _ = ∑ z, Pm v z * value Y z := by simp only [hv, Y]
      _ = _ := by
          simp only [value, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hcol]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  have : (fun v => (Pm * Y : Matrix _ _ L.K) v (t, ())) = ∑ k, a k • famCols f (famIdx n R (k, t)) := by
    funext v
    refine (congrFun (congrFun ha v) (t, ())).symm.trans ?_
    simp [famCols, Finset.sum_apply, Matrix.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **The rows of a self-adjoint corner lie in the span of the conjugated columns.** -/
theorem rows_of_family {w : List (Fin R.letters)} {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (Pm : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hf : ∀ X, R.RightLinVec laws X → Pm * X ∈ Submodule.span L.K (Set.range f))
    (hadj : R.adj Pm = Pm) (x : R.Reg × WordIdx R.letterDim w) :
    Pm x ∈ Submodule.span L.K (Set.range (famRows f)) := by
  classical
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp (cols_of_family (laws := laws) f Pm hf x)
  refine (Submodule.mem_span_range_iff_exists_fun L.K).mpr ⟨fun k => R.conj (a k), ?_⟩
  funext v
  have h1 := congrFun ha v
  have h2 : Pm x v = R.conj (Pm v x) := by
    conv_lhs => rw [← hadj]
    rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, famRows] at h1 ⊢
  rw [h2, ← h1, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]

/-- **The corner tables in the chart of a spanning family** (Lemma 15.24 with the product law and faithfulness, the
actions being bimodule maps and the corner projection self-adjoint): the pairing chart of the conjugated columns and
the columns of a family spanning the corner applied to the right-linear maps. -/
theorem cornerTablesAtL_of_family (Dr : RealizationData V P) {C : Type} [Fintype C]
    [DecidableEq C] {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ Dr.dom [] g.word) (bs : List (C → Bool))
    (U : List (Fin V.pieces)) (hmul : ∀ p q : V.NMor [] U, act laws V.pass U (V.wordProd p q).1 =
      ocomp laws (act laws V.pass U p.1) (act laws V.pass U q.1))
    (hfaith : ∀ p : V.NMor [] U, act laws V.pass U p.1 = 0 → p.1 = 0)
    (hbim : ∀ y ∈ V.actual [] U, R.OBimod laws (act laws V.pass U y)) (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (Dst : V.NMor [] U) (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls))
    (Pst Qst : R.OMap (R.jflat V.base []) (R.jflat V.base U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (hMs : ∀ α, R.LeftLinear (Ms α) ∧
      atUnitLin laws _ (act laws V.pass U Dst.1) * atUnitLin laws _ (Ms α) * atUnitLin laws _ (act laws V.pass U Dst.1) =
        atUnitLin laws _ (Ms α))
    {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hf : ∀ X, R.RightLinVec laws X → atUnitLin laws _ (act laws V.pass U Dst.1) * X ∈ Submodule.span L.K (Set.range f))
    (hadj : R.adj (atUnitLin laws _ (act laws V.pass U Dst.1)) = atUnitLin laws _ (act laws V.pass U Dst.1)) :
    CornerTablesAtL Dr.toPhaseRealization gens bs U cls Dst Pst Qst Ms
      (let φ := (Phase.pairingChart (famRows f) (famCols f)).comp (atUnitLin laws (U.map V.base))
      ((List.ofFn fun e : Fin (n * Fintype.card R.Reg * (n * Fintype.card R.Reg)) =>
          List.ofFn fun j : Fin (cutMembers V gens bs U cls Dst).length =>
          P.ι (φ (act laws V.pass U (cutMembers V gens bs U cls Dst)[j]) e),
        List.ofFn fun e : Fin (n * Fintype.card R.Reg * (n * Fintype.card R.Reg)) => List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (act laws V.pass U Pst) e),
        List.ofFn fun e => P.ι (φ (act laws V.pass U Qst) e)))) :=
  cornerTablesAtL_of_pairing_actions Dr gens hgens bs U hmul hfaith hbim cls hcls Dst hD Pst Qst Ms hMs
    (famRows f) (famCols f) (rows_of_family (laws := laws) f _ hf hadj)
    (cols_of_family (laws := laws) f _ hf)

/-- **The entries of the chart of a family are `R`-valued pairings** `(f_i^* X f_k)(t, t')`. -/
theorem pairingChart_family_apply {w : List (Fin R.letters)} {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) (i k : Fin n) (t t' : R.Reg) :
    Phase.pairingChart (famRows f) (famCols f) X (finProdFinEquiv (famIdx n R (i, t), famIdx n R (k, t'))) =
      (R.adj (f i) * X * f k) (t, ()) (t', ()) := by
  simp only [Phase.pairingChart, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  unfold famRows famCols
  simp only [Equiv.symm_apply_apply]
  simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, RecordDatum.adj, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

end SymPlGH.Evaluation.Odd.Record
