module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerMember

@[expose] public section

attribute [local simp] Function.swap

/-!
# Corner families in columns, and the families of the nodes of a tree of intervals

Lemma 15.24 (independent columns of this product are kept with their original ambient labels; the
whole supported end algebras are kept at intermediate cuts; a basis of
`D_I T_I` is kept).

The pairing chart of Lemma 15.24 reads the corner `𝔇` through the columns of a family of maps `R → F(w)`: it needs the
members right-linear and fixed by `𝔇`, and the columns of `𝔇` in the span of the columns of the members
(`IsCornerCols`, `VerificationData.cornerTablesAtL_of_cols`). A corner family gives this (`IsCornerFamily.cornerCols`).

On the empty word the right-linear maps are the left multiplications of `R`, while every ambient vector of a label is
the unit, so the family of a list of labels is `𝔇` repeated and cannot span `𝔇 RL ≅ eR` once `dim eR > 1`. The
families of the nodes of a tree of intervals are therefore asked to span `𝔇 RL` on a nonempty word and to contain `𝔇`
applied to the unit on the empty word (`IsNodeFamily`); both give the columns (`IsNodeFamily.cornerCols`), since on the
empty word the columns of `𝔇` are those of `𝔇` applied to the unit.

* `IsCornerCols`, `IsCornerFamily.cornerCols`, `rows_of_cols`, `VerificationData.cornerTablesAtL_of_cols`.
* `IsNodeFamily`, `IsCornerFamily.nodeFamily`, `IsNodeFamily.corner_family`, `IsNodeFamily.cornerCols`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- **A corner family in columns**: right-linear members fixed by `𝔇` whose columns span the columns of `𝔇`. -/
def IsCornerCols {w : List (Fin R.letters)} {n : ℕ}
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) : Prop :=
  (∀ i, R.RightLinVec laws (f i) ∧ 𝔇 * f i = f i) ∧
    ∀ y, (fun v => 𝔇 v y) ∈ Submodule.span L.K (Set.range (famCols f))

/-- **A corner family is a corner family in columns** (`cols_of_family`). -/
theorem IsCornerFamily.cornerCols {w : List (Fin R.letters)} {n : ℕ}
    {𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    {f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K} (hf : IsCornerFamily laws 𝔇 f) :
    IsCornerCols laws 𝔇 f :=
  ⟨hf.1, fun y => cols_of_family (laws := laws) f 𝔇 hf.2 y⟩

/-- **The rows of a self-adjoint corner lie in the span of the conjugated columns** of a corner family in columns. -/
theorem rows_of_cols {w : List (Fin R.letters)} {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (Pm : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hf : ∀ y, (fun v => Pm v y) ∈ Submodule.span L.K (Set.range (famCols f)))
    (hadj : R.adj Pm = Pm) (x : R.Reg × WordIdx R.letterDim w) :
    Pm x ∈ Submodule.span L.K (Set.range (famRows f)) := by
  classical
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp (hf x)
  refine (Submodule.mem_span_range_iff_exists_fun L.K).mpr ⟨fun k => R.conj (a k), ?_⟩
  funext v
  have h1 := congrFun ha v
  have h2 : Pm x v = R.conj (Pm v x) := by
    conv_lhs => rw [← hadj]
    rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, famRows] at h1 ⊢
  rw [h2, ← h1, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]

variable (laws) in
/-- **The family of a node of a tree of intervals**: right-linear members fixed by `𝔇` whose span contains `𝔇 X` for
every right-linear `X`, where on the empty word `X` is the unit (the ambient vector of the empty label). -/
def IsNodeFamily {w : List (Fin R.letters)} {n : ℕ}
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) : Prop :=
  (∀ i, R.RightLinVec laws (f i) ∧ 𝔇 * f i = f i) ∧
    ∀ X, R.RightLinVec laws X → (w = [] → X = ambVec laws w []) → 𝔇 * X ∈ Submodule.span L.K (Set.range f)

/-- A corner family is a node family. -/
theorem IsCornerFamily.nodeFamily {w : List (Fin R.letters)} {n : ℕ}
    {𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    {f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K} (hf : IsCornerFamily laws 𝔇 f) :
    IsNodeFamily laws 𝔇 f :=
  ⟨hf.1, fun X hX _ => hf.2 X hX⟩

/-- **On a nonempty word the family of a node is a corner family.** -/
theorem IsNodeFamily.corner_family {w : List (Fin R.letters)} {n : ℕ}
    {𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    {f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K} (hf : IsNodeFamily laws 𝔇 f)
    (hw : w ≠ []) : IsCornerFamily laws 𝔇 f :=
  ⟨hf.1, fun X hX => hf.2 X hX fun h => absurd h hw⟩

/-- **On the empty word the family of a node contains the corner.** -/
theorem IsNodeFamily.mem_span_nil {n : ℕ}
    {𝔇 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K}
    {f : Fin n → Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K} (hf : IsNodeFamily laws 𝔇 f) :
    𝔇 ∈ Submodule.span L.K (Set.range f) := by
  have h := hf.2 (ambVec laws [] []) (rightLinVec_ambVec laws [] []) fun _ => rfl
  have e : 𝔇 * ambVec laws [] [] = 𝔇 := Matrix.mul_one 𝔇
  rwa [e] at h

/-- **The family of a node is a corner family in columns**: on a nonempty word by `cols_of_family`, on the empty word
because the columns of `𝔇` are those of `𝔇` applied to the unit. -/
theorem IsNodeFamily.cornerCols {w : List (Fin R.letters)} {n : ℕ}
    {𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    {f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K} (hf : IsNodeFamily laws 𝔇 f) :
    IsCornerCols laws 𝔇 f := by
  cases w with
  | nil =>
    refine ⟨hf.1, fun y => ?_⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hf.mem_span_nil
    have hcol : (fun v => 𝔇 v y) = ∑ i, a i • famCols f (famIdx n R (i, y.1)) := by
      funext v
      have h := congrFun (congrFun ha v) y
      rw [← h]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [famCols]
    rw [hcol]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | cons a w => exact (hf.corner_family (List.cons_ne_nil a w)).cornerCols

namespace VerificationData

variable {V : VerificationData R laws} {P : PhaseRecipe R laws}

/-- **The corner tables in the chart of a corner family in columns** (Lemma 15.24, the actions being
bimodule maps and the corner projection self-adjoint): the pairing chart of the conjugated columns and the columns of
a family whose columns span those of the corner. -/
theorem cornerTablesAtL_of_cols (hM : V.ActMul) (hA : V.ActAdj) (hF : V.ActFaithful)
    (Dr : RealizationData V P) {C : Type} [Fintype C]
    [DecidableEq C] {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ Dr.dom [] g.word) (bs : List (C → Bool))
    (U : List (Fin V.pieces)) (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (Dst : V.NMor [] U) (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls))
    (Pst Qst : R.OMap (R.jflat V.base []) (R.jflat V.base U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (hMs : ∀ α, R.LeftLinear (Ms α) ∧
      atUnitLin laws _ (act laws V.pass U Dst.1) * atUnitLin laws _ (Ms α) * atUnitLin laws _ (act laws V.pass U Dst.1) =
        atUnitLin laws _ (Ms α))
    {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hf : ∀ y, (fun v => V.stateMat U Dst v y) ∈ Submodule.span L.K (Set.range (famCols f))) :
    CornerTablesAtL Dr.toPhaseRealization gens bs U cls Dst Pst Qst Ms
      (let φ := (Phase.pairingChart (famRows f) (famCols f)).comp (atUnitLin laws (U.map V.base))
      ((List.ofFn fun e : Fin (n * Fintype.card R.Reg * (n * Fintype.card R.Reg)) =>
          List.ofFn fun j : Fin (cutMembers V gens bs U cls Dst).length =>
          P.ι (φ (act laws V.pass U (cutMembers V gens bs U cls Dst)[j]) e),
        List.ofFn fun e : Fin (n * Fintype.card R.Reg * (n * Fintype.card R.Reg)) => List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (act laws V.pass U Pst) e),
        List.ofFn fun e => P.ι (φ (act laws V.pass U Qst) e)))) :=
  cornerTablesAtL_of_pairing_actions Dr gens hgens bs U (hM U) (hF U) (fun _ hy => V.obimod_act U hy) cls hcls Dst hD
    Pst Qst Ms hMs (famRows f) (famCols f) (rows_of_cols f _ hf (stateMat_corner_adj hA cls hcls Dst hD)) hf

end VerificationData

end SymPlGH.Evaluation.Odd.Record
