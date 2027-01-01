module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ComplexReadings
public import SymPlGH.Paper.Section17OneFieldPrinted
public import SymPlGH.Core.Finite.FinitePowerTableCalibration

/-!
# Lemma 17.29 at the tables of the scheme of Section 17.7

The tables of the scheme are read in the fibre of the code legs: a table of `n` labels is the value, at the tuple of
labels placed on the legs, of a ray-realized map of code legs at one face label (`complexReadings`), or the mean of
such values over the face labels (`complexMeans`). The readings are complex: nothing is assumed of the field of their
values. They are closed under products (`complexReadings_mul`), their powers are readings again, and they lie on
finitely many lines at every number of labels (`complexReadings_rays_finite`); so the quotient of two nonzero entries
of a reading has finite order and is algebraic (`complexReadings_ratios`). With the loop average a mean is a reading at
one face label (`complexMeans_sub_readings`), and the same holds for the means.

`one_number_field_scheme`: Lemma 17.29 with (c) at every table of the scheme, given by a polynomial with algebraic
coefficients in the entries of the arrays and their conjugates whose value at the arrays is a reading or a mean.
`one_number_field_records`: the same at the records of a family of closed expressions whose records are means
(`RecordsMeans`), such as the table `F` of every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Scheme

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs SymPlGH.Paper.LabelTables
open scoped Kronecker BigOperators



section Arrays

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Paper.Section17
open MvPolynomial

variable {nS : ℕ} {S : CouponSignature nS} (dim : Fin nS → ℕ) (Dt : ℕ)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **A table of the scheme, as it is computed from the arrays** `z`: a polynomial with algebraic coefficients in the
entries of the arrays and their conjugates at each tuple of `n` labels, whose value at `z` is a complex reading of
the code legs at the face label `x₀` or a mean of readings over the face labels. -/
abbrev SchemeTable (z : TableCoord S dim Dt → ℂ) (C : CodeFibre Φ Dp) {d : ℕ} (e : Fin d ≃ Fin Dp) (x₀ : J₀) : Type :=
  {τ : Σ n : ℕ, (Fin n → Fin d) → MvPolynomial (TableCoord S dim Dt ⊕ TableCoord S dim Dt) ℂ //
    (∀ t, AlgPoly (τ.2 t)) ∧
      ((fun t => evc z (τ.2 t)) ∈ complexReadings C e x₀ τ.1 ∨ (fun t => evc z (τ.2 t)) ∈ complexMeans C e τ.1)}

variable {dim Dt}

/-- **Lemma 17.29 (one number field) at the tables of the scheme.** Let `matC`, `tagC` be the complex arrays of the
tensors of the list and of the operators of the labels, the operators at each position summing to the identity, and
let the tables of the scheme be read in a fibre of code legs whose alphabet has finitely many rays of diagrams at
every boundary, with the loop average at `x₀`. There are algebraic arrays such that

* (a) the operators of the labels at each position still sum to the identity, and each that is equal to its conjugate
  transpose is still so;
* (b) every polynomial identity with algebraic coefficients in the entries and their conjugates is kept (the forms on
  the slots, the adjoints, the closures as traces), every two entries equal or conjugate stay so, and every algebraic
  entry is kept;
* (c) every table of the scheme (`SchemeTable`: a reading at one face label or a mean over the face labels, as it is
  computed from the arrays), in particular every table `F` and every table of a test, computed with the new arrays
  is a multiple of the same table computed with the old ones, by a number that may be zero, and not zero for the
  tables of a given finite list of tables that are not zero;
* (d) every entry of a table of the scheme that is algebraic is kept, and so is every algebraic entry of the record of
  a closed expression;
* (e) every relation `κ₁ · Z = κ₂` with algebraic `κ₁`, `κ₂` is kept, for the value of a closed expression and for
  every polynomial with algebraic coefficients, among them the values at the face labels of the outer face.

No field of values is assumed for the arrays or the readings: the quotients of a table are roots of unity by the
finitely many lines of the readings (`complexReadings_ratios`). -/
theorem one_number_field_scheme
    (matC : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) ℂ)
    (tagC : ∀ a, Fin Dt → Matrix (Fin (dim a)) (Fin (dim a)) ℂ) (hC : ∀ a, ∑ i, tagC a i = 1)
    (C : CodeFibre Φ Dp) {d : ℕ} (e : Fin d ≃ Fin Dp) (x₀ : J₀) {O : CodeOps F} (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (hL : SymPlGH.Evaluation.Ordinary.TypedRecord.LoopAverage C x₀)
    (keep : List (SchemeTable dim Dt (tableVec matC tagC) C e x₀))
    (hkeep : ∀ τ ∈ keep, ∃ t, evc (tableVec matC tagC) (τ.1.2 t) ≠ 0) :
    ∃ w : TableCoord S dim Dt → ℂ, (∀ s, IsAlgebraic ℚ (w s)) ∧
      -- (a)
      (∀ a, ∑ i, vecTag w a i = 1) ∧
      (∀ a i, (tagC a i)ᴴ = tagC a i → (vecTag w a i)ᴴ = vecTag w a i) ∧
      -- (b)
      (∀ P : MvPolynomial (TableCoord S dim Dt ⊕ TableCoord S dim Dt) ℂ, AlgPoly P →
        evc (tableVec matC tagC) P = 0 → evc w P = 0) ∧
      (∀ s s', tableVec matC tagC s' = starRingEnd ℂ (tableVec matC tagC s) → w s' = starRingEnd ℂ (w s)) ∧
      (∀ s c, IsAlgebraic ℚ c → tableVec matC tagC s = c → w s = c) ∧
      -- (c)
      (∀ τ : SchemeTable dim Dt (tableVec matC tagC) C e x₀, ∃ μ : ℂ, (τ ∈ keep → μ ≠ 0) ∧
        ∀ t, evc w (τ.1.2 t) = μ * evc (tableVec matC tagC) (τ.1.2 t)) ∧
      -- (d)
      (∀ (τ : SchemeTable dim Dt (tableVec matC tagC) C e x₀) t c, IsAlgebraic ℚ c →
        evc (tableVec matC tagC) (τ.1.2 t) = c → evc w (τ.1.2 t) = c) ∧
      (∀ (e : Expr S [] []) (d : ℕ) (t : Fin (tagCount e) → Fin d) (c : ℂ), IsAlgebraic ℚ c →
        recordTable dim Dt matC tagC e d t = c → recordTable dim Dt (vecMat w) (vecTag w) e d t = c) ∧
      -- (e)
      (∀ (e : Expr S [] []) (κ₁ κ₂ : ℂ), IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ →
        κ₁ * Expr.value dim matC e () () = κ₂ → κ₁ * Expr.value dim (vecMat w) e () () = κ₂) ∧
      (∀ (Z : MvPolynomial (TableCoord S dim Dt ⊕ TableCoord S dim Dt) ℂ) (κ₁ κ₂ : ℂ), AlgPoly Z →
        IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ → κ₁ * evc (tableVec matC tagC) Z = κ₂ → κ₁ * evc w Z = κ₂) := by
  have hSch : ∀ τ : SchemeTable dim Dt (tableVec matC tagC) C e x₀, (fun _ => True) τ →
      (∀ t, evc (tableVec matC tagC) (τ.1.2 t) = 0) ∨
        ∃ r, evc (tableVec matC tagC) (τ.1.2 r) ≠ 0 ∧
          ∀ s, IsAlgebraic ℚ (evc (tableVec matC tagC) (τ.1.2 s) / evc (tableVec matC tagC) (τ.1.2 r)) := by
    intro τ _
    rcases τ.2.2 with h | h
    · exact complexReadings_ratios hO finite h
    · exact complexReadings_ratios hO finite (complexMeans_sub_readings hL τ.1.1 h)
  obtain ⟨w, walg, ha1, ha2, hb1, hb2, hb3, hc, hd1, hd2, he1, he2⟩ := one_number_field dim Dt matC tagC hC
    (fun τ : SchemeTable dim Dt (tableVec matC tagC) C e x₀ => τ.1.1) (fun _ => d) (fun τ => τ.1.2)
    (fun τ t => τ.2.1 t) (fun _ => True) hSch keep (fun τ hτ => ⟨trivial, hkeep τ hτ⟩)
  exact ⟨w, walg, ha1, ha2, hb1, hb2, hb3, fun τ => hc τ trivial, hd1, hd2, he1, he2⟩

/-- **The record of a closed expression is a table of the scheme** when its value at the arrays is a mean of
readings over the face labels (as for the table `F` and the tables of the tests, `recTupleTagged_eq_meanTable`). -/
def recordSchemeTable (matC : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) ℂ)
    (tagC : ∀ a, Fin Dt → Matrix (Fin (dim a)) (Fin (dim a)) ℂ) (C : CodeFibre Φ Dp) {d : ℕ} (e : Fin d ≃ Fin Dp)
    (x₀ : J₀) (ex : Expr S [] []) (hm : recordTable dim Dt matC tagC ex d ∈ complexMeans C e (tagCount ex)) :
    SchemeTable dim Dt (tableVec matC tagC) C e x₀ :=
  ⟨⟨tagCount ex, recordPoly dim Dt ex d⟩, fun t => recordPoly_alg dim Dt ex d t, Or.inr (by
    have h : (fun t => evc (tableVec matC tagC) (recordPoly dim Dt ex d t)) = recordTable dim Dt matC tagC ex d := by
      funext t
      rw [recordPoly_eval, vecMat_tableVec, vecTag_tableVec]
    rw [h]
    exact hm)⟩

end Arrays

section RecordsGeneric

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Paper.Section17
open MvPolynomial

variable {nS : ℕ} {S : CouponSignature nS} {dim : Fin nS → ℕ} {Dt : ℕ}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Lemma 17.29 at the records of a family of closed expressions whose records are means of readings** (the
table `F` of every input, `RecordsMeans`): with the loop average at `x₀` and the operators of the labels summing to
the identity at each position, there are algebraic arrays with (a), (b), (e) of `one_number_field_scheme` such that
the record of every member of the family, computed with the new arrays, is a multiple of the same record computed with
the old ones, by a number that may be zero, and not zero for the members of a given finite list whose record is not
zero. -/
theorem one_number_field_records
    (matC : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) ℂ)
    (tagC : ∀ a, Fin Dt → Matrix (Fin (dim a)) (Fin (dim a)) ℂ) (hC : ∀ a, ∑ i, tagC a i = 1)
    (C : CodeFibre Φ Dp) (e : Fin Dt ≃ Fin Dp) (x₀ : J₀) {O : CodeOps F} (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (hL : SymPlGH.Evaluation.Ordinary.TypedRecord.LoopAverage C x₀) {Ix : Type} (E : Ix → Expr S [] [])
    (hE : RecordsMeans C e dim matC tagC E) (keep : List Ix)
    (hkeep : ∀ i ∈ keep, ∃ z, recordTable dim Dt matC tagC (E i) Dt z ≠ 0) :
    ∃ w : TableCoord S dim Dt → ℂ, (∀ s, IsAlgebraic ℚ (w s)) ∧
      (∀ a, ∑ i, vecTag w a i = 1) ∧
      (∀ a i, (tagC a i)ᴴ = tagC a i → (vecTag w a i)ᴴ = vecTag w a i) ∧
      (∀ P : MvPolynomial (TableCoord S dim Dt ⊕ TableCoord S dim Dt) ℂ, AlgPoly P →
        evc (tableVec matC tagC) P = 0 → evc w P = 0) ∧
      (∀ i, ∃ μ : ℂ, (i ∈ keep → μ ≠ 0) ∧ ∀ z,
        recordTable dim Dt (vecMat w) (vecTag w) (E i) Dt z = μ * recordTable dim Dt matC tagC (E i) Dt z) ∧
      (∀ (ex : Expr S [] []) (κ₁ κ₂ : ℂ), IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ →
        κ₁ * Expr.value dim matC ex () () = κ₂ → κ₁ * Expr.value dim (vecMat w) ex () () = κ₂) := by
  classical
  let τ : Ix → SchemeTable dim Dt (tableVec matC tagC) C e x₀ := fun i =>
    recordSchemeTable matC tagC C e x₀ (E i) (hE i)
  have hev : ∀ (u : TableCoord S dim Dt → ℂ) i z,
      evc u ((τ i).1.2 z) = recordTable dim Dt (vecMat u) (vecTag u) (E i) Dt z := fun u i z =>
    recordPoly_eval _ _ u _ _ _
  obtain ⟨w, walg, ha1, ha2, hb1, -, -, hc, -, -, he1, -⟩ := one_number_field_scheme matC tagC hC C e x₀ hO finite hL
    (keep.map τ) (fun t ht => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      obtain ⟨z, hz⟩ := hkeep i hi
      refine ⟨z, fun h0 => hz ?_⟩
      have e1 := hev (tableVec matC tagC) i z
      rw [vecMat_tableVec, vecTag_tableVec] at e1
      exact e1.symm.trans h0)
  refine ⟨w, walg, ha1, ha2, hb1, fun i => ?_, he1⟩
  obtain ⟨μ, hμ, hm⟩ := hc (τ i)
  refine ⟨μ, fun hi => hμ (List.mem_map_of_mem hi), fun z => ?_⟩
  have e1 := hev (tableVec matC tagC) i z
  rw [vecMat_tableVec, vecTag_tableVec] at e1
  exact (hev w i z).symm.trans ((hm z).trans (congrArg (μ * ·) e1))

end RecordsGeneric

end SymPlGH.Paper.Section17Scheme
