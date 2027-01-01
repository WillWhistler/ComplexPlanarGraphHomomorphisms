module

public import SymPlGH.Even.Direct.Even.EvenRouteFullFiniteType
public import SymPlGH.Even.Direct.Even.EvenRouteCarriers

/-!
# The coactions of the letters of the even datum

Lemma 13.19 (a reader which is a natural dagger action of a code splits a strand into the projections of its points),
Lemma 14.32 and Section 14.

Every oriented name of the even datum is read by the natural action `ρ` of a code
(`EvenDatumCore.reader`). Its coaction `y ↦ Σ_x e_x ⊗ ρ_x y` is a member of the bank at the
placement of the letter and the ordered product of the code placement with it (`CoactionMem`): this
is the hypothesis `memCoaction` of `exists_probeColumnBank_ofNames`.

* `EvenDatumCore.memCoaction_of_names`: the coactions of the letters from those of the names in
  their two orientations.
* `PortPlacement.conj`: a placement moved along a unitary `U` of the coordinates, with chart
  `A Uᴴ`; `PortPlacement.conj_mate`: the mate of a moved placement is the mate moved by `Ū`.
* `coactionMatrix_unitaryConj`: the coaction of the reader `U ρ_x Uᴴ` is `(1 ⊗ U) δ Uᴴ`.
* `coactionMem_conj`: a coaction member at a placement stays a member at the moved placement.
* `NameCarriers.ofCarrier_coactionMem`: the coactions of the two orientations of a name built
  from a carrier, from those of the readers of the carrier and of its mate at a placement of the
  carrier and at its mate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The coaction of a reader is a member** (Lemma 13.19): the coaction `y ↦ Σ_x e_x ⊗ ρ_x y` of the
action `ρ` of the points of a code placed at `codePl` on a letter placed at `L` is a member of the
bank from the word of the letter to the word of the code followed by that of the letter. -/
def CoactionMem {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (codePl : PortPlacement R X) (L : PortPlacement R Y) (ρ : X → Matrix Y Y ℂ) : Prop :=
  SymPlGH.Evaluation.Frames.coactionMatrix ρ ∈ R.currentCodeMapBank (shores L.word)
    (Fin.append (shores codePl.word) (shores L.word)) (currents L.word)
    (Fin.append (currents codePl.word) (currents L.word)) L.wordChart
    (orderedProductChart codePl.wordChart L.wordChart)

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The coactions of the letters from those of the names** (Lemma 13.19 and Theorem 14.1): the letter of
a name in an orientation is read by the reader of the name in that orientation, at the placement of
the name or of its genuine mate. -/
theorem memCoaction_of_names (codePl : ∀ s, PortPlacement R (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement R (Fin (dimOf names[i])))
    (name : ∀ (i : Fin names.length) (o : Bool),
      CoactionMem (codePl (C.letterSort i o)) (cond o (pl i).mate (pl i)) (C.reader i o).proj)
    (a : Fin (2 * names.length)) :
    SymPlGH.Evaluation.Frames.coactionMatrix (C.letterReader a).proj ∈ R.currentCodeMapBank
      (shores (C.letterPlacement pl a).word)
      (Fin.append (shores (codePl (C.letterSort (nameOf a) (orientOf a))).word)
        (shores (C.letterPlacement pl a).word))
      (currents (C.letterPlacement pl a).word)
      (Fin.append (currents (codePl (C.letterSort (nameOf a) (orientOf a))).word)
        (currents (C.letterPlacement pl a).word))
      (C.letterPlacement pl a).wordChart
      (orderedProductChart (codePl (C.letterSort (nameOf a) (orientOf a))).wordChart
        (C.letterPlacement pl a).wordChart) :=
  name (nameOf a) (orientOf a)

end EvenDatumCore

namespace PortPlacement

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **A placement moved along a unitary of the coordinates** (Theorem 14.1): the same ports and
currents, the chart `A Uᴴ`. -/
def conj (L : PortPlacement R Y) (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) :
    PortPlacement R Y' where
  n := L.n
  shore := L.shore
  current := L.current
  chart := L.chart * Uᴴ
  typed z hz x := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun y _ => by rw [L.typed z hz y, zero_mul]
  iso := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc L.chartᴴ, L.iso, Matrix.one_mul, coiso]
  wire := by
    refine (R.currentCodeMapBank_rechart L.chart L.chart Uᴴ Uᴴ 1).mpr ?_
    rw [Matrix.mul_one, Matrix.conjTranspose_conjTranspose, iso]
    exact L.wire

/-- The chart of a conjugated letter is the chart times the adjoint of `U`. -/
theorem conj_chart (L : PortPlacement R Y) (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) :
    (L.conj U iso coiso).chart = L.chart * Uᴴ := rfl

/-- **The mate of a moved placement is the mate moved by the conjugate unitary** (Theorem 14.1). -/
theorem conj_mate (L : PortPlacement R Y) (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) :
    (L.conj U iso coiso).mate = L.mate.conj (U.map star) (map_star_iso iso) (map_star_coiso coiso) := by
  have hc : reverseDualProbeChart (L.chart * Uᴴ) = reverseDualProbeChart L.chart * (U.map star)ᴴ := by
    ext z x
    simp only [reverseDualProbeChart, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, star_sum, star_mul', star_star]
  cases L
  simp only [conj, mate]
  congr 1

end PortPlacement

/-- The coaction of a reader followed by `1 ⊗ U`, read entrywise: `(1 ⊗ U) δ = (U ρ_x)_x`. -/
theorem one_kronecker_mul_coactionMatrix {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (ρ : X → Matrix Y Y ℂ) (U : Matrix Y' Y ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ U) * SymPlGH.Evaluation.Frames.coactionMatrix ρ =
      Matrix.of fun (xy : X × Y') (y : Y) => (U * ρ xy.1) xy.2 y := by
  ext ⟨x, y'⟩ y
  simp only [SymPlGH.Evaluation.Frames.coactionMatrix, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The coaction of a moved reader** (Theorem 14.1): the coaction of `x ↦ U ρ_x Uᴴ` is `(1 ⊗ U) δ Uᴴ`. -/
theorem coactionMatrix_unitaryConj {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Y']
    (ρ : X → Matrix Y Y ℂ) (U : Matrix Y' Y ℂ) :
    SymPlGH.Evaluation.Frames.coactionMatrix (fun x => unitaryConj U (ρ x)) =
      ((1 : Matrix X X ℂ) ⊗ₖ U) * SymPlGH.Evaluation.Frames.coactionMatrix ρ * Uᴴ := by
  rw [one_kronecker_mul_coactionMatrix]
  ext ⟨x, y⟩ w
  rfl

/-- **The ordered product with a moved chart** is the ordered product moved on its second factor. -/
theorem orderedProductChart_mul_right {n m : ℕ} {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (A : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ) (B : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ) (V : Matrix Y Y' ℂ) :
    orderedProductChart A (B * V) = orderedProductChart A B * ((1 : Matrix X X ℂ) ⊗ₖ V) := by
  unfold orderedProductChart
  rw [show A ⊗ₖ (B * V) = (A ⊗ₖ B) * ((1 : Matrix X X ℂ) ⊗ₖ V) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]

/-- **A coaction member at a placement stays a member at the moved placement** (Theorem 14.1). -/
theorem coactionMem_conj {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Y'] [DecidableEq Y'] (codePl : PortPlacement R X) (L : PortPlacement R Y)
    (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) {ρ : X → Matrix Y Y ℂ}
    (h : CoactionMem codePl L ρ) :
    CoactionMem codePl (L.conj U iso coiso) (fun x => unitaryConj U (ρ x)) := by
  show SymPlGH.Evaluation.Frames.coactionMatrix (fun x => unitaryConj U (ρ x)) ∈ R.currentCodeMapBank
    (shores L.word) (Fin.append (shores codePl.word) (shores L.word)) (currents L.word)
    (Fin.append (currents codePl.word) (currents L.word)) (L.wordChart * Uᴴ)
    (orderedProductChart codePl.wordChart (L.wordChart * Uᴴ))
  rw [orderedProductChart_mul_right, coactionMatrix_unitaryConj]
  refine (R.currentCodeMapBank_rechart L.wordChart (orderedProductChart codePl.wordChart L.wordChart) Uᴴ
    ((1 : Matrix X X ℂ) ⊗ₖ Uᴴ) _).mpr ?_
  have e : ((1 : Matrix X X ℂ) ⊗ₖ Uᴴ) * (((1 : Matrix X X ℂ) ⊗ₖ U) *
      SymPlGH.Evaluation.Frames.coactionMatrix ρ * Uᴴ) * Uᴴᴴ = SymPlGH.Evaluation.Frames.coactionMatrix ρ := by
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, iso, Matrix.one_kronecker_one, Matrix.one_mul,
      Matrix.mul_assoc, iso, Matrix.mul_one]
  rw [e]
  exact h

namespace NameCarriers

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The coactions of the two orientations of a name built from a carrier** (Lemma 13.19 and Theorem 14.1):
the forward orientation at the moved placement, the dual orientation at its genuine mate, from the
coactions of the readers of the carrier and of its mate at the placement and at its mate. -/
theorem ofCarrier_coactionMem {n : ℕ} (P : F.Carrier Y) (U : Matrix (Fin n) Y ℂ) (iso : Uᴴ * U = 1)
    (coiso : U * Uᴴ = 1) (s : σ) (ρ : F.Reader P s) (ρ' : F.Reader (CodeFamily.Carrier.mate P) s)
    (line line' : Prop) (facts : line → ReaderLineFacts P s ρ)
    (facts' : line' → ReaderLineFacts (CodeFamily.Carrier.mate P) s ρ')
    (law : CupLawRaw ρ.proj (passageBlock (P.pass s)) ρ'.proj)
    (law' : CupLawRaw ρ'.proj (passageBlock ((CodeFamily.Carrier.mate P).pass s)) ρ.proj)
    (codePl : PortPlacement R (F.X s)) (L : PortPlacement R Y)
    (h : CoactionMem codePl L ρ.proj) (h' : CoactionMem codePl L.mate ρ'.proj) (o : Bool) :
    CoactionMem codePl (cond o (L.conj U iso coiso).mate (L.conj U iso coiso))
      ((NameCarriers.ofCarrier P U iso coiso s ρ ρ' line line' facts facts' law law').reader o).proj := by
  cases o
  · exact coactionMem_conj codePl L U iso coiso h
  · rw [Bool.cond_true, PortPlacement.conj_mate]
    exact coactionMem_conj codePl L.mate (U.map star) (map_star_iso iso) (map_star_coiso coiso) h'

end NameCarriers

end SymPlGH.Record.Direct
