module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreValues
public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkCongruence

/-!
# The labels of the readings of the nested fold are label congruences

Lemma 14.36, with the quotient lemma of Lemma 12.4 (the fibres of a label congruence of a preserved
relation).

The readings of the nested fold of an island core are read in the labels through the codes of their values
(`valueCode`). A reading whose values lie in the values of its shape on the domain is a label congruence there as soon
as its value is (`labelCongruence_valueCode`): the code determines the value. A value is a triple, a label congruence
when its three parts are (`labelCongruence_triple`), and a constant part is one (`labelCongruence_const`). So the labels
of the readings are label congruences when their codes, their twists and their selected words at the lifts are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Core (LabelCongruence)
open SymPlGH.Record.Direct (CExpr)

section Congruence

variable {D' : Type} {N : ℕ} {op : D' → D' → D' → D'} {S : (Fin N → D') → Prop}

variable {n : ℕ} {readers : Fin n → ℕ} {d Kmax Omax : ℕ}

/-- **A reading read through the codes of the values of its shape is a label congruence** when its value is one and
its values lie in the values of the shape on the domain. -/
theorem labelCongruence_valueCode {ξ : CoreShape Kmax Omax} {val : (Fin N → D') → CoreValue readers d}
    (hmem : ∀ z, S z → val z ∈ shapeValues readers d ξ) (hval : LabelCongruence op S val) :
    LabelCongruence op S fun z => valueCode readers d ξ (val z) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  exact congrArg (valueCode readers d ξ) (hval a b c a' b' c' ha hb hc ha' hb' hc'
    (valueCode_inj readers d (hmem a ha) e₁) (valueCode_inj readers d (hmem b hb) e₂)
    (valueCode_inj readers d (hmem c hc) e₃))

/-- **The code of a value read as an element of the labels is a label congruence** when the value is one and lies in
the values of its shape on the domain: any label equal on the domain to the code of the value. -/
theorem labelCongruence_of_valueCode {r : ℕ} {ξ : CoreShape Kmax Omax} {val : (Fin N → D') → CoreValue readers d}
    {lab : (Fin N → D') → Fin r} (hlab : ∀ z, S z → (lab z : ℕ) = valueCode readers d ξ (val z))
    (hmem : ∀ z, S z → val z ∈ shapeValues readers d ξ) (hval : LabelCongruence op S val)
    (hS : PreservesRelation op S) :
    LabelCongruence op S lab := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have hv : valueCode readers d ξ (val (SymPlGH.Core.tupleTernaryOperation op a b c)) =
      valueCode readers d ξ (val (SymPlGH.Core.tupleTernaryOperation op a' b' c')) :=
    labelCongruence_valueCode hmem hval a b c a' b' c' ha hb hc ha' hb' hc'
      (show valueCode readers d ξ (val a) = valueCode readers d ξ (val a') by rw [← hlab a ha, ← hlab a' ha', e₁])
      (show valueCode readers d ξ (val b) = valueCode readers d ξ (val b') by rw [← hlab b hb, ← hlab b' hb', e₂])
      (show valueCode readers d ξ (val c) = valueCode readers d ξ (val c') by rw [← hlab c hc, ← hlab c' hc', e₃])
  exact Fin.ext (by
    rw [hlab (SymPlGH.Core.tupleTernaryOperation op a b c) (hS a b c ha hb hc),
      hlab (SymPlGH.Core.tupleTernaryOperation op a' b' c') (hS a' b' c' ha' hb' hc'), hv])

end Congruence

/-! ## The values of the readings -/

section Values

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (code : R.Perms ↪ Fin d)
  {op : Fin q → Fin q → Fin q → Fin q} {D : (Fin N → Fin q) → Prop}

/-- **The value of a leaf is a label congruence** when its codes, its turn tuple, its twist and its selected output word
are, its codes having a fixed length on the domain. -/
theorem labelCongruence_coreLeafValue (w : CoreVisit.Of Wk) (τ : (Fin N → Fin q) → List (Fin d)) {k : ℕ}
    (hlen : ∀ z, D z → (w.row.y z).length = k) (hy : LabelCongruence op D w.row.y) (hτ : LabelCongruence op D τ)
    (htw : LabelCongruence op D w.tw) (hsv : LabelCongruence op D fun z => (Wk.AL z).den (w.sv z)) :
    LabelCongruence op D fun z => coreLeafValue code w (τ z) z :=
  labelCongruence_triple (labelCongruence_append hlen hy hτ)
    (labelCongruence_comp_inj (f := w.tw) (g := fun t => ((code t : Fin d) : ℕ))
      (fun _ _ h => code.injective (Fin.ext h)) htw) hsv

/-- **The value of a local composite is a label congruence** when the codes of its local coupon, its turn tuple and its
twist are, the codes having a fixed length on the domain. -/
theorem labelCongruence_coreLocalValue (w : CoreVisit.Of Wk) (f : CExpr S) (τ : (Fin N → Fin q) → List (Fin d))
    {k : ℕ} (hlen : ∀ z, D z → ((w.row.y z).take (nVars f)).length = k)
    (hy : LabelCongruence op D fun z => (w.row.y z).take (nVars f)) (hτ : LabelCongruence op D τ)
    (htw : LabelCongruence op D w.tw) : LabelCongruence op D fun z => coreLocalValue code w f (τ z) z :=
  labelCongruence_triple (labelCongruence_append hlen hy hτ)
    (labelCongruence_comp_inj (f := w.tw) (g := fun t => ((code t : Fin d) : ℕ))
      (fun _ _ h => code.injective (Fin.ext h)) htw) (labelCongruence_const [])

/-- **The value of the closure of a core is a label congruence** when the codes of the closure and its turn tuple are,
the codes having a fixed length on the domain. -/
theorem labelCongruence_coreClosureValue (v : CoreVisit.Of Wk) (cl : CExpr S) (τ : (Fin N → Fin q) → List (Fin d))
    {k : ℕ} (hlen : ∀ z, D z → ((v.row.y z).take (nVars cl)).length = k)
    (hy : LabelCongruence op D fun z => (v.row.y z).take (nVars cl)) (hτ : LabelCongruence op D τ) :
    LabelCongruence op D fun z => coreClosureValue v cl (τ z) z :=
  labelCongruence_triple (labelCongruence_append hlen hy hτ) (labelCongruence_const 0) (labelCongruence_const [])

/-- **The value of the input letter of a core is a label congruence** when the letter is. -/
theorem labelCongruence_coreInValue {inL : (Fin N → Fin q) → Σ a : Fin n, Fin (readers a)}
    (h : LabelCongruence op D inL) : LabelCongruence op D fun z => coreInValue (d := d) (readers := readers) (inL z) :=
  labelCongruence_comp_inj (fun s s' e => by
    simp only [coreInValue, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at e
    exact e) h

end Values

end SymPlGH.Evaluation.Odd.Record
