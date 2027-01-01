module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrips
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTable
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalFallback
public import SymPlGH.Evaluation.Odd.Record.MoritaLines

/-!
# The gate family of the island cores for the probe evaluator

Lemma 14.37 (a word subdivision with the child t : Q -> Y, a bent disk whose old legs are read at their positions).

The probe evaluator reads every strip coupon of an island core as the read gate of its word on one gate family
(far letters, dual letters, next ports, gates). The gate family of the enlarged strips (`stripGate`) satisfies the
hypotheses of the evaluator on it:

* its gates are forced, so each has one consistent labelling (`gateLabels`), its term at every consistent labelling is
  the term at that one (`gateTerm_eq`), its top label is `1` (`gate_topLabel`) and it reads no slot;
* the leg ports of the two shores form a class of ports kept by every gate at their length (`portNext_legPorts`);
* its far and dual letters are line letters when the line test selects line letters closed under duals
  (`isLine_farOf`, `isLine_dualOf`);
* every strip entry is the read gate of its word on this family, at the leg port of its shore (`slAtOf_readFold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Forced gates -/

section ForcedGates

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {far dualL : Fin R.letters → Fin R.letters}
  {nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters)}
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    SymPlGH.Evaluation.Odd.Record.Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
  (hF : ∀ a Q, Forced R laws (gate a Q))

/-- **The consistent labelling of a forced gate** (Lemma 14.34). -/
def gateLabels (a : Fin R.letters) (Q : List (Fin R.letters)) : Expr.Labels R.Perms R.readerCount (gate a Q) :=
  (exists_consistent_forced (laws := laws) _ (hF a Q)).choose

theorem gateLabels_consistent (a : Fin R.letters) (Q : List (Fin R.letters)) :
    R.ConsistentNode laws (gate a Q) (gateLabels gate hF a Q) :=
  (exists_consistent_forced (laws := laws) _ (hF a Q)).choose_spec

/-- The opened map of a forced gate, its term at its consistent labelling. -/
def gateTerm (a : Fin R.letters) (Q : List (Fin R.letters)) :
    R.OMap Q ([far a] ++ (nextPort a Q ++ [dualL a])) :=
  R.termOf laws (gate a Q) (gateLabels gate hF a Q)

/-- **The term of a forced gate does not depend on its consistent labelling.** -/
theorem gateTerm_eq (a : Fin R.letters) (Q : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (gate a Q)) (hc : R.ConsistentNode laws (gate a Q) ℓ) :
    R.termOf laws (gate a Q) ℓ = gateTerm gate hF a Q := by
  rw [gateTerm, forced_unique _ (hF a Q) ℓ (gateLabels gate hF a Q) hc (gateLabels_consistent gate hF a Q)]

include hF in
/-- **A forced gate has the top label `1`.** -/
theorem gate_topLabel (a : Fin R.letters) (Q : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (gate a Q)) (hc : R.ConsistentNode laws (gate a Q) ℓ) :
    R.topLabel (gate a Q) ℓ = 1 :=
  forced_topLabel _ (hF a Q) ℓ hc

end ForcedGates

/-! ## The ports and letters of the gate family -/

section Family

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {line : Fin R.letters → Bool} {ℓ₀ : Fin R.letters}

/-- **The far letters are line letters** when the line test selects line letters and `ℓ₀` passes it. -/
theorem isLine_farOf (hline : ∀ a, line a = true → M.isLine a) (hℓ : line ℓ₀ = true) (a : Fin R.letters) :
    M.isLine (farOf line ℓ₀ a) :=
  hline _ (line_farOf hℓ a)

/-- **The dual letters are line letters** when the duals of the selected letters are line letters. -/
theorem isLine_dualOf (hdual : ∀ a, line a = true → M.isLine (R.dual a)) (hℓ : line ℓ₀ = true) (a : Fin R.letters) :
    M.isLine (dualOf R line ℓ₀ a) :=
  hdual _ (line_farOf hℓ a)

end Family

/-! ## The strip entries are read gates -/

section Entries

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {nodup : κ.names.Nodup} {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters}

/-- **Every strip entry is the read gate of its word on the gate family** (Lemma 14.37): at the leg port of its
shore, on the datum word of its far word. -/
theorem slAtOf_readFold {s : Bool} {Y : Word}
    {e : OExpr (C.datum f conj).signature ((enlargedLegWord (T.L.strand s)).map C.lo)
      ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo)}
    (he : slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y = some e) :
    ∃ hv : (Y.map (loD C f conj)).map (farOf line ℓ₀) ++
        (innerPort (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T)) (Y.map (loD C f conj))
          (legW C f conj T s) ++ ((Y.map (loD C f conj)).map (dualOf (C.datum f conj) line ℓ₀)).reverse) =
        (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map (loD C f conj),
      e = castTarget hv (readFold (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
        (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
        (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀) (Y.map (loD C f conj)) (legW C f conj T s)) := by
  obtain ⟨h, rfl⟩ := slAtOf_eq he
  exact ⟨slOut_eq C f conj T line ℓ₀ s Y h.2, rfl⟩

end Entries

/-! ## The strip coupons of the table with the island cores -/

/-- The strip labels of the island cores. -/
def coreStripL (coreOf : ℕ → Option CoreKind) (l : ℕ) : Bool :=
  match coreOf l with
  | some (.sl _) => true
  | _ => false

/-- **The word of a strip coupon read off its ports**: the far word of its output word, at a strip label. -/
def coreStripOf {n : ℕ} (lo : Letter → Fin n) (coreOf : ℕ → Option CoreKind) (l : ℕ) (_us vs : Word) :
    Option (List (Fin n)) :=
  match coreOf l with
  | some (.sl _) => some ((RouteCoupons.farWordOf vs).map lo)
  | _ => none

theorem castSource_castTarget_castTarget {n : ℕ} {S : CouponSignature n} {u v v' v'' : List (Fin n)}
    (h₁ : u = u) (h₂ : v' = v'') (h₃ : v = v') (e : OExpr S u v) :
    castSource h₁ (castTarget h₂ (castTarget h₃ e)) = castTarget (h₃.trans h₂) e := by
  subst h₂ h₃
  rfl

section Table

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K} {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters}
  (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
    (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo)))
  (clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (coreOf : ℕ → Option CoreKind)

/-- **Every strip coupon of the table is the read gate of its word on the gate family** (Lemma 14.37): at a strip
label of the island cores the entry of the table is the read gate of the datum word of its far word, at the leg port
of its shore, on the gates `stripGate`. -/
theorem routeCoreTable_strip :
    ∀ (l : ℕ) (us vs : Word) (e : OExpr (C.datum f conj).signature (us.map (loD C f conj)) (vs.map (loD C f conj))),
      coreStripL coreOf l = true →
      (datumExpansion (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))
        (H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt rail
          transportLabel stripAt coreOf)).table l us vs = some e →
      ∃ W, coreStripOf (loD C f conj) coreOf l us vs = some W ∧
        ∃ hv : W.map (farOf line ℓ₀) ++ (innerPort (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T)) W
            (us.map (loD C f conj)) ++ (W.map (dualOf (C.datum f conj) line ℓ₀)).reverse) = vs.map (loD C f conj),
          e = castTarget hv (readFold (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
            (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
            (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀) W (us.map (loD C f conj))) := by
  intro l us vs e hl he
  obtain ⟨s, hs⟩ : ∃ s, coreOf l = some (.sl s) := by
    unfold coreStripL at hl
    split at hl
    · rename_i s' hs'
      exact ⟨s', hs'⟩
    · exact absurd hl (by simp)
  have he' := he
  change H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt rail
    transportLabel stripAt coreOf l us vs = some e at he'
  rw [RouteCoupons.routeCoreTable_of_some H f conj nodup chartAt _ dlAt clAt rail transportLabel stripAt coreOf hs]
    at he'
  simp only [RouteCoupons.coreAt] at he'
  by_cases h : us = enlargedLegWord (T.L.strand s) ∧ vs = RouteCoupons.farWordOf vs ++
      (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord (RouteCoupons.farWordOf vs))
  · rw [dite_eq_left h] at he'
    obtain ⟨e', he'', rfl⟩ := Option.map_eq_some_iff.mp he'
    obtain ⟨hv, rfl⟩ := slAtOf_readFold he''
    refine ⟨(RouteCoupons.farWordOf vs).map (loD C f conj), by simp [coreStripOf, hs], ?_⟩
    obtain ⟨hu, -⟩ := h
    subst hu
    exact ⟨_, castSource_castTarget_castTarget _ _ _ _⟩
  · rw [dite_eq_right h] at he'
    cases he'

/-- **The input port of every strip coupon of the table is a leg port.** -/
theorem routeCoreTable_strip_port :
    ∀ (l : ℕ) (us vs : Word) (e : OExpr (C.datum f conj).signature (us.map (loD C f conj)) (vs.map (loD C f conj))),
      coreStripL coreOf l = true →
      (datumExpansion (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))
        (H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt rail
          transportLabel stripAt coreOf)).table l us vs = some e →
      us.map (loD C f conj) ∈ legPorts C f conj T := by
  intro l us vs e hl he
  obtain ⟨s, hs⟩ : ∃ s, coreOf l = some (.sl s) := by
    unfold coreStripL at hl
    split at hl
    · rename_i s' hs'
      exact ⟨s', hs'⟩
    · exact absurd hl (by simp)
  have he' := he
  change H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt rail
    transportLabel stripAt coreOf l us vs = some e at he'
  rw [RouteCoupons.routeCoreTable_of_some H f conj nodup chartAt _ dlAt clAt rail transportLabel stripAt coreOf hs]
    at he'
  simp only [RouteCoupons.coreAt] at he'
  by_cases h : us = enlargedLegWord (T.L.strand s) ∧ vs = RouteCoupons.farWordOf vs ++
      (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord (RouteCoupons.farWordOf vs))
  · rw [h.1]
    exact legW_mem_legPorts C f conj T s
  · rw [dite_eq_right h] at he'
    cases he'

end Table

end SymPlGH.Record.Direct
