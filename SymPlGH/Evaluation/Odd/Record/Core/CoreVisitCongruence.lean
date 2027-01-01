module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreTwistLists
public import SymPlGH.Evaluation.Odd.Record.Core.CoreValueCongruence
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafLabels

/-!
# The codes, the turn tuples and the selected words of the visits of a core are label congruences

Lemma 14.36 (the readings at the local legs are positions and
lists, whose fibres are computed as for the word tables), with the quotient lemma of Lemma 12.4.

The rows of the visits of the walk of a core reached from a visit are nodes reached by the walk of the rows
(`CoreVisit.rowVisits_of_walkVisits`). So the codes of a reached visit are a segment of those of the start
(`RowVisits.y_eq`) and its turn tuple a segment of that of the start (`RowVisits.turns_eq`), and the output selected
word of a reached visit is obtained from that of the start by taking and dropping letters. Their entries are label
congruences when those of the start are (`coreVisit_y_congruent`, `coreVisit_turns_congruent`,
`coreVisit_sv_congruent`), and then so are the values of the leaves and of the local composites
(`coreVisit_leafValue_congruent`, `coreVisit_localValue_congruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Core (LabelCongruence)
open SymPlGH.Record.Direct (CExpr)

section Visits

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  {Wk : CoreWalk R S H d mv Z} {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **The rows of the visits reached from a visit are reached by the walk of the rows**: the arms of a visit have the
arms of its row as their rows. -/
theorem CoreVisit.rowVisits_of_walkVisits {u₀ w : CoreVisit.Of Wk}
    (hw : WalkVisits carries island (fun v : CoreVisit.Of Wk => v.row.node) (CoreVisit.armCL Wk)
      (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) u₀ w) :
    RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island u₀.row w.row := by
  induction hw with
  | root => exact RowVisits.root
  | compL _ hn hi ih => exact RowVisits.compL ih hn hi
  | compR _ hn hi ih => exact RowVisits.compR ih hn hi
  | tensorL _ hn ih => exact RowVisits.tensorL ih hn
  | tensorR _ hn ih => exact RowVisits.tensorR ih hn

end Visits

section Entries

variable {D' : Type} {N : ℕ} {op : D' → D' → D' → D'} {D : (Fin N → D') → Prop}

/-- The entries of the letters taken from a list are label congruences when those of the list are. -/
theorem labelCongruence_take_entries {Q : Type} {f : (Fin N → D') → List Q}
    (hf : ∀ j : ℕ, LabelCongruence op D fun z => (f z)[j]?) (k j : ℕ) :
    LabelCongruence op D fun z => ((f z).take k)[j]? := by
  by_cases hj : j < k
  · have e : (fun z => ((f z).take k)[j]?) = fun z => (f z)[j]? := funext fun z => List.getElem?_take_of_lt hj
    rw [e]
    exact hf j
  · have e : (fun z => ((f z).take k)[j]?) = fun _ => (none : Option Q) :=
      funext fun z => List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [e]
    exact labelCongruence_const none

/-- The entries of the letters dropped from a list are label congruences when those of the list are. -/
theorem labelCongruence_drop_entries {Q : Type} {f : (Fin N → D') → List Q}
    (hf : ∀ j : ℕ, LabelCongruence op D fun z => (f z)[j]?) (k j : ℕ) :
    LabelCongruence op D fun z => ((f z).drop k)[j]? := by
  have e : (fun z => ((f z).drop k)[j]?) = fun z => (f z)[k + j]? := funext fun z => List.getElem?_drop
  rw [e]
  exact hf (k + j)

end Entries

section Tuples

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}
  {op : Fin q → Fin q → Fin q → Fin q} {D : (Fin N → Fin q) → Prop}

/-- **The output selected words of the visits reached from a visit are label congruences letter by letter** when that
of the start is: the arms of a composite and the right arm of a tensor product keep it or drop letters of it, the left
arm takes letters of it. -/
theorem coreVisit_sv_congruent {u₀ w : CoreVisit.Of Wk}
    (hw : WalkVisits carries island (fun v : CoreVisit.Of Wk => v.row.node) (CoreVisit.armCL Wk)
      (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) u₀ w)
    (h₀ : ∀ j : ℕ, LabelCongruence op D fun z => ((Wk.AL z).den (u₀.sv z))[j]?) (j : ℕ) :
    LabelCongruence op D fun z => ((Wk.AL z).den (w.sv z))[j]? := by
  induction hw generalizing j with
  | root => exact h₀ j
  | compL _ _ _ ih => exact ih j
  | compR _ _ _ ih => exact ih j
  | @tensorL v f g _ _ ih =>
      have e : (fun z => ((Wk.AL z).den ((CoreVisit.armTL Wk v f g).sv z))[j]?) =
          fun z => (((Wk.AL z).den (v.sv z)).take (outLenC Wk.ws f))[j]? :=
        funext fun z => by
          show ((Wk.AL z).den ((Wk.AL z).take (outLenC Wk.ws f) (v.sv z)))[j]? = _
          rw [(Wk.AL z).den_take]
      rw [e]
      exact labelCongruence_take_entries ih _ j
  | @tensorR v f g _ _ ih =>
      have e : (fun z => ((Wk.AL z).den ((CoreVisit.armTR Wk v f g).sv z))[j]?) =
          fun z => (((Wk.AL z).den (v.sv z)).drop (outLenC Wk.ws f))[j]? :=
        funext fun z => by
          show ((Wk.AL z).den ((Wk.AL z).drop (outLenC Wk.ws f) (v.sv z)))[j]? = _
          rw [(Wk.AL z).den_drop]
      rw [e]
      exact labelCongruence_drop_entries ih _ j

/-- **The codes of the visits reached from a visit are label congruences** when those of the start are, on a preserved
domain: a segment of the codes of the start (`RowVisits.y_eq`, `labelCongruence_segment`). -/
theorem coreVisit_y_congruent (hD : PreservesRelation op D) {u₀ w : CoreVisit.Of Wk}
    (hw : WalkVisits carries island (fun v : CoreVisit.Of Wk => v.row.node) (CoreVisit.armCL Wk)
      (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) u₀ w)
    (hy₀ : ∀ z, (u₀.row.y z).length ≤ nVars u₀.row.node)
    (h₀ : ∀ j : ℕ, LabelCongruence op D fun z => (u₀.row.y z)[j]?) (j : ℕ) :
    LabelCongruence op D fun z => (w.row.y z)[j]? := by
  obtain ⟨vb, -, h⟩ := RowVisits.y_eq (CoreVisit.rowVisits_of_walkVisits hw) hy₀
  exact labelCongruence_segment hD vb (nVars w.row.node) (fun z _ => h z) h₀ j

/-- **The turn tuples of the visits reached from a visit are label congruences** when that of the start is and the
oracle fits the start on the domain: a segment of the turn tuple of the start (`RowVisits.turns_eq`). -/
theorem coreVisit_turns_congruent (hr : ∀ a, R.readerCount a ≤ d) {wp : CExpr S → List ℕ} {Asel : SelAlg R}
    {O : (Fin N → Fin q) → ℕ → Asel.Sel} {Qo : CExpr S → Asel.Sel → Prop} (hD : PreservesRelation op D)
    {u₀ w : CoreVisit.Of Wk}
    (hw : WalkVisits carries island (fun v : CoreVisit.Of Wk => v.row.node) (CoreVisit.armCL Wk)
      (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) u₀ w)
    (hfit₀ : ∀ z, D z → OracleFits wp Asel (O z) Qo u₀.row.node u₀.row.off)
    (h₀ : ∀ j : ℕ, LabelCongruence op D fun z => (oracleTurns hr Asel (O z) u₀.row.node u₀.row.off)[j]?) (j : ℕ) :
    LabelCongruence op D fun z => (oracleTurns hr Asel (O z) w.row.node w.row.off)[j]? :=
  rowVisits_turns_congruent hr hD (CoreVisit.rowVisits_of_walkVisits hw) hfit₀ h₀ j

/-- The entries of the turn tuple of the first arm of a composite are label congruences when those of the composite
are, on a fitting oracle. -/
theorem labelCongruence_turns_left (hr : ∀ a, R.readerCount a ≤ d) (hD : PreservesRelation op D) {Asel : SelAlg R}
    {O : (Fin N → Fin q) → ℕ → Asel.Sel} {Qo : CExpr S → Asel.Sel → Prop} {wp : CExpr S → List ℕ}
    {f₁ g₁ : CExpr S} {off : ℕ} (hfit : ∀ a, D a → OracleFits wp Asel (O a) Qo (.comp f₁ g₁) off)
    (h : ∀ j : ℕ, LabelCongruence op D fun a => (oracleTurns hr Asel (O a) (.comp f₁ g₁) off)[j]?) (j : ℕ) :
    LabelCongruence op D fun a => (oracleTurns hr Asel (O a) f₁ off)[j]? := by
  by_cases hj : j < turnLen wp f₁
  · refine labelCongruence_congr hD (fun a ha => ?_) (h j)
    show _ = (oracleTurns hr Asel (O a) f₁ off ++ oracleTurns hr Asel (O a) g₁ (off + nWord f₁))[j]?
    rw [List.getElem?_append_left (by rw [length_oracleTurns hr f₁ off (hfit a ha).1]; exact hj)]
  · refine labelCongruence_congr hD (g := fun _ => (none : Option (Fin d))) (fun a ha => ?_)
      (labelCongruence_const none)
    exact List.getElem?_eq_none (by rw [length_oracleTurns hr f₁ off (hfit a ha).1]; omega)

omit [Group H] in
/-- **The value of a reached leaf is a label congruence** (Lemma 14.36): its codes, its turn tuple, its twist
and its selected output word are, letter by letter, the codes having a fixed length on the domain. -/
theorem coreVisit_leafValue_congruent (w : CoreVisit.Of Wk) (τ : (Fin N → Fin q) → List (Fin d)) {k : ℕ}
    (hlen : ∀ z, D z → (w.row.y z).length = k) (hy : ∀ j : ℕ, LabelCongruence op D fun z => (w.row.y z)[j]?)
    (hτ : ∀ j : ℕ, LabelCongruence op D fun z => (τ z)[j]?) (htw : LabelCongruence op D w.tw)
    (hsv : ∀ j : ℕ, LabelCongruence op D fun z => ((Wk.AL z).den (w.sv z))[j]?) :
    LabelCongruence op D fun z => coreLeafValue Wk.code w (τ z) z :=
  labelCongruence_coreLeafValue Wk.code w τ hlen (labelCongruence_of_getElem? hy) (labelCongruence_of_getElem? hτ)
    htw (labelCongruence_of_getElem? hsv)

omit [Group H] in
/-- **The value of a reached local composite is a label congruence** (Lemma 14.36): the codes of its local
coupon, its turn tuple and its twist are, the codes having a fixed length on the domain. -/
theorem coreVisit_localValue_congruent (w : CoreVisit.Of Wk) (f : CExpr S) (τ : (Fin N → Fin q) → List (Fin d))
    {k : ℕ} (hlen : ∀ z, D z → ((w.row.y z).take (nVars f)).length = k)
    (hy : ∀ j : ℕ, LabelCongruence op D fun z => (w.row.y z)[j]?)
    (hτ : ∀ j : ℕ, LabelCongruence op D fun z => (τ z)[j]?) (htw : LabelCongruence op D w.tw) :
    LabelCongruence op D fun z => coreLocalValue Wk.code w f (τ z) z :=
  labelCongruence_coreLocalValue Wk.code w f τ hlen
    (labelCongruence_of_getElem? (labelCongruence_take_entries hy (nVars f))) (labelCongruence_of_getElem? hτ) htw

end Tuples

section Members

variable {n : ℕ} {readers : Fin n → ℕ} {d Kmax Omax : ℕ}

/-- **The value of a leaf lies in the values of its shape** when its codes followed by its turn tuple have the number
`k` of its codes, its label is a code and its selected word has the length `m`. -/
theorem mem_shapeValues_leaf {k : Fin (Kmax + 1)} {m : Fin (Omax + 1)} (cs : List (Fin d)) (t : Fin d)
    (sw : List (Σ a : Fin n, Fin (readers a))) (hcs : cs.length = k) (hsw : sw.length = m) :
    (cs, (t : ℕ), sw) ∈ shapeValues readers d (CoreShape.leaf k m) := by
  simp only [shapeValues, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨cs, TreeFold.mem_allWords _ _ cs (fun _ _ => List.mem_finRange _) hcs, t, t.isLt, sw,
    TreeFold.mem_allWords _ _ sw (fun s _ => mem_readerSlotList readers s) hsw, rfl⟩

/-- **The value of a local composite lies in the values of its shape** when its codes followed by its turn tuple have
the number `k` of its codes and its label is a code. -/
theorem mem_shapeValues_local {k : Fin (Kmax + 1)} (cs : List (Fin d)) (t : Fin d) (hcs : cs.length = k) :
    (cs, (t : ℕ), ([] : List (Σ a : Fin n, Fin (readers a)))) ∈
      shapeValues readers d (CoreShape.local (Omax := Omax) k) := by
  simp only [shapeValues, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨cs, TreeFold.mem_allWords _ _ cs (fun _ _ => List.mem_finRange _) hcs, t, t.isLt, rfl⟩

/-- **The value of a closure lies in the values of its shape** when its codes followed by its turn tuple have the
number `k` of its codes. -/
theorem mem_shapeValues_closure {k : Fin (Kmax + 1)} (cs : List (Fin d)) (hcs : cs.length = k) :
    (cs, 0, ([] : List (Σ a : Fin n, Fin (readers a)))) ∈
      shapeValues readers d (CoreShape.closure (Omax := Omax) k) := by
  simp only [shapeValues, List.mem_map]
  exact ⟨cs, TreeFold.mem_allWords _ _ cs (fun _ _ => List.mem_finRange _) hcs, rfl⟩

/-- **The value of an input letter lies in the values of its shape.** -/
theorem mem_shapeValues_inLetter (s : Σ a : Fin n, Fin (readers a)) :
    (([] : List (Fin d)), 0, [s]) ∈ shapeValues readers d (CoreShape.inLetter (Kmax := Kmax) (Omax := Omax)) := by
  simp only [shapeValues, List.mem_map]
  exact ⟨s, mem_readerSlotList readers s, rfl⟩

end Members

end SymPlGH.Evaluation.Odd.Record
