module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafLabels
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkRecs

/-!
# The fibres of a uniform segment of the third segment lie in the definitions

Lemma 14.36 (at the transports: the fibres of the slots of the end letter at the root token of
a transport), with the readings of Section 12.

When the third segment of the labels is a segment `Lg` followed by a uniform segment, with one marker per token and
the values `V` at every marker, the fibres of the values of the uniform segment come after the first fibre of the third
segment and the values of `Lg`. The definitions of the fibres reach past the last of them
(`length_fibreDefs_uniform_ge`), so the fibre of the value `a` at the marker `t` lies in the definitions followed by
any further definitions (`uniformFibre_lt`). A token whose tag is a tag of the walk lies in the tokens
(`lt_length_of_tokAt_fst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs)
open EvenProg (addP addP_run)

section Bounds

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}
  (markersP : Program Context (List Unit) bits (listBitEncoding unitBitEncoding)) (V : List (Fin r))
  (lab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r)
  (queryP : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
  (read : ∀ x ℓ (a : Fin (arity x) → Fin q), queryP.run ((x, ℓ), List.ofFn a) = lab x ℓ a)
  (W K Lg Dg Rt : LabelSegment bits q r arity)

/-- The values of the readings of a uniform segment: the values `V` at every marker. -/
theorem valueCount_uniform (x : Context) :
    valueCount ((uniformSegment markersP V lab queryP read).rdsProgram.run x) = (markersP.run x).length * V.length := by
  have h := valueCount_take_uniform markersP V lab queryP read x (markersP.run x).length le_rfl
  rwa [uniformSegment_rdsP_run, List.take_of_length_le (by simp), ← uniformSegment_rdsP_run markersP V lab queryP
    read] at h

/-- **The definitions of the fibres reach past the fibres of the uniform segment**: the first fibre of the third
segment, the values of `Lg` and the values of the uniform segment. -/
theorem length_fibreDefs_uniform_ge (x : Context) :
    (thirdFibreBaseProgram W K).run x + valueCount (Lg.rdsProgram.run x) + (markersP.run x).length * V.length ≤
      (fibreDefs id (labelsRds W K ((Lg.append ((uniformSegment markersP V lab queryP read).append Dg)).append Rt)
        x)).length := by
  rw [length_fibreDefs_labels, labelsFibreLenProgram, addP_run, valueCountProgram_run, LabelSegment.append_rdsP_run,
    LabelSegment.append_rdsP_run, LabelSegment.append_rdsP_run, valueCount_append, valueCount_shiftReadings,
    valueCount_append, valueCount_shiftReadings, valueCount_append, valueCount_shiftReadings,
    valueCount_uniform markersP V lab queryP read x]
  omega

/-- **The fibre of a value of the uniform segment at a marker lies in the definitions**, followed by any further
definitions. -/
theorem uniformFibre_lt (rest : FoldDefs r) (x : Context) {t a : ℕ} (ht : t < (markersP.run x).length)
    (ha : a < V.length) :
    (thirdFibreBaseProgram W K).run x + valueCount (Lg.rdsProgram.run x) + t * V.length + a <
      ((fibreDefs id (labelsRds W K ((Lg.append ((uniformSegment markersP V lab queryP read).append Dg)).append Rt)
        x)) ++ rest).length := by
  have h := length_fibreDefs_uniform_ge markersP V lab queryP read W K Lg Dg Rt x
  have h2 : t * V.length + a < (markersP.run x).length * V.length :=
    calc t * V.length + a < t * V.length + V.length := Nat.add_lt_add_left ha _
      _ = (t + 1) * V.length := (Nat.succ_mul t V.length).symm
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  rw [List.length_append]
  omega

end Bounds

/-- **A position whose token has a tag other than the default lies in the tokens.** -/
theorem lt_length_of_tokAt_fst {toks : List SymPlGH.Record.Direct.CToken} {t k : ℕ} (hk : k ≠ 10)
    (h : (EvenProg.tokAt toks t).1 = k) : t < toks.length := by
  by_contra hn
  apply hk
  rw [← h, EvenProg.tokAt, List.getD_eq_default _ _ (by omega)]

end SymPlGH.Evaluation.Odd.Record
