module

public import SymPlGH.Even.Direct.GateRange
public import SymPlGH.Even.Direct.CupSelLines
public import SymPlGH.Evaluation.Odd.Record.TransportGate

/-!
# The range and the kill of the transport gates at their far and dual slots

Lemma 14.37 (the crossing `D` is unitary between the selected lines, so `T_c`
is a unitary image of the column `t_b` tensored with a nonzero map, and the update is linear on the whole column: no
nonzero row cancels; a transport read at two bounded ends is the word subdivision whose gate at a letter is
the cup of the dual letter beside the current, then the transport of the current through the letter), Lemma 14.24
(the travelling letter keeps its position through a transport), Lemma 14.23 (a genuine cup intertwines the readers
of a letter and its dual).

The gate `trGate y N : [N] → [yᵛ, N', y]` of the bent transport is the leg of a strip on the current
(`trGate_eq_legMidG`): the cup of `yᵛ y`, then the current passing the letter `y` by the letter transport. So the range
and the kill of the leg (`RecordDatum.legMidG_range`, `RecordDatum.legMidG_kill`) are those of the gate: when the letter
transport carries the reader of its travelling letter at the slot `j` on its input to the reader of the letter at `j` on
its output and has a right inverse, the summed readers of the selected words of the output with the far letter `yᵛ` at
the slot `i` and the dual letter `y` at the slot `j` factor through the gate when the readers of the cup word at
`(i, j)` factor through the cup (`trGate_selOn_range`), and kill the gate when they kill the cup (`trGate_selOn_kill`).

With the readers of one slot factoring through the cup (Lemma 14.13) and the readers of two different slots killing it
(Section 14), this is the range condition of Lemma 14.37 at the transport gates, in the form of the hypothesis of the
rule
of the nested word subdivisions with letters read at the port: on the diagonal of the far and dual slots no nonzero row
supported there is killed by the gate, off it every such row is (`trGate_hB`, the child of the subdivision of top label
`1`), at the letters of a class at which the letter transports are natural and carry the reader of their letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Letter dualLetter transportLeafS OExpr Forced)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The selected words of three letters with the far letter at `sf` and the dual letter at `sd` are read at `sf` at
the first letter and at `sd` at the last. -/
theorem subPos_endSelP_three {y a y' : Fin R.letters} (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y'))
    (s : SelOver R ([y] ++ ([a] ++ [y']))) (hs : EndSelP y y' sf sd ([y] ++ ([a] ++ [y'])) s) :
    RecordDatum.SubPos ([y] ++ ([a] ++ [y'])) (R.posOf s.1) (optPos [some sf.val, none, some sd.val]) := by
  obtain ⟨σ, hσ⟩ := hs
  have hlen : σ.length = 1 := by
    have h2 := congrArg List.length s.2
    rw [hσ] at h2
    simp at h2
    omega
  intro k hk
  rcases k with _ | _ | _ | k
  · right
    simp [optPos, RecordDatum.posOf, hσ]
  · left; rfl
  · right
    simp [optPos, RecordDatum.posOf, hσ, hlen]
  · simp only [List.length_append, List.length_cons, List.length_nil] at hk
    omega

section Gate

variable (laws : R.Laws) {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}

/-- **The range of a transport gate at its far and dual slots** (Lemmas 14.13 and 14.37): when the letter transport
carries
the reader of its letter at `j` to the reader of the letter at `j` on its output and has a right inverse, and the
readers of the cup word at `(i, j)` factor through the cup, the readers of the output of the gate with the far letter
at
`i` and the dual letter at `j` factor through the gate. -/
theorem trGate_range (y : Letter) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y N))
    (hc : R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y N) ℓ)
    (hF : Forced R laws (transportLeafS lo cl tr tp tin tout y N)) (i j : ℕ)
    (hsq : ∀ ℓ', R.ConsistentNode laws (transportLeafS lo cl tr tp tin tout y N) ℓ' →
      R.unitOf laws (transportLeafS lo cl tr tp tin tout y N) ℓ' *
          R.selAtO laws [lo N y, cl N] (optPos [some j, none]) =
        R.selAtO laws [cl (tr y N), lo N y] (optPos [none, some j]) *
          R.unitOf laws (transportLeafS lo cl tr tp tin tout y N) ℓ')
    (hW : ∀ ℓ', R.ConsistentNode laws (transportLeafS lo cl tr tp tin tout y N) ℓ' →
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim [lo N y, cl N]) (R.Reg × WordIdx R.letterDim [cl (tr y N), lo N y]) L.K,
        R.unitOf laws (transportLeafS lo cl tr tp tin tout y N) ℓ' * W = 1)
    (hcup : ∀ ℓ', R.ConsistentNode laws (cupG N y) ℓ' → ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [])
      (R.Reg × WordIdx R.letterDim [lo (tr y N) (dualLetter y), lo N y]) L.K,
        R.selAtO laws [lo (tr y N) (dualLetter y), lo N y] (optPos [some i, some j]) *
            (R.unitOf laws (cupG N y) ℓ' * Z) =
          R.selAtO laws [lo (tr y N) (dualLetter y), lo N y] (optPos [some i, some j])) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [cl N])
        (R.Reg × WordIdx R.letterDim ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y]))) L.K,
      R.selAtO laws ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y])) (optPos [some i, none, some j]) *
          (R.unitOf laws (trGate lo cl tr tp tin tout cupG y N) ℓ * Z) =
        R.selAtO laws ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y])) (optPos [some i, none, some j]) :=
  R.legMidG_range laws (cupG N y) (transportLeafS lo cl tr tp tin tout y N) ℓ hc hF i j hsq hW hcup

/-- **The kill of a transport gate at different far and dual slots** (Lemmas 14.23 and 14.37): when the letter
transport
carries the reader of its letter at `j` and the readers of the cup word at `(i, j)` kill the cup, the readers of the
output of the gate with the far letter at `i` and the dual letter at `j` kill the gate. -/
theorem trGate_kill (y : Letter) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y N))
    (hc : R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y N) ℓ)
    (hF : Forced R laws (transportLeafS lo cl tr tp tin tout y N)) (i j : ℕ)
    (hsq : ∀ ℓ', R.ConsistentNode laws (transportLeafS lo cl tr tp tin tout y N) ℓ' →
      R.unitOf laws (transportLeafS lo cl tr tp tin tout y N) ℓ' *
          R.selAtO laws [lo N y, cl N] (optPos [some j, none]) =
        R.selAtO laws [cl (tr y N), lo N y] (optPos [none, some j]) *
          R.unitOf laws (transportLeafS lo cl tr tp tin tout y N) ℓ')
    (hcup : ∀ ℓ', R.ConsistentNode laws (cupG N y) ℓ' →
      R.selAtO laws [lo (tr y N) (dualLetter y), lo N y] (optPos [some i, some j]) * R.unitOf laws (cupG N y) ℓ' = 0) :
    R.selAtO laws ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y])) (optPos [some i, none, some j]) *
      R.unitOf laws (trGate lo cl tr tp tin tout cupG y N) ℓ = 0 :=
  R.legMidG_kill laws (cupG N y) (transportLeafS lo cl tr tp tin tout y N) ℓ hc hF i j hsq hcup

/-- **The gate covers the readers at a transport gate in the summed form** (Lemma 14.37): the summed readers of the
selected words of the output with the far letter at the slot `sf` and the dual letter at the slot `sd` factor through
the gate, the hypothesis `hZ` of `MultLines.compProgram_eq_zero_of_range`. -/
theorem trGate_selOn_range (y : Letter) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y N))
    (hc : R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y N) ℓ)
    (hF : Forced R laws (transportLeafS lo cl tr tp tin tout y N))
    (sf : Fin (R.readerCount (lo (tr y N) (dualLetter y)))) (sd : Fin (R.readerCount (lo N y)))
    (hsq : ∀ ℓ', R.ConsistentNode laws (transportLeafS lo cl tr tp tin tout y N) ℓ' →
      R.unitOf laws (transportLeafS lo cl tr tp tin tout y N) ℓ' *
          R.selAtO laws [lo N y, cl N] (optPos [some sd.val, none]) =
        R.selAtO laws [cl (tr y N), lo N y] (optPos [none, some sd.val]) *
          R.unitOf laws (transportLeafS lo cl tr tp tin tout y N) ℓ')
    (hW : ∀ ℓ', R.ConsistentNode laws (transportLeafS lo cl tr tp tin tout y N) ℓ' →
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim [lo N y, cl N]) (R.Reg × WordIdx R.letterDim [cl (tr y N), lo N y]) L.K,
        R.unitOf laws (transportLeafS lo cl tr tp tin tout y N) ℓ' * W = 1)
    (hcup : ∀ ℓ', R.ConsistentNode laws (cupG N y) ℓ' → ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [])
      (R.Reg × WordIdx R.letterDim [lo (tr y N) (dualLetter y), lo N y]) L.K,
        R.selAtO laws [lo (tr y N) (dualLetter y), lo N y] (optPos [some sf.val, some sd.val]) *
            (R.unitOf laws (cupG N y) ℓ' * Z) =
          R.selAtO laws [lo (tr y N) (dualLetter y), lo N y] (optPos [some sf.val, some sd.val])) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [cl N])
        (R.Reg × WordIdx R.letterDim ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y]))) L.K,
      R.selOn laws ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y]))
          (EndSelP (lo (tr y N) (dualLetter y)) (lo N y) sf sd
            ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y]))) *
          (R.unitOf laws (trGate lo cl tr tp tin tout cupG y N) ℓ * Z) =
        R.selOn laws ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y]))
          (EndSelP (lo (tr y N) (dualLetter y)) (lo N y) sf sd
            ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y]))) := by
  obtain ⟨Z, hZ⟩ := trGate_range laws y N ℓ hc hF sf.val sd.val hsq hW hcup
  have hab := R.selOn_mul_selAtO laws _ (EndSelP (lo (tr y N) (dualLetter y)) (lo N y) sf sd
    ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y]))) (optPos [some sf.val, none, some sd.val])
    (fun s hs => subPos_endSelP_three sf sd s hs)
  refine ⟨Z, ?_⟩
  conv_lhs => rw [← hab]
  rw [Matrix.mul_assoc, hZ, hab]

/-- **A transport gate kills the summed readers at different slots** (Lemmas 14.23 and 14.37): the vanishing of
`MultLines.compProgram_eq_zero_of_kill` at the gate. -/
theorem trGate_selOn_kill (y : Letter) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y N))
    (hc : R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y N) ℓ)
    (hF : Forced R laws (transportLeafS lo cl tr tp tin tout y N))
    (sf : Fin (R.readerCount (lo (tr y N) (dualLetter y)))) (sd : Fin (R.readerCount (lo N y)))
    (hsq : ∀ ℓ', R.ConsistentNode laws (transportLeafS lo cl tr tp tin tout y N) ℓ' →
      R.unitOf laws (transportLeafS lo cl tr tp tin tout y N) ℓ' *
          R.selAtO laws [lo N y, cl N] (optPos [some sd.val, none]) =
        R.selAtO laws [cl (tr y N), lo N y] (optPos [none, some sd.val]) *
          R.unitOf laws (transportLeafS lo cl tr tp tin tout y N) ℓ')
    (hcup : ∀ ℓ', R.ConsistentNode laws (cupG N y) ℓ' →
      R.selAtO laws [lo (tr y N) (dualLetter y), lo N y] (optPos [some sf.val, some sd.val]) *
        R.unitOf laws (cupG N y) ℓ' = 0) :
    R.selOn laws ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y]))
        (EndSelP (lo (tr y N) (dualLetter y)) (lo N y) sf sd
          ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y]))) *
      R.unitOf laws (trGate lo cl tr tp tin tout cupG y N) ℓ = 0 := by
  have hab := R.selOn_mul_selAtO laws _ (EndSelP (lo (tr y N) (dualLetter y)) (lo N y) sf sd
    ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y]))) (optPos [some sf.val, none, some sd.val])
    (fun s hs => subPos_endSelP_three sf sd s hs)
  rw [← hab, Matrix.mul_assoc, trGate_kill laws y N ℓ hc hF sf.val sd.val hsq hcup, Matrix.mul_zero]

/-- The rows read at the far slot moved back by the unit and at the dual slot are rows of the selected words with the
far letter at the far slot and the dual letter at the dual slot. -/
theorem endSelP_of_moveOne {y y' : Fin R.letters} {w : List (Fin R.letters)} (sf : Fin (R.readerCount y))
    (sd : Fin (R.readerCount y')) (s : SelOver R w)
    (hs : ∃ σ : SelWord R, s.1 = SelWord.move (1 : R.Perms)⁻¹ [⟨y, sf⟩] ++ (σ ++ [⟨y', sd⟩])) :
    EndSelP y y' sf sd w s := by
  obtain ⟨σ, hσ⟩ := hs
  refine ⟨σ, ?_⟩
  rw [hσ, inv_one, SelWord.move_one]
  rfl

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}

/-- **The range condition of Lemma 14.37 at the transport gates**, the hypothesis of the rule of the nested word
subdivisions with letters read at the port at the bent transport (the far letter `yᵛ` read at the current after the
letter, the dual letter `y` at the current before it, the child of top label `1`, the diagonal the equality of the far
and dual slots): at a letter of the class `A`, at every current, a probe row supported on the selected words with the
far letter at `fi` and the dual letter at `di` and killed by the local matrix of the gate at any twist is zero when
`fi = di`, and every such row is killed when `fi ≠ di`. The letter transports at the letters of `A` are natural, carry
the reader of their letter at every slot and have right inverses; the readers of the cup word at one slot factor through
the cup and those at two different slots kill it. -/
theorem trGate_hB (ML : MultLines M hsize) (A : Letter → Prop)
    (natural : ∀ a, A a → ∀ Q, R.NaturalCoupon laws (tp a Q))
    (hsq : ∀ a, A a → ∀ (Q n : ℕ) ℓ', R.ConsistentNode laws (transportLeafS lo cl tr tp tin tout a Q) ℓ' →
      R.unitOf laws (transportLeafS lo cl tr tp tin tout a Q) ℓ' *
          R.selAtO laws [lo Q a, cl Q] (optPos [some n, none]) =
        R.selAtO laws [cl (tr a Q), lo Q a] (optPos [none, some n]) *
          R.unitOf laws (transportLeafS lo cl tr tp tin tout a Q) ℓ')
    (hW : ∀ a, A a → ∀ Q ℓ', R.ConsistentNode laws (transportLeafS lo cl tr tp tin tout a Q) ℓ' →
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim [lo Q a, cl Q]) (R.Reg × WordIdx R.letterDim [cl (tr a Q), lo Q a]) L.K,
        R.unitOf laws (transportLeafS lo cl tr tp tin tout a Q) ℓ' * W = 1)
    (hcupF : ∀ a, A a → ∀ (Q n : ℕ) ℓ', R.ConsistentNode laws (cupG Q a) ℓ' →
      ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [])
          (R.Reg × WordIdx R.letterDim [lo (tr a Q) (dualLetter a), lo Q a]) L.K,
        R.selAtO laws [lo (tr a Q) (dualLetter a), lo Q a] (optPos [some n, some n]) *
            (R.unitOf laws (cupG Q a) ℓ' * Z) =
          R.selAtO laws [lo (tr a Q) (dualLetter a), lo Q a] (optPos [some n, some n]))
    (hcupK : ∀ a, A a → ∀ (Q i j : ℕ), i ≠ j → ∀ ℓ', R.ConsistentNode laws (cupG Q a) ℓ' →
      R.selAtO laws [lo (tr a Q) (dualLetter a), lo Q a] (optPos [some i, some j]) * R.unitOf laws (cupG Q a) ℓ' = 0) :
    ∀ (a : Letter), A a → ∀ (Q : ℕ) (ℓg : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG a Q)),
      R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG a Q) ℓg →
      ∀ (h : R.Perms) (fi : Fin (R.readerCount (lo (tr a Q) (dualLetter a)))) (di : Fin (R.readerCount (lo Q a))),
      (fi.val = di.val → ∀ G : M.PRow,
        (∀ r o q, G ⟨[lo (tr a Q) (dualLetter a)] ++ ([cl (tr a Q)] ++ [lo Q a]), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = SelWord.move (1 : R.Perms)⁻¹ [⟨lo (tr a Q) (dualLetter a), fi⟩] ++ (σ ++ [⟨lo Q a, di⟩])) →
        M.compP ([lo (tr a Q) (dualLetter a)] ++ ([cl (tr a Q)] ++ [lo Q a]))
          (ML.lmat (trGate lo cl tr tp tin tout cupG a Q) ℓg h) G = 0 →
          ∀ r o q, G ⟨[lo (tr a Q) (dualLetter a)] ++ ([cl (tr a Q)] ++ [lo Q a]), r⟩ o q = 0) ∧
      (¬ fi.val = di.val → ∀ G : M.PRow,
        (∀ r o q, G ⟨[lo (tr a Q) (dualLetter a)] ++ ([cl (tr a Q)] ++ [lo Q a]), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = SelWord.move (1 : R.Perms)⁻¹ [⟨lo (tr a Q) (dualLetter a), fi⟩] ++ (σ ++ [⟨lo Q a, di⟩])) →
        M.compP ([lo (tr a Q) (dualLetter a)] ++ ([cl (tr a Q)] ++ [lo Q a]))
          (ML.lmat (trGate lo cl tr tp tin tout cupG a Q) ℓg h) G = 0) := by
  intro a ha Q ℓg hcg h fi di
  have hF : Forced R laws (transportLeafS lo cl tr tp tin tout a Q) := forced_transportLeafS (natural a ha Q)
  constructor
  · intro hd G hG h0
    obtain ⟨Z, hZ⟩ := trGate_selOn_range laws a Q ℓg hcg hF fi di (hsq a ha Q di.val) (hW a ha Q)
      (fun ℓ' hc' => by
        have e := hcupF a ha Q fi.val ℓ' hc'
        rw [hd] at e ⊢
        exact e)
    exact ML.compProgram_eq_zero_of_range _ ℓg h _ Z hZ G
      (fun r o q hne => endSelP_of_moveOne fi di r.1 (hG r o q hne)) h0
  · intro hd G hG
    exact ML.compProgram_eq_zero_of_kill _ ℓg h _
      (trGate_selOn_kill laws a Q ℓg hcg hF fi di (hsq a ha Q di.val)
        (fun ℓ' hc' => hcupK a ha Q fi.val di.val hd ℓ' hc')) G
      (fun r o q hne => endSelP_of_moveOne fi di r.1 (hG r o q hne))

end Gate

end SymPlGH.Evaluation.Odd.Record
