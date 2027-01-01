module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QValueClosed
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPathShift
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPathKernelCorr

/-!
# The substitution `c = c' + t` on the bit tables

See Lemma 17.27.

Shifting the bits of a list by `s` times a list `χ` (`bitShift`) changes a linear exponent modulo four by `[s]` times
its value at `χ` and twice `s` times the mixed term of the odd coefficients (`linSumZ_shift`, from
$[a+b]=[a]+[b]+2[a][b]$ modulo four), and an attachment term by `s` times its value at `χ` (`listDot_shift`). So at an
occurrence with no quadratic part, the local exponent with its offset and its twist term at the shifted bits is the
local exponent with the offset at the bits, with the twist entering through the attachment plus the mixed term and
the fixed exponent `κE` (`occ_exp_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-- The bits of a list shifted by `s` times the list `χ`. -/
def bitShift (y χ : List (ZMod 2)) (s : ZMod 2) : List (ZMod 2) := List.zipWith (fun a c => a + s * c) y χ

/-- A linear exponent modulo four at a list of bits. -/
def linSumZ (lin : List (Fin 4)) (y : List (ZMod 2)) : ZMod 4 :=
  (List.zipWith (fun a b => (a.val : ZMod 4) * z4OfF2 b) lin y).sum

/-- **The mixed term of the odd coefficients** of a linear exponent at the lists `χ` and `y`. -/
def oddDot : List (Fin 4) → List (ZMod 2) → List (ZMod 2) → ZMod 2
  | l :: ls, c :: cs, a :: ys => ((l.val : ℕ) : ZMod 2) * c * a + oddDot ls cs ys
  | _, _, _ => 0

/-- One term of the exponent under the substitution `c = c' + t`. -/
theorem elem_shift (l : Fin 4) (a c s : ZMod 2) :
    (l.val : ZMod 4) * z4OfF2 (a + s * c) =
      (l.val : ZMod 4) * z4OfF2 a + z4OfF2 s * ((l.val : ZMod 4) * z4OfF2 c) +
        evenLift (s * (((l.val : ℕ) : ZMod 2) * c * a)) := by
  revert l a c s
  decide

/-- **The shift of a linear exponent modulo four.** -/
theorem linSumZ_shift (s : ZMod 2) : ∀ (lin : List (Fin 4)) (y χ : List (ZMod 2)), y.length = χ.length →
    linSumZ lin (bitShift y χ s) = linSumZ lin y + z4OfF2 s * linSumZ lin χ + evenLift (s * oddDot lin χ y)
  | [], _, _, _ => by simp [linSumZ, bitShift, oddDot, evenLift]
  | _ :: _, [], χ, h => by
    have : χ = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst this
    simp [linSumZ, bitShift, oddDot, evenLift]
  | _ :: _, _ :: _, [], h => by simp at h
  | l :: ls, a :: y, c :: χ, h => by
    have ih := linSumZ_shift s ls y χ (by simpa using h)
    simp only [linSumZ, bitShift, List.zipWith_cons_cons, List.sum_cons, oddDot] at ih ⊢
    rw [ih, elem_shift]
    simp only [mul_add, evenLift_add]
    ring

/-- **The shift of an attachment term.** -/
theorem listDot_shift (s : ZMod 2) : ∀ (att : List Bool) (y χ : List (ZMod 2)), y.length = χ.length →
    listDot att (bitShift y χ s) = listDot att y + s * listDot att χ
  | [], _, _, _ => by simp [listDot]
  | _ :: _, [], χ, h => by
    have : χ = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst this
    simp [listDot, bitShift]
  | _ :: _, _ :: _, [], h => by simp at h
  | b :: att, a :: y, c :: χ, h => by
    have ih := listDot_shift s att y χ (by simpa using h)
    simp only [listDot, bitShift, List.zipWith_cons_cons] at ih ⊢
    rw [ih]
    ring

/-- Shifting the bits `y` by `s` along `χ` adds `z4OfF2 s * linSumZ lin χ + evenLift (s * oddDot
    lin χ y)` to the polynomial value. -/
theorem polyVal_nil_shift (cst : ZMod 4) (lin : List (Fin 4)) (y χ : List (ZMod 2)) (s : ZMod 2)
    (h : y.length = χ.length) :
    polyVal cst lin [] (bitShift y χ s) = polyVal cst lin [] y + z4OfF2 s * linSumZ lin χ +
      evenLift (s * oddDot lin χ y) := by
  have e := linSumZ_shift s lin y χ h
  simp only [polyVal, List.map_nil, List.sum_nil, add_zero, linSumZ] at e ⊢
  rw [e]
  ring

/-- **The local exponent at the shifted bits** (Lemma 17.27, Clifford summands, the substitution `c = c' + t` at an
occurrence): with no quadratic part, the local exponent plus the offset term plus the twist term at the bits shifted
by the twist times `χ` is the local exponent plus the offset term at the bits plus the twist times twice the
attachment plus the mixed term and the fixed exponent `shiftK cOff κ + lin·χ + 2 att(χ) + 2 cOff att(χ)`. -/
theorem occ_exp_shift (cst κ : ZMod 4) (lin : List (Fin 4)) (att : List Bool) (cOff t : Fin 2) (y χ : List (ZMod 2))
    (h : y.length = χ.length) :
    polyVal cst lin [] (bitShift y χ ((t.val : ℕ) : ZMod 2)) +
        ((cOff.val : ℕ) : ZMod 4) * (evenLift (listDot att (bitShift y χ ((t.val : ℕ) : ZMod 2))) + κ) +
        ((t.val : ℕ) : ZMod 4) * (evenLift (listDot att (bitShift y χ ((t.val : ℕ) : ZMod 2))) + shiftK cOff κ) =
      polyVal cst lin [] y + ((cOff.val : ℕ) : ZMod 4) * (evenLift (listDot att y) + κ) +
        ((t.val : ℕ) : ZMod 4) * (evenLift (listDot att y + oddDot lin χ y) +
          (shiftK cOff κ + linSumZ lin χ + evenLift (listDot att χ) +
            ((cOff.val : ℕ) : ZMod 4) * evenLift (listDot att χ))) := by
  rw [polyVal_nil_shift cst lin y χ _ h, listDot_shift _ att y χ h]
  generalize polyVal cst lin [] y = P
  generalize linSumZ lin χ = Lc
  generalize oddDot lin χ y = O
  generalize listDot att y = A
  generalize listDot att χ = Ac
  fin_cases t <;> fin_cases cOff <;> simp [evenLift_add, shiftK] <;> ring_nf

section Global

variable {n : ℕ} {nb : Fin n → ℕ} {A : Type} {inp out : A → List (Fin n)} {e : PExpr A inp out [] []}
  {P : Type} [Fintype P] [DecidableEq P]

/-- Closed values are additive in the assignment. -/
theorem closedVal_add (y z : WireBit nb e → ZMod 2) (l : Loc nb e) :
    closedVal nb e (y + z) l = closedVal nb e y l + closedVal nb e z l := by
  rcases l with b | b | b
  · rfl
  · exact (b : Empty).elim
  · exact (b : Empty).elim

/-- The twist exponents of the paths as a sum over the occurrences. -/
theorem sum_paths_eq_sum_occ (pathOf : POcc e → P) {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (m : POcc e → V →ₗ[ZMod 2] ZMod 2) (κ : POcc e → ZMod 4) (t : P → Fin 2) (d : V) :
    ∑ p, ((t p).val : ZMod 4) * (evenLift (pathAtt pathOf m p d) + pathKappa pathOf κ p) =
      ∑ k, (((t (pathOf k)).val : ℕ) : ZMod 4) * (evenLift (m k d) + κ k) := by
  symm
  rw [← Finset.sum_fiberwise Finset.univ pathOf]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pathAtt, pathKappa, LinearMap.sum_apply, evenLift_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2]

variable (T : QBitTable A) (κa : A → ZMod 4) (cs : List (Fin 2)) (pathOf : POcc e → P)
  (h : P → WireBit nb e → ZMod 2) (χ : POcc e → List (ZMod 2))

/-- **The fixed exponent of an occurrence after the substitution.** -/
def κShift (k : POcc e) : ZMod 4 :=
  shiftK (occShift e cs k) (κa (PExpr.atomOf e k)) + linSumZ (T.lin (PExpr.atomOf e k)) (χ k) +
    evenLift (listDot (T.attT (PExpr.atomOf e k)) (χ k)) +
      (((occShift e cs k).val : ℕ) : ZMod 4) * evenLift (listDot (T.attT (PExpr.atomOf e k)) (χ k))

/-- **The substitution `c = c' + t` on the bit tables** (Lemma 17.27, Clifford summands): when every atom has no
quadratic part, the shift of an admissible twist moves the port bits of every occurrence by the twist of its path
times `χ` (`hshift`), and the effective attachment row is the attachment row plus the mixed term of the odd
coefficients at `χ` (`hEff`), the exponent with offsets and twists at the shifted solution is the exponent with
offsets at the solution with the twists entering through the effective attachments and the fixed
exponents `κShift`. This is `hstar` of `bitValue_shift`. -/
theorem hstar_of_tables (hquad : ∀ k, T.quad (PExpr.atomOf e k) = [])
    (hlen : ∀ k, (χ k).length = (portLocs nb e k).length)
    (closed : P → Prop) (hshift : ∀ k (t : P → Fin 2), AdmTwist closed t →
      (portLocs nb e k).map (closedVal nb e (twistShift h t)) =
        (χ k).map fun c => (((t (pathOf k)).val : ℕ) : ZMod 2) * c)
    (hEff : ∀ k (y : List (ZMod 2)), y.length = (portLocs nb e k).length →
      listDot (attEffRow T (PExpr.atomOf e k)) y =
        listDot (T.attT (PExpr.atomOf e k)) y + oddDot (T.lin (PExpr.atomOf e k)) (χ k) y)
    (t : P → Fin 2) (ht : AdmTwist closed t) (d : WireBit nb e → ZMod 2) :
    qGlobalPhaseShift nb e cs T κa (d + twistShift h t) + ∑ p, ((t p).val : ZMod 4) *
        (evenLift (pathAtt pathOf (fun k => locForm nb e (T.attT (PExpr.atomOf e k)) (portLocs nb e k)) p
          (d + twistShift h t)) +
          pathKappa pathOf (fun k => shiftK (occShift e cs k) (κa (PExpr.atomOf e k))) p) =
      qGlobalPhaseShift nb e cs T κa d + ∑ p, ((t p).val : ZMod 4) *
        (evenLift (pathAtt pathOf (fun k => locForm nb e (attEffRow T (PExpr.atomOf e k)) (portLocs nb e k)) p
          d) +
          pathKappa pathOf (κShift T κa cs χ) p) := by
  rw [sum_paths_eq_sum_occ, sum_paths_eq_sum_occ]
  simp only [qGlobalPhaseShift, qGlobalPhase, locForm_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hy : (portLocs nb e k).map (closedVal nb e (d + twistShift h t)) =
      bitShift ((portLocs nb e k).map (closedVal nb e d)) (χ k) (((t (pathOf k)).val : ℕ) : ZMod 2) := by
    have e1 : (portLocs nb e k).map (closedVal nb e (d + twistShift h t)) =
        List.zipWith (· + ·) ((portLocs nb e k).map (closedVal nb e d))
          ((portLocs nb e k).map (closedVal nb e (twistShift h t))) := by
      rw [List.zipWith_map, List.zipWith_self]
      congr 1
      funext l
      exact closedVal_add d _ l
    rw [e1, hshift k t ht, bitShift, List.zipWith_map_right]
  have hl : ((portLocs nb e k).map (closedVal nb e d)).length = (χ k).length := by
    rw [List.length_map, hlen]
  rw [hy, hquad, hEff k _ (by rw [List.length_map]), occ_exp_shift _ _ _ _ _ _ _ _ hl]
  simp only [κShift]

/-- **The bit value at an admissible offset twist after the substitution** (Lemma 17.27, Clifford summands): the phase
sum of the phase with offsets, the closed paths entering through the effective attachments and the fixed exponents
`κShift`. -/
theorem bitValue_closed_of_table {μ : Fin n → ℕ} {bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2)} {K : Type}
    [CommRing K] [Nontrivial K] {ι : K} (hι : ι ^ 2 = -1)
    (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K) (LP : QLocalPhase ι Bt)
    (hrows : ∀ a o i, LP.rows a o i ↔ ∀ r ∈ T.rowsT a, listDot r.1 (localBits nb bx a o i) = boolToF2 r.2)
    (hatt : ∀ a o i, LP.att a o i = listDot (T.attT a) (localBits nb bx a o i))
    (hphase : ∀ a o i, LP.phase a o i = polyVal (T.const a) (T.lin a) (T.quad a) (localBits nb bx a o i))
    (hquad : ∀ k, T.quad (PExpr.atomOf e k) = []) (hlen : ∀ k, (χ k).length = (portLocs nb e k).length)
    (closed : P → Prop) (hh : ∀ p, globalMap nb e T (h p) = 0)
    (hshift : ∀ k (t : P → Fin 2), AdmTwist closed t →
      (portLocs nb e k).map (closedVal nb e (twistShift h t)) =
        (χ k).map fun c => (((t (pathOf k)).val : ℕ) : ZMod 2) * c)
    (hEff : ∀ k (y : List (ZMod 2)), y.length = (portLocs nb e k).length →
      listDot (attEffRow T (PExpr.atomOf e k)) y =
        listDot (T.attT (PExpr.atomOf e k)) y + oddDot (T.lin (PExpr.atomOf e k)) (χ k) y)
    (t : P → Fin 2) (ht : AdmTwist closed t) :
    PExpr.valueT μ Bt e (fun k => t (pathOf k) + occShift e cs k) () () =
      ∑ d ∈ Finset.univ.filter (fun d => globalMap nb e T d = globalTarget nb e T),
      fourthPhase ι (qGlobalPhaseShift nb e cs T LP.κ d + ∑ p, ((t p).val : ZMod 4) *
        (evenLift (pathAtt pathOf (fun k => locForm nb e (attEffRow T (PExpr.atomOf e k)) (portLocs nb e k)) p
          d) +
          pathKappa pathOf (κShift T LP.κ cs χ) p)) := by
  rw [bitValue_offset_of_table (bx := bx) hι Bt LP hrows hatt hphase pathOf t]
  exact bitValue_shift (ι := ι) pathOf _ _ _ _ (globalMap nb e T) (globalTarget nb e T) _ h hh t
    (fun d _ => hstar_of_tables T LP.κ cs pathOf h χ hquad hlen closed hshift hEff t ht d)


/-- **The effective bit table**: the attachment rows replaced by the effective attachment rows. -/
def effTable (T : QBitTable A) : QBitTable A := { T with attT := attEffRow T }

section Print

open SymPlGH.Statement

variable {q : ℕ} (Pr : Presentation q) (ι : Pr.K) {dim dim₀ μ : Fin n → ℕ}
  (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x)) {bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2)} {s : QSystem}

open Classical in
/-- **The value of a closed expression from a print with offsets and the substitution `c = c' + t`** (Lemma 17.27,
Clifford summands): the print of the bit system with the effective attachments and the fixed exponents `κShift` gives
the phase of the bit program, a fixed root of the printed codes of the offset occurrences, and the value of the
expression coded by the printed codes negated at the offset occurrences, when the matrix parts vanish off the
admissible offset twists and the effective attachments satisfy the kernel condition on the closed paths. -/
theorem value_of_printShift_closed (hι : ι ^ 2 = -1)
    (M₀ : ∀ a, Fin 2 → Matrix (WordIdx dim₀ (out a)) (WordIdx dim₀ (inp a)) Pr.K)
    (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) Pr.K)
    (mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) Pr.K)
    (hmat : ∀ a, mat a = ∑ τ, krW sp (M₀ a τ) (Bt a τ)) (hsurj : Function.Surjective pathOf)
    (closed : P → Prop) [DecidablePred closed]
    (hvan : ∀ τ : POcc e → Fin 2, (∀ t : P → Fin 2, AdmTwist closed t → τ ≠ fun k => t (pathOf k) + occShift e cs k) →
      PExpr.valueT dim₀ M₀ e τ () () = 0)
    (LP : QLocalPhase ι Bt)
    (hrows : ∀ a o i, LP.rows a o i ↔ ∀ r ∈ T.rowsT a, listDot r.1 (localBits nb bx a o i) = boolToF2 r.2)
    (hatt : ∀ a o i, LP.att a o i = listDot (T.attT a) (localBits nb bx a o i))
    (hphase : ∀ a o i, LP.phase a o i = polyVal (T.const a) (T.lin a) (T.quad a) (localBits nb bx a o i))
    (hquad : ∀ k, T.quad (PExpr.atomOf e k) = []) (hlen : ∀ k, (χ k).length = (portLocs nb e k).length)
    (hh : ∀ p, globalMap nb e T (h p) = 0)
    (hshift : ∀ k (t : P → Fin 2), AdmTwist closed t →
      (portLocs nb e k).map (closedVal nb e (twistShift h t)) =
        (χ k).map fun c => (((t (pathOf k)).val : ℕ) : ZMod 2) * c)
    (hEff : ∀ k (y : List (ZMod 2)), y.length = (portLocs nb e k).length →
      listDot (attEffRow T (PExpr.atomOf e k)) y =
        listDot (T.attT (PExpr.atomOf e k)) y + oddDot (T.lin (PExpr.atomOf e k)) (χ k) y)
    (hker : ∀ p, closed p → ∀ δ, globalMap nb e T δ = 0 →
      pathAtt pathOf (fun k => locForm nb e (attEffRow T (PExpr.atomOf e k)) (portLocs nb e k)) p δ = 0)
    (H : QPrintsG nb e (effTable T) (qGlobalPhaseShift nb e cs T LP.κ) (κShift T LP.κ cs χ) s) :
    PExpr.value dim mat e () () = ((qBitOfSystem Pr ι).run s).1 *
      fourthPhase ι (∑ o, (((occShift e cs o).val : ℕ) : ZMod 4) * qPrintedCode Pr ι H o) *
      PExpr.value dim₀ (fun aw => ∑ τ, qWeight ι aw.2 τ • M₀ aw.1 τ)
        (PExpr.retag e fun o => shiftK (occShift e cs o) (qPrintedCode Pr ι H o)) () () := by
  rw [qBitOfSystem_phase Pr ι hι H, qPrintedCode_eq Pr ι H]
  exact value_qCodes_offset_closed closed sp hι M₀ Bt mat hmat e pathOf hsurj (occShift e cs) hvan
    (fun k => locForm nb e (attEffRow T (PExpr.atomOf e k)) (portLocs nb e k))
    (κShift T LP.κ cs χ) (globalMap nb e T) (globalTarget nb e T) hker
    (qGlobalPhaseShift nb e cs T LP.κ) _ (fun d hd => (Finset.mem_filter.1 hd).2) (H.Φ (solverVec s))
    (fun hne => solverVec_solves H (let ⟨d, hd⟩ := hne; ⟨d, (Finset.mem_filter.1 hd).2⟩))
    (fun t ht => bitValue_closed_of_table T cs pathOf h χ (bx := bx) hι Bt LP hrows hatt hphase hquad hlen closed hh
      hshift hEff t ht)

end Print

end Global

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
