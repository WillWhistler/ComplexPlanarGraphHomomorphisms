module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEntryValue
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEffTables

/-!
# The value of a Q template of layers with offset occurrences

See Lemma 17.27.

With an offset at every occurrence of a closed expression, in the order of its layers (`cs`), such that the matrix
parts vanish off the twists `t ∘ pathOf + c` with `t` zero on the open paths, the printed bit system of the bit data
with offsets at local tables of the offset codes agreeing with the bit table at its effective attachment rows, with the
fixed exponents of the substitution `c = c' + t` on the closed paths, gives: its phase sum, times the fourth root of the
sum of the codes of the offset occurrences (`shiftPhaseExp`), times the strand value of the template coded by the codes
negated at the offset occurrences (`shiftCodes`), is the value of the expression at the Q coordinates
(`qValue_layers_of_skelShift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement SymPlGH.Complexity.Structured
open SymPlGH.Complexity SymPlGH.Evaluation.Ordinary LabelProp Strand
open scoped BigOperators

/-! ## Codes at offsets -/

/-- A code negated at the offset `1`. -/
def shiftF (c : Fin 2) (k : Fin 4) : Fin 4 := if c = 1 then -k else k

/-- **The codes negated at the offset occurrences.** -/
def shiftCodes (cs : List (Fin 2)) (codes : List (Fin 4)) : List (Fin 4) :=
  codes.mapIdx fun j k => shiftF (cs.getD j 0) k

/-- **The exponent of the fixed root at offsets**: the sum of the codes of the offset occurrences. -/
def shiftPhaseExp (cs : List (Fin 2)) (codes : List (Fin 4)) : ZMod 4 :=
  (codes.mapIdx fun j k => (((cs.getD j 0).val : ℕ) : ZMod 4) * ((k.val : ℕ) : ZMod 4)).sum

/-- The entry of an index-mapped list at a valid position. -/
theorem getD_mapIdx' {α β : Type} (l : List α) (f : ℕ → α → β) (i : ℕ) (h : i < l.length) (d : α) (d' : β) :
    (l.mapIdx f).getD i d' = f i (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A sum over an index map. -/
theorem sum_mapIdx_eq {β : Type} [AddCommMonoid β] (l : List (Fin 4)) (g : ℕ → Fin 4 → β) :
    (l.mapIdx g).sum = ∑ j : Fin l.length, g j (l.getD j 0) := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp [List.getD_eq_getElem?_getD]

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)}

variable {m : ℕ} {E : Type} (shiftE : ℕ → E → E) (atomQ : A → List (E × Bool)) (inst : E → MoveCode m)
  (codeLetter : Fin m → Fin 4 → Fin m) (sc : Fin n → ℕ)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)

open Classical in
/-- **The Q value of the template of the layers of a closed expression with offsets** (Lemma 17.27, Clifford
summands): with offsets `cs` of the occurrences in the order of the layers such that the matrix parts vanish off the
twists `t ∘ pathOf + c` with `t` zero on the open paths, and local tables of the offset codes agreeing with the bit
table at its effective attachment rows with the fixed exponents `κShift`, the phase sum of the bit program at the
printed bit system with offsets, times the fixed root of the codes of the offset occurrences, times the strand value
of the template coded by the codes negated there, is the value of the expression at the Q coordinates. -/
theorem qValue_layers_of_skelShift {nb : Fin n → ℕ} {e : PExpr A inp out [] []} {T : QBitTable A}
    (hcomp : ∀ a b x, shiftE a (shiftE b x) = shiftE (a + b) x)
    (hshift : ∀ k x, inst (shiftE k x) = shiftCode k (inst x)) (ι : L.K) (hι : ι ^ 2 = -1)
    {μ : Fin n → ℕ} {bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2)} {dim : Fin n → ℕ}
    (sp : ∀ x, Fin (dim x) ≃ Fin (strandDim (d := sd) sc x) × Fin (μ x))
    (M₀ : ∀ a, Fin 2 → Matrix (WordIdx (strandDim (d := sd) sc) (out a)) (WordIdx (strandDim (d := sd) sc) (inp a)) L.K)
    (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) L.K)
    (mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K)
    (hmat : ∀ a, mat a = ∑ τ, krW sp (M₀ a τ) (Bt a τ)) (offL : A → List (Option (Fin 2)))
    {χ : POcc e → List (ZMod 2)} (Xd : QXPathData nb e offL T χ) (cs : List (Fin 2))
    (hvan : ∀ τ : POcc e → Fin 2, (∀ t : XPath nb e offL → Fin 2, AdmTwist Xd.closed t →
      τ ≠ fun k => t (xPathOf nb e offL k) + occShift e cs k) →
      PExpr.valueT (strandDim (d := sd) sc) M₀ e τ () () = 0)
    (LP : QLocalPhase ι Bt)
    (hrows : ∀ a o i, LP.rows a o i ↔ ∀ r ∈ T.rowsT a, listDot r.1 (localBits nb bx a o i) = boolToF2 r.2)
    (hatt : ∀ a o i, LP.att a o i = listDot (T.attT a) (localBits nb bx a o i))
    (hphase : ∀ a o i, LP.phase a o i = polyVal (T.const a) (T.lin a) (T.quad a) (localBits nb bx a o i))
    (hR : AtomForm par sc (fun aw => ∑ τ, qWeight ι aw.2 τ • M₀ aw.1 τ) (qAtomProg atomQ inst codeLetter Tab))
    (hH : ∀ a (c : Fin 4), ∀ tb ∈ atomQ a,
      MoveHomog par (codeMove Tab (qCodeInst inst codeLetter [c] (tb.1, (tb.2, 0)))))
    {Oc : Type} (ocOf : A → Oc) (tab2 : Oc × Fin 2 → QLocal) (htab : QShiftAgrees ocOf T tab2 (attEffRow T) LP.κ)
    (hκ : ∀ k, localKappa (tab2 (ocOf (PExpr.atomOf e k), occShift e cs k)) = κShift T LP.κ cs χ k) :
    (show L.K from ((qBitOfSystem L.toValueCodecPresentation ι).run
        (qSysOf tab2 (skelShift cs (qSkelOf nb ocOf e)))).1) *
      fourthPhase ι (shiftPhaseExp cs ((qBitOfSystem L.toValueCodecPresentation ι).run
        (qSysOf tab2 (skelShift cs (qSkelOf nb ocOf e)))).2) *
        (strandValueProgram L par Tab).run ((qLayerEntries shiftE atomQ (PExpr.layers sc e) 0).map
          (qCodeInst inst codeLetter (shiftCodes cs ((qBitOfSystem L.toValueCodecPresentation ι).run
            (qSysOf tab2 (skelShift cs (qSkelOf nb ocOf e)))).2))) =
      PExpr.value dim mat e () () := by
  set s := qSysOf tab2 (skelShift cs (qSkelOf nb ocOf e)) with hs
  set H : QPrintsG nb e (effTable T) (qGlobalPhaseShift nb e cs T LP.κ) (κShift T LP.κ cs χ) s :=
    qSysPrintsShift (nb := nb) (cs := cs) (T := T) htab (κShift T LP.κ cs χ) hκ with hH'
  have hlen : ((qBitOfSystem L.toValueCodecPresentation ι).run s).2.length = PExpr.occCount e := by
    erw [qBitOfSystem_run]
    rw [List.length_map]
    exact qSysOfShift_atts_length
  have hcode : ∀ k : POcc e, ((((qBitOfSystem L.toValueCodecPresentation ι).run s).2.getD (PExpr.occEquiv e k) 0 :
      Fin 4) : ZMod 4) = qPrintedCode L.toValueCodecPresentation ι H k :=
    getD_qBitOfSystem L.toValueCodecPresentation ι H (qSysPrintsShift_occ htab _ hκ)
  have hv := value_of_printShift_closed T cs (xPathOf nb e offL) Xd.h χ L.toValueCodecPresentation ι sp hι M₀ Bt
    mat hmat (xPathOf_surjective nb e offL) Xd.closed hvan LP hrows hatt hphase Xd.hquad Xd.hlen Xd.hh Xd.hshift
    Xd.hEff Xd.hker H
  rw [strandValue_qLayerEntries shiftE atomQ inst codeLetter sc L par Tab hcomp hshift _ _ hR hH e]
  refine Eq.trans ?_ hv.symm
  congr 2
  · congr 1
    rw [shiftPhaseExp, sum_mapIdx_eq]
    refine Fintype.sum_equiv ((finCongr hlen).trans (PExpr.occEquiv e).symm) _ _ fun j => ?_
    have hk : ((PExpr.occEquiv e ((PExpr.occEquiv e).symm (finCongr hlen j)) : Fin _) : ℕ) = j := by simp
    rw [Equiv.trans_apply, ← hcode, occShift, hk]
    congr 1
    exact ZMod.natCast_zmod_val (n := 4) _
  · refine congrArg (PExpr.retag e) (funext fun k => ?_)
    rw [shiftCodes, getD_mapIdx' _ _ _ (by rw [hlen]; exact (PExpr.occEquiv e k).isLt) 0, ← hcode]
    simp only [shiftF, shiftK, occShift]
    by_cases h : cs.getD (PExpr.occEquiv e k) 0 = 1 <;> simp only [h, ite_true, ite_false] <;> rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord
