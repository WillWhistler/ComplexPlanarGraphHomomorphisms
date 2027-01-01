module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QShiftTables

/-!
# The local tables of the substitution `c = c' + t`

See Lemma 17.27.

At an offset code the bit program reads the local table of the substitution (`effLocal`): the rows of the table, its
effective attachment row (the attachment row plus the parity of the linear coefficients, `attEffLocal`), at the offset
`1` the constant plus the fixed exponent and the linear coefficients plus twice the attachment row, and the fixed
exponent of the substitution at the list `χ` of the ports of the paths (`effKappa`). These tables agree with the bit
table at its effective attachment rows (`qShiftAgrees_effTab`) and have the fixed exponents `κShift`
(`localKappa_effTab`). The data of the closed paths of a closed expression (`QXPathData`) bundle the hypotheses of the
value from the print (`value_of_printShift_closed`) on the paths of the shared sector slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-! ## The local tables -/

/-- **The effective attachment row of a local table**: the attachment row plus the parity of the linear
coefficients. -/
def attEffLocal (t : QLocal) : List Bool :=
  List.zipWith (fun b (l : Fin 4) => xor b (decide (l.val % 2 = 1))) t.2.1 t.2.2.2.1

/-- **The fixed exponent of the substitution** at an offset, for the list `χ` of the ports on the paths: the fixed
exponent at the offset plus the linear exponent at `χ` plus twice the attachment term at `χ`, plus twice it again at
the offset `1`. -/
def effKappa (χ : List (ZMod 2)) (t : QLocal) (c : Fin 2) : ZMod 4 :=
  shiftK c (localKappa t) + linSumZ t.2.2.2.1 χ + evenLift (listDot t.2.1 χ) +
    ((c.val : ℕ) : ZMod 4) * evenLift (listDot t.2.1 χ)

/-- **The local table of the substitution at an offset** (Lemma 17.27, Clifford summands): the rows, the effective
attachment row, at the offset `1` the constant plus the fixed exponent and the linear coefficients plus twice the
attachment row, the quadratic part, and the fixed exponent of the substitution. -/
def effLocal (χ : List (ZMod 2)) (t : QLocal) (c : Fin 2) : QLocal :=
  (t.1, attEffLocal t, if c = 1 then t.2.2.1 + t.2.2.2.2.2 else t.2.2.1,
    if c = 1 then addAtt t.2.2.2.1 t.2.1 else t.2.2.2.1, t.2.2.2.2.1, effKappa χ t c)

/-- **The local tables of the substitution at the offset codes.** -/
def effTab {Oc : Type} (χF : Oc → List (ZMod 2)) (tab : Oc → QLocal) (os : Oc × Fin 2) : QLocal :=
  effLocal (χF os.1) (tab os.1) os.2

/-- The exponent of the effective local table is the exponent of `t` plus `c` times the lifted
    attachment plus offset of `t`. -/
theorem localExp_effLocal (χ : List (ZMod 2)) (t : QLocal) (c : Fin 2) (y : List (ZMod 2)) :
    localExp (effLocal χ t c) y = localExp t y + ((c.val : ℕ) : ZMod 4) * (evenLift (localAtt t y) + localKappa t) := by
  by_cases h : c = 1
  · subst h
    have e1 : localExp (effLocal χ t 1) y = localExp (shiftLocal t) y := by
      simp [localExp, effLocal, shiftLocal]
    rw [e1, localExp_shiftLocal]
    simp
  · have h0 : c = 0 := by revert h; generalize c = c; revert c; decide
    subst h0
    simp [localExp, effLocal]

/-- The offset of the effective local table is `effKappa χ t c`. -/
theorem localKappa_effLocal (χ : List (ZMod 2)) (t : QLocal) (c : Fin 2) :
    localKappa (effLocal χ t c) = effKappa χ t c :=
  ZMod.natCast_zmod_val (n := 4) _

variable {n : ℕ} {nb : Fin n → ℕ} {A : Type} {inp out : A → List (Fin n)} {Oc : Type} {ocOf : A → Oc}
  {tab : Oc → QLocal} {T : QBitTable A} {κa : A → ZMod 4} (χF : Oc → List (ZMod 2))

/-- **The tables of the substitution agree with the bit table** at its effective attachment rows. -/
theorem qShiftAgrees_effTab (htab : QLocalAgrees tab ocOf T κa) :
    QShiftAgrees ocOf T (effTab χF tab) (attEffRow T) κa where
  rows a c := htab.rows a
  att a c := by
    show attEffLocal (tab (ocOf a)) = attEffRow T a
    rw [attEffLocal, attEffRow, htab.att, htab.lin]
  exp a c y := by
    rw [effTab, localExp_effLocal, localExp, localAtt, localKappa, htab.const, htab.lin, htab.quad, htab.att, htab.κ]

/-- **The tables of the substitution have the fixed exponents `κShift`** at the offsets of the occurrences, `χ` being
the lists of the codes. -/
theorem localKappa_effTab (htab : QLocalAgrees tab ocOf T κa) (e : PExpr A inp out [] []) (cs : List (Fin 2))
    (k : POcc e) :
    localKappa (effTab χF tab (ocOf (PExpr.atomOf e k), occShift e cs k)) =
      κShift T κa cs (fun k => χF (ocOf (PExpr.atomOf e k))) k := by
  rw [effTab, localKappa_effLocal, effKappa, κShift, localKappa, htab.κ, htab.lin, htab.att]

/-! ## The data of the closed paths -/

open Classical in
/-- **The data of the closed paths of a closed expression** (Lemma 17.27, Clifford summands, the substitution
`c = c' + t` on each closed path): the closed paths among the paths of the shared sector slots, a homogeneous shift of
the wire bits for every path that moves the port bits of every occurrence by the twist of its path times `χ` at the
admissible twists, the effective attachment rows the attachment rows plus the mixed term of the odd coefficients at
`χ`, no quadratic parts, and the kernel condition of the effective attachments on the closed paths. -/
structure QXPathData (nb : Fin n → ℕ) (e : PExpr A inp out [] []) (offL : A → List (Option (Fin 2)))
    (T : QBitTable A) (χ : POcc e → List (ZMod 2)) where
  closed : XPath nb e offL → Prop
  h : XPath nb e offL → WireBit nb e → ZMod 2
  hh : ∀ p, globalMap nb e T (h p) = 0
  hlen : ∀ k, (χ k).length = (portLocs nb e k).length
  hshift : ∀ k (t : XPath nb e offL → Fin 2), AdmTwist closed t →
    (portLocs nb e k).map (closedVal nb e (twistShift h t)) =
      (χ k).map fun c => (((t (xPathOf nb e offL k)).val : ℕ) : ZMod 2) * c
  hEff : ∀ k (y : List (ZMod 2)), y.length = (portLocs nb e k).length →
    listDot (attEffRow T (PExpr.atomOf e k)) y =
      listDot (T.attT (PExpr.atomOf e k)) y + oddDot (T.lin (PExpr.atomOf e k)) (χ k) y
  hquad : ∀ k, T.quad (PExpr.atomOf e k) = []
  hker : ∀ p, closed p → ∀ δ, globalMap nb e T δ = 0 →
    pathAtt (xPathOf nb e offL) (fun k => locForm nb e (attEffRow T (PExpr.atomOf e k)) (portLocs nb e k)) p δ = 0

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
