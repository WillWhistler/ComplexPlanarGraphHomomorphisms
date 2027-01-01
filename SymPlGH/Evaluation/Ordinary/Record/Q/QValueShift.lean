module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QValueLink
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEntryShift
public import SymPlGH.Evaluation.Ordinary.Record.Q.QShiftSolve

/-!
# The Q value at an exterior label with the offsets of the paths

See Lemma 17.27.

The bit computation with offsets (`qBitShiftRun`): solve the equations of a potential of the offsets of the sector slots
and the fixed twists of printed bit data; without a solution return zero; with offsets `cs` print the bit system of the
bit data with offsets at the local tables of the offset codes, run the bit program, and return its phase times the
fixed root of the codes of the offset occurrences, with the codes negated there. The matrix parts of an atom fixing its
twist vanish at the other twist (`PinLaw`). A wire assignment of nonzero weight has twists forming a potential with the
fixed twists (`pot_pin_of_wireWtT`), so at a potential with the fixed twists the matrix parts vanish off the twists
that are zero on the open paths, when every open path carries an occurrence fixing its twist
(`valueT_eq_zero_of_pot_pin`, Records: "propagate the fixed endpoint twist"), and without such a potential they vanish
(`value_eq_zero_of_noPot`). When a bit program computes the bit computation at tables agreeing with the bit table at
its effective attachment rows with the fixed exponents of the substitution `c = c' + t`, and the closed paths carry
their data (`QXPathData`), the Q value of the template of a closed expression at an exterior label is the value of the
expression at the Q coordinates (`qValueL_of_skelShift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement SymPlGH.Complexity.Structured
open SymPlGH.Complexity SymPlGH.Evaluation.Ordinary LabelProp Strand
open scoped BigOperators

/-- **The bit computation with offsets** at local tables of the offset codes. -/
def qBitShiftRun (L : ExactFieldPresentation) (ι : L.K) {Oc : Type} (offF : Oc → List (Option (Fin 2)))
    (pinF : Oc → Option (Fin 2)) (tab2 : Oc × Fin 2 → QLocal) (sk : QSkel Oc) : L.K × List (Fin 4) :=
  match potSolve offF pinF sk with
  | none => (0, [])
  | some cs => ((show L.K from
      ((qBitOfSystem L.toValueCodecPresentation ι).run (qSysOf tab2 (skelShift cs sk))).1) *
      fourthPhase ι (shiftPhaseExp cs
        ((qBitOfSystem L.toValueCodecPresentation ι).run (qSysOf tab2 (skelShift cs sk))).2),
      shiftCodes cs ((qBitOfSystem L.toValueCodecPresentation ι).run (qSysOf tab2 (skelShift cs sk))).2)

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)}

/-- Nonzero occurrence values satisfy the property of their factors. -/
theorem occVal_ne_zero_prop {K : Type} [Zero K] {dS : Fin n → ℕ}
    (F : ∀ a, WordIdx dS (out a) → WordIdx dS (inp a) → K) (P : A → Prop) (hF : ∀ a o i, F a o i ≠ 0 → P a) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (k : POcc e) (x : PWires dS e) (o : WordIdx dS v)
      (i : WordIdx dS u), PExpr.occVal dS F e k x o i ≠ 0 → P (PExpr.atomOf e k)
  | _, _, .atom a, _, _, o, i, h => hF a o i h
  | _, _, .id _, k, _, _, _, _ => (k : Empty).elim
  | _, _, .comp f g, k, x, o, i, h => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · exact occVal_ne_zero_prop F P hF f k x.1 x.2.1 i h
    · exact occVal_ne_zero_prop F P hF g k x.2.2 o x.2.1 h
  | _, _, .tensor f g, k, x, o, i, h => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · exact occVal_ne_zero_prop F P hF f k x.1 _ _ h
    · exact occVal_ne_zero_prop F P hF g k x.2 _ _ h

section Pins

variable {K : Type} [CommRing K] [Nontrivial K] {nb : Fin n → ℕ} {dS : Fin n → ℕ}
  (rd : ∀ x, Fin (dS x) → Fin (nb x) → Fin 2) (offL : A → List (Option (Fin 2))) (pinL : A → Option (Fin 2))
  (M₀ : ∀ a, Fin 2 → Matrix (WordIdx dS (out a)) (WordIdx dS (inp a)) K)

/-- **The fixed twists of the atoms**: the matrix part of an atom fixing the twist `f` vanishes at the other twist
(Section 17). -/
def PinLaw : Prop := ∀ a τ o i, M₀ a τ o i ≠ 0 → ∀ f, pinL a = some f → τ = f

variable {rd offL pinL M₀}

/-- **The twists of a wire assignment of nonzero weight are a potential with the fixed twists.** -/
theorem pot_pin_of_wireWtT (hlaw : SecLaw nb rd offL M₀) (hpl : PinLaw pinL M₀) (e : PExpr A inp out [] [])
    (τ : POcc e → Fin 2) (x : PWires dS e) (hx : PExpr.wireWtT dS M₀ e τ x () () ≠ 0) :
    XPot nb e offL τ ∧ ∀ k f, pinL (PExpr.atomOf e k) = some f → τ k = f := by
  refine ⟨xPot_of_wireWtT M₀ hlaw τ x hx, fun k f hf => ?_⟩
  rw [wireWtT_eq_prod] at hx
  have hk : PExpr.occVal dS (fun a o i => M₀ a (τ k) o i) e k x () () ≠ 0 := fun h0 =>
    hx (by rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero])
  exact occVal_ne_zero_prop _ (fun a => ∀ f, pinL a = some f → τ k = f)
    (fun a o i h f hf => hpl a (τ k) o i h f hf) e k x () () hk f hf

open Classical in
/-- **The matrix parts vanish off the admissible twists** at a potential with the fixed twists (Lemma 17.27, Clifford
summands), when every open path carries an occurrence fixing its twist. -/
theorem valueT_eq_zero_of_pot_pin (hlaw : SecLaw nb rd offL M₀) (hpl : PinLaw pinL M₀) (e : PExpr A inp out [] [])
    (closed : XPath nb e offL → Prop)
    (hopen : ∀ p, ¬ closed p → ∃ k f, xPathOf nb e offL k = p ∧ pinL (PExpr.atomOf e k) = some f)
    {c : POcc e → Fin 2} (hc : XPot nb e offL c) (hcp : ∀ k f, pinL (PExpr.atomOf e k) = some f → c k = f)
    (τ : POcc e → Fin 2)
    (hτ : ∀ t : XPath nb e offL → Fin 2, AdmTwist closed t → τ ≠ fun k => t (xPathOf nb e offL k) + c k) :
    PExpr.valueT dS M₀ e τ () () = 0 := by
  rw [valueT_eq_sum_wireWtT]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_contra hx
  obtain ⟨hτp, hτpin⟩ := pot_pin_of_wireWtT hlaw hpl e τ x hx
  have hd := xPot_add_const hτp hc
  let t : XPath nb e offL → Fin 2 := Quotient.lift (fun k => τ k + c k) fun k k' h => hd k k' h
  have htk : ∀ k, t (xPathOf nb e offL k) = τ k + c k := fun _ => rfl
  have h2 : ∀ a b : Fin 2, a = a + b + b := by decide
  refine hτ t (fun p hp => ?_) (funext fun k => by rw [htk]; exact h2 _ _)
  obtain ⟨k, f, rfl, hf⟩ := hopen p hp
  rw [htk, hτpin k f hf, hcp k f hf]
  have h3 : ∀ g : Fin 2, g + g = 0 := by decide
  exact h3 f

/-- **Without a potential with the fixed twists the matrix parts vanish at every twist.** -/
theorem valueT_eq_zero_of_noPot_pin (hlaw : SecLaw nb rd offL M₀) (hpl : PinLaw pinL M₀) (e : PExpr A inp out [] [])
    (hno : ∀ c, XPot nb e offL c → ¬ ∀ k f, pinL (PExpr.atomOf e k) = some f → c k = f) (τ : POcc e → Fin 2) :
    PExpr.valueT dS M₀ e τ () () = 0 := by
  rw [valueT_eq_sum_wireWtT]
  exact Finset.sum_eq_zero fun x _ => by_contra fun hx =>
    let h := pot_pin_of_wireWtT hlaw hpl e τ x hx
    hno τ h.1 h.2

end Pins

/-- **Without a potential with the fixed twists the value vanishes** (Lemma 17.27, Clifford summands). -/
theorem value_eq_zero_of_noPot {K : Type} [CommRing K] [Nontrivial K] {nb : Fin n → ℕ} {dS μ dim : Fin n → ℕ}
    (rd : ∀ x, Fin (dS x) → Fin (nb x) → Fin 2) (offL : A → List (Option (Fin 2))) (pinL : A → Option (Fin 2))
    (sp : ∀ x, Fin (dim x) ≃ Fin (dS x) × Fin (μ x))
    (M₀ : ∀ a, Fin 2 → Matrix (WordIdx dS (out a)) (WordIdx dS (inp a)) K)
    (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K)
    (mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (hmat : ∀ a, mat a = ∑ τ, krW sp (M₀ a τ) (Bt a τ)) (e : PExpr A inp out [] [])
    (hlaw : SecLaw nb rd offL M₀) (hpl : PinLaw pinL M₀)
    (hno : ∀ c, XPot nb e offL c → ¬ ∀ k f, pinL (PExpr.atomOf e k) = some f → c k = f) :
    PExpr.value dim mat e () () = 0 := by
  have hm : mat = fun a => ∑ τ, krW sp (M₀ a τ) (Bt a τ) := funext hmat
  rw [hm, value_eq_sum_occ dim (fun a τ => krW sp (M₀ a τ) (Bt a τ)) e, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [valueT_kron sp _ M₀ Bt (fun _ _ => rfl) e τ]
  change PExpr.valueT dS M₀ e τ () () * PExpr.valueT μ Bt e τ () () = 0
  rw [valueT_eq_zero_of_noPot_pin hlaw hpl e hno τ, zero_mul]

section Link

variable (nb : Fin n → ℕ) {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K) {Oc : Type} (ob : BitEncoding Oc)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (sc : Fin n → ℕ) (atomQ : A → List (RefEntryL m R nA nC × Bool)) (ocOf : A → Oc) (ι : L.K)
  (offF : Fin nJ × (List (Fin D) × List (Fin D)) → Oc → List (Option (Fin 2)))
  (pinF : Fin nJ × (List (Fin D) × List (Fin D)) → Oc → Option (Fin 2))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QSkel Oc) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (qSkelBits ob))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (tabQ2 : Fin nJ → List (Fin D) × List (Fin D) → Oc × Fin 2 → QLocal)

open Classical in
/-- **The Q value of the template of a closed expression at an exterior label with the offsets of
the paths** (Lemma 17.27, Clifford summands): when the bit program computes the bit computation with
offsets at local tables of the
offset codes agreeing with the bit table at its effective attachment rows with the fixed exponents `κShift`, the
matrix parts satisfy the sector law with the offsets `offL` of the atoms read from the codes at the label and the tags
and vanish off the twists that are zero on the open paths at the potential of the solver, and the closed paths carry
their data, the Q value is the value of the expression at the Q coordinates. -/
theorem qValueL_of_skelShift
    (hbitP : ∀ j z sk, qBitL.run ((j, z), sk) =
      qBitShiftRun L ι (offF (j, z)) (pinF (j, z)) (tabQ2 j z) sk)
    (j : Fin nJ) (z : List (Fin D) × List (Fin D)) (e : PExpr A inp out [] []) (hι : ι ^ 2 = -1)
    {μ : Fin n → ℕ} {bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2)} {dim : Fin n → ℕ}
    (sp : ∀ x, Fin (dim x) ≃ Fin (strandDim (d := sd) sc x) × Fin (μ x))
    (M₀ : ∀ a, Fin 2 → Matrix (WordIdx (strandDim (d := sd) sc) (out a)) (WordIdx (strandDim (d := sd) sc) (inp a)) L.K)
    (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) L.K)
    (mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K)
    (hmat : ∀ a, mat a = ∑ τ, krW sp (M₀ a τ) (Bt a τ))
    (rd : ∀ x, Fin (strandDim (d := sd) sc x) → Fin (nb x) → Fin 2) (offL : A → List (Option (Fin 2)))
    (hoff : ∀ a, offF (j, z) (ocOf a) = offL a) (hlaw : SecLaw nb rd offL M₀) (pinL : A → Option (Fin 2))
    (hpin : ∀ a, pinF (j, z) (ocOf a) = pinL a) (hpl : PinLaw pinL M₀)
    {T : QBitTable A} (LP : QLocalPhase ι Bt)
    (hrows : ∀ a o i, LP.rows a o i ↔ ∀ r ∈ T.rowsT a, listDot r.1 (localBits nb bx a o i) = boolToF2 r.2)
    (hatt : ∀ a o i, LP.att a o i = listDot (T.attT a) (localBits nb bx a o i))
    (hphase : ∀ a o i, LP.phase a o i = polyVal (T.const a) (T.lin a) (T.quad a) (localBits nb bx a o i))
    {χ : POcc e → List (ZMod 2)} (Xd : QXPathData nb e offL T χ)
    (hopen : ∀ p, ¬ Xd.closed p → ∃ k f, xPathOf nb e offL k = p ∧ pinL (PExpr.atomOf e k) = some f)
    (hR : AtomForm par sc (fun aw => ∑ τ, qWeight ι aw.2 τ • M₀ aw.1 τ)
      (qAtomProg atomQ (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter Tab))
    (hH : ∀ a (c : Fin 4), ∀ tb ∈ atomQ a,
      MoveHomog par (codeMove Tab (qCodeInst (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter [c]
        (tb.1, (tb.2, 0)))))
    (htab : QShiftAgrees ocOf T (tabQ2 j z) (attEffRow T) LP.κ)
    (hκ : ∀ cs k, localKappa (tabQ2 j z (ocOf (PExpr.atomOf e k), occShift e cs k)) = κShift T LP.κ cs χ k) :
    qValueL codeLetter L par Tab (qSkelBits ob) tabP qBitL j z (qTemplateOf nb sc atomQ ocOf e) =
      PExpr.value dim mat e () () := by
  simp only [qValueL, qTemplateOf, hbitP, qInstantiateL_eq_qCodeInst]
  cases hsol : potSolve (offF (j, z)) (pinF (j, z)) (qSkelOf nb ocOf e) with
  | none =>
    simp only [qBitShiftRun, hsol, zero_mul]
    exact (value_eq_zero_of_noPot rd offL pinL sp M₀ Bt mat hmat e hlaw hpl
      (noPot_of_potSolve (offF (j, z)) (pinF (j, z)) hoff hpin hsol)).symm
  | some cs =>
    simp only [qBitShiftRun, hsol]
    exact qValue_layers_of_skelShift shiftRefL atomQ (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter sc L
      par Tab (fun a b x => shiftRefL_shiftRefL a b x) (fun k x => instantiateRefL_shiftRefL _ z k x) ι hι sp M₀ Bt
      mat hmat offL Xd cs (valueT_eq_zero_of_pot_pin hlaw hpl e Xd.closed hopen
        (xPot_of_potSolve (offF (j, z)) (pinF (j, z)) hoff hsol)
        (pin_of_potSolve (offF (j, z)) (pinF (j, z)) hpin hsol))
      LP hrows hatt hphase hR hH ocOf (tabQ2 j z) htab (hκ cs)

end Link

end SymPlGH.Evaluation.Ordinary.TypedRecord
