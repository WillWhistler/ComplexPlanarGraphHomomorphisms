module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsOffC
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCupCells

/-!
# The closed paths at the sectors read off the configurations with the cups read off the configurations

Lemma 17.27 (a relaxed cup bends a reference), Lemma 17.27 (Clifford summands), Lemma 17.26.

With the cups of the bit tables read off the configurations and the outer labels of their codes (`bitCellC`), the
table of every code is the table of the cells with the cups fixed at the configuration and the outer labels of that
code, so it has the laws of the tables of the codes (`qTabLaw_atomsCC`), and an expression over codes has the data of
its closed paths at these cells (`qXdCodesCC`, `qXdCodesCC_open`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace Ribbon

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  [NeZero T.letters] {G : Type} [CommGroup G] [DecidableEq G] {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (nb : Fin T.letters → ℕ) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (δcup : Fin T.letters → ℕ → Fin 2)
  (εC : ∀ k : Fin (withReaders T.signature).coupons, Config D → J₀ → J₀ → SecAtom ρ (k, qNoRefs))

variable (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  (hE : nb (ρ.letter .even) = 1) (hO : ∀ o, nb (ρ.letter (.odd o)) = 1)
  (hLn : ∀ r b, nb (ρ.letter (.line r b)) = 0)

variable
  (acc : ∀ k : Fin (withReaders T.signature).coupons, Config D → Path J₀ ((withReaders T.signature).input k) → Prop)
  (cupTC : Fin T.letters → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (pinC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Option (Fin 2))
  (Pk : Fin (withReaders T.signature).coupons → Prop)
  (μ : Fin T.letters → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
  {A : Type} {inp out : A → List (Fin T.letters)} (e : PExpr A inp out [] [])
  (ocOf : A → QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))
  (hwo : ∀ a, out a = qOutQ ρ (ocOf a)) (hwi : ∀ a, inp a = qInpQ ρ (ocOf a))
  (offL : A → List (Option (Fin 2))) (pinL : A → Option (Fin 2)) (x : J₀) (z : List (Fin D) × List (Fin D))
  (hoffL : ∀ a, offL a = qCellAt (tagSteps tagTr) (codeTrOf lineR)
    (offCellC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC) x z (ocOf a))
  (hpinL : ∀ a, pinL a = qCellAt (tagSteps tagTr) (codeTrOf lineR) (pinCell tagTr lineR pinC) x z (ocOf a))


include hwo hwi hoffL hpinL in
/-- **The laws of the tables of the atoms of an expression over codes** at the cells with the cups read off the
configurations, from the laws of the cup cells at every configuration and outer labels (`hcupC`). -/
theorem qTabLaw_atomsCC
    (hfwd : ∀ k τ l d, QTabLaw nb (qXi ρ rS) ((withReaders T.signature).output k) ((withReaders T.signature).input k)
      (xMarks ρ nb ((withReaders T.signature).output k) ++ xMarks ρ nb ((withReaders T.signature).input k))
      (fwdC ρ rS nb roleOf hcoup uC εC offK k τ l d) (Pk k))
    (hcupC : ∀ a' τc l (v₀ v₁ : LabVal D (1 + 2 * N)), QTabLaw nb (qXi ρ rS) [qDualLetter ρ a', a'] []
      (xMarks ρ nb [qDualLetter ρ a', a'] ++ xMarks ρ nb []) (cupTC a' τc l v₀ v₁) False)
    (hpin : ∀ k τ l d, pinC k τ l d ≠ none ↔ Pk k) (a : A) :
    QTabLaw nb (qXi ρ rS) (out a) (inp a) (slotMarks offL a)
      (qTabQ (tagSteps tagTr) (codeTrOf lineR)
        (bitCellC ρ tagTr lineR nb (fwdC ρ rS nb roleOf hcoup uC εC offK) acc cupTC) x z (ocOf a))
      (pinL a ≠ none) :=
  qTabLaw_atomsC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC offK acc
    (fun a'' => cupTC a'' (refConfigL z (ocOf a).2.2).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z (ocOf a).2.2).2.1)
      ((refConfigL z (ocOf a).2.2).2.2.getD 0 labDflt) ((refConfigL z (ocOf a).2.2).2.2.getD 1 labDflt))
    pinC Pk ocOf hwo hwi offL pinL x z hoffL hpinL hfwd (fun a'' => hcupC a'' _ _ _ _) hpin a

/-- **The data of the closed paths of an expression over codes at the cells with the cups read off the
configurations** (Lemma 17.27, Clifford summands): the closed paths are those without an occurrence fixing the twist. -/
def qXdCodesCC
    (hfwd : ∀ k τ l d, QTabLaw nb (qXi ρ rS) ((withReaders T.signature).output k) ((withReaders T.signature).input k)
      (xMarks ρ nb ((withReaders T.signature).output k) ++ xMarks ρ nb ((withReaders T.signature).input k))
      (fwdC ρ rS nb roleOf hcoup uC εC offK k τ l d) (Pk k))
    (hcupC : ∀ a' τc l (v₀ v₁ : LabVal D (1 + 2 * N)), QTabLaw nb (qXi ρ rS) [qDualLetter ρ a', a'] []
      (xMarks ρ nb [qDualLetter ρ a', a'] ++ xMarks ρ nb []) (cupTC a' τc l v₀ v₁) False)
    (hpin : ∀ k τ l d, pinC k τ l d ≠ none ↔ Pk k) :
    QXPathData nb e offL
      (qBitTableOf (qTabQ (tagSteps tagTr) (codeTrOf lineR)
        (bitCellC ρ tagTr lineR nb (fwdC ρ rS nb roleOf hcoup uC εC offK) acc cupTC) x z) ocOf)
      (fun k => qChiK ρ nb (ocOf (PExpr.atomOf e k)).1 (ocOf (PExpr.atomOf e k)).2.1) :=
  qXPathDataOfLaws μ nb bx (qXi ρ rS) e offL _ ocOf (fun a => pinL a ≠ none)
    (qTabLaw_atomsCC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC offK acc cupTC pinC Pk ocOf hwo hwi offL pinL x z
      hoffL hpinL hfwd hcupC hpin)
    (hX_codesC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC e ocOf hwo hwi offL x z hoffL)
    (hlen_codesC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC e ocOf hwo hwi offL x z hoffL) _
    (hχ_codesC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC e ocOf hwo hwi offL x z hoffL)

/-- **A path of an expression over codes that is not closed has an occurrence fixing the twist**, at the cells with
the cups read off the configurations. -/
theorem qXdCodesCC_open
    (hfwd : ∀ k τ l d, QTabLaw nb (qXi ρ rS) ((withReaders T.signature).output k) ((withReaders T.signature).input k)
      (xMarks ρ nb ((withReaders T.signature).output k) ++ xMarks ρ nb ((withReaders T.signature).input k))
      (fwdC ρ rS nb roleOf hcoup uC εC offK k τ l d) (Pk k))
    (hcupC : ∀ a' τc l (v₀ v₁ : LabVal D (1 + 2 * N)), QTabLaw nb (qXi ρ rS) [qDualLetter ρ a', a'] []
      (xMarks ρ nb [qDualLetter ρ a', a'] ++ xMarks ρ nb []) (cupTC a' τc l v₀ v₁) False)
    (hpin : ∀ k τ l d, pinC k τ l d ≠ none ↔ Pk k) (p : XPath nb e offL)
    (hp : ¬ (qXdCodesCC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC offK acc cupTC pinC Pk μ bx e ocOf hwo hwi offL
      pinL x z hoffL hpinL hfwd hcupC hpin).closed p) :
    ∃ k f, xPathOf nb e offL k = p ∧ pinL (PExpr.atomOf e k) = some f :=
  qXPathDataOfLaws_open μ nb bx (qXi ρ rS) e offL _ ocOf pinL _ _ _ _ _ p hp

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
