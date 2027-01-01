module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsOffCells
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsConst

/-!
# The offsets and the closed paths at the sectors read off the configurations

Section 17 (at products), Lemma 17.27 (Clifford summands: the fixed changes of the sector), Lemma 17.26.

When the sector vector of every coupon is read off its configuration and its outer labels (`εC`), the offsets of the
sectors of a code are those of its shifted port laws at that vector (`offCellC`). They mark the slots of a code as the
offsets without sectors do (`slotMarks_offCellC`), so an expression over codes has the data of its closed paths at the
cells of the coupons at the sectors (`qXdCodesC`, `qXdCodesC_open`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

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

/-- **The offsets of a coupon at its bits and the sectors read off its configuration and its outer labels.** -/
def δKC (τ : Config D) (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N)) (k : Fin (withReaders T.signature).coupons)
    (u : Fin 2 × Fin 2) :
    Fin ((withReaders T.signature).output k).length ⊕ Fin ((withReaders T.signature).input k).length → Fin 2 :=
  δKR ρ rS roleOf hcoup (epsRaw (εC k τ l (endLabel2 tagTr lineR ((withReaders T.signature).input k).length l v₀ v₁)))
    k u

/-- **The cell of the offsets of the slots of a code at the sectors read off the configurations.** -/
def offCellC (b : Bool) (i : Fin ((withReaders T.signature).coupons + T.letters)) (τ : Config D) (l : J₀)
    (v₀ v₁ : LabVal D (1 + 2 * N)) : List (Option (Fin 2)) :=
  offCell ρ tagTr lineR nb (QIsX ρ) (δKC ρ rS tagTr lineR roleOf hcoup εC τ l v₀ v₁) uC δcup b i τ l v₀ v₁

/-- The slot marks of the offset cells at the sectors read off the configurations. -/
theorem slotMarks_offCellC (b : Bool) (i : Fin ((withReaders T.signature).coupons + T.letters)) (τ : Config D)
    (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N)) :
    (offCellC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC b i τ l v₀ v₁).map
      (fun o => if o.isSome then (1 : ZMod 2) else 0) = qChiK ρ nb b i :=
  slotMarks_offCell ρ nb tagTr lineR _ uC δcup b i τ l v₀ v₁

/-- The offset cells have one entry per slot. -/
theorem length_offCellC (b : Bool) (i : Fin ((withReaders T.signature).coupons + T.letters)) (τ : Config D)
    (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N)) :
    (offCellC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC b i τ l v₀ v₁).length =
      LabelProp.wordBits nb (qCodeWords ρ (b, i)).2 + LabelProp.wordBits nb (qCodeWords ρ (b, i)).1 :=
  length_offCell ρ nb tagTr lineR _ uC δcup b i τ l v₀ v₁

variable (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  (hE : nb (ρ.letter .even) = 1) (hO : ∀ o, nb (ρ.letter (.odd o)) = 1)
  (hLn : ∀ r b, nb (ρ.letter (.line r b)) = 0)

/-- **The cell of the phase table of a coupon at the sectors read off its configuration.** -/
abbrev fwdC (k : Fin (withReaders T.signature).coupons) (τ : Config D) (l d : J₀) : QLocal :=
  atomCellε ρ rS nb roleOf hcoup offK uC k τ l d (epsRaw (εC k τ l d))

include hE hO hLn in
/-- **The laws of the phase tables of the coupons at the sectors read off their configurations.** -/
theorem hfwd_fwdC (hnb : ∀ x, nb x = 0 ∨ nb x = 1) (k : Fin (withReaders T.signature).coupons) (τ : Config D)
    (l d : J₀) :
    QTabLaw nb (qXi ρ rS) ((withReaders T.signature).output k) ((withReaders T.signature).input k)
      (xMarks ρ nb ((withReaders T.signature).output k) ++ xMarks ρ nb ((withReaders T.signature).input k))
      (fwdC ρ rS nb roleOf hcoup uC εC offK k τ l d) (atomPin roleOf (fun _ => (0, 0)) (k, qNoRefs) ≠ none) :=
  hfwd_atomCellε ρ rS nb uC roleOf hcoup hE hO hLn hnb offK k τ l d _

variable
  (acc : ∀ k : Fin (withReaders T.signature).coupons, Config D → Path J₀ ((withReaders T.signature).input k) → Prop)
  (cupT : Fin T.letters → QLocal)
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

/-- The offsets at the output positions of a code at an exterior label and two tuples of tags. -/
def offSideO (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) : ℕ → Fin 2 :=
  if o.1 then (offPairCell tagTr lineR (δKC ρ rS tagTr lineR roleOf hcoup εC (refConfigL z o.2.2).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z o.2.2).2.1)
      ((refConfigL z o.2.2).2.2.getD 0 labDflt) ((refConfigL z o.2.2).2.2.getD 1 labDflt)) uC δcup o.2.1
      (refConfigL z o.2.2).1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z o.2.2).2.1)
      ((refConfigL z o.2.2).2.2.getD 0 labDflt) ((refConfigL z o.2.2).2.2.getD 1 labDflt)).2
  else (offPairCell tagTr lineR (δKC ρ rS tagTr lineR roleOf hcoup εC (refConfigL z o.2.2).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z o.2.2).2.1)
      ((refConfigL z o.2.2).2.2.getD 0 labDflt) ((refConfigL z o.2.2).2.2.getD 1 labDflt)) uC δcup o.2.1
      (refConfigL z o.2.2).1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z o.2.2).2.1)
      ((refConfigL z o.2.2).2.2.getD 0 labDflt) ((refConfigL z o.2.2).2.2.getD 1 labDflt)).1

/-- The offsets at the input positions of a code at an exterior label and two tuples of tags. -/
def offSideI (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) : ℕ → Fin 2 :=
  if o.1 then (offPairCell tagTr lineR (δKC ρ rS tagTr lineR roleOf hcoup εC (refConfigL z o.2.2).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z o.2.2).2.1)
      ((refConfigL z o.2.2).2.2.getD 0 labDflt) ((refConfigL z o.2.2).2.2.getD 1 labDflt)) uC δcup o.2.1
      (refConfigL z o.2.2).1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z o.2.2).2.1)
      ((refConfigL z o.2.2).2.2.getD 0 labDflt) ((refConfigL z o.2.2).2.2.getD 1 labDflt)).1
  else (offPairCell tagTr lineR (δKC ρ rS tagTr lineR roleOf hcoup εC (refConfigL z o.2.2).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z o.2.2).2.1)
      ((refConfigL z o.2.2).2.2.getD 0 labDflt) ((refConfigL z o.2.2).2.2.getD 1 labDflt)) uC δcup o.2.1
      (refConfigL z o.2.2).1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z o.2.2).2.1)
      ((refConfigL z o.2.2).2.2.getD 0 labDflt) ((refConfigL z o.2.2).2.2.getD 1 labDflt)).2

include hwo hwi hoffL in
/-- No slot is both unflagged and flagged among the occurrence slots. -/
theorem hX_codesC :
    ∀ k k' v f, (v, none) ∈ occSlots nb e offL k → (v, some f) ∉ occSlots nb e offL k' := by
  have hO : offL = fun a => wordOff nb (QIsX ρ) (out a)
      (offSideO ρ rS tagTr lineR roleOf hcoup uC δcup εC x z (ocOf a)) ++
      wordOff nb (QIsX ρ) (inp a) (offSideI ρ rS tagTr lineR roleOf hcoup uC δcup εC x z (ocOf a)) := by
    funext a
    rw [hoffL, hwo, hwi]
    unfold offSideO offSideI
    rfl
  rw [hO]
  exact occSlots_consistent nb (QIsX ρ) e _ _

include hwo hwi hoffL in
/-- Each occurrence has as many port locations as offsets. -/
theorem hlen_codesC : ∀ k, (portLocs nb e k).length = (offL (PExpr.atomOf e k)).length := fun k => by
  rw [length_portLocs, hoffL, hwo, hwi]
  exact (length_offCellC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC _ _ _ _ _ _).symm

include hwo hwi hoffL in
/-- The marks of each occurrence are its slot marks. -/
theorem hχ_codesC : ∀ k, qChiK ρ nb (ocOf (PExpr.atomOf e k)).1 (ocOf (PExpr.atomOf e k)).2.1 =
    slotMarks offL (PExpr.atomOf e k) := fun k => by
  unfold slotMarks
  rw [hoffL]
  exact (slotMarks_offCellC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC _ _ _ _ _ _).symm

include hwo hwi hoffL hpinL in
/-- The tables of the atoms satisfy the table law at the sectors read off the configurations. -/
theorem qTabLaw_atomsC
    (hfwd : ∀ k τ l d, QTabLaw nb (qXi ρ rS) ((withReaders T.signature).output k) ((withReaders T.signature).input k)
      (xMarks ρ nb ((withReaders T.signature).output k) ++ xMarks ρ nb ((withReaders T.signature).input k))
      (fwdC ρ rS nb roleOf hcoup uC εC offK k τ l d) (Pk k))
    (hcup : ∀ a', QTabLaw nb (qXi ρ rS) [qDualLetter ρ a', a'] []
      (xMarks ρ nb [qDualLetter ρ a', a'] ++ xMarks ρ nb []) (cupT a') False)
    (hpin : ∀ k τ l d, pinC k τ l d ≠ none ↔ Pk k) (a : A) :
    QTabLaw nb (qXi ρ rS) (out a) (inp a) (slotMarks offL a)
      (qTabQ (tagSteps tagTr) (codeTrOf lineR)
        (bitCell ρ tagTr lineR nb (fwdC ρ rS nb roleOf hcoup uC εC offK) acc cupT) x z (ocOf a))
      (pinL a ≠ none) := by
  have h := qTabLaw_code ρ rS nb tagTr lineR (fwdC ρ rS nb roleOf hcoup uC εC offK) acc cupT
    (fun _ _ _ => 0) uC δcup pinC Pk hfwd hcup hpin x z (ocOf a)
  have hm : slotMarks (qCellAt (tagSteps tagTr) (codeTrOf lineR)
      (offCell ρ tagTr lineR nb (QIsX ρ) (fun _ _ _ => 0) uC δcup) x z) (ocOf a) = slotMarks offL a := by
    unfold slotMarks
    rw [hoffL]
    obtain ⟨bf, i, rs⟩ := ocOf a
    exact (slotMarks_offCell ρ nb tagTr lineR _ uC δcup _ _ _ _ _ _).trans
      (slotMarks_offCellC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC _ _ _ _ _ _).symm
  rw [hm, ← hwo, ← hwi, ← hpinL] at h
  exact h

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
