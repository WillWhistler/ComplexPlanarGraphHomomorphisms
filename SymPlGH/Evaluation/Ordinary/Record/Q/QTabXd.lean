module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QTabRoles
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPinCodes
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSlotLetters

/-!
# The data of the closed paths of an expression of codes

See Lemma 17.27.

The slots of a word carrying offsets exactly at its letters of type `X` are marked by the marks of type `X` of the word
(`slotMarks_wordOff`), so the offset cell of a code marks its slots by `qChiK` (`slotMarks_offCell`). With the laws of
the tables of the coupons and of the cups, every code has the laws of `QTabLaw` at the cell of the bit tables, pinned
exactly where its pin cell fixes the twist (`qTabLaw_code`). For an expression over codes the closed paths are those
without a pinned occurrence; they carry the data of the closed paths (`qXdCodes`), and every other path has an
occurrence fixing the twist (`qXdCodes_open`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace LabelProp

variable {n : ℕ} (nb : Fin n → ℕ)

/-- **The marks of the slots of the offsets of the positions of a word.** -/
theorem slotMarks_offW (f : ℕ → Option (Fin 2)) (g : ℕ → Fin 2) (hfg : ∀ j, (f j).isSome ↔ g j = 1) :
    ∀ (w : List (Fin n)) (k : ℕ),
      (offW nb f w k).map (fun o => if o.isSome then (1 : ZMod 2) else 0) = coefZ nb g w k
  | [], _ => rfl
  | x :: w, k => by
    simp only [offW, coefZ, coefW, List.map_append, List.map_replicate]
    rw [slotMarks_offW f g hfg w (k + 1)]
    congr 1
    by_cases h : g k = 1
    · simp [h, (hfg k).2 h, SymPlGH.Core.boolToF2]
    · have h' : (f k).isSome = false := by
        rcases hf : (f k).isSome with _ | _
        · rfl
        · exact absurd ((hfg k).1 hf) h
      simp [h, h', SymPlGH.Core.boolToF2]

/-- The offsets of a word have one entry per bit. -/
theorem length_offW (f : ℕ → Option (Fin 2)) : ∀ (w : List (Fin n)) (k : ℕ),
    (offW nb f w k).length = wordBits nb w
  | [], _ => rfl
  | x :: w, k => by simp [offW, wordBits, length_offW f w (k + 1)]

end LabelProp

namespace Ribbon

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)] (nb : Fin T.letters → ℕ)

/-- **The slots of a word with offsets at its letters of type `X`** are marked by its marks of type `X`. -/
theorem slotMarks_wordOff (w : List (Fin T.letters)) (δ : ℕ → Fin 2) :
    (wordOff nb (QIsX ρ) w δ).map (fun o => if o.isSome then (1 : ZMod 2) else 0) = xMarks ρ nb w := by
  unfold wordOff xMarks
  refine slotMarks_offW nb _ _ (fun j => ?_) w 0
  unfold xOff qXf
  split_ifs <;> simp

/-- The word offsets have one entry per bit. -/
theorem length_wordOff (w : List (Fin T.letters)) (δ : ℕ → Fin 2) :
    (wordOff nb (QIsX ρ) w δ).length = LabelProp.wordBits nb w :=
  length_offW nb _ w 0

variable [NeZero T.letters]

/-- **The marks of a code**: the marks of type `X` of its output and its input word. -/
def qChiK (b : Bool) (i : Fin ((withReaders T.signature).coupons + T.letters)) : List (ZMod 2) :=
  xMarks ρ nb (qCodeWords ρ (b, i)).2 ++ xMarks ρ nb (qCodeWords ρ (b, i)).1

/-- The table law is invariant under equivalent propositions. -/
theorem QTabLaw_congrP {n : ℕ} {nb' : Fin n → ℕ} {ξ : Fin n → ZMod 2} {wo wi : List (Fin n)} {m : List (ZMod 2)}
    {t : QLocal} {P P' : Prop} (h : QTabLaw nb' ξ wo wi m t P) (hP : P ↔ P') : QTabLaw nb' ξ wo wi m t P' :=
  propext hP ▸ h

variable {G : Type} [CommGroup G] [DecidableEq G] {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (fwd : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → QLocal)
  (acc : ∀ k : Fin (withReaders T.signature).coupons, Config D → Path J₀ ((withReaders T.signature).input k) → Prop)
  (cupT : Fin T.letters → QLocal)
  (δK : ∀ k : Fin (withReaders T.signature).coupons, Fin 2 × Fin 2 →
    Fin ((withReaders T.signature).output k).length ⊕ Fin ((withReaders T.signature).input k).length → Fin 2)
  (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (δcup : Fin T.letters → ℕ → Fin 2)
  (pinC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Option (Fin 2))
  (Pk : Fin (withReaders T.signature).coupons → Prop)

/-- The slot marks of an offset cell are the marks `qChiK ρ nb b i`. -/
theorem slotMarks_offCell (b : Bool) (i : Fin ((withReaders T.signature).coupons + T.letters)) (τ : Config D)
    (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N)) :
    (offCell ρ tagTr lineR nb (QIsX ρ) δK uC δcup b i τ l v₀ v₁).map
      (fun o => if o.isSome then (1 : ZMod 2) else 0) = qChiK ρ nb b i := by
  rw [offCell, List.map_append, slotMarks_wordOff, slotMarks_wordOff]
  rfl

/-- An offset cell has one entry per slot. -/
theorem length_offCell (b : Bool) (i : Fin ((withReaders T.signature).coupons + T.letters)) (τ : Config D)
    (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N)) :
    (offCell ρ tagTr lineR nb (QIsX ρ) δK uC δcup b i τ l v₀ v₁).length =
      LabelProp.wordBits nb (qCodeWords ρ (b, i)).2 + LabelProp.wordBits nb (qCodeWords ρ (b, i)).1 := by
  rw [offCell, List.length_append, length_wordOff, length_wordOff]

/-- **The laws of the table of a code** at the cell of the bit tables, at the marks of the slots of its offset cell,
pinned exactly where its pin cell fixes the twist. -/
theorem qTabLaw_code
    (hfwd : ∀ k τ l d, QTabLaw nb (qXi ρ rS) ((withReaders T.signature).output k) ((withReaders T.signature).input k)
      (xMarks ρ nb ((withReaders T.signature).output k) ++ xMarks ρ nb ((withReaders T.signature).input k))
      (fwd k τ l d) (Pk k))
    (hcup : ∀ a', QTabLaw nb (qXi ρ rS) [qDualLetter ρ a', a'] []
      (xMarks ρ nb [qDualLetter ρ a', a'] ++ xMarks ρ nb []) (cupT a') False)
    (hpin : ∀ k τ l d, pinC k τ l d ≠ none ↔ Pk k) (x : J₀) (z : List (Fin D) × List (Fin D))
    (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :
    QTabLaw nb (qXi ρ rS) (qOutQ ρ o) (qInpQ ρ o)
      (slotMarks (qCellAt (tagSteps tagTr) (codeTrOf lineR) (offCell ρ tagTr lineR nb (QIsX ρ) δK uC δcup) x z) o)
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) (bitCell ρ tagTr lineR nb fwd acc cupT) x z o)
      (qCellAt (tagSteps tagTr) (codeTrOf lineR) (pinCell tagTr lineR pinC) x z o ≠ none) := by
  obtain ⟨bf, i, rs⟩ := o
  let Pc : Fin ((withReaders T.signature).coupons + T.letters) → Prop :=
    Fin.addCases (motive := fun _ => Prop) Pk (fun _ => False)
  have hF : ∀ k τ l d, QTabLaw nb (qXi ρ rS) ((withReaders T.signature).output k)
      ((withReaders T.signature).input k)
      (xMarks ρ nb ((withReaders T.signature).output k) ++ xMarks ρ nb ((withReaders T.signature).input k))
      (fwd k τ l d) (Pc (Fin.castAdd T.letters k)) := fun k τ l d => by
    simp only [Pc, Fin.addCases_left]
    exact hfwd k τ l d
  have hC : ∀ a', QTabLaw nb (qXi ρ rS) [qDualLetter ρ a', a'] []
      (xMarks ρ nb [qDualLetter ρ a', a'] ++ xMarks ρ nb []) (cupT a') (Pc (Fin.natAdd _ a')) := fun a' => by
    simp only [Pc, Fin.addCases_right]
    exact hcup a'
  have h := qTabLaw_bitCell ρ rS nb tagTr lineR fwd acc cupT Pc hF hC bf i
    (refConfigL z rs).1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z rs).2.1)
    ((refConfigL z rs).2.2.getD 0 labDflt) ((refConfigL z rs).2.2.getD 1 labDflt)
  have hm : slotMarks (qCellAt (tagSteps tagTr) (codeTrOf lineR) (offCell ρ tagTr lineR nb (QIsX ρ) δK uC δcup) x z)
      (bf, i, rs) = qChiK ρ nb bf i := slotMarks_offCell ρ nb tagTr lineR δK uC δcup _ _ _ _ _ _
  rw [hm]
  refine QTabLaw_congrP h ?_
  show Pc i ↔ pinCell tagTr lineR pinC bf i _ _ _ _ ≠ none
  induction i using Fin.addCases with
  | left k =>
    simp only [Pc, Fin.addCases_left, pinCell]
    exact (hpin _ _ _ _).symm
  | right a' =>
    simp only [Pc, Fin.addCases_right, pinCell, ne_eq, not_true_eq_false]

variable (μ : Fin T.letters → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
  {A : Type} {inp out : A → List (Fin T.letters)} (e : PExpr A inp out [] [])
  (ocOf : A → QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))
  (hwo : ∀ a, out a = qOutQ ρ (ocOf a)) (hwi : ∀ a, inp a = qInpQ ρ (ocOf a))
  (offL : A → List (Option (Fin 2))) (pinL : A → Option (Fin 2)) (x : J₀) (z : List (Fin D) × List (Fin D))
  (hoffL : ∀ a, offL a = qCellAt (tagSteps tagTr) (codeTrOf lineR) (offCell ρ tagTr lineR nb (QIsX ρ) δK uC δcup) x z
    (ocOf a))
  (hpinL : ∀ a, pinL a = qCellAt (tagSteps tagTr) (codeTrOf lineR) (pinCell tagTr lineR pinC) x z (ocOf a))

section Split

variable (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)

/-- **Whether an atom fixes the twist does not depend on its edge bits.** -/
theorem atomPin_none_iff (uE uE' : RefAtom (withReaders T.signature) → Fin 2 × Fin 2)
    (k : Fin (withReaders T.signature).coupons) (r r' : TagRefs) :
    atomPin roleOf uE (k, r) = none ↔ atomPin roleOf uE' (k, r') = none := by
  induction k using Fin.addCases with
  | left c =>
    unfold atomPin
    rw [Fin.addCases_left, Fin.addCases_left]
    generalize roleOf c = k'
    cases k' <;> simp
  | right a =>
    unfold atomPin
    rw [Fin.addCases_right, Fin.addCases_right]

variable (hE : nb (ρ.letter .even) = 1) (hO : ∀ o, nb (ρ.letter (.odd o)) = 1)
  (hLn : ∀ r b, nb (ρ.letter (.line r b)) = 0)

end Split

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
