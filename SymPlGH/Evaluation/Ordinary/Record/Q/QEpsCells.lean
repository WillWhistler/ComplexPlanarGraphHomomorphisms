module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QTabXd
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsAtoms

/-!
# The cells of the bit tables at the sectors of the legs of `A`

Lemmas 17.27 and 17.26 (the tags and labels, hence the sectors of the legs of `A`, are fixed before the
bits are summed).

At fixed sectors `ε` of the legs of `A` of a word pair (`SecW`), the sign of rule 1 at a product of two letters `A` is
a linear phase: twice the sector of the first factor on the bit of the second (`epsLin`); the cup of `A`, the coproduct
of a unit, carries twice the sector of its letter leg on its bit (`cupCellε`). The cell of a coupon at a sequence of
sectors of its legs (`atomCellε`) is the phase table of its port laws at the sectors, read at the legs of its words
(`legOut`, `legIn`): the even shifts of the exponents keep the parities of the coefficients of the role, so the cells
have the laws of `QTabLaw` of the cells without sectors (`qTabLaw_roleE`, `qTabLaw_atomCellε`, `qTabLaw_cupCellε`).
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
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)] (nb : Fin T.letters → ℕ)

/-- **The sectors of the legs of `A` of a pair of words**: one bit for every leg of `A` of the output and the input
word, in order. -/
abbrev SecW (wo wi : List (Fin T.letters)) : Type := Fin ((wo ++ wi).count (ρ.letter .even)) → Fin 2

/-- The sector of the leg of `A` at a position of the output word, zero off the letters `A`. -/
def secOut (wo wi : List (Fin T.letters)) (ε : SecW ρ wo wi) (p : ℕ) : Fin 2 :=
  if h : p < wo.length ∧ wo[p]? = some (ρ.letter .even) then
    ε ⟨(wo.take p).count (ρ.letter .even), by
      have h1 : (wo.take p).count (ρ.letter .even) < (wo.take (p + 1)).count (ρ.letter .even) := by
        rw [List.take_add_one, List.count_append, h.2]
        simp
      have h2 : (wo.take (p + 1)).count (ρ.letter .even) ≤ (wo ++ wi).count (ρ.letter .even) := by
        rw [List.count_append]
        exact le_add_right ((List.take_sublist _ _).count_le _)
      omega⟩
  else 0

/-- **The even coefficients of the sectors**: twice the sector of the first output leg on the second output bit, at
two output letters `A` (the product of rule 1), and twice the sector of the second output leg on it at a cup of `A`. -/
def epsLin (prod : Bool) (wo wi : List (Fin T.letters)) (ε : SecW ρ wo wi) :
    Fin wo.length ⊕ Fin wi.length → Fin 2 :=
  Sum.elim (fun p => if p.val = 1 then (if prod then secOut ρ wo wi ε 0 else secOut ρ wo wi ε 1) else 0) (fun _ => 0)

/-- Adding an even element of `Fin 4` does not change the parity. -/
theorem par_add_even (l : Fin 4) (g : Fin 2) : (l + 2 * f4 g).val % 2 = l.val % 2 := par_add1 l g

/-- **The laws of a phase table with added even coefficients** are those of the phase table. -/
theorem qTabLaw_phaseLocal_addEven (wo wi : List (Fin T.letters)) (lin : Fin wo.length ⊕ Fin wi.length → Fin 4)
    (g : Fin wo.length ⊕ Fin wi.length → Fin 2) (ν : Fin 4) (att : Fin wo.length ⊕ Fin wi.length → Fin 2)
    (κ off : Fin 2) (lo : ℕ → Fin 2) (P : Prop)
    (hlo : ∀ j, j < wo.length → (posOut lin j).val % 2 = (lo j).val) (hli : ∀ j, (posIn lin j).val % 2 = 0)
    (hlx : ∀ j, j < wo.length → lo j = 1 → qXf (QIsX ρ) wo j = 1)
    (hB : ¬ P → BitId ρ rS nb wo wi att lo)
    (hbal : ¬ P → (xMarks ρ nb wo).sum = (xMarks ρ nb wi).sum) :
    QTabLaw nb (qXi ρ rS) wo wi (xMarks ρ nb wo ++ xMarks ρ nb wi)
      (phaseLocal nb wo wi (fun p => lin p + 2 * f4 (g p)) ν att κ off) P :=
  qTabLaw_phaseLocal ρ rS nb wo wi _ ν att κ off lo P
    (fun j hj => by
      have h := hlo j hj
      simp only [posOut, hj, ↓reduceDIte] at h ⊢
      rw [par_add_even]
      exact h)
    (fun j => by
      have h := hli j
      simp only [posIn] at h ⊢
      split_ifs at h ⊢ with hj
      · rw [par_add_even]
        exact h
      · rfl)
    hlx hB hbal

variable (hE : nb (ρ.letter .even) = 1) (hO : ∀ o, nb (ρ.letter (.odd o)) = 1)
  (hLn : ∀ r b, nb (ρ.letter (.line r b)) = 0)

/-- **The sectors of the legs at the output positions**: at a letter `xa` of the output word the sector of its leg, the
number of letters `xa` before it, `0` elsewhere. -/
def legOut {n : ℕ} (xa : Fin n) (wo : List (Fin n)) (r : ℕ → Fin 2) (m : ℕ) : Fin 2 :=
  if wo[m]? = some xa then r ((wo.take m).count xa) else 0

/-- **The sectors of the legs at the input positions**: their legs follow those of the output word. -/
def legIn {n : ℕ} (xa : Fin n) (wo wi : List (Fin n)) (r : ℕ → Fin 2) (m : ℕ) : Fin 2 :=
  if wi[m]? = some xa then r (wo.count xa + (wi.take m).count xa) else 0

/-- The output leg sign vanishes at outputs other than the letter `A`. -/
theorem legOut_of_ne {n : ℕ} (xa : Fin n) (wo : List (Fin n)) (r : ℕ → Fin 2) (m : ℕ) (hm : m < wo.length)
    (h : wo[m] ≠ xa) : legOut xa wo r m = 0 := by
  unfold legOut
  rw [List.getElem?_eq_getElem hm]
  simp [h]

/-- The input leg sign vanishes at inputs other than the letter `A`. -/
theorem legIn_of_ne {n : ℕ} (xa : Fin n) (wo wi : List (Fin n)) (r : ℕ → Fin 2) (m : ℕ) (hm : m < wi.length)
    (h : wi[m] ≠ xa) : legIn xa wo wi r m = 0 := by
  unfold legIn
  rw [List.getElem?_eq_getElem hm]
  simp [h]

/-- The parity of the pair linear part at an output. -/
theorem par_pairLin (wo wi : List (Fin T.letters)) (P Q : Bool) (e : Fin 4) (a b : Fin 2) (z : Bool) (m m' : ℕ)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (off : Fin 2) (j : ℕ) :
    (posOut (pairLin rS (QIsX ρ) wo wi P Q (e + 2 * f4 a + 2 * f4 b) z m m' δ off) j).val % 2 =
      (posOut (pairLin rS (QIsX ρ) wo wi P Q e z m m' (fun _ => 0) 0) j).val % 2 := by
  unfold pairLin posLin posOut
  split_ifs <;> simp only [Sum.elim_inl] <;> split_ifs <;> simp [par_add1]

/-- The parity of the pair linear part at an input. -/
theorem par_pairLin_in (wo wi : List (Fin T.letters)) (P Q : Bool) (e : Fin 4) (z : Bool) (m m' : ℕ)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (off : Fin 2) (j : ℕ) :
    (posIn (pairLin rS (QIsX ρ) wo wi P Q e z m m' δ off) j).val % 2 = 0 := by
  unfold pairLin posLin posIn
  split_ifs <;> rfl

/-- **The parities of the linear coefficients of a role at fixed sectors** at the output are `roleLo`. -/
theorem roleLinE_parOut (u : Fin 2 × Fin 2) (k : CompiledRole N W) (wo wi : List (Fin T.letters))
    (tO tI : ℕ → Fin 2) (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (off : Fin 2) (j : ℕ) (hj : j < wo.length) :
    (posOut (roleLinE ρ rS wo wi tO tI u k δ off) j).val % 2 = (roleLo k j).val := by
  have h0 := roleLin_parOut ρ rS u k wo wi (fun _ => 0) 0 j hj
  cases k <;> simp only [roleLinE, roleLin] at h0 ⊢ <;> try exact h0
  all_goals first
    | (rw [par_pairLin]; exact h0)
    | (simp only [prodLinE, posLin, posOut, hj, ↓reduceDIte, Sum.elim_inl]
       split_ifs <;> first | exact par_two _ | rfl)

/-- **The linear coefficients of a role at fixed sectors at the input are even.** -/
theorem roleLinE_parIn (u : Fin 2 × Fin 2) (k : CompiledRole N W) (wo wi : List (Fin T.letters))
    (tO tI : ℕ → Fin 2) (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (off : Fin 2) (j : ℕ) :
    (posIn (roleLinE ρ rS wo wi tO tI u k δ off) j).val % 2 = 0 := by
  cases k <;> simp only [roleLinE, pairLin, prodLinE, posLin, posIn] <;> split_ifs <;>
    first | rfl | (simp only [Sum.elim_inr]; split_ifs <;> first | exact par_two _ | rfl)

include hE hO hLn in
/-- **The laws of the phase table of a role at fixed sectors of the legs of `A`.** -/
theorem qTabLaw_roleE (u : Fin 2 × Fin 2) (k : CompiledRole N W) (wo wi : List (Fin T.letters))
    (hwo : wo = (k.output ρ.words).map ρ.letter) (hwi : wi = k.input.map ρ.letter) (tO tI : ℕ → Fin 2)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (off : Fin 2) (ν : Fin 4) (κ off' : Fin 2) (P : Prop)
    (hP : ¬ P → ∀ r o, k ≠ .oddField r o ∧ k ≠ .oddLeaf r o) :
    QTabLaw nb (qXi ρ rS) wo wi (xMarks ρ nb wo ++ xMarks ρ nb wi)
      (phaseLocal nb wo wi (roleLinE ρ rS wo wi tO tI u k δ off) ν (roleAtt ρ rS k wo wi) κ off') P :=
  qTabLaw_phaseLocal ρ rS nb wo wi _ ν _ κ off' (roleLo k) P (roleLinE_parOut ρ rS u k wo wi tO tI δ off)
    (roleLinE_parIn ρ rS u k wo wi tO tI δ off) (fun j hj h => by subst hwo; exact roleLo_X ρ k j hj h)
    (fun _ => role_bitId ρ rS nb hE hO hLn k wo wi hwo hwi)
    (fun hp => by subst hwo hwi; exact role_xBal ρ nb hE hO hLn k (hP hp))

section Atoms

variable (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  {D : ℕ} [NeZero D] (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)

/-- **The cell of the phase table of a coupon at the sectors `r` of its legs of `A`** (Lemma 17.27): the phase
table of its port laws at the sectors, read at the legs of its words. -/
def atomCellε (k : Fin (withReaders T.signature).coupons) (τ : Config D) (l d : J₀) (r : ℕ → Fin 2) : QLocal :=
  phaseLocal nb _ _
    (atomLinE ρ rS roleOf hcoup (fun _ => uC k τ l d) (k, qNoRefs)
      (legOut (ρ.letter .even) ((withReaders T.signature).output k) r)
      (legIn (ρ.letter .even) ((withReaders T.signature).output k) ((withReaders T.signature).input k) r)
      (offK k l d))
    (-(atomLinE ρ rS roleOf hcoup (fun _ => uC k τ l d) (k, qNoRefs)
      (legOut (ρ.letter .even) ((withReaders T.signature).output k) r)
      (legIn (ρ.letter .even) ((withReaders T.signature).output k) ((withReaders T.signature).input k) r)
      (offK k l d) (atomHub ρ roleOf hcoup (k, qNoRefs)) * f4 (offK k l d)))
    (atomAtt ρ rS roleOf (k, qNoRefs)) (atomAtt ρ rS roleOf (k, qNoRefs) (atomHub ρ roleOf hcoup (k, qNoRefs)) *
      offK k l d) (offK k l d)

include hE hO hLn in
/-- **The laws of the cell of a coupon at the sectors of its legs of `A`**, off the atoms with a fixed twist. -/
theorem qTabLaw_atomCellε (hnb : ∀ x, nb x = 0 ∨ nb x = 1) (k : Fin (withReaders T.signature).coupons)
    (τ : Config D) (l d : J₀) (r : ℕ → Fin 2)
    (P : Prop) (hP : ¬ P → atomPin roleOf (fun _ => uC k τ l d) (k, qNoRefs) = none) :
    QTabLaw nb (qXi ρ rS) ((withReaders T.signature).output k) ((withReaders T.signature).input k)
      (xMarks ρ nb ((withReaders T.signature).output k) ++ xMarks ρ nb ((withReaders T.signature).input k))
      (atomCellε ρ rS nb roleOf hcoup offK uC k τ l d r) P := by
  induction k using Fin.addCases with
  | left c =>
    unfold atomCellε atomLinE
    rw [Fin.addCases_left, atomAtt_coupon]
    exact qTabLaw_roleE ρ rS nb hE hO hLn _ (roleOf c) _ _ (coupon_output ρ roleOf hcoup c)
      (coupon_input ρ roleOf hcoup c) _ _ _ _ _ _ _ P fun hp => role_of_atomPin roleOf _ c _ (hP hp)
  | right x =>
    unfold atomCellε atomLinE
    rw [Fin.addCases_right, atomAtt_reader]
    refine qTabLaw_phaseLocal ρ rS nb _ _ _ _ _ _ _ (fun _ => 0) P (fun j hj => ?_) (fun j => ?_)
      (fun _ _ h => absurd h (by decide))
      (fun _ => bitId_reader' ρ rS nb x (hnb x) _ _ (withReaders_output_reader _ x) (withReaders_input_reader _ x))
      (fun _ => by rw [withReaders_output_reader, withReaders_input_reader])
    · rw [par_pairLin]
      simp only [pairLin, posLin, posOut, hj, ↓reduceDIte, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte, add_zero,
        zero_add]
      split_ifs
      · exact par_two _
      · rfl
    · exact par_pairLin_in ρ rS _ _ _ _ _ _ _ _ _ _ j

end Atoms

open Classical in
/-- **The cell of the cup of a letter at the sector of its leg of `A`**: the zero phase table with twice the sector of
the letter leg on its bit (the coproduct of a unit, Lemma 17.27). -/
def cupCellε [NeZero T.letters] (a' : Fin T.letters) (ε : SecW ρ [qDualLetter ρ a', a'] []) : QLocal :=
  if ∃ x, ρ.letter x = a' then
    phaseLocal nb [qDualLetter ρ a', a'] [] (fun p => 2 * f4 (epsLin ρ false _ _ ε p)) 0 (fun _ => 0) 0 0
  else contraLocal (phaseLocal nb [qDualLetter ρ a', a'] [] (fun p => 2 * f4 (epsLin ρ false _ _ ε p)) 0
    (fun _ => 0) 0 0)

include hE hO hLn in
/-- **The laws of the cell of the cup of a letter at the sector of its leg of `A`.** -/
theorem qTabLaw_cupCellε [NeZero N] [NeZero T.letters] (hrS : ∀ b, rS (ρ.letter (.odd b)) = b)
    (a' : Fin T.letters) (ε : SecW ρ [qDualLetter ρ a', a'] []) (P : Prop) :
    QTabLaw nb (qXi ρ rS) [qDualLetter ρ a', a'] [] (xMarks ρ nb [qDualLetter ρ a', a'] ++ xMarks ρ nb [])
      (cupCellε ρ nb a' ε) P := by
  have h0 : ∀ g : Fin 2, (2 * f4 g : Fin 4) = 0 + 2 * f4 g := fun g => (zero_add _).symm
  unfold cupCellε
  split_ifs with h
  · obtain ⟨x, rfl⟩ := h
    have hl : (fun p => 2 * f4 (epsLin ρ false [qDualLetter ρ (ρ.letter x), ρ.letter x] [] ε p)) =
        fun p => (fun _ => (0 : Fin 4)) p + 2 * f4 (epsLin ρ false [qDualLetter ρ (ρ.letter x), ρ.letter x] [] ε p) :=
      funext fun p => h0 _
    rw [hl]
    refine qTabLaw_phaseLocal_addEven ρ rS nb _ _ _ _ 0 _ 0 0 (fun _ => 0) P (fun j _ => by simp [posOut])
      (fun j => by simp [posIn]) (fun _ _ h => absurd h (by decide)) (fun _ => ?_) (fun _ => ?_)
    · rw [qDualLetter_letter]
      exact bitId_letterCup ρ rS nb hE hO hLn hrS x
    · rw [qDualLetter_letter]
      cases x <;> try (rename_i o; cases o)
      all_goals simp [CompiledLetter.dualL, xMarks, coefZ, coefW, qXf, hE, hO, hLn, qIsX_odd, not_qIsX_even,
        not_qIsX_line, SymPlGH.Core.boolToF2]
      all_goals decide
  · have hX : ¬ QIsX ρ a' := fun ⟨o, ho⟩ => h ⟨_, ho.symm⟩
    have hd : qDualLetter ρ a' = a' := qDualLetter_of_not ρ a' h
    have hl : (fun p => 2 * f4 (epsLin ρ false [qDualLetter ρ a', a'] [] ε p)) =
        fun p => (fun _ => (0 : Fin 4)) p + 2 * f4 (epsLin ρ false [qDualLetter ρ a', a'] [] ε p) :=
      funext fun p => h0 _
    rw [hl]
    refine QTabLaw.contra nb _ (qTabLaw_phaseLocal_addEven ρ rS nb _ _ _ _ 0 _ 0 0 (fun _ => 0) P
      (fun j _ => by simp [posOut]) (fun j => by simp [posIn]) (fun _ _ h => absurd h (by decide))
      (fun _ => bitId_noX ρ rS nb _ _ (fun x hx => ?_) (fun x hx => by simp at hx)) (fun _ => ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [hd]; exact hX
      · exact hX
    · rw [xMarks_sum_zero ρ nb _ fun x hx => ?_, xMarks_sum_zero ρ nb _ fun x hx => by simp at hx]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [hd]; exact hX
      · exact hX

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
