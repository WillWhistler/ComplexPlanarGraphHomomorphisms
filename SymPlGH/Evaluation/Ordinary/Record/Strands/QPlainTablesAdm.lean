module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QPlainTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The table of a collected block of type Q from its letters on the admitted strand lists

See Lemma 17.27.

The letters of a collected block are read off the union of its matrix parts of a grade, over the tags of that grade,
and the gate of a tag admits only the strand lists of that tag. The gate times the value of the letters is unchanged
when the condition of the letters is restricted to the strand lists the gate admits (`gate_mul_posVal_adm`), so the
table of a collected block at the twist zero is its strand matrix when its letters are read off where the gate does
not vanish under that restricted condition (`qM₀TableK_block_adm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Ribbon Strand
open Matrix
open scoped Matrix Kronecker BigOperators

section AdmValues

variable {S : Type} {n m : ℕ} {K : Type} [Field K]

open Classical in
/-- **The gate times the value of letters is unchanged when the condition is restricted to the admitted strand
lists.** -/
theorem gate_mul_posVal_adm (cond : S → S → Prop) (pos : Fin m → S → S → Fin n × Fin n)
    (M : Fin m → Matrix (Fin n) (Fin n) K) (gate : S → S → K) (ys xs : S) :
    gate ys xs * posVal (fun ys xs => cond ys xs ∧ gate ys xs ≠ 0) pos M ys xs =
      gate ys xs * posVal cond pos M ys xs := by
  by_cases hg : gate ys xs = 0
  · rw [hg, zero_mul, zero_mul]
  · unfold posVal
    simp only [hg, ne_eq, not_false_eq_true, and_true]

end AdmValues

namespace Ribbon

section Roles

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2)
  (secR : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Fin n × Fin n → Fin 2)
  {Kc : KronCoords T.letters J₀} {C : QCoordsK Kc} {kt : ℕ}
  (Ψk : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    Matrix (WordIdx Kc.dim ((withReaders T.signature).output a.1))
      (WordIdx Kc.dim ((withReaders T.signature).input a.1)) ℂ)
  (Bt : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx C.μx ((withReaders T.signature).output a.1))
      (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
  (τOf : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
      Fin 2)
  (hbb : ∀ t, BitBlocks Kc (Ψk t) C (Bt t) (τOf t))
  (gr₀ : ∀ x, Fin (C.dim₀ x) → G) (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (sOf ρ x) → Fin n)
  (hinj₀ : ∀ x i j, C.lab₀ x i = C.lab₀ x j → gr₀ x i = gr₀ x j → tup₀ x i = tup₀ x j → i = j)
  (κ : Lp.K →+* ℂ)

open scoped Notation.SO_strands Notation.CFG

open Classical in
include hinj₀ in
/-- **The table of the matrix part of a collected block at the twist zero is its strand matrix** (the hypothesis
`hphys` of `qM₀C_coupon` there), under the hypotheses of `block_atomMatAtP_posVal` on its letters, when its
sector-blind matrix part is its gate times `U` (`hblk`), its letters are read off from `U` where the gate does not
vanish, under the condition of the block restricted to the strand lists the gate admits (`hread`), the twist of its
nonzero entries is zero (`hsec`) and they fit the label paths (`hfit`). -/
theorem qM₀TableK_block_adm (hinj : ∀ k, roleOf (ρ.coupon k) = k) (w : W) (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (cL : ∀ ℓ : LineLetter N, J₀ → Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ))))
    (Mg : G → Fin 2 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : ∀ j, plainML (.blockA (ρ.coupon (.block w)) j) (p 0) = gradedL crd (blockL id fun h => Mg h j))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hRA : ∀ (j : Fin 4) v h, h ≠ tagTr v → frRL (.gradeReader (ρ.letter .even) j) v h (p 0) = 0)
    (hcup : ∀ (l' : J₀) ℓ y x, plainML (.lineCup ℓ) l' y x ≠ 0 →
      [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l'))
    (U : Matrix (WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
      (WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))) ℂ)
    (hblk : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) (p 0)
        (p (Fin.last _)) o i =
      κ (blockGate ρ lineR crd frRL plainML cL w t refs (p 0) (SO _ o) (SO _ i) * 1) * U o i)
    (hread : ReadOff κ (fun ys xs => BlockCond crd (tagTr (CFG t refs).1) (blockCodes ρ lineR cL w (p 0)) ys xs ∧
        blockGate ρ lineR crd frRL plainML cL w t refs (p 0) ys xs * 1 ≠ 0)
      (blockPos crd (2 * (ρ.words w).length)) (Mg (tagTr (CFG t refs).1))
      (fun o i => if blockGate ρ lineR crd frRL plainML cL w t refs (p 0) (SO _ o) (SO _ i) * 1 = 0 then 0
        else U o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) (p 0) (p (Fin.last _)) o i = 0)
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) := by
  ext y x
  have e := qM₀TableK_eq_gate_posVal (hbb t) crd gr₀ tup₀ (sOf_pos ρ) hinj₀ κ _ _ (Mg (tagTr (CFG t refs).1))
    (fun ys xs => blockGate ρ lineR crd frRL plainML cL w t refs (p 0) ys xs * 1) _ p q U hblk hread hsec hfit y x
  have e2 := e.trans (gate_mul_posVal_adm (fun ys xs => BlockCond crd (tagTr (CFG t refs).1)
    (blockCodes ρ lineR cL w (p 0)) ys xs) (blockPos crd (2 * (ρ.words w).length)) (Mg (tagTr (CFG t refs).1))
    (fun ys xs => blockGate ρ lineR crd frRL plainML cL w t refs (p 0) ys xs * 1) _ _)
  have hRd' : ∀ s v h l', PlainRd ρ s → (twFrRL (qCar ρ) secR 0 frRL s v h l').IsDiag := fun s v h l' hs => by
    rw [twFrRL_plainRd ρ secR 0 frRL s hs]
    exact hRd s v h l' hs
  have hRA' : ∀ (j : Fin 4) v h, h ≠ tagTr v →
      twFrRL (qCar ρ) secR 0 frRL (.gradeReader (ρ.letter .even) j) v h (p 0) = 0 := fun j v h hh => by
    rw [twFrRL_gradeA]
    exact hRA j v h hh
  rw [e2, block_atomMatAtP_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par hinj w t refs (p 0) cL Mg hPl
    hRd' hRA' hcup y x, blockGate_tw, mul_assoc]

end Roles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
