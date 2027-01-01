module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QRoleTablesSigned
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QUnitValues
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The tables of the matrix parts of the root and the counit of type Q

Lemma 17.27 (**Q**).

An atom without a carrier whose strand matrix at the letters of the twist zero is the value of letters read off from
its sector-blind matrix part, at the twist zero of its nonzero entries, has its table at the twist zero equal to that
strand matrix (`qM₀TableK_atom_zero`). This gives the tables of the root and of the counit (`qM₀TableK_root`,
`qM₀TableK_counit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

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

include hinj₀ in
/-- **The table at the twist zero of an atom without a carrier is its strand matrix**, when its strand matrix at the
letters of the twist zero is the value of letters `M` (`hrole`) read off from its sector-blind matrix part (`hread`),
the twist of its nonzero entries is zero (`hsec`) and its nonzero entries fit the label paths (`hfit`). -/
theorem qM₀TableK_atom_zero (a : RefAtom (withReaders T.signature)) (ha : NotPlainAtom roleOf a) {m : ℕ}
    (c : Fin m) (cond : List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n) (M : Fin m → Matrix (Fin n) (Fin n) Lp.K)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
    (q : Path J₀ ((withReaders T.signature).output a.1))
    (hrole : ∀ y x, atomMatAt ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL)
        frSh plainML σc par t (p 0) a y x = posVal cond pos M (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x))
    (hread : ReadOff κ cond pos M (fun o i => blindM (Ψk t) (Bt t) (τOf t) a (p 0) (p (Fin.last _)) o i)
      (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) a (p 0) (p (Fin.last _)) o i ≠ 0 →
      τOf t a (p 0) (p (Fin.last _)) o i = 0)
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) a (p 0) (p (Fin.last _)) o i ≠ 0 →
      Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t)) a p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL) frSh
        plainML σc par t (p 0) a := by
  ext y x
  have e := qM₀TableK_eq_posVal (hbb t) crd gr₀ tup₀ (sOf_pos ρ) hinj₀ κ cond pos c (fun _ => 0) M a p q hread
    hsec hfit 0 y x
  rw [e, twistLetters_zero, atomMatAtP_eq ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par t (p 0) a ha,
    hrole y x]

include hinj₀ in
/-- **The table of the matrix part of the root at the twist zero is its strand matrix**, its plain letter at the
label being the graded unit letter `U` (`hplain`). -/
theorem qM₀TableK_root (hinj : ∀ k, roleOf (ρ.coupon k) = k) (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
    (U : Matrix (Fin n) (Fin n) Lp.K) (hplain : plainML .rootU (p 0) = gradedL crd (moveL 1 1 U))
    (hread : ReadOff κ (rootCond crd) (rootPos crd) (fun _ => U)
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → τOf t (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0) (p (Fin.last _)) o i = 0)
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon .root), refs) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon .root), refs) :=
  qM₀TableK_atom_zero ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par secF secR Ψk Bt τOf hbb gr₀ tup₀
    hinj₀ κ _ (notPlain_role ρ roleOf hinj .root rfl refs) (0 : Fin 1) _ _ _ t p q
    (fun y x => root_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par hinj t refs (p 0) U hplain
      y x) hread hsec hfit

include hinj₀ in
/-- **The table of the matrix part of the counit at the twist zero is its strand matrix.** -/
theorem qM₀TableK_counit (hinj : ∀ k, roleOf (ρ.coupon k) = k) (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (hread : ReadOff κ (fun ys xs => tagTr (CFG t refs).1 = 1 ∧ CounitCond crd ys xs) (counitPos crd)
      (fun _ => frL .counitU (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0))
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0) (p (Fin.last _)) o i = 0)
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon .counit), refs) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon .counit), refs) := by
  refine qM₀TableK_atom_zero ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par secF secR Ψk Bt τOf hbb gr₀
    tup₀ hinj₀ κ _ (notPlain_role ρ roleOf hinj .counit rfl refs) (0 : Fin 1) _ _ _ t p q (fun y x => ?_) hread hsec
    hfit
  rw [counit_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par hinj t refs (p 0) y x,
    twFrL_of_not (qCar ρ) secF 0 frL .counitU (by simp [qCar])]

end Roles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
