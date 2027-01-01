module

public import SymPlGH.Evaluation.Ordinary.Record.QTFrameAlphabetA
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupKernelsOffA
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCouponM0E

/-!
# The kernels of the good codes of the T-frame with the sectors of the cup of `A`

Lemma 17.27 (Clifford summands: the sector `ε` of a coordinate of `A` at its labels), Lemma 17.27 (Clifford summands).

At the alphabet with the sectors of the cup of `A` (`tfTabA`, the cells `tfTabLA` with the cup of `A` reading the
sector `cupSecC` of the configuration), the kinds `qTMA` and the matrix parts of the indexed codes at the indices read
off the codes, with the cups at the sectors of the cup letters (`qRelM₀ε`), the local matrix part of every good code
(cups at the letters of the compiled expression, good references) is the kernel form of its program
(`qM₀CE_kernA`, the hypothesis `hM₀` of `atomForm_codes_onOf`): at the coupon codes by `qM₀CE_coupon_kern`, at the
cups of the letters other than `A` by `qM₀CE_cup_kernM₀_of_ne`, at the cup of `A` by `qM₀C_cupA` and `tfTabA_cupA`.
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

section FrameKernels

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  [NeZero T.letters]
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2)
  (secR : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Fin n × Fin n → Fin 2)
  [NeZero (closedSlots N T * posBound ρ roleOf (d := d))]
  (secV : Fin sd → Fin 2) (ι : Lp.K) (εA : J₀ → J₀ → Fin sd → Fin 2)
  (εCup : ∀ a' : Fin T.letters, Config d → J₀ → LabVal d (1 + 2 * N) → LabVal d (1 + 2 * N) →
    SecW ρ [qDualLetter ρ a', a'] [])
  {kt : ℕ}
  (M₀s : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature),
    Path J₀ ((withReaders T.signature).input a.1) → Path J₀ ((withReaders T.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) Lp.K)
  (σ : Lp.K →+* Lp.K)
  (rdS : ∀ y, Fin (sd ^ sOf ρ y) → Fin 2) (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2)

set_option hygiene false in
local notation "TabF" => tfTabA tagTr lineR trXL eJ crd frL frRL (fun τ => twFrL (qCar ρ) secF τ frL)
  (fun τ => twFrRL (qCar ρ) secR τ frRL) frSh plainML σc secV ι εA

set_option hygiene false in
local notation "TabSF" => tfTabSA tagTr lineR trXL eJ crd (fun τ => twFrL (qCar ρ) secF τ frL)
  (fun τ => twFrRL (qCar ρ) secR τ frRL) frSh plainML σc secV εA

set_option hygiene false in
local notation "TabLF" => tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc (cupSecC ρ εCup) x₀

set_option hygiene false in
local notation "ProgsF" => fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map
  (mapEntry (tfLfA (N := N) (T := T) (d := d) (nJ := nJ)) id)

set_option hygiene false in
local notation "QTF" => qTMA tfAdjA tfConjA (adjTabLc ρ roleOf) (conjTabLc ρ roleOf) tfIdLA tfJLA ProgsF
  (xFlagC ρ roleOf) (sOf ρ) (qCupFlag ρ) (ρ.letter .even) 0

set_option hygiene false in
local notation "IdxF" a:max b:max o:max => qIdxC tagTr lineR (E := fun _ => Unit) (fun _ _ => ()) (cupSecC ρ εCup)
  (List.ofFn a, List.ofFn b) x₀ o.1 o.2

variable
  (hphys : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1)) τ,
    (∀ x, a.1 = Fin.natAdd T.signature.coupons x → IsSortT ρ x) →
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      M₀s t a p q τ = if xFlagC ρ roleOf a.1 = none ∧ τ = 1 then 0 else
        atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML
          σc 0 t (p 0) a)
  (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (hrdX : ∀ b c (h : multIdx b < sOf ρ (ρ.letter (.odd b))),
    rdS (ρ.letter (.odd b)) c = secV (finFunctionFinEquiv.symm c ⟨multIdx b, h⟩))
  (hrd0 : ∀ y c, ¬ QIsX ρ y → rdS y c = 0)
  (hε : ∀ y l m c, y ≠ ρ.letter .even → εS y l m c = 0)
  (hεA : ∀ m l u, εS (ρ.letter .even) m l u = εA m l (finFunctionFinEquiv.symm u ⟨0, sOf_pos ρ _⟩))

omit [Fintype G] [DecidableEq J₀] in
/-- The index type of a cup code, cast. -/
theorem qIdxC_cup_cast {E : RefAtom (withReaders T.signature) → Type}
    (eC : ∀ (k : Fin (withReaders T.signature).coupons) (r : TagRefs), E (k, r))
    (gC : Fin T.letters → Config d → J₀ → LabVal d (1 + 2 * N) → LabVal d (1 + 2 * N) → Fin 2)
    (z : List (Fin d) × List (Fin d)) (x : J₀) (a' : Fin T.letters) (rs : TagRefsL (1 + 2 * N)) :
    cast (qIdxE_cup E rs a') (qIdxC tagTr lineR eC gC z x (Fin.natAdd (withReaders T.signature).coupons a') rs) =
      gC a' (refConfigL z rs).1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z rs).2.1)
        ((refConfigL z rs).2.2.getD 0 labDflt) ((refConfigL z rs).2.2.getD 1 labDflt) := by
  unfold qIdxC
  rw [Fin.addCases_right, cast_cast, cast_eq]

include hphys hcoup hrdX hrd0 hε hεA in
/-- **The local matrix parts of the good codes are the kernel forms of the kinds `qTMA`** (the hypothesis `hM₀` of
`atomForm_codes_onOf` for the T-frame with the sectors of the cup of `A`), the readers of the codes being on the sort
letters. -/
theorem qM₀CE_kernA (a b : Fin kt → Fin d)
    (o : QCodeAtom (withReaders T.signature).coupons T.letters (1 + 2 * N)) (hg : CupAtLetter ρ o)
    (hc : CodeGood (T := T) (N := N) ((false, o) : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))
    (hsr : SortReaders ρ o) (τ : Fin 2) (y x) :
    qM₀CE ρ roleOf tagTr lineR (E := fun _ => Unit) σ (sOf ρ) (fun t pa => M₀s t pa.1)
        (fun y l m g τ => qRelM₀ε ρ (sOf_dualL ρ) crd (K := Lp.K) rdS εS y l m g τ) a b x₀
        ⟨(false, o), IdxF a b o⟩ τ y x =
      kernM₀Of ρ TabF TabSF 0 (sOf ρ) TabLF (List.ofFn a, List.ofFn b) QTF o τ y x := by
  obtain ⟨k, rs⟩ := o
  induction k using Fin.addCases with
  | left c =>
    have hne : (Fin.castAdd T.letters c : Fin ((withReaders T.signature).coupons + T.letters)) ≠
        Fin.natAdd (withReaders T.signature).coupons (ρ.letter .even) := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    rw [kernM₀Of_qTMA_of_ne ρ TabF TabSF TabLF (List.ofFn a, List.ofFn b) tfAdjA tfConjA (adjTabLc ρ roleOf)
      (conjTabLc ρ roleOf) tfIdLA tfJLA ProgsF (xFlagC ρ roleOf) (sOf ρ) (qCupFlag ρ) (ρ.letter .even) 0 0 (sOf ρ)
      (Fin.castAdd T.letters c, rs) hne]
    exact qM₀CE_coupon_kern (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (trXL := trXL)
      (eJ := eJ) (x₀ := x₀) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh) (plainML := plainML) (σc := σc)
      (par := 0) (secF := secF) (secR := secR) (Tab := TabF) (TabS := TabSF) (tabL := TabLF)
      (ℓf := tfLfA) (κf := id) (adjLetter := tfAdjA) (conjLetter := tfConjA) (adjTab := adjTabLc ρ roleOf)
      (conjTab := conjTabLc ρ roleOf) (idL := tfIdLA) (jL := tfJLA) (sw := sOf ρ) (cupFlag := qCupFlag ρ)
      (M₀s := M₀s) (σ := σ) (M₀E := fun t pa => M₀s t pa.1)
      (cM₀E := fun y l m g τ => qRelM₀ε ρ (sOf_dualL ρ) crd (K := Lp.K) rdS εS y l m g τ)
      (fun ℓ => tfTabA_lf tagTr lineR trXL eJ crd frL frRL _ _ frSh plainML σc secV ι εA ℓ)
      (fun ℓ τ => tfTabSA_lf tagTr lineR trXL eJ crd _ _ frSh plainML σc secV εA ℓ τ)
      (fun κ c τL => tfTabLA_coupon ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc (cupSecC ρ εCup) x₀ κ c
        τL)
      hphys hcoup (fun _ _ _ _ _ => rfl) a b c rs hc hsr _ τ y x
  | right a' =>
    by_cases hA : a' = ρ.letter .even
    · subst hA
      rw [qM₀CE_cup ρ roleOf tagTr lineR (sOf ρ) σ (fun t pa => M₀s t pa.1)
        (fun y l m g τ => qRelM₀ε ρ (sOf_dualL ρ) crd (K := Lp.K) rdS εS y l m g τ) M₀s a b x₀ false _ rs _ τ,
        qIdxC_cup_cast]
      have hrs : rs.2.2 ≠ [] := by
        intro h
        have := (hg _ rfl).2
        simp only [h, List.length_nil] at this
        omega
      exact qM₀C_cupA ρ roleOf tagTr lineR M₀s σ crd rdS εS εA TabF TabSF TabLF tfAdjA tfConjA (adjTabLc ρ roleOf)
        (conjTabLc ρ roleOf) tfIdLA tfJLA ProgsF (xFlagC ρ roleOf) 0 0
        (tfTabA_idL tagTr lineR trXL eJ crd frL frRL _ _ frSh plainML σc secV ι εA)
        (tfTabA_jL tagTr lineR trXL eJ crd frL frRL _ _ frSh plainML σc secV ι εA) hrd0 hεA a b x₀ rs _
        (tfTabA_cupA ρ roleOf tagTr lineR trXL eJ crd frL frRL _ _ frSh plainML σc secV ι εA (cupSecC ρ εCup) x₀ 0
          (List.ofFn a, List.ofFn b) rs hrs) τ y x
    · have hne : (Fin.natAdd (withReaders T.signature).coupons a' :
          Fin ((withReaders T.signature).coupons + T.letters)) ≠
          Fin.natAdd (withReaders T.signature).coupons (ρ.letter .even) := fun h => hA ((Fin.natAdd_inj _).mp h)
      rw [kernM₀Of_qTMA_of_ne ρ TabF TabSF TabLF (List.ofFn a, List.ofFn b) tfAdjA tfConjA (adjTabLc ρ roleOf)
        (conjTabLc ρ roleOf) tfIdLA tfJLA ProgsF (xFlagC ρ roleOf) (sOf ρ) (qCupFlag ρ) (ρ.letter .even) 0 0 (sOf ρ)
        (Fin.natAdd _ a', rs) hne]
      have hs : cast (qIdxE_cup (fun _ => Unit) rs a') (IdxF a b (Fin.natAdd (withReaders T.signature).coupons a', rs))
          = 0 := by
        rw [qIdxC_cup_cast]
        exact cupSecC_of_ne ρ εCup a' hA _ _ _ _
      exact qM₀CE_cup_kernM₀_of_ne ρ roleOf tagTr lineR (fun t pa => M₀s t pa.1) σ crd secV rdS εS TabF TabSF TabLF
        (List.ofFn a, List.ofFn b) tfAdjA tfConjA (adjTabLc ρ roleOf) (conjTabLc ρ roleOf) tfIdLA tfJLA ProgsF
        (xFlagC ρ roleOf) 0 (tfTabA_idL tagTr lineR trXL eJ crd frL frRL _ _ frSh plainML σc secV ι εA)
        (tfTabA_jL tagTr lineR trXL eJ crd frL frRL _ _ frSh plainML σc secV ι εA)
        (tfTabSA_jL tagTr lineR trXL eJ crd _ _ frSh plainML σc secV εA) hrdX hrd0 hε a b x₀ a' hA rs hg _ hs τ y x

end FrameKernels

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
