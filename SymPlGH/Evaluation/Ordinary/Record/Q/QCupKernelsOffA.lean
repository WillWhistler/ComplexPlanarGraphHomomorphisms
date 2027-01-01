module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupCodeKernels
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCupCells
public import SymPlGH.Evaluation.Ordinary.Record.QM0CEBridge

/-!
# The kernels of the indexed cup codes off the letter `A`

A relaxed cup bends a reference; at the blocks of type Q, the sector `ε`
lives on the legs of `A` (Lemma 17.27).

The sector of the letter leg of a cup read off a configuration is zero at the cups of the letters other than `A`
(`cupSecC_of_ne`). When the sectors `εS` vanish off `A`, the
cup of such a letter at the sector zero is the relaxed cup (`qRelM₀ε_zero_of_ne`), so the local matrix part of its
indexed code is the local matrix part of the plain code (`qM₀CE_cup_of_ne`), which is the kernel of its program
(`qM₀CE_cup_kernM₀_of_ne`: the hypothesis `hM₀` of `atomForm_codes_on` at the cup codes off `A`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

section OffA

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) [NeZero T.letters]

/-- **The sector of the letter leg of a cup off `A` is zero.** -/
theorem secOut_cup_of_ne (a' : Fin T.letters) (ha : a' ≠ ρ.letter .even) (ε : SecW ρ [qDualLetter ρ a', a'] []) :
    secOut ρ _ _ ε 1 = 0 := by
  unfold secOut
  split_ifs with h
  · exact absurd (by simpa using h.2) ha
  · rfl

/-- Away from the letter `ρ.letter .even`, the indexed cup sector `cupSecC` is `0`. -/
theorem cupSecC_of_ne {D : ℕ} {J₀ : Type}
    (εCup : ∀ a' : Fin T.letters, Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) →
      SecW ρ [qDualLetter ρ a', a'] [])
    (a' : Fin T.letters) (ha : a' ≠ ρ.letter .even) (τc : Config D) (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N)) :
    cupSecC ρ εCup a' τc l v₀ v₁ = 0 :=
  secOut_cup_of_ne ρ a' ha _

variable {J₀ : Type} {sd : ℕ} [NeZero sd] {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (crd : G × Fin k ↪ Fin sd) {K : Type} [Field K]

/-- **At the sector zero the cup of a letter whose sectors vanish is the relaxed cup.** -/
theorem qRelM₀ε_zero_of_ne (rdS : ∀ y, Fin (sd ^ sOf ρ y) → Fin 2)
    (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2) (x : CompiledLetter N)
    (hε : ∀ l m c, εS (ρ.letter x) l m c = 0) (l m : J₀) (τ : Fin 2) :
    qRelM₀ε ρ (sOf_dualL ρ) crd (K := K) rdS εS x l m 0 τ = qRelM₀ ρ (sOf_dualL ρ) crd (K := K) rdS x τ := by
  classical
  ext y i
  simp only [qRelM₀ε, qRelM₀, hε, true_and]

end OffA

section CupCodesE

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {K : Type} [Field K] {kt : ℕ} {sd : ℕ} [NeZero sd]
  {E : RefAtom (withReaders Tb.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]
  (M₀E : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output pa.1.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input pa.1.1)) K)
  (σ : K →+* K)
  {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {kq : ℕ} (crd : Gq × Fin kq ↪ Fin sd) (secV : Fin sd → Fin 2)
  (rdS : ∀ y, Fin (sd ^ sOf ρ y) → Fin 2) (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2)
  {m R : ℕ} [NeZero R]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K)
  (tabL : Fin R → Fin ((withReaders Tb.signature).coupons + Tb.letters) → ConfigL D (1 + 2 * N) → Fin m × ZMod 2)
  (z : List (Fin D) × List (Fin D))
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m)
  (progs : Fin (withReaders Tb.signature).coupons → List (LocalEntry m R))
  (xFlag : Fin (withReaders Tb.signature).coupons → Option ℕ) (par : Fin sd → ZMod 2)
  (hid : Tab idL = 1) (hTab : Tab jL = jinvMat crd) (hTabS : ∀ τ, TabS jL τ = cupTwS crd secV τ)
  (hrdX : ∀ b c (h : multIdx b < sOf ρ (ρ.letter (.odd b))),
    rdS (ρ.letter (.odd b)) c = secV (finFunctionFinEquiv.symm c ⟨multIdx b, h⟩))
  (hrd0 : ∀ y c, ¬ QIsX ρ y → rdS y c = 0)
  (hε : ∀ y l m c, y ≠ ρ.letter .even → εS y l m c = 0)

omit [Fintype J₀] [DecidableEq J₀] in
/-- The cup of a letter depends on the cups only at the letter. -/
theorem qCupBase_congr {dQ : Fin Tb.letters → ℕ}
    (F F' : ∀ x : CompiledLetter N, J₀ → J₀ →
      Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) K)
    (a' : Fin Tb.letters) (h : ∀ x, ρ.letter x = a' → ∀ l m, F x l m = F' x l m) :
    qCupBase ρ F a' = qCupBase ρ F' a' := by
  unfold qCupBase
  by_cases hx : ∃ x, ρ.letter x = a'
  · rw [dite_eq_left hx, dite_eq_left hx]
    congr 1
    funext p q
    exact h _ hx.choose_spec (p 0) (q 1)
  · rw [dite_eq_right hx, dite_eq_right hx]

include hε in
/-- **The local matrix part of an indexed cup code off `A` at the index zero is that of the plain cup code at the
relaxed cups**, for any matrix parts `M₀s` of the atoms. -/
theorem qM₀CE_cup_of_ne
    (M₀s : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
      Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
      Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
        (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) K)
    (a b : Fin kt → Fin D) (x₀ : J₀) (a' : Fin Tb.letters) (ha : a' ≠ ρ.letter .even)
    (rs : TagRefsL (1 + 2 * N)) (s : qCodeIdx E (false, Fin.natAdd (withReaders Tb.signature).coupons a', rs))
    (hs : cast (qIdxE_cup E rs a') s = 0) (τ : Fin 2) :
    qM₀CE ρ roleOf tagTr lineR σ (sOf ρ) M₀E
        (fun y l m g τ' => qRelM₀ε ρ (sOf_dualL ρ) crd (K := K) rdS εS y l m g τ') a b x₀
        ⟨(false, Fin.natAdd _ a', rs), s⟩ τ =
      qM₀C ρ roleOf tagTr lineR (sOf ρ) M₀s (fun x' _ _ τ' => qRelM₀ ρ (sOf_dualL ρ) crd (K := K) rdS x' τ') σ a b x₀
        (false, (Fin.natAdd _ a', rs)) τ := by
  rw [qM₀CE_cup ρ roleOf tagTr lineR (sOf ρ) σ M₀E
    (fun y l m g τ' => qRelM₀ε ρ (sOf_dualL ρ) crd (K := K) rdS εS y l m g τ') M₀s a b x₀ false a' rs s τ]
  simp only [hs]
  simp only [qM₀C, qLocGen, Fin.addCases_right]
  rw [qCupBase_congr ρ (K := K) (fun x l m => qRelM₀ε ρ (sOf_dualL ρ) crd (K := K) rdS εS x l m 0 τ)
    (fun x _ _ => qRelM₀ ρ (sOf_dualL ρ) crd (K := K) rdS x τ) a'
    (fun x hx l m => qRelM₀ε_zero_of_ne ρ crd rdS εS x (fun l' m' c => hε _ l' m' c (hx ▸ ha)) l m τ)]

include hid hTab hTabS hrdX hrd0 hε in
/-- **`hM₀` of `atomForm_codes_on` at the indexed cup codes off `A`**: at the index zero the local matrix part of the
cup code of a letter of the compiled expression other than `A` is the kernel form. -/
theorem qM₀CE_cup_kernM₀_of_ne (a b : Fin kt → Fin D) (x₀ : J₀) (a' : Fin Tb.letters) (ha : a' ≠ ρ.letter .even)
    (rs : TagRefsL (1 + 2 * N)) (hg : CupAtLetter ρ (Fin.natAdd (withReaders Tb.signature).coupons a', rs))
    (s : qCodeIdx E (false, Fin.natAdd (withReaders Tb.signature).coupons a', rs))
    (hs : cast (qIdxE_cup E rs a') s = 0) (τ : Fin 2)
    (yy : WordIdx (strandDim (d := sd) (sOf ρ)) (qOutQ ρ (false, (Fin.natAdd _ a', rs))))
    (xx : WordIdx (strandDim (d := sd) (sOf ρ)) (qInpQ ρ (false, (Fin.natAdd _ a', rs)))) :
    qM₀CE ρ roleOf tagTr lineR σ (sOf ρ) M₀E
        (fun y l m g τ' => qRelM₀ε ρ (sOf_dualL ρ) crd (K := K) rdS εS y l m g τ') a b x₀
        ⟨(false, Fin.natAdd _ a', rs), s⟩ τ yy xx =
      kernM₀ ρ Tab TabS par (sOf ρ) tabL z adjLetter conjLetter adjTab conjTab idL jL progs xFlag (sOf ρ) (qCupFlag ρ)
        (Fin.natAdd _ a', rs) τ yy xx := by
  rw [qM₀CE_cup_of_ne ρ roleOf tagTr lineR M₀E σ crd rdS εS hε (fun _ _ _ _ _ => 0) a b x₀ a' ha rs s hs τ]
  exact qM₀C_cup_kernM₀ ρ roleOf tagTr lineR (fun _ _ _ _ _ => 0) σ crd secV rdS Tab TabS tabL z adjLetter conjLetter
    adjTab conjTab idL jL progs xFlag par hid hTab hTabS hrdX hrd0 a b x₀ a' rs hg τ yy xx

end CupCodesE

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
