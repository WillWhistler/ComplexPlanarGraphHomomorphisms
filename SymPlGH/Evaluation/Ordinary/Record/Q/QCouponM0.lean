module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCouponKernels
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpLabelData
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The matrix parts of the coded coupons of type Q as kernels of their programs

A coupon is tabulated at the full list of labels of its incident faces, the relative product being zero on
mismatched ends; at the blocks of type Q, $\sigma=t+\sigma_0$ with one independent $t$ per path, and a multiplicity
product is computed for both choices (Lemma 17.27).

The local matrix part at a twist of an unreflected coded coupon (`qM₀C`) is the matrix part of its forgotten atom at
the label path of its label references, zero where the law rejects the path. When the matrix parts of the atoms at
their law paths are the strand matrices at the twist with the carrier letter restricted to the twist, and zero at the
twist one for an atom without a carrier (`hphys`), these local matrix parts are the kernels of the programs of the codes
at the twists (`qM₀C_coupon`), in the form of the hypothesis `hM₀` of `atomForm_codes` at the coded coupons: a kind with
a carrier has exactly one flagged entry (`flag_count_of_some`), a kind without one has none.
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

/-! ## The number of flagged entries -/

section Count

variable {α : Type}

/-- Flagging a position before the start flags nothing. -/
theorem flagFrom_count_lt (j : ℕ) : ∀ (i : ℕ) (l : List α), j < i → ((flagFrom (some j) i l).filter (·.2)).length = 0
  | _, [], _ => rfl
  | i, e :: l, h => by
    have hne : (some j = some i) = False := by simp; omega
    simp only [flagFrom, hne, decide_false, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
    exact flagFrom_count_lt j (i + 1) l (by omega)

/-- Flagging a position within the list flags exactly one entry. -/
theorem flagFrom_count (j : ℕ) : ∀ (i : ℕ) (l : List α), i ≤ j → j < i + l.length →
    ((flagFrom (some j) i l).filter (·.2)).length = 1
  | _, [], h₁, h₂ => by simp at h₂; omega
  | i, e :: l, h₁, h₂ => by
    by_cases hij : i = j
    · subst hij
      simp only [flagFrom, decide_true, List.filter_cons_of_pos, List.length_cons]
      rw [flagFrom_count_lt i (i + 1) l (by omega)]
    · have hne : (some j = some i) = False := by simp; omega
      simp only [flagFrom, hne, decide_false, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact flagFrom_count j (i + 1) l (by omega) (by simp at h₂; omega)

/-- **A list flagged at one of its positions has exactly one flagged entry.** -/
theorem flag_count_of_some (j : ℕ) (l : List α) (hj : j < l.length) :
    ((flagAt (some j) l).filter (·.2)).length = 1 :=
  flagFrom_count j 0 l (Nat.zero_le _) (by omega)

/-- Flagging no position flags nothing. -/
theorem flagFrom_none_count : ∀ (i : ℕ) (l : List α), ((flagFrom none i l).filter (·.2)).length = 0
  | _, [] => rfl
  | i, e :: l => by
    simp only [flagFrom, reduceCtorEq, decide_false, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
    exact flagFrom_none_count (i + 1) l

/-- **A list flagged nowhere has no flagged entry.** -/
theorem flag_count_none (l : List α) : ((flagAt none l).filter (·.2)).length = 0 := flagFrom_none_count 0 l

end Count

section Range

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d nJ : ℕ} [NeZero d] [NeZero (closedSlots N T * posBound ρ roleOf (d := d))]

/-- The carrier position of a role is within its output. -/
theorem carrierPos_lt {L C D : ℕ} (words : W → List (LineLetter N)) (blockC : W → Fin C) (k : CompiledRole N W)
    (j : ℕ) (hj : carrierPos k = some j) : j < (roleProg (L := L) (D := D) words blockC k).length := by
  cases k <;> simp only [carrierPos, reduceCtorEq, Option.some.injEq] at hj <;> subst hj
  all_goals rename_i ob
  all_goals cases ob <;> simp [roleProg]

/-- **The flagged position of a coupon or reader is a position of its program.** -/
theorem xFlagC_lt (c : Fin (withReaders T.signature).coupons) (j : ℕ) (hj : xFlagC ρ roleOf c = some j) :
    j < (progsLc ρ roleOf (d := d) (nJ := nJ) c).length := by
  induction c using Fin.addCases with
  | left c' =>
    simp only [xFlagC, couponsWithReaders, Fin.addCases_left] at hj
    simp only [progsLc, couponsWithReaders, Fin.addCases_left, couponLLc, couponLCP, couponLSP, couponLSPT,
      roleProgT_of_not_plain _ _ _ (isPlain_of_carrierPos _ _ hj), List.length_mapIdx, List.length_map]
    exact carrierPos_lt _ _ _ j hj
  | right x =>
    simp only [xFlagC, couponsWithReaders, Fin.addCases_right, readerFlag] at hj
    simp only [progsLc, couponsWithReaders, Fin.addCases_right, readerLLc, readerLC, readerLS, readerProg,
      List.length_map, List.length_mapIdx, List.length_take, List.length_finRange]
    split_ifs at hj with h1 h2
    · subst h1
      cases hj
      rw [sOf_odd]
      decide
    · subst h2
      cases hj
      rw [sOf_odd]
      decide

end Range

/-! ## Casts of matrices of words -/

section Cast

variable {n : ℕ} {dim : Fin n → ℕ} {K : Type} (s : Fin n → ℕ)

/-- Casting a strand matrix along equal words, as a function of indices. -/
theorem castMatW_eq_fun {sd : ℕ} {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (X : Matrix (WordIdx (strandDim (d := sd) s) v) (WordIdx (strandDim (d := sd) s) u) K)
    (F : List (Fin sd) → List (Fin sd) → K) (hX : ∀ y x, X y x = F (toListS s v y) (toListS s u x)) :
    ∀ y x, castMatW hu hv X y x = F (toListS s v' y) (toListS s u' x) := by
  subst hu; subst hv; exact hX

end Cast

/-! ## The local matrix parts of the coded coupons -/

section Coupons

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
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
  (par : Fin sd → ZMod 2)
  (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2)
  (secR : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Fin n × Fin n → Fin 2)
  [NeZero (closedSlots N T * posBound ρ roleOf (d := d))]
  {m R : ℕ} [NeZero R] (Tab : Fin m → Matrix (Fin sd) (Fin sd) Lp.K)
  (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) Lp.K)
  (tabL : Fin R → Fin ((withReaders T.signature).coupons + T.letters) → ConfigL d (1 + 2 * N) → Fin m × ZMod 2)
  (ℓf : Fin (lettersOfL 2 (closedSlots N T) d nJ) → Fin m)
  (κf : Fin (closedSlots N T * posBound ρ roleOf (d := d)) → Fin R)
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m) (sw : Fin T.letters → ℕ)
  (cupFlag : Fin T.letters → Option ℕ)
  {kt : ℕ}
  (M₀s : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature),
    Path J₀ ((withReaders T.signature).input a.1) → Path J₀ ((withReaders T.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) Lp.K)
  (cM₀ : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sd) (sOf ρ)) ([] : List (Fin T.letters))) Lp.K)
  (σ : Lp.K →+* Lp.K)

open scoped Notation.QTc Notation.QEntry

variable (hTab : ∀ ℓ, Tab (ℓf ℓ) = TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc ℓ)
  (hTabS : ∀ ℓ τ, TabS (ℓf ℓ) τ =
    TabLc tagTr lineR trXL eJ crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc ℓ)
  (htab : ∀ κ (c : Fin (withReaders T.signature).coupons) τL, tabL (κf κ) (Fin.castAdd T.letters c) τL =
    (ℓf (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).1,
      (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).2))
  (hphys : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1)) τ,
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      M₀s t a p q τ = if xFlagC ρ roleOf a.1 = none ∧ τ = 1 then 0 else
        atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML
          σc par t (p 0) a)

/-- A coupon code has no flagged entry. -/
theorem flags_qAtomQC_coupon (c : Fin (withReaders T.signature).coupons) (rs : TagRefsL (1 + 2 * N)) :
    ((qAtomQC QTc (false, Fin.castAdd T.letters c, rs)).filter (fun tb : QEntry => tb.2)).length =
      ((flagAt (xFlagC ρ roleOf c) (progsLc ρ roleOf (d := d) (nJ := nJ) c)).filter (·.2)).length := by
  simp only [qAtomQC, qTM, qTUp, Bool.false_eq_true, ite_false, Fin.addCases_left, flagAt_map, List.filter_map,
    List.length_map]
  rfl

end Coupons

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
