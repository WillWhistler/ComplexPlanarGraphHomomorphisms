module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTwistTables
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The kernels of the coded coupons of type Q at a twist

See Lemma 17.27.

The kinds of the coupons and readers in the table of the kinds (`qTM`) carry their programs over the labelled letters
read in any alphabet through maps of the letters and of the cells (`mapEntry ℓf κf`), with the carrier flagged
(`xFlagC`). When the letters of the alphabet at the images are the labelled letters, their twisted parts the labelled
letters at the twist (`twFrL`, `twFrRL` at the carrier slots `qCar`), and the cells at the coupon kinds the images of
the labelled cells, the moves at a twist of an unreflected coded coupon are the moves of its labelled program over the
letters at the twist (`secMoves_coupon`). Its kernel is therefore the strand matrix at the twist of the atom at the
label of its left face where the check of the law passes and zero where it fails (`kern_secMoves_coupon_pass`,
`kern_secMoves_coupon_fail`).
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

/-! ## Flags of mapped lists -/

section Flags

variable {α β : Type} (p : Option ℕ) (f : α → β)

/-- Flagging commutes with mapping. -/
theorem flagFrom_map : ∀ (i : ℕ) (l : List α),
    flagFrom p i (l.map f) = (flagFrom p i l).map fun tb => (f tb.1, tb.2)
  | _, [] => rfl
  | i, e :: l => by simp [flagFrom, flagFrom_map (i + 1) l]

/-- **Flagging a mapped list is mapping the flagged list.** -/
theorem flagAt_map (l : List α) : flagAt p (l.map f) = (flagAt p l).map fun tb => (f tb.1, tb.2) :=
  flagFrom_map p f 0 l

end Flags

/-! ## Move codes read in another alphabet -/

section Codes

variable {m m' : ℕ} {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (ℓf : Fin m → Fin m')

/-- A move code with its letter read through a map of the letters. -/
def mapMoveCode (μ : MoveCode m) : MoveCode m' := (μ.1, μ.2.1, ℓf μ.2.2.1, μ.2.2.2)

/-- For a constant table, relabelling a code does not change its move. -/
theorem toMove_mapMoveCode (μ : MoveCode m) (M : Matrix (Fin sd) (Fin sd) K) :
    (mapMoveCode ℓf μ).decode.1.toMove (fun _ => M) = μ.decode.1.toMove (fun _ => M) := by
  obtain ⟨kd, pos, ℓ, sh⟩ := μ
  simp only [MoveCode.decode, mapMoveCode]
  fin_cases kd <;> simp [SMove.toMove]

/-- The move of a relabelled code is the move with the relabelled table. -/
theorem codeMove_mapMoveCode (Tab : Fin m' → Matrix (Fin sd) (Fin sd) K) (μ : MoveCode m) :
    (codeMove Tab (mapMoveCode ℓf μ)).1 = μ.decode.1.toMove (fun _ => Tab (ℓf μ.2.2.1)) := by
  rw [codeMove_fst_eq]
  exact toMove_mapMoveCode ℓf μ _

variable {R R' nA nA' D nC : ℕ} [NeZero D] (κf : Fin R → Fin R')
  (tab : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2) (tab' : Fin R' → Fin nA' → ConfigL D nC → Fin m' × ZMod 2)

/-- **An entry read through maps of the letters and the cells instantiates to the mapped code** when the cells are
the images of the cells at the kind. -/
theorem instLocalL_mapEntry (k : Fin nA) (k' : Fin nA') (τL : ConfigL D nC)
    (ht : ∀ κ, tab' (κf κ) k' τL = (ℓf (tab κ k τL).1, (tab κ k τL).2)) (e : LocalEntry m R) :
    instLocalL tab' k' τL (mapEntry ℓf κf e) = mapMoveCode ℓf (instLocalL tab k τL e) := by
  obtain ⟨⟨kd, pos, ℓ, sh⟩, b, κ⟩ := e
  cases b
  · rfl
  · simp only [instLocalL, mapEntry, ↓reduceIte, mapMoveCode, ht κ]

end Codes

/-! ## The coded coupons -/

section Coupons

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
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

open scoped Notation.QTc SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TwL

set_option hygiene false in
local notation "TbL" => tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc

variable (hTab : ∀ ℓ, Tab (ℓf ℓ) = TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc ℓ)
  (hTabS : ∀ ℓ τ, TabS (ℓf ℓ) τ =
    TabLc tagTr lineR trXL eJ crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc ℓ)
  (htab : ∀ κ (c : Fin (withReaders T.signature).coupons) τL, tabL (κf κ) (Fin.castAdd T.letters c) τL =
    (ℓf (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).1,
      (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).2))

include hTab hTabS htab in
/-- **The moves at a twist of an unreflected coded coupon are the moves of its labelled program over the letters at
the twist** (Lemma 17.27, Clifford summands): the flagged carrier entry reads the twisted part of its letter, which is
the letter at the twist, and the other entries read the sector-blind letters, which agree with the letters at the
twist off the carriers. -/
theorem secMoves_coupon (c : Fin (withReaders T.signature).coupons) (rs : TagRefsL (1 + 2 * N))
    (z : List (Fin d) × List (Fin d)) (τ : Fin 2) :
    secMoves Tab TabS tabL z τ (qAtomQC QTc (false, Fin.castAdd T.letters c, rs)) =
      (progAtL (TwL τ) (progsLc ρ roleOf (d := d) (nJ := nJ)) TbL c (refConfigL z rs)).map Prod.fst := by
  have hq : QTc (false, Fin.castAdd T.letters c) =
      (flagAt (xFlagC ρ roleOf c) (progsLc ρ roleOf (d := d) (nJ := nJ) c)).map
        fun tb => (mapEntry ℓf κf tb.1, tb.2) := by
    simp only [qTM, qTUp, Bool.false_eq_true, ite_false, Fin.addCases_left]
    exact flagAt_map _ _ _
  have hr : (progAtL (TwL τ) (progsLc ρ roleOf (d := d) (nJ := nJ)) TbL c (refConfigL z rs)).map Prod.fst =
      (flagAt (xFlagC ρ roleOf c) (progsLc ρ roleOf (d := d) (nJ := nJ) c)).map
        fun tb => (localMoveL (TwL τ) TbL c (refConfigL z rs) tb.1).1 := by
    unfold progAtL
    conv_lhs => rw [← map_fst_flagFrom (xFlagC ρ roleOf c) 0 (progsLc ρ roleOf (d := d) (nJ := nJ) c)]
    simp only [List.map_map]
    rfl
  rw [hr]
  simp only [secMoves, qAtomQC, hq, List.map_map]
  refine List.map_congr_left fun tb htb => ?_
  simp only [Function.comp_apply, instantiateRefL_place]
  rw [instLocalL_mapEntry ℓf κf TbL tabL c (Fin.castAdd T.letters c) (refConfigL z rs) (fun κ => htab κ c _)]
  unfold localMoveL
  cases hb : tb.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [codeMove_mapMoveCode, hTab,
      hfix_qCar ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc secF secR c (refConfigL z rs) τ tb htb hb,
      codeMove_fst_eq]
  · simp only [↓reduceIte]
    rw [toMove_mapMoveCode]
    simp only [mapMoveCode]
    rw [hTabS, codeMove_fst_eq]

end Coupons

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
