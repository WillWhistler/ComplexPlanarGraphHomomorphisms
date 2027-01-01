module

public import SymPlGH.Even.Direct.TD.TDWalkRelifts
public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWith

/-!
# The move by the unit fixes the selected words of the visits of the walk in the relifting algebra

Lemma 14.36, at the typed datum, read in the labelled frame of Section 13 (the re-lift at the lift of every
visit).

In the relifting algebra at the typed decorated program (`liftSelReliftTD`), with the output handle retyping its
outputs (`rtOut`), the walk reaches its visits from a root along the arms of its composites and tensor products. Where
the conditions of the walk at the typed datum flow (`TDWalkC'`, under the laws of the walk `TDWalkLaws`) and the move
by the unit fixes the selected word of the root at its lift, it fixes the selected word of every visit at the lift of
its input (`rowVisits_move_one_relift`):
* the first arm of a composite reads the input of the composite at the same lift;
* the second arm reads the output of the first, which keeps the re-lift (`compRelift_tdWalkC'`); so does the output of
  the first arm of every visited composite (`rowVisits_move_one_compR`);
* the first arm of a tensor product reads a term moved at its own lift, which a second move by the unit keeps
  (`liftSelReliftTD_move_move_lift`);
* the second arm reads the rest of the input, moved by the unit as the rest of the moved input
  (`tensorMoves_tdWalkC'`).
The walk with the coupons mapped reads the same algebras and the input permutations at the mapped expressions, so the
move by the unit fixes there the same selected words (`move_one_mapSigWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Rows

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) {Z : Type} (D₀Z : Z → DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vZ : Z → ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)

set_option quotPrecheck false in
local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DTZ" z:max => tdReading (D₀Z z) loT untyped hcount (vZ z) P act κ
set_option quotPrecheck false in
local notation "ARZ" z:max => liftSelReliftTD lo tl loT hτ P (D₀Z z) untyped hcount (vZ z) κ hun hunlo hlo hdual
  hmate hS
set_option quotPrecheck false in
local notation "HCZ" z:max => refCons_typed T untyped lo tl P (DTZ z) hmate hdual hlo hunlo
set_option quotPrecheck false in
local notation "HRZ" z:max => untypeSel_den_retypeRef lo tl loT hτ P (D₀Z z) untyped hcount (vZ z) κ hun hunlo hlo
  hdual
set_option quotPrecheck false in
local notation "HOZ" z:max => rtOut lo tl loT hτ P (D₀Z z) untyped hcount (vZ z) κ hun hunlo hlo hdual hmate hS

variable {S : CouponSignature R₀.letters} {d : ℕ} (X : CompressedExpansion S) (ws : WordProgram)
  (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

include hτ in
/-- **The move by the unit fixes the selected word of every visit of the walk at the lift of its input** in the
relifting algebra at the typed decorated program, with the output handle retyping its outputs
(Section 13 and Lemma 14.36): from a root where the condition of the walk along the output holds and
the move by the unit fixes the selected
word, under the laws of the walk, at every visit the condition along the output holds and the move by the unit fixes
the selected word at the lift of the input of its node. -/
theorem rowVisits_move_one_relift
    (Hout : ∀ z, CExpr S → List (Fin d) → ℕ → H → (ARZ z).Sel → (ARZ z).Sel)
    {Qt Qo : Z → CExpr S → List (Fin d) → ℕ → H → Prop} (D : Z → Prop)
    (W : ∀ z, D z → TDWalkLaws T readers hreaders untyped hun act PT (DTZ z) hunlo hS (HCZ z) lo P (HRZ z) X ws inProgram
      outP ((HOZ z) (Hout z)) (Qt z) (Qo z))
    (hact1 : ∀ t, act t 1 = 1) {v₀ : RowVisit S H Z (fun z => (ARZ z).Sel) d}
    (hJ₀ : ∀ z, D z → TDWalkC' T readers hreaders untyped hun act PT (DTZ z) hunlo hS (HCZ z) lo P (HRZ z) X ws outP
      (Qo z) v₀.node (v₀.y z) v₀.off v₀.ρ (v₀.σ z))
    (h₀ : ∀ z, D z → (ARZ z).move 1 (permLift (inProgram v₀.node) v₀.ρ) (v₀.σ z) = v₀.σ z)
    {v : RowVisit S H Z (fun z => (ARZ z).Sel) d}
    (hv : RowVisits code act inProgram outP ws (fun z => ARZ z) (fun z => (HOZ z) (Hout z)) carries island v₀ v) :
    ∀ z, D z → TDWalkC' T readers hreaders untyped hun act PT (DTZ z) hunlo hS (HCZ z) lo P (HRZ z) X ws outP (Qo z)
        v.node (v.y z) v.off v.ρ (v.σ z) ∧
      (ARZ z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z) = v.σ z := by
  have hact' : ∀ g, act 1 g = g := act_one_of hτ.act hτ.mul
  induction hv with
  | root => exact fun z hz => ⟨hJ₀ z hz, h₀ z hz⟩
  | @compL v f g _ hn _ ih =>
      intro z hz
      obtain ⟨hJ, hF⟩ := ih z hz
      rw [hn] at hJ hF
      obtain ⟨E, ps, hE⟩ := (W z hz).expandsO _ _ _ _ (NodesFit.here outP _ _ _ _ hJ.1)
      obtain ⟨u, v', w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      have hin : inProgram (.comp f g) = inProgram f := by rw [(W z hz).inP_eq _ hE, (W z hz).inP_eq f hf]
      refine ⟨(tdWalkC'_comp (code := code) (W z hz) hJ).1, ?_⟩
      show (ARZ z).move 1 (permLift (inProgram f) v.ρ) (v.σ z) = v.σ z
      rw [← hin]
      exact hF
  | @compR v f g _ hn _ ih =>
      intro z hz
      obtain ⟨hJ, hF⟩ := ih z hz
      rw [hn] at hJ hF
      obtain ⟨E, ps, hE⟩ := (W z hz).expandsO _ _ _ _ (NodesFit.here outP _ _ _ _ hJ.1)
      obtain ⟨u, v', w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      have hin : inProgram (.comp f g) = inProgram f := by rw [(W z hz).inP_eq _ hE, (W z hz).inP_eq f hf]
      have hmv : (ARZ z).move 1 (permLift (inProgram f) v.ρ) (v.σ z) = v.σ z := by
        rw [← hin]
        exact hF
      refine ⟨?_, ?_⟩
      · show TDWalkC' T readers hreaders untyped hun act PT (DTZ z) hunlo hS (HCZ z) lo P (HRZ z) X ws outP (Qo z) g
          ((v.y z).drop (nVars f)) (v.off + nWord f) v.ρ (outOL code act inProgram outP ws (ARZ z) ((HOZ z) (Hout z)) f
            ((v.y z).take (nVars f)) v.off v.ρ ((ARZ z).move 1 (permLift (inProgram f) v.ρ) (v.σ z)))
        rw [hmv]
        exact (tdWalkC'_comp (code := code) (W z hz) hJ).2
      · exact compRelift_tdWalkC' (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (P := P) (D₀ := D₀Z z)
          (untyped := untyped) (hcount := hcount) (vals := vZ z) (κ := κ) (hun := hun) (hunlo := hunlo) (hlo := hlo)
          (hdual := hdual) (hmate := hmate) (hS := hS) (X := X) (ws := ws) (code := code) (inProgram := inProgram)
          (outP := outP) (Hout z) (W z hz) hJ
  | @tensorL v f g _ hn ih =>
      intro z hz
      obtain ⟨hJ, -⟩ := ih z hz
      rw [hn] at hJ
      refine ⟨(tdWalkC'_tensor (W z hz) hJ _ _).1, ?_⟩
      refine (liftSelReliftTD_move_move_lift lo tl loT hτ P (D₀Z z) untyped hcount (vZ z) κ hun hunlo hlo hdual hmate
        hS 1 _ (permLift (inProgram f) (permLift (outP g) v.ρ)) (permLift (inProgram f) (permLift (outP g) v.ρ)) _).trans ?_
      rw [inv_mul_cancel, hact', one_mul]
      rfl
  | @tensorR v f g _ hn ih =>
      intro z hz
      obtain ⟨hJ, hF⟩ := ih z hz
      rw [hn] at hJ hF
      refine ⟨(tdWalkC'_tensor (W z hz) hJ 1 1).2, ?_⟩
      have h := (tensorMoves_tdWalkC' (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (P := P) (D₀ := D₀Z z)
        (untyped := untyped) (hcount := hcount) (vals := vZ z) (κ := κ) (hun := hun) (hunlo := hunlo) (hlo := hlo)
        (hdual := hdual) (hmate := hmate) (hS := hS) (X := X) (ws := ws) (code := code) (inProgram := inProgram) (outP := outP)
        (W z hz) hact1 hact' hJ).2
      rw [hF] at h
      exact h.symm

include hτ in
/-- **The move by the unit fixes the output of the first arm of every visited composite at the lift of the input of
the second arm** (the premise `hone` at the visits; Section 13), under the hypotheses of
`rowVisits_move_one_relift`. -/
theorem rowVisits_move_one_compR
    (Hout : ∀ z, CExpr S → List (Fin d) → ℕ → H → (ARZ z).Sel → (ARZ z).Sel)
    {Qt Qo : Z → CExpr S → List (Fin d) → ℕ → H → Prop} (D : Z → Prop)
    (W : ∀ z, D z → TDWalkLaws T readers hreaders untyped hun act PT (DTZ z) hunlo hS (HCZ z) lo P (HRZ z) X ws inProgram
      outP ((HOZ z) (Hout z)) (Qt z) (Qo z))
    (hact1 : ∀ t, act t 1 = 1) {v₀ : RowVisit S H Z (fun z => (ARZ z).Sel) d}
    (hJ₀ : ∀ z, D z → TDWalkC' T readers hreaders untyped hun act PT (DTZ z) hunlo hS (HCZ z) lo P (HRZ z) X ws outP
      (Qo z) v₀.node (v₀.y z) v₀.off v₀.ρ (v₀.σ z))
    (h₀ : ∀ z, D z → (ARZ z).move 1 (permLift (inProgram v₀.node) v₀.ρ) (v₀.σ z) = v₀.σ z)
    {v : RowVisit S H Z (fun z => (ARZ z).Sel) d}
    (hv : RowVisits code act inProgram outP ws (fun z => ARZ z) (fun z => (HOZ z) (Hout z)) carries island v₀ v)
    {f g : CExpr S} (hn : v.node = .comp f g) :
    ∀ z, D z → (ARZ z).move 1 (permLift (inProgram g) v.ρ) (outOL code act inProgram outP ws (ARZ z) ((HOZ z) (Hout z)) f
        ((v.y z).take (nVars f)) v.off v.ρ ((ARZ z).move 1 (permLift (inProgram f) v.ρ) (v.σ z))) =
      outOL code act inProgram outP ws (ARZ z) ((HOZ z) (Hout z)) f ((v.y z).take (nVars f)) v.off v.ρ
        ((ARZ z).move 1 (permLift (inProgram f) v.ρ) (v.σ z)) := by
  intro z hz
  have hJ := (rowVisits_move_one_relift lo tl loT hτ P D₀Z untyped hcount vZ κ hun hunlo hlo hdual hmate hS X ws code
    inProgram outP carries island Hout D W hact1 hJ₀ h₀ hv z hz).1
  rw [hn] at hJ
  exact compRelift_tdWalkC' (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (P := P) (D₀ := D₀Z z)
    (untyped := untyped) (hcount := hcount) (vals := vZ z) (κ := κ) (hun := hun) (hunlo := hunlo) (hlo := hlo)
    (hdual := hdual) (hmate := hmate) (hS := hS) (X := X) (ws := ws) (code := code) (inProgram := inProgram) (outP := outP)
    (Hout z) (W z hz) hJ

end Rows

section Mirror

variable {n : ℕ} {S S' : CouponSignature n} {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}

end Mirror

end SymPlGH.Record.Direct
