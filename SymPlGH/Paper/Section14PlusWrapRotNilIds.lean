module

public import SymPlGH.Paper.Section14WrapCrossBandIds
public import SymPlGH.Paper.Section14WrapCrossBandLabels
public import SymPlGH.Paper.Section14WrapCrossGateWordIds

/-!
# A crossing wrap whose crossings are identities is a band at the lifts (Lemma 14.51)

A wrap of a rotation whose two sides are identities has the empty port and, as its crossings, the composite
`(1_[] ⊗ 1_Y) ; (1_Y ⊗ 1_[])` of identities. Its expansion is that of a crossing wrap (`wrapYE`) with the identity of
the empty port and crossings `χ` that are an expression of identities (`Expr.IdOnly`). At consistent labels an
expression of identities has the value `1` at the lifts and the top label `1` (`unitL_idOnly`), so the expansion has,
at the lifts, the value of the expansion of the wrap by the band `Y` round the same disc (`bandIn`), at the labels
`nilChiLab` (`unitL_wrapYE_nilChi`), which are consistent and carry the labels of the wrapped disc unchanged
(`bandInner_nilChiLab`). So its value at a station is that of the band (`stationRow_wrapYE_nilChi`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **An expression of identities has the value `1` at the lifts and the top label `1`**, at consistent labels. -/
theorem unitL_idOnly (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e → ∀ ℓ : Expr.Labels R.Perms readers e,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
      HEq (T.unitL laws mat A readers hreaders ρ e ℓ)
          (1 : Matrix (R.Reg × WordIdx T.dim u) (R.Reg × WordIdx T.dim u) L.K) ∧ Expr.top e ℓ = 1
  | _, _, _, .coupon _, h, _, _ => h.elim
  | ρ, _, _, .id w, _, ℓ, hc => ⟨heq_of_eq (T.unitL_id hA ρ w ℓ hc), hc⟩
  | _, _, _, .read _, h, _, _ => h.elim
  | ρ, _, _, .comp (v := v) (w := w) f g, h, ℓ, hc => by
      have hf := unitL_idOnly hA hT ρ f h.1 ℓ.2.1 hc.1
      have hg := unitL_idOnly hA hT ρ g h.2 ℓ.2.2 hc.2.1
      have ef := Expr.IdOnly.eq f h.1
      have eg := Expr.IdOnly.eq g h.2
      subst ef eg
      refine ⟨heq_of_eq ?_, ?_⟩
      · rw [T.unitL_comp hA ρ f g ℓ hc, eq_of_heq hf.1, eq_of_heq hg.1, Matrix.mul_one]
      · change ℓ.1 = 1
        rw [hc.2.2, hf.2, hg.2, RecordDatum.act_one_right laws hA, mul_one]
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ, hc => by
      have hf := unitL_idOnly hA hT (leftLift T.σ v' ρ) f h.1 ℓ.2.1 hc.1
      have hg := unitL_idOnly hA hT ρ g h.2 ℓ.2.2 hc.2.1
      have ef := Expr.IdOnly.eq f h.1
      have eg := Expr.IdOnly.eq g h.2
      subst ef eg
      refine ⟨heq_of_eq ?_, ?_⟩
      · have hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
            (Expr.tensor (Expr.id (S := S) u) (Expr.id u')) ((1 : R.Perms), (1 : R.Perms), (1 : R.Perms)) := by
          refine ⟨rfl, rfl, ?_⟩
          change (1 : R.Perms) = 1 * act _ 1
          rw [RecordDatum.act_one_right laws hA, mul_one]
        rw [unitL_tensor_congr hA hT ρ f (Expr.id u) g (Expr.id u') ℓ ((1 : R.Perms), (1 : R.Perms), (1 : R.Perms))
          hc hc' ((eq_of_heq hf.1).trans (unitL_id_one hA _ u).symm)
          ((eq_of_heq hg.1).trans (unitL_id_one hA _ u').symm) hg.2]
        exact (natOne_tensor (natOne_id (laws := laws) (T := T) (mat := mat) (A := A) u)
          (natOne_id u')).unitL_eq_one hA hT ρ _ hc'
      · change ℓ.1 = 1
        rw [hc.2.2, hf.2, hg.2, RecordDatum.act_one_right laws hA, mul_one]

section NilChi

variable {Lw Rd Cw vd : List (Fin n)}

set_option quotPrecheck false
set_option hygiene false
/-- The expansion of a crossing wrap with the empty port and crossings `χ` round `ed`. -/
local notation "𝐘" => wrapYE (Expr.id (S := S) []) cupE (idsE Lw) (idsE Rd) chiE ed h₁
/-- The expansion of the wrap by the band round `ed`. -/
local notation "𝐁" => bandIn cupE (Expr.tensor (idsE (S := S) Lw) (idsE Rd)) (idsE Lw) (idsE Rd) ed h
/-- The composite after the cups in the crossing wrap. -/
local notation "𝐌𝐘" => Expr.comp (Expr.tensor chiE (idsE (S := S) Rd))
  (SymPlGH.Record.Direct.castSource (List.append_assoc Lw [] Rd).symm
    (Expr.tensor (idsE Lw) (Expr.tensor ed (idsE Rd))))
/-- The composite after the cups in the band. -/
local notation "𝐌𝐁" => Expr.comp (Expr.tensor (idsE (S := S) Lw) (idsE Rd))
  (Expr.tensor (idsE Lw) (Expr.tensor ed (idsE Rd) : Expr S ([] ++ Rd) (vd ++ Rd)))
local notation "𝐂" => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
local notation "𝐕" => T.unitL laws mat A readers hreaders

variable (laws T mat A) in
/-- **The labels of the band from the labels of a crossing wrap whose crossings are identities**: the labels of the
cups and of the identities round the wrapped disc kept, the labels `1` at the identities of the band and its dual. -/
def nilChiLab (cupE : Expr S [] Cw) (chiE : Expr S ([] ++ Lw) (Lw ++ [])) (ed : Expr S [] vd)
    (h₁ : ([] ++ Lw) ++ Rd = [] ++ Cw) (h : Lw ++ Rd = [] ++ Cw) (μ : Expr.Labels R.Perms readers 𝐘) :
    Expr.Labels R.Perms readers 𝐁 :=
  (μ.1, μ.2.1, castSourceLab h 𝐌𝐁 ((castSourceLabInv h₁ 𝐌𝐘 μ.2.2).1,
    natLab (laws := laws) (T := T) (mat := mat) (A := A) _ (natOne_tensor (natOne_idsE Lw) (natOne_idsE Rd)),
    castSourceLabInv (List.append_assoc Lw [] Rd).symm _ (castSourceLabInv h₁ 𝐌𝐘 μ.2.2).2.2))

set_option maxHeartbeats 4000000 in
/-- **A crossing wrap with the empty port whose crossings are identities has, at the lifts, the value of the wrap by
the band round the same disc**, at the labels `nilChiLab`, which are consistent; at consistent labels. -/
theorem unitL_wrapYE_nilChi (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (cupE : Expr S [] Cw)
    (chiE : Expr S ([] ++ Lw) (Lw ++ [])) (hχ : Expr.IdOnly chiE) (ed : Expr S [] vd)
    (h₁ : ([] ++ Lw) ++ Rd = [] ++ Cw) (h : Lw ++ Rd = [] ++ Cw) (μ : Expr.Labels R.Perms readers 𝐘)
    (hc : 𝐂 ρ 𝐘 μ) :
    𝐕 ρ 𝐘 μ = 𝐕 ρ 𝐁 (nilChiLab laws T mat A cupE chiE ed h₁ h μ) ∧
      𝐂 ρ 𝐁 (nilChiLab laws T mat A cupE chiE ed h₁ h μ) := by
  have hN : NatOne (laws := laws) T mat A (Expr.tensor (idsE (S := S) Lw) (idsE Rd)) :=
    natOne_tensor (natOne_idsE Lw) (natOne_idsE Rd)
  set ℓ := castSourceLabInv h₁ 𝐌𝐘 μ.2.2 with hℓ
  have hμ2 : μ.2.2 = castSourceLab h₁ 𝐌𝐘 ℓ := (castSourceLab_castSourceLabInv h₁ _ μ.2.2).symm
  have hcM : 𝐂 ρ 𝐌𝐘 ℓ := by
    have := hc.2.1
    rw [hμ2] at this
    exact (castSourceLab_consistent_iff ρ h₁ _ ℓ).mp this
  set ℓW := castSourceLabInv (List.append_assoc Lw [] Rd).symm
    (Expr.tensor (idsE Lw) (Expr.tensor ed (idsE Rd))) ℓ.2.2 with hℓW
  have hℓ2 : ℓ.2.2 = castSourceLab (List.append_assoc Lw [] Rd).symm _ ℓW :=
    (castSourceLab_castSourceLabInv _ _ ℓ.2.2).symm
  have hcW : 𝐂 ρ (Expr.tensor (idsE Lw) (Expr.tensor ed (idsE Rd))) ℓW := by
    have := hcM.2.1
    rw [hℓ2] at this
    exact (castSourceLab_consistent_iff ρ _ _ ℓW).mp this
  have hχR := unitL_idOnly (hreaders := hreaders) hA hT ρ (Expr.tensor chiE (idsE (S := S) Rd))
    ⟨hχ, idOnly_idsE Rd⟩ ℓ.2.1 hcM.1
  have hNt : Expr.top (Expr.tensor (idsE (S := S) Lw) (idsE Rd))
      (natLab (laws := laws) (T := T) (mat := mat) (A := A) _ hN : Expr.Labels R.Perms readers _) = 1 :=
    hN.top_eq_one hA ρ _ (natLab_consistent hA _ hN ρ)
  -- the labels of the composite of the band
  let ℓ' : Expr.Labels R.Perms readers 𝐌𝐁 :=
    (ℓ.1, natLab (laws := laws) (T := T) (mat := mat) (A := A) _ hN, ℓW)
  have hc' : 𝐂 ρ 𝐌𝐁 ℓ' := by
    refine ⟨natLab_consistent hA _ hN ρ, hcW, ?_⟩
    change ℓ.1 = Expr.top _ ℓW * act _ (Expr.top _ (natLab (laws := laws) (T := T) (mat := mat) (A := A) _ hN))
    rw [hNt, RecordDatum.act_one_right laws hA, mul_one, hcM.2.2, hχR.2, RecordDatum.act_one_right laws hA,
      mul_one, hℓ2, castSourceLab_top]
  have hMM : 𝐕 ρ 𝐌𝐘 ℓ = 𝐕 ρ 𝐌𝐁 ℓ' := by
    rw [T.unitL_comp hA ρ _ _ ℓ hcM, T.unitL_comp hA ρ _ _ ℓ' hc']
    refine eq_of_heq ?_
    rw [hN.unitL_eq_one hA hT ρ _ (natLab_consistent hA _ hN ρ), Matrix.mul_one]
    refine (heq_mul_words (T := T) rfl (List.append_assoc Lw [] Rd) rfl
      (X' := 𝐕 ρ (Expr.tensor (idsE Lw) (Expr.tensor ed (idsE Rd))) ℓW)
      (Y' := (1 : Matrix (R.Reg × WordIdx T.dim (Lw ++ Rd)) (R.Reg × WordIdx T.dim (Lw ++ Rd)) L.K)) ?_ hχR.1).trans ?_
    · rw [hℓ2]
      exact castSourceLab_unitL ρ _ _ ℓW
    · exact heq_of_eq (Matrix.mul_one _)
  have hcB2 : 𝐂 ρ (SymPlGH.Record.Direct.castSource h 𝐌𝐁) (castSourceLab h 𝐌𝐁 ℓ') :=
    (castSourceLab_consistent_iff ρ h _ ℓ').mpr hc'
  have hcB : 𝐂 ρ 𝐁 (nilChiLab laws T mat A cupE chiE ed h₁ h μ) := by
    refine ⟨hc.1, hcB2, ?_⟩
    change μ.1 = Expr.top _ (castSourceLab h 𝐌𝐁 ℓ') * act _ (Expr.top _ μ.2.1)
    rw [castSourceLab_top, hc.2.2, hμ2, castSourceLab_top]
    rfl
  refine ⟨?_, hcB⟩
  rw [T.unitL_comp hA ρ _ _ μ hc, T.unitL_comp hA ρ _ _ _ hcB]
  congr 1
  refine eq_of_heq ?_
  rw [hμ2]
  refine (castSourceLab_unitL ρ h₁ _ ℓ).trans ?_
  rw [hMM]
  exact (castSourceLab_unitL ρ h _ ℓ').symm

/-- **The labels of the band from a crossing wrap whose crossings are identities carry the labels of the wrapped disc
unchanged.** -/
theorem nilChiLab_inner (cupE : Expr S [] Cw) (chiE : Expr S ([] ++ Lw) (Lw ++ [])) (ed : Expr S [] vd)
    (h₁ : ([] ++ Lw) ++ Rd = [] ++ Cw) (h : Lw ++ Rd = [] ++ Cw) (μ : Expr.Labels R.Perms readers 𝐘) :
    (castSourceLabInv h 𝐌𝐁 (nilChiLab laws T mat A cupE chiE ed h₁ h μ).2.2).2.2.2.2.2.1 = wrapYInner μ := by
  change (castSourceLabInv h 𝐌𝐁 (castSourceLab h 𝐌𝐁 _)).2.2.2.2.2.1 = _
  rw [castSourceLabInv_castSourceLab]
  rfl

/-- **The labels of the wrapped disc** read off the labels `nilChiLab` of a wrap by a band are those of the crossing
wrap (`bandInner` at `bandX`). -/
theorem bandInner_nilChiLab {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x]) (Xs : List ι)
    (chiE : Expr S ([] ++ bandLeftW fa Xs) (bandLeftW fa Xs ++ [])) (ed : Expr S [] vd)
    (h₁ : ([] ++ bandLeftW fa Xs) ++ bandRightW fb Xs = [] ++ bandCupW fa fb Xs)
    (μ : Expr.Labels R.Perms readers
      (wrapYE (Expr.id (S := S) []) (bandCupE rc Xs) (idsE (bandLeftW fa Xs)) (idsE (bandRightW fb Xs)) chiE ed h₁)) :
    bandInner rc Xs ed (nilChiLab laws T mat A (bandCupE rc Xs) chiE ed h₁ (bandW_eq fa fb Xs) μ) =
      wrapYInner μ :=
  nilChiLab_inner (laws := laws) (T := T) (mat := mat) (A := A) _ _ _ _ _ μ

/-- **A crossing wrap with the empty port whose crossings are identities has, at a station, the value of the wrap by
the band round the same disc**, at the labels `nilChiLab`; at consistent labels. -/
theorem stationRow_wrapYE_nilChi (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (cupE : Expr S [] Cw) (chiE : Expr S ([] ++ Lw) (Lw ++ [])) (hχ : Expr.IdOnly chiE) (ed : Expr S [] vd)
    (h₁ : ([] ++ Lw) ++ Rd = [] ++ Cw) (h : Lw ++ Rd = [] ++ Cw) (μ : Expr.Labels R.Perms readers 𝐘)
    (hc : 𝐂 ρ 𝐘 μ) (tw : TSel readers) (hw : tw.letters = Lw ++ (vd ++ Rd)) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ 𝐘 μ tw hw c =
      stationRow ML T mat A readers hreaders ρ 𝐁 (nilChiLab laws T mat A cupE chiE ed h₁ h μ) tw hw c :=
  stationRow_eq_of_heq_unitL ML ρ rfl _ _ μ _
    (heq_of_eq (unitL_wrapYE_nilChi hA hT ρ cupE chiE hχ ed h₁ h μ hc).1) tw hw c

end NilChi

end SymPlGH.Paper.StepsDiscs
