module

public import SymPlGH.Paper.Section14WrapCrossBandIds
public import SymPlGH.Paper.Section14WrapCrossBandLabels

/-!
# The wrap by the empty band (Lemma 14.51 with no letter)

The expansion of the wrap by the empty band round a disc `Y` (`bandX [] Y`) is `Y` beside and between identities of
the empty word: at consistent labels its value at the lifts is that of `Y` at the labels of the wrapped disc
(`heq_unitL_bandX_nil`), so its value at a station is that of `Y` at the same lift and station
(`stationRow_bandX_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

set_option maxHeartbeats 4000000 in
/-- **The value at the lifts of the wrap by the empty band is that of the wrapped disc**, at consistent labels. -/
theorem heq_unitL_bandX_nil (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {w : List (Fin n)}
    (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX rc ([] : List ι) Y))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandX rc ([] : List ι) Y) μ) :
    HEq (T.unitL laws mat A readers hreaders ρ (bandX rc ([] : List ι) Y) μ)
      (T.unitL laws mat A readers hreaders ρ Y (bandInner rc ([] : List ι) Y μ)) := by
  have hG := NatOne.unitL_eq_one (laws := laws) (T := T) (mat := mat) (A := A) (act := act)
    (hreaders := hreaders) (e := Expr.tensor (Expr.id (S := S) []) (bandCupE rc ([] : List ι))) hA hT
    (natOne_tensor (natOne_id []) (natOne_id [] : NatOne (laws := laws) T mat A (bandCupE rc ([] : List ι)))) ρ
    μ.2.1 hc.1
  rw [T.unitL_comp hA ρ _ _ μ hc]
  erw [hG, Matrix.mul_one]
  have hc2 := hc.2.1
  have hν := castSourceLab_castSourceLabInv (bandW_eq fa fb ([] : List ι)) _ μ.2.2
  have hcν := (castSourceLab_consistent_iff (laws := laws) (T := T) (mat := mat) (A := A) (act := act) ρ
    (bandW_eq fa fb ([] : List ι)) _ (castSourceLabInv (bandW_eq fa fb ([] : List ι)) _ μ.2.2)).mp (by
      rw [hν]; exact hc2)
  have e1 := castSourceLab_unitL (laws := laws) (T := T) (mat := mat) (A := A) (hreaders := hreaders)
    ρ (bandW_eq fa fb ([] : List ι)) _ (castSourceLabInv (bandW_eq fa fb ([] : List ι)) _ μ.2.2)
  rw [hν] at e1
  refine e1.trans ?_
  have hB := NatOne.unitL_eq_one (laws := laws) (T := T) (mat := mat) (A := A) (act := act)
    (hreaders := hreaders) hA hT (natOne_tensor (natOne_idsE (S := S) (laws := laws) (T := T) (mat := mat) (A := A)
      (bandLeftW fa ([] : List ι))) (natOne_idsE (bandRightW fb ([] : List ι)))) ρ _ hcν.1
  rw [T.unitL_comp hA ρ _ _ _ hcν]
  erw [hB, Matrix.mul_one]
  exact T.heq_unitL_sandwich_nil (hreaders := hreaders) laws hA hT ρ Y _ hcν.2.1

set_option maxHeartbeats 4000000 in
/-- **The value of the wrap by the empty band at a station is that of the wrapped disc** at the same lift and station,
at consistent labels. -/
theorem stationRow_bandX_nil (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {w : List (Fin n)}
    (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX rc ([] : List ι) Y))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandX rc ([] : List ι) Y) μ)
    (tw : TSel readers) (hw : tw.letters = bandLeftW fa ([] : List ι) ++ (w ++ bandRightW fb ([] : List ι)))
    (hw' : tw.letters = w) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (bandX rc ([] : List ι) Y) μ tw hw c =
      stationRow ML T mat A readers hreaders ρ Y (bandInner rc ([] : List ι) Y μ) tw hw' c :=
  stationRow_eq_of_heq_unitL ML ρ (by simp [bandLeftW, bandRightW]) _ Y μ _
    (heq_unitL_bandX_nil rc hA hT ρ Y μ hc) tw hw c

end SymPlGH.Paper.StepsDiscs
