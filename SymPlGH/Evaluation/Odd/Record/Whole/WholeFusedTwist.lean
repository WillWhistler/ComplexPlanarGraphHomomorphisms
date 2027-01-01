module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPieceWholeLaw
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotConjFrobRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole turned fused actions of a twisted vacuum are twisted (Lemmas 13.27 and 15.17)

Lemmas 13.27 and 15.17 (the slot arrows act by conjugation with `α_g`).

The whole turned left action of a vacuum on a fused pair word is built from the turned action `turnedSideRU` on the
letter `d`, the projection `e` of the host and, on the side `false`, the passage of the host over `dᵛ`
(`RecordVacua.fusedLactOf`, `RecordVacua.fusedRactOf` for the right action). The slot twist commutes with every step,
so when these three maps are the twists by one slot permutation of maps `S₀`, `e₀`, `p₀`, the whole turned action is
the twist of the action built from `S₀`, `e₀`, `p₀` (`RecordVacua.wholeFusedLactO_eq_otwist`,
`RecordVacua.wholeFusedRactO_eq_otwist`). The scale factors out (`RecordVacua.fusedLactOf_smul`), and a twist moves
the elements of a reading on right multiplications by the slot action (`RecordDatum.unitValC_otwist_pins`), so the
chart of the whole turned action is read on right multiplications as soon as the chart of the untwisted action is
(`RecordVacua.wordMatChart_wholeFusedLact_pins`, `RecordVacua.wordMatChart_wholeFusedRact_pins`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

open scoped Kronecker in
/-- **A reading on right multiplications under a slot twist** (Lemma 13.27): if `U(f) = ∑_s R'_(b_s) ⊗ P_s`, then
`U(otwist g f) = ∑_s R'_(α_g b_s) ⊗ P_s`. -/
theorem unitValC_otwist_pins (g : R.Perms) {u v : List (Fin R.letters)} (f : R.OMap u v)
    {m' : Matrix R.Reg (R.Reg × R.Reg) ℂ} (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m' i (a, b))
    {T : Type} [Fintype T] (bv : T → R.Reg → ℂ) (P : T → Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ)
    (hU : R.unitValC laws f = ∑ s, rightMulM m' (bv s) ⊗ₖ P s) :
    R.unitValC laws (otwist laws g f) =
      ∑ s, rightMulM m' ((R.slotAction g).map L.complexEmbedding *ᵥ bv s) ⊗ₖ P s := by
  have hk : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix R.Reg R.Reg L.K),
      (A ⊗ₖ (1 : Matrix Y Y L.K)).map L.complexEmbedding =
        A.map L.complexEmbedding ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intro Y _ _ A
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite L.complexEmbedding]
  have e : R.unitValC laws (otwist laws g f) = (slotTwist g (atUnit (R.regAlgebra laws) f)).map L.complexEmbedding :=
    congrArg (fun M => M.map L.complexEmbedding) (atUnit_otwist laws g f)
  have hU' : (atUnit (R.regAlgebra laws) f).map L.complexEmbedding = ∑ s, rightMulM m' (bv s) ⊗ₖ P s := hU
  rw [e, slotTwist, Matrix.map_mul, Matrix.map_mul, hk, hk, hU', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    R.slotAction_conj_rightMulM laws g hm]

namespace RecordVacua

variable (X : RecordVacua laws) {d : Fin R.letters}

/-- **The whole turned left action on a fused pair word built from its parts** (Lemma 15.17): the action `S₀` on `d`
after the projection `e₀` of the host at the scale `ξ`; on `[d, dᵛ]` beside `dᵛ`, on `[dᵛ, d]` after the passage `p₀`
of the host over `dᵛ`. -/
def fusedLactOf (v : X.V) (S₀ : R.OMap (X.host v ++ [d]) [d]) (e₀ : R.OMap (X.host v) (X.host v))
    (p₀ : R.OMap (X.host v ++ [R.dual d]) ([R.dual d] ++ X.host v)) (ξ : L.K) :
    ∀ b : Bool, R.OMap (X.host v ++ [fusedX R d b, fusedY R d b]) [fusedX R d b, fusedY R d b]
  | true => ocast R (List.append_assoc _ _ _) rfl
      (otensor laws (ξ • ocomp laws S₀ (otensor laws e₀ (oid laws [d]))) (oid laws [R.dual d]))
  | false => ocomp laws
      (ocast R (List.append_assoc _ _ _).symm rfl
        (otensor laws (oid laws [R.dual d]) (ξ • ocomp laws S₀ (otensor laws e₀ (oid laws [d])))))
      (ocast R (List.append_assoc _ _ _) rfl (otensor laws p₀ (oid laws [d])))

/-- **The scale of the built left action factors out.** -/
theorem fusedLactOf_smul (v : X.V) (S₀ : R.OMap (X.host v ++ [d]) [d]) (e₀ : R.OMap (X.host v) (X.host v))
    (p₀ : R.OMap (X.host v ++ [R.dual d]) ([R.dual d] ++ X.host v)) (ξ : L.K) (b : Bool) :
    X.fusedLactOf v S₀ e₀ p₀ ξ b = ξ • X.fusedLactOf v S₀ e₀ p₀ 1 b := by
  have hF : ∀ c : L.K, c • ocomp laws S₀ (otensor laws e₀ (oid laws [d])) =
      c • ((1 : L.K) • ocomp laws S₀ (otensor laws e₀ (oid laws [d]))) := fun c => by rw [one_smul]
  cases b with
  | true =>
    exact (congrArg (fun F => ocast R (List.append_assoc (X.host v) [d] [R.dual d]) rfl
        (otensor laws F (oid laws [R.dual d]))) (hF ξ)).trans
      ((congrArg (ocast R (List.append_assoc (X.host v) [d] [R.dual d]) rfl) (otensor_smul_left ξ _ _)).trans
        (ocast_smul _ _ _ _))
  | false =>
    exact (congrArg (fun F => ocomp laws (ocast R (List.append_assoc [R.dual d] (X.host v) [d]).symm rfl
        (otensor laws (oid laws [R.dual d]) F)) (ocast R (List.append_assoc (X.host v) [R.dual d] [d]) rfl
          (otensor laws p₀ (oid laws [d])))) (hF ξ)).trans
      ((congrArg (fun G => ocomp laws (ocast R (List.append_assoc [R.dual d] (X.host v) [d]).symm rfl G)
        (ocast R (List.append_assoc (X.host v) [R.dual d] [d]) rfl (otensor laws p₀ (oid laws [d]))))
          (otensor_smul_right ξ _ _)).trans
        ((congrArg (fun G => ocomp laws G (ocast R (List.append_assoc (X.host v) [R.dual d] [d]) rfl
          (otensor laws p₀ (oid laws [d])))) (ocast_smul _ _ _ _)).trans (ocomp_smul_left ξ _ _)))

variable {X} {B : X.BlockLetterActs d} (ξ : L.K)

/-- **The whole turned left action of a twisted vacuum is twisted** (Lemmas 13.27 and 15.17): if the turned action on
`d`, the projection of the host and its passage over `dᵛ` at `v` are the twists by `k` of `S₀`, `e₀`, `p₀`, the whole
turned left action is the twist by `k` of the action built from them. -/
theorem wholeFusedLactO_eq_otwist (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (k : R.Perms) {S₀ : R.OMap (X.host v ++ [d]) [d]} {e₀ : R.OMap (X.host v) (X.host v)}
    {p₀ : R.OMap (X.host v ++ [R.dual d]) ([R.dual d] ++ X.host v)} (hS₀ : R.LeftLinear S₀)
    (hS : X.turnedSideRU B v hH = otwist laws k S₀) (he : X.e v = otwist laws k e₀)
    (hp : X.pass v (R.dual d) = otwist laws k p₀) (b : Bool) :
    X.wholeFusedLactO B ξ v hH b = otwist laws k (X.fusedLactOf v S₀ e₀ p₀ ξ b) := by
  have hw : otwist laws k (ξ • ocomp laws S₀ (otensor laws e₀ (oid laws [d]))) = X.wholeSideRO B ξ v hH := by
    rw [otwist_smul, otwist_ocomp laws k hS₀, otwist_otensor, otwist_oid, ← hS, ← he]
    rfl
  cases b with
  | true =>
    change ocast R (List.append_assoc _ _ _) rfl (otensor laws (X.wholeSideRO B ξ v hH) (oid laws [R.dual d])) =
      otwist laws k (ocast R (List.append_assoc _ _ _) rfl
        (otensor laws (ξ • ocomp laws S₀ (otensor laws e₀ (oid laws [d]))) (oid laws [R.dual d])))
    rw [otwist_ocast, otwist_otensor, otwist_oid, hw]
  | false =>
    change X.passLeft v (R.dual d) d
        (ocast R (List.append_assoc _ _ _).symm rfl (otensor laws (oid laws [R.dual d]) (X.wholeSideRO B ξ v hH))) =
      otwist laws k (ocomp laws
        (ocast R (List.append_assoc _ _ _).symm rfl
          (otensor laws (oid laws [R.dual d]) (ξ • ocomp laws S₀ (otensor laws e₀ (oid laws [d])))))
        (ocast R (List.append_assoc _ _ _) rfl (otensor laws p₀ (oid laws [d]))))
    unfold passLeft
    rw [otwist_ocomp laws k (leftLinear_ocast _ _ (leftLinear_otensor laws _ _)), otwist_ocast, otwist_ocast,
      otwist_otensor, otwist_otensor, otwist_oid, otwist_oid, hw, ← hp]

open scoped Kronecker

/-- **The chart of the whole turned left action of a twisted vacuum read on right multiplications**
(Lemmas 13.27 and 15.17): if the untwisted built action reads as `∑_s R'_(b_s) ⊗ P_s`, the whole
turned left action reads as
`∑_s R'_(α_k b_s) ⊗ ξ P_s`. -/
theorem wordMatChart_wholeFusedLact_pins (hB : B.Obimod) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (k : R.Perms) {S₀ : R.OMap (X.host v ++ [d]) [d]} {e₀ : R.OMap (X.host v) (X.host v)}
    {p₀ : R.OMap (X.host v ++ [R.dual d]) ([R.dual d] ++ X.host v)} (hS₀ : R.LeftLinear S₀)
    (hS : X.turnedSideRU B v hH = otwist laws k S₀) (he : X.e v = otwist laws k e₀)
    (hp : X.pass v (R.dual d) = otwist laws k p₀) (b : Bool)
    {m' : Matrix R.Reg (R.Reg × R.Reg) ℂ} (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m' i (a, b))
    {T : Type} [Fintype T] (bv : T → R.Reg → ℂ)
    (P : T → Matrix (WordIdx R.letterDim [fusedX R d b, fusedY R d b])
      (WordIdx R.letterDim (X.host v ++ [fusedX R d b, fusedY R d b])) ℂ)
    (hF : R.unitValC laws (X.fusedLactOf v S₀ e₀ p₀ 1 b) = ∑ s, rightMulM m' (bv s) ⊗ₖ P s) :
    wordMatChart laws (wholeFusedLact B ξ v hH b) =
      ∑ s, rightMulM m' ((R.slotAction k).map L.complexEmbedding *ᵥ bv s) ⊗ₖ (L.complexEmbedding ξ • P s) := by
  have hF' : R.unitValC laws (X.fusedLactOf v S₀ e₀ p₀ ξ b) =
      ∑ s, rightMulM m' (bv s) ⊗ₖ (L.complexEmbedding ξ • P s) := by
    rw [fusedLactOf_smul]
    ext p q
    have h := congrFun (congrFun hF p) q
    simp only [unitValC, atUnit_smul, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul] at h ⊢
    rw [h]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← wordRd_wholeFusedLactO ξ hB v hH b, wordMatChart_wordRd laws (obimod_wholeFusedLactO ξ hB v hH b),
    wholeFusedLactO_eq_otwist ξ v hH k hS₀ hS he hp b]
  exact unitValC_otwist_pins k _ hm bv _ hF'

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
