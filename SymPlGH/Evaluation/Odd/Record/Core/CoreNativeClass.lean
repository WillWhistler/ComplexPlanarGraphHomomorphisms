module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreGadgetChain
public import SymPlGH.Evaluation.Odd.Record.Core.CoreNativeOf
public import SymPlGH.Evaluation.Odd.Record.VisibleClasses
public import SymPlGH.Evaluation.Odd.Record.PermittedPath

/-!
# The support of a visit of a core is constant on the visible classes of the column

Lemma 14.36 (the support of every test is a union of visible classes),
Lemma 12.7 (`G(λ, λ) > 0` exactly for a nonzero row), read in the labelled frame of
Section 14 (a node at a right lift, twisted or not).

At a visit whose entries represent the probe rows of the value of a node at the lifts, after the input list `α_h A_s`
of the visit, the row at a column is nonzero exactly when the row of the value at the list `1` is (the input list is
invertible, `mrow_mul_eq_zero_iff`), exactly when the lifted column of the doubled test is (`colM_ne_zero_iff_mrowAt`),
exactly when the column of the state of the pair test is (`gadget_col_eq_zero_iff`). Whether a column of a state is
nonzero is constant on a visible class (`twX_colMat_ne_zero_congr`), so the support of the visit is the same at two
columns of one visible class, at which the columns are reached alike (`entryNZ_classConst`; `CoreNative.classConst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace LoopCaps

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type}
  [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (Mr : LiftMirrors R T.dim S mat)

/-- **The support of a visit is constant on the visible classes of the column** (Lemma 14.36;
`CoreNative.classConst`): when the entries represent the probe rows of the value of a node at the lifts at the readings
of the tuples, after the input list of the visit, at every column, and the two columns are reached alike. -/
theorem entryNZ_classConst [Finite H] (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n' d' : ℕ} {S' : CouponSignature n'}
    {H' : Type} [Group H'] {readers' : Fin n' → ℕ}
    {mv : R.Perms → H' → List (Σ a : Fin n', Fin (readers' a)) → List (Σ a : Fin n', Fin (readers' a))} {N q : ℕ}
    (Wk : CoreWalk R S' H' d' mv (Fin N → Fin q))
    (Ev : CoreEval Wk M hsize Λ val)
    (ok : H' → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (vis : CoreVisit.Of Wk) (ρ sT : H)
    (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v)
    (hN : Mr.Good (LiftedLetters.readNodeE S e)) (hP : Mr.Good (K.gadgetState Mr u e hN))
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u)) (hν : Expr.IsOnes _ ν)
    (tv : (Fin N → Fin q) → TSel readers) (htv : ∀ z, (tv z).letters = v)
    (ℓ₀ : (Fin N → Fin q) → Expr.Labels R.Perms readers e)
    (hl : ∀ z, D z → ∀ s ∈ T.selWord readers hreaders (tv z) (leftLift T.σ v ρ), M.isLine s.1)
    (hrep : ∀ col z, ok vis.row.ρ col → D z →
      Ev.P.Represents (CoreVisit.entryOf Wk Ev vis z col)
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * sT) ρ e (ℓ₀ z) (vis.tw z) sT)
          (T.selWord readers hreaders (tv z) (leftLift T.σ v ρ))
          (T.letters_selWord readers hreaders (tv z) (leftLift T.σ v ρ) (htv z)) col))
    {b b' : Fin M.blocks} (hbb : (K.visibleClasses readers hreaders M hA hT hL).classOf ρ b =
      (K.visibleClasses readers hreaders M hA hT hL).classOf ρ b')
    (hok : ok vis.row.ρ b ↔ ok vis.row.ρ b') :
    CoreVisit.entryNZ Wk Ev ok D vis b = CoreVisit.entryNZ Wk Ev ok D vis b' := by
  -- the row at a column is nonzero exactly when the column of the state of the pair test is
  have hcol : ∀ z, D z → ∀ c : Fin M.blocks,
      ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * sT) ρ e (ℓ₀ z) (vis.tw z) sT)
          (T.selWord readers hreaders (tv z) (leftLift T.σ v ρ))
          (T.letters_selWord readers hreaders (tv z) (leftLift T.σ v ρ) (htv z)) c ≠ 0 ↔
        twX R laws T mat A readers (T.liftedReader readers hreaders) ρ (K.gadgetState Mr u e hN)
          (K.gadgetLabels (act := act) Mr ρ u e hN ν (ℓ₀ z) (tv z) (htv z)) * twColMat (T := T) M c ≠ 0 := by
    intro z hz c
    rw [T.twX_eq_unitL mat A readers hreaders, T.typedVal_eq_mul_twistMat hA]
    exact ((ML.mrow_mul_eq_zero_iff _ _ _ (T.twistMat_mul_inv (laws := laws) hA u _ _ (vis.tw z) sT) _ _ c).not).trans
      (((ML.mrow_eq_zero_iff_mrowAt _ _ _ c).not).trans
        ((ML.colM_ne_zero_iff_mrowAt _ (T.typedVal_twistedRL hA ρ e (ℓ₀ z)) _ _ (hl z hz) c).symm.trans
          (K.gadget_col_eq_zero_iff (act := act) (hreaders := hreaders) Mr hA hT M ρ u e hN ν hν (ℓ₀ z) (tv z)
            (htv z) c).not.symm))
  funext z
  apply propext
  rw [entryNZ_iff_row Wk Ev ok D vis b _ (hrep b), entryNZ_iff_row Wk Ev ok D vis b' _ (hrep b')]
  constructor
  · rintro ⟨hk, hz, hx⟩
    exact ⟨hok.mp hk, hz, (hcol z hz b').mpr
      ((K.twX_colMat_ne_zero_congr M hA hT hL Mr _ hP _ hbb).mp ((hcol z hz b).mp hx))⟩
  · rintro ⟨hk, hz, hx⟩
    exact ⟨hok.mpr hk, hz, (hcol z hz b).mpr
      ((K.twX_colMat_ne_zero_congr M hA hT hL Mr _ hP _ hbb).mpr ((hcol z hz b').mp hx))⟩

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
