module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCentreSum
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutStates

/-!
# The separability projection cut by a copy, for copies resolving it (Lemma 15.17)

Lemma 15.17 (the centre of the vacuum is spanned by its block units), Lemma 15.17 (the cut by a
lifted block unit `p̂_i`, `Q Z Q = d_B⁻¹ (η Q)^* (η Q)`).

* `RecordDatum.centre_of_copies`: for central idempotent mutually orthogonal copies `c_x` in the range of a host with
  `Z = d_B⁻¹ Σ_x c_x c_x^*`, the copy cut `Q_y` cuts `Z` to `d_B⁻¹ c_y c_y^*` (`CopyCutData.c_centre`): the copy cuts
  are self-adjoint (`oadj_copyCutO`) and act by `Q_y c_x = δ_(x y) c_y` (`copyCutO_states`);
* `RecordDatum.gram_of_copy`: `c^* c = η^* c` for a central idempotent copy in the range of a host;
* `RecordDatum.copyCutData_of_copies`: the copy cut data of copies resolving the separability projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {w : List (Fin R.letters)}

/-- **The separability projection cut by a copy is the projection onto the copy divided by `d_B`**
(`CopyCutData.c_centre`) when the copies resolve it: `Z = d_B⁻¹ Σ_x c_x c_x^*`. -/
theorem centre_of_copies {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
    {X : R.OMap (w ++ w) (w ++ w)} (hL : OpenedHostLaws laws e mul unit) {ι : Type} [Fintype ι] [DecidableEq ι]
    {c : ι → R.OMap [] w} (hc : ∀ x, R.OBimod laws (c x)) (hce : ∀ x, ocomp laws e (c x) = c x)
    (hidem : ∀ x, ocomp laws mul (otensor laws (c x) (c x)) = c x)
    (horth : ∀ x y, x ≠ y → ocomp laws mul (otensor laws (c y) (c x)) = 0)
    (hcen : ∀ x, ocomp laws mul (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) (c x))) =
      copyCutO laws mul (c x))
    {b : ℕ} (hZ : osepW laws mul unit X = ((b : L.K))⁻¹ • ∑ x, ocomp laws (c x) (oadj laws (c x))) (y : ι) :
    ocomp laws (copyCutO laws mul (c y)) (ocomp laws (osepW laws mul unit X) (copyCutO laws mul (c y))) =
      ((b : L.K))⁻¹ • ocomp laws (c y) (oadj laws (c y)) :=
  centre_of_sum (fun y => oadj_copyCutO hL (hc y) (hce y) (hidem y) (hcen y))
    (copyCutO_states hL.obimod_mul hc hidem horth) hZ y

/-- **The Gram of a copy is its norm against the unit** (`CopyCutData.c_cut` through `cut_of_gram`): for a central
idempotent copy `c = Q η` in the range of a host, `c^* c = η^* Q^* Q η = η^* c`. -/
theorem gram_of_copy {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
    (hL : OpenedHostLaws laws e mul unit) {c : R.OMap [] w} (hc : R.OBimod laws c) (hce : ocomp laws e c = c)
    (hidem : ocomp laws mul (otensor laws c c) = c)
    (hcen : ocomp laws mul (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) = copyCutO laws mul c)
    {s : R.Reg → L.K} {b : ℕ} (hnorm : ocomp laws (oadj laws unit) c = (b : L.K) • ocut R s (oid laws [])) :
    ocomp laws (oadj laws c) c = (b : L.K) • ocut R s (oid laws []) := by
  have hQu := copyCutO_unit hL hc hce
  have hQc : ocomp laws (copyCutO laws mul c) c = c := (ocomp_copyCutO_state hL.obimod_mul hc hc).trans hidem
  calc ocomp laws (oadj laws c) c = ocomp laws (oadj laws (ocomp laws (copyCutO laws mul c) unit)) c := by
        rw [hQu]
    _ = ocomp laws (oadj laws unit) (ocomp laws (oadj laws (copyCutO laws mul c)) c) := by
        rw [oadj_ocomp, ocomp_assoc]
    _ = ocomp laws (oadj laws unit) c := by rw [oadj_copyCutO hL hc hce hidem hcen, hQc]
    _ = _ := hnorm

/-- **The copy cut data of the copies resolving the separability projection of a host** (Lemma 15.17):
for central idempotent mutually orthogonal copies in the range of a host, fixed by the separability projection
`Z = d_B⁻¹ Σ_x c_x c_x^*`, passing the crossing and with central supports normalized by the unit, the involution,
the idempotence of the supports, the cut of the copies by their supports and the cut of `Z` by the copy cuts follow
(`star_of_central`, `sstar_of_central`, `sidem_of_centre`, `cut_of_gram`, `centre_of_copies`). -/
theorem copyCutData_of_copies {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
    {X : R.OMap (w ++ w) (w ++ w)} (hL : OpenedHostLaws laws e mul unit) {ι : Type} [Fintype ι] [DecidableEq ι]
    {c : ι → R.OMap [] w} {s : ι → R.Reg → L.K} {b : ℕ} (hb : (b : L.K) ≠ 0)
    (hc : ∀ x, R.OBimod laws (c x)) (hce : ∀ x, ocomp laws e (c x) = c x)
    (hidem : ∀ x, ocomp laws mul (otensor laws (c x) (c x)) = c x)
    (horth : ∀ x y, x ≠ y → ocomp laws mul (otensor laws (c y) (c x)) = 0)
    (hcen : ∀ x, ocomp laws mul (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) (c x))) =
      copyCutO laws mul (c x))
    (hcross : ∀ x, ocomp laws X (otensor laws (c x) (oid laws w)) =
      ocomp laws (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) (c x))) e)
    (hs : ∀ x, R.IsCentral (s x)) (hletter : ∀ x a, ocut R (s x) (oid laws [a]) = rcut laws (s x) (oid laws [a]))
    (hnorm : ∀ x, ocomp laws (oadj laws unit) (c x) = (b : L.K) • ocut R (s x) (oid laws []))
    (hZ : osepW laws mul unit X = ((b : L.K))⁻¹ • ∑ x, ocomp laws (c x) (oadj laws (c x)))
    (hZc : ∀ x, ocomp laws (osepW laws mul unit X) (c x) = c x)
    (htr : ∀ x, bendTrace laws w (copyCutO laws mul (c x)) = (b : L.K) • ocut R (s x) (oid laws [])) (x : ι) :
    CopyCutData laws e mul unit X b (c x) (s x) := by
  have hcentre := centre_of_copies hL hc hce hidem horth hcen hZ x
  have hsidem := sidem_of_centre hb (hs x) hL (hc x) (hce x) (hidem x) (hcen x) (hnorm x) (hZc x) hcentre
  have hsstar := sstar_of_central hb (hs x) hL (hc x) (hce x) (hidem x) (hcen x) (hnorm x)
  exact
    { obimod_c := hc x
      c_e := hce x
      c_idem := hidem x
      c_central := hcen x
      c_star := star_of_central hL (hc x) (hce x) (hidem x) (hcen x)
      c_cross := hcross x
      s_central := hs x
      s_star := hsstar
      s_idem := hsidem
      s_letter := hletter x
      c_cut := cut_of_gram (hs x) hsstar (hc x) (gram_of_copy hL (hc x) (hce x) (hidem x) (hcen x) (hnorm x))
        hsidem
      c_norm := hnorm x
      c_centre := hcentre
      trD := htr x }

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
