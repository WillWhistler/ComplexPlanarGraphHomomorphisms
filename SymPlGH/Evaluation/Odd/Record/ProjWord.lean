module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct

/-!
# The projection of a word of letter algebras and compression

Lemma 15.17 (the neutral object of a word of pieces is the range
of `⊗_a Q_a`; the grade-zero projections).

For grade-zero projections `Q_a` that are opened bimodule maps, the projection of a word
`⊗_{a ∈ U} Q_a` is a bimodule map (`obimod_projWord`), multiplicative along concatenation
(`projWord_append`), idempotent and self-adjoint when the `Q_a` are (`projWord_idem`,
`projWord_adj`). Compressed maps `P_V f P_U = f` (`Compressed`) are closed under composition,
the tensor rule, adjoints and central cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {p : ℕ}
  {base : Fin p → Fin R.letters}

/-! ## Casts -/

/-- Transport along reflexive equalities is the identity. -/
theorem ocast_self {u v : List (Fin R.letters)} (hu : u = u) (hv : v = v) (f : R.OMap u v) :
    ocast R hu hv f = f := rfl

/-- Tensoring with a transported right factor is the transported tensor product. -/
theorem otensor_ocast_right {u v u' v' u'' v'' : List (Fin R.letters)} (hu : u' = u'') (hv : v' = v'')
    (f : R.OMap u v) (g : R.OMap u' v') :
    otensor laws f (ocast R hu hv g) = ocast R (by rw [hu]) (by rw [hv]) (otensor laws f g) := by
  subst hu hv; rfl

/-- Tensoring with a transported left factor is the transported tensor product. -/
theorem otensor_ocast_left {u v u' v' u'' v'' : List (Fin R.letters)} (hu : u = u'') (hv : v = v'')
    (f : R.OMap u v) (g : R.OMap u' v') :
    otensor laws (ocast R hu hv f) g = ocast R (by rw [hu]) (by rw [hv]) (otensor laws f g) := by
  subst hu hv; rfl

/-- A transported map equals `g` exactly when the map equals the inversely transported `g`. -/
theorem ocast_eq_iff {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v)
    (g : R.OMap u' v') : ocast R hu hv f = g ↔ f = ocast R hu.symm hv.symm g := by
  subst hu hv; rfl

/-- The cut commutes with transport. -/
theorem ocut_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (z : R.Reg → L.K)
    (f : R.OMap u v) : ocut R z (ocast R hu hv f) = ocast R hu hv (ocut R z f) := by
  subst hu hv; rfl

/-- The word projection of bimodule projections is a bimodule map. -/
theorem obimod_projWord (Q : R.LetterProjections base) (hQ : ∀ a, R.OBimod laws (Q a)) :
    ∀ U, R.OBimod laws (projWord laws Q U)
  | [] => obimod_oid laws []
  | a :: U => obimod_ocast _ _ (obimod_otensor (hQ a) (obimod_projWord Q hQ U))

/-- The word projection of bimodule projections is left linear. -/
theorem leftLinear_projWord (Q : R.LetterProjections base) (hQ : ∀ a, R.OBimod laws (Q a)) (U : List (Fin p)) :
    R.LeftLinear (projWord laws Q U) := (obimod_projWord laws Q hQ U).1

/-- **The projection of a concatenation is the tensor product of the projections.** -/
theorem projWord_append (Q : R.LetterProjections base) (hQ : ∀ a, R.OBimod laws (Q a)) :
    ∀ U V : List (Fin p), projWord laws Q (U ++ V) =
      ocast R (jflat_append base U V).symm (jflat_append base U V).symm
        (otensor laws (projWord laws Q U) (projWord laws Q V))
  | [], V => by
    change projWord laws Q V = ocast R _ _ (otensor laws (oid laws []) (projWord laws Q V))
    rw [oid_nil_otensor laws _ (leftLinear_projWord laws Q hQ V)]
    rfl
  | a :: U, V => by
    change ocast R _ _ (otensor laws (Q a) (projWord laws Q (U ++ V))) = _
    rw [projWord_append Q hQ U V, otensor_ocast_right, ocast_ocast]
    have h := otensor_assoc laws (Q a) (projWord laws Q U) (projWord laws Q V)
    change _ = ocast R _ _ (otensor laws (ocast R _ _ (otensor laws (Q a) (projWord laws Q U)))
      (projWord laws Q V))
    rw [otensor_ocast_left, ocast_ocast, h, ocast_ocast]

/-- **The projection of a word is idempotent.** -/
theorem projWord_idem (Q : R.LetterProjections base) (hQ : ∀ a, R.OBimod laws (Q a))
    (hidem : ∀ a, ocomp laws (Q a) (Q a) = Q a) :
    ∀ U, ocomp laws (projWord laws Q U) (projWord laws Q U) = projWord laws Q U
  | [] => ocomp_oid_right laws _
  | a :: U => by
    change ocomp laws (ocast R _ _ (otensor laws (Q a) (projWord laws Q U)))
      (ocast R _ _ (otensor laws (Q a) (projWord laws Q U))) = ocast R _ _ _
    rw [← ocast_ocomp, otensor_ocomp laws _ _ _ _ (hQ a).2.2 (obimod_projWord laws Q hQ U).2.1,
      hidem a, projWord_idem Q hQ hidem U]

/-- **The projection of a word is self-adjoint.** -/
theorem projWord_adj (Q : R.LetterProjections base) (hQ : ∀ a, R.OBimod laws (Q a))
    (hadj : ∀ a, oadj laws (Q a) = Q a) : ∀ U, oadj laws (projWord laws Q U) = projWord laws Q U
  | [] => by
    change oadj laws (oid laws []) = oid laws []
    rw [oid_eq_leftExtend]
    unfold oadj
    rw [atUnit_leftExtend, R.adj_one]
  | a :: U => by
    change oadj laws (ocast R _ _ (otensor laws (Q a) (projWord laws Q U))) = ocast R _ _ _
    rw [← ocast_oadj, oadj_otensor laws _ _ (hQ a).2.2 (obimod_projWord laws Q hQ U).2.1, hadj a,
      projWord_adj Q hQ hadj U]

/-! ## Compressed maps -/

/-- A map between words of letter algebras is compressed: `P_V f P_U = f`. -/
def Compressed (Q : R.LetterProjections base) {U V : List (Fin p)}
    (f : R.OMap (R.jflat base U) (R.jflat base V)) : Prop :=
  compress laws Q f = f

variable (Q : R.LetterProjections base) (hQ : ∀ a, R.OBimod laws (Q a))
include hQ

/-- Compressed maps are closed under composition. -/
theorem compressed_ocomp (hidem : ∀ a, ocomp laws (Q a) (Q a) = Q a) {U V W : List (Fin p)} {g : R.OMap (R.jflat base V) (R.jflat base W)}
    {f : R.OMap (R.jflat base U) (R.jflat base V)} (hg : R.Compressed laws Q g)
    (hf : R.Compressed laws Q f) : R.Compressed laws Q (ocomp laws g f) := by
  unfold Compressed compress at *
  rw [← hg, ← hf]
  simp only [← ocomp_assoc, projWord_idem laws Q hQ hidem]
  simp only [ocomp_assoc, projWord_idem laws Q hQ hidem]

/-- The word projection is compressed. -/
theorem compressed_projWord (hidem : ∀ a, ocomp laws (Q a) (Q a) = Q a) (U : List (Fin p)) : R.Compressed laws Q (projWord laws Q U) := by
  unfold Compressed compress
  rw [projWord_idem laws Q hQ hidem, projWord_idem laws Q hQ hidem]

/-- The compression of every map is compressed. -/
theorem compressed_compress (hidem : ∀ a, ocomp laws (Q a) (Q a) = Q a) {U V : List (Fin p)} (f : R.OMap (R.jflat base U) (R.jflat base V)) :
    R.Compressed laws Q (compress laws Q f) := by
  unfold Compressed compress
  simp only [← ocomp_assoc, projWord_idem laws Q hQ hidem]
  simp only [ocomp_assoc, projWord_idem laws Q hQ hidem]

/-- Compressed maps are closed under adjoints when the projections are self-adjoint. -/
theorem compressed_oadj (hidem : ∀ a, ocomp laws (Q a) (Q a) = Q a) (hadj : ∀ a, oadj laws (Q a) = Q a) {U V : List (Fin p)}
    {f : R.OMap (R.jflat base U) (R.jflat base V)} (hf : R.Compressed laws Q f) :
    R.Compressed laws Q (oadj laws f) := by
  unfold Compressed compress at *
  rw [← hf, oadj_ocomp, oadj_ocomp, projWord_adj laws Q hQ hadj, projWord_adj laws Q hQ hadj,
    ocomp_assoc]
  simp only [← ocomp_assoc, projWord_idem laws Q hQ hidem]
  simp only [ocomp_assoc, projWord_idem laws Q hQ hidem]

/-- Compressed maps are closed under cuts by central elements. -/
theorem compressed_ocut {z : R.Reg → L.K} (hz : R.IsCentral z) {U V : List (Fin p)}
    {f : R.OMap (R.jflat base U) (R.jflat base V)} (hf : R.Compressed laws Q f) :
    R.Compressed laws Q (ocut R z f) := by
  unfold Compressed compress at *
  rw [← ocut_ocomp, ocomp_ocut_right laws hz _ _ (obimod_projWord laws Q hQ V).1
    (obimod_projWord laws Q hQ V).2.1, hf]

/-- Compressed maps are closed under transported tensor products. -/
theorem compressed_otensor {U V U' V' : List (Fin p)} {f : R.OMap (R.jflat base U) (R.jflat base V)}
    {g : R.OMap (R.jflat base U') (R.jflat base V')} (hfb : R.OBimod laws f) (hgb : R.OBimod laws g)
    (hf : R.Compressed laws Q f) (hg : R.Compressed laws Q g) :
    R.Compressed laws Q
      (ocast R (jflat_append base U U').symm (jflat_append base V V').symm (otensor laws f g)) := by
  unfold Compressed compress at *
  rw [projWord_append laws Q hQ, projWord_append laws Q hQ, ← ocast_ocomp, ← ocast_ocomp,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_projWord laws Q hQ U) hgb,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_ocomp hfb (obimod_projWord laws Q hQ U))
      (obimod_projWord laws Q hQ V'), hf, hg]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
