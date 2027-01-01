module

public import SymPlGH.Paper.Section15CutsTestStrand
public import SymPlGH.Paper.Section15CutsUnderEnds

/-!
# Lemma 15.74, proof: the algebra `𝒞` of the cuts is carried through a piece

Let the tests `T` of the cuts pass a piece `Y` through their strand `Q` (`Q.Nat i Y`). For a projection `z` of `𝒞` and a
scalar `z'` of the whole lifts with `z Y = Y z'`, the passage of a test carries `P ⊗ z Y = z P ⊗ Y` onto
`z Y ⊗ P = Y ⊗ z' P`, and the same space `P ⊗ Y z'` onto `Y ⊗ P z'`: so `Y ⊗ z' P = Y ⊗ P z'`
(`otensor_ocut_eq_rcut_of_carried`). By (T0b) (the closure of a piece from the left reads `Y ⊗ f` as `f` cut by the
right end projection of the piece) the two actions of `z'` agree on the test below that end projection, and so
everywhere when `z'` lies below a projection `k` of `𝒞` below the end projection (`testScalar_of_carried_right`). The
same holds from the right end to the left end (`otensor_ocut_eq_rcut_of_carried_left`,
`testScalar_of_carried_left`).

Paper: Lemma 15.74 (proof, "the algebra `𝒞` is carried through a piece"); (T0b) of Lemma 15.73.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws} {Q : TestStrand T}

section Carried

variable {u : List (Fin R.letters)} {Y : R.OMap u u} (hY : R.OBimod laws Y) (i : T.ι) (hn : Q.Nat i Y)
include hY hn

/-- **A projection of `𝒞` carried through a piece, the passage of a test**: if `z` lies in `𝒞` and `z Y = Y z'` for a
central `z'`, then `Y ⊗ z' P = Y ⊗ P z'` for the test `P`. -/
theorem otensor_ocut_eq_rcut_of_carried {z z' : R.Reg → L.K} (hz : TestScalar W T z) (hz' : R.IsCentral z')
    (hzY : ocut R z Y = rcut laws z' Y) :
    otensor laws Y (ocut R z' (T.proj i)) = otensor laws Y (rcut laws z' (T.proj i)) := by
  have hzc : R.IsCentral z := hz.1.1
  have hP := T.obimod i
  have hπ := Q.obimod i u
  have hπa := obimod_oadj laws hπ
  have hPY : R.OBimod laws (otensor laws (T.proj i) Y) := obimod_otensor hP hY
  -- the test cut by `z` beside the piece is the test beside the piece cut by `z'`
  have hA : ocut R z (otensor laws (T.proj i) Y) = rcut laws z' (otensor laws (T.proj i) Y) := by
    rw [← otensor_ocut_left laws hzc, hz.2 i, otensor_rcut_left laws hzc _ _ hY.1, hzY, otensor_rcut_right]
  -- the passage of the test carries `P ⊗ Y` onto `Y ⊗ P`
  have hB : otensor laws Y (T.proj i) =
      ocomp laws (ocomp laws (Q.pass i u) (otensor laws (T.proj i) Y)) (oadj laws (Q.pass i u)) := by
    rw [hn, ← ocomp_assoc, (Q.unitary i u).2, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hP,
      ocomp_oid_right, Q.proj_idem i]
  have hC : ocut R z (otensor laws Y (T.proj i)) = rcut laws z' (otensor laws Y (T.proj i)) := by
    rw [hB, ocut_ocomp, ← ocomp_ocut_right laws hzc _ _ hπ.1 hπ.2.1, hA,
      rcut_ocomp hz' _ _ hπa, ocomp_rcut hz' _ _ hπ.1 hPY]
  rw [← otensor_ocut_left laws hzc, hzY, otensor_rcut_left laws hz' _ _ hP.1, ← otensor_rcut_right] at hC
  exact hC

/-- **A projection of `𝒞` carried back through a piece, the passage of a test**: if `z` lies in `𝒞` and `b Y = Y z`
for a central `b`, then `b P ⊗ Y = P b ⊗ Y` for the test `P`. -/
theorem otensor_ocut_eq_rcut_of_carried_left {z b : R.Reg → L.K} (hz : TestScalar W T z) (hb : R.IsCentral b)
    (hbY : ocut R b Y = rcut laws z Y) :
    otensor laws (ocut R b (T.proj i)) Y = otensor laws (rcut laws b (T.proj i)) Y := by
  have hzc : R.IsCentral z := hz.1.1
  have hP := T.obimod i
  have hπ := Q.obimod i u
  have hπa := obimod_oadj laws hπ
  have hYP : R.OBimod laws (otensor laws Y (T.proj i)) := obimod_otensor hY hP
  -- the piece cut by `b` beside the test is the piece beside the test cut by `z`
  have hA : ocut R b (otensor laws Y (T.proj i)) = rcut laws z (otensor laws Y (T.proj i)) := by
    rw [← otensor_rcut_right, ← hz.2 i, ← otensor_rcut_left laws hzc _ _ hP.1, ← hbY, otensor_ocut_left laws hb]
  -- the passage of the test carries `Y ⊗ P` back onto `P ⊗ Y`
  have hB : otensor laws (T.proj i) Y =
      ocomp laws (oadj laws (Q.pass i u)) (ocomp laws (otensor laws Y (T.proj i)) (Q.pass i u)) := by
    rw [← hn, ocomp_assoc, (Q.unitary i u).1, otensor_ocomp_obimod laws _ _ _ _ hP (obimod_oid laws _),
      Q.proj_idem i, ocomp_oid_left laws _ hY.1]
  have hC : ocut R b (otensor laws (T.proj i) Y) = rcut laws z (otensor laws (T.proj i) Y) := by
    rw [hB, ← ocomp_ocut_right laws hb _ _ hπa.1 hπa.2.1, ocut_ocomp, hA,
      ← ocomp_rcut hzc _ _ hπa.1 (obimod_ocomp hYP hπ), rcut_ocomp hzc _ _ hπ]
  rw [← otensor_ocut_left laws hb, ← otensor_rcut_right, ← hbY, ← otensor_rcut_left laws hb _ _ hY.1] at hC
  exact hC

end Carried

section Faithful

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- **`𝒞` is carried through a piece to its right end** (Lemma 15.74, proof; (T0b)): let the tests pass the reader
`Y` of a piece, `z` be in `𝒞`, `z'` a scalar of the whole lifts with `z Y = Y z'`, and `z' ≤ k` for a projection `k`
of `𝒞` below the right end projection of the piece. Then `z'` lies in `𝒞`. -/
theorem testScalar_of_carried_right (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p)
    (hn : ∀ i, Q.Nat i (rd a)) {z z' k : R.Reg → L.K} (hz : TestScalar W T z) (hz' : W.Scalar z')
    (hzY : ocut R z (rd a) = rcut laws z' (rd a)) (hk : TestScalar W T k) (hz'k : R.prod k z' = z')
    (hks : R.prod k (Ch.rightSupp a) = k) : TestScalar W T z' := by
  refine ⟨hz', fun i => ?_⟩
  have hzc : R.IsCentral z' := hz'.1
  have hkc : R.IsCentral k := hk.1.1
  have hP := T.obimod i
  have h1 := otensor_ocut_eq_rcut_of_carried (hrd a) i (hn i) hz hzc hzY
  have h2 := congrArg (pieceTrL laws rd a) h1
  rw [LocalCharts.pieceTrL_otensor_reader (Ch := Ch) hW hrd hri hra a (obimod_ocut hzc hP),
    LocalCharts.pieceTrL_otensor_reader (Ch := Ch) hW hrd hri hra a (obimod_rcut hzc hP), ocut_smul_left,
    ocut_smul_left] at h2
  have h3 := smul_right_injective _ (LocalCharts.dim_ne_zero hW (Ch.ty a)) h2
  have eA : ocut R z' (T.proj i) = ocut R k (ocut R (Ch.rightSupp a) (ocut R z' (T.proj i))) := by
    rw [ocut_ocut laws, hks, ocut_ocut laws, hz'k]
  have eB : rcut laws z' (T.proj i) = ocut R k (ocut R (Ch.rightSupp a) (rcut laws z' (T.proj i))) := by
    rw [ocut_ocut laws, hks, ← rcut_ocut laws hkc, hk.2 i, rcut_rcut hkc hzc, hz'k]
  rw [eA, eB, h3]

/-- **`𝒞` is carried through a piece to its left end** (Lemma 15.74, proof; (T0b)): let the tests pass the reader `Y`
of a piece, `z` be in `𝒞`, `b` a scalar of the whole lifts with `b Y = Y z`, and `b ≤ k` for a projection `k` of `𝒞`
below the left end projection of the piece. Then `b` lies in `𝒞`. -/
theorem testScalar_of_carried_left (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
    (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) (hn : ∀ i, Q.Nat i (rd a)) {z b k : R.Reg → L.K}
    (hz : TestScalar W T z) (hb : W.Scalar b) (hbY : ocut R b (rd a) = rcut laws z (rd a)) (hk : TestScalar W T k)
    (hbk : R.prod b k = b) (hks : R.prod (Ch.leftSupp a) k = k) : TestScalar W T b := by
  refine ⟨hb, fun i => ?_⟩
  have hbc : R.IsCentral b := hb.1
  have hkc : R.IsCentral k := hk.1.1
  have hP := T.obimod i
  have h1 := otensor_ocut_eq_rcut_of_carried_left (hrd a) i (hn i) hz hbc hbY
  have hside : ∀ {g : R.OMap (T.word i) (T.word i)}, R.OBimod laws g →
      ocomp laws (otensor laws (oid laws (T.word i)) (rd a)) (otensor laws g (oid laws [base a])) =
        otensor laws g (rd a) := fun {g} hg => by
    rw [otensor_ocomp_obimod laws _ _ _ _ hg (hrd a), ocomp_oid_left laws _ hg.1, ocomp_oid_right]
  have hA := obimod_ocut hbc hP
  have hB := obimod_rcut hbc hP
  have h2 := congrArg (pieceTrR laws rd a) h1
  rw [← hside hA, ← hside hB, LocalCharts.pieceTrR_reader hCh hW snake hrd a hA,
    LocalCharts.pieceTrR_reader hCh hW snake hrd a hB, rcut_smul_left, rcut_smul_left] at h2
  have h3 := smul_right_injective _ (LocalCharts.dim_ne_zero hW (Ch.ty a)) h2
  have hls : R.IsCentral (Ch.leftSupp a) := (LocalCharts.scalar_leftSupp (Ch := Ch) hW hR hrd a).1
  have eA : ocut R b (T.proj i) = rcut laws k (rcut laws (Ch.leftSupp a) (ocut R b (T.proj i))) := by
    rw [rcut_rcut hls hkc, hks, rcut_ocut laws hbc, ← hk.2 i, ocut_ocut laws, hbk]
  have eB : rcut laws b (T.proj i) = rcut laws k (rcut laws (Ch.leftSupp a) (rcut laws b (T.proj i))) := by
    rw [rcut_rcut hls hkc, hks, rcut_rcut hbc hkc, hbk]
  rw [eA, eB, h3]

end Faithful

end SymPlGH.Paper.Section15Steps
