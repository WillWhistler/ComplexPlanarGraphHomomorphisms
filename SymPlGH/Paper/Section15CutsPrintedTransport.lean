module

public import SymPlGH.Paper.Section15CutsCarriedPiece

/-!
# Lemma 15.74 ((T1) cuts go to cuts) at the cuts of `𝒞`

The cuts of Lemma 15.74 are the cuts of the algebra `𝒞` (clause (CU), `IsPrintedCut`): the minimal nonzero self-adjoint
idempotents of `𝒞`. Let the tests of the cuts pass the readers of the pieces through their strand, and let the
realisable central projections lie in `𝒞`.

* `atomSum`: the sum of a finite set of atoms of the scalars of the whole lifts, a self-adjoint idempotent scalar whose
  atoms are those of the set; `ocut_atomSum_eq_rcut`: `e Y = Y e'` for sums of atoms matched by `e_i Y = Y e'_i ≠ 0`.
* `printedCut_reach_piece`: **one piece**: for minimal realisable `k₀`, `k₁` with `k₀ Y = Y k₁ ≠ 0` and a cut
  `e ≤ k₀`, the sum `ẽ` of the atoms reached from the atoms below `e` lies in `𝒞` (`𝒞` is carried through the piece)
  and is a cut below `k₁` with `e Y = Y ẽ`: a projection of `𝒞` below `ẽ` is carried back to a projection of `𝒞`
  below `e`, which is `0` or `e`. `printedCut_reached_piece`: every cut below `k₁` is so reached.
* `lemma_15_74_printedCut`: **Lemma 15.74 (T1) at the cuts of `𝒞`**: along a string `T₁` from `k₀` to `k`, for
  every cut `e ≤ k₀` there is exactly one cut `ẽ ≤ k` with `e T₁ = T₁ ẽ ≠ 0`, `e ↦ ẽ` is a bijection from the cuts
  below `k₀` onto the cuts below `k`, and the closure from the left of an operator of a cut piece is the trace of its
  matrix in the signed coordinates at every atom below a cut below the left end projection.

Paper: Lemma 15.74 and its proof; clause (CU).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Paper.Section15 (PieceSupports)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws}

/-! ### Finite sums of atoms -/

section AtomSum

variable (W) in
/-- **The sum of a finite set of atoms** of the scalars of the whole lifts. -/
def atomSum (S : Finset W.Atom) : R.Reg → L.K := ∑ a ∈ S, a.1

theorem scalar_atomSum (hW : W.Laws) (S : Finset W.Atom) : W.Scalar (atomSum W S) := by
  classical
  unfold atomSum
  induction S using Finset.induction_on with
  | empty =>
    have h := W.scalar_smul (0 : L.K) (W.scalar_unit hW)
    rwa [zero_smul] at h
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact W.scalar_add a.2.1 ih

theorem star_atomSum (S : Finset W.Atom) : R.star (atomSum W S) = atomSum W S := by
  unfold atomSum
  rw [PhaseMember.star_sum]
  exact Finset.sum_congr rfl fun a _ => a.2.2.1

open Classical in
theorem prod_atom_atomSum (b : W.Atom) (S : Finset W.Atom) :
    R.prod b.1 (atomSum W S) = if b ∈ S then b.1 else 0 := by
  classical
  unfold atomSum
  rw [PhaseMember.prod_sum_right]
  simp_rw [prod_atom_ite]
  rw [Finset.sum_ite_eq]

open Classical in
theorem atom_le_atomSum_iff (b : W.Atom) (S : Finset W.Atom) : R.prod b.1 (atomSum W S) = b.1 ↔ b ∈ S := by
  rw [prod_atom_atomSum]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0.symm b.2.2.2.2.1, fun h' => absurd h' h⟩

theorem atomSum_prod_of_le {S : Finset W.Atom} {k : R.Reg → L.K} (h : ∀ a ∈ S, R.prod a.1 k = a.1) :
    R.prod (atomSum W S) k = atomSum W S := by
  unfold atomSum
  rw [PhaseMember.prod_sum_left]
  exact Finset.sum_congr rfl h

theorem atomSum_idem (S : Finset W.Atom) : R.prod (atomSum W S) (atomSum W S) = atomSum W S :=
  atomSum_prod_of_le fun a ha => (atom_le_atomSum_iff a S).2 ha

theorem prod_atomSum_of_le {S : Finset W.Atom} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (h : ∀ a ∈ S, R.prod a.1 k = a.1) : R.prod k (atomSum W S) = atomSum W S := by
  rw [prod_comm_of_central hk]
  exact atomSum_prod_of_le h

theorem atomSum_empty : atomSum W ∅ = 0 := by
  simp [atomSum]

variable [Fintype W.Atom]

theorem atomSum_atomsUnder {z : R.Reg → L.K} (hz : W.Scalar z) (hzs : R.star z = z) (hzz : R.prod z z = z) :
    atomSum W (atomsUnder W z) = z :=
  (sum_atomsUnder_eq hz hzs hzz).symm

omit [Fintype W.Atom] in
/-- **Sums of atoms matched through a map**: if every atom `a` of `S` has `a Y = Y f(a) ≠ 0` with `f(a)` in `S'`, and
every atom of `S'` is some `f(a)`, then `(Σ S) Y = Y (Σ S')`. -/
theorem ocut_atomSum_eq_rcut {u v : List (Fin R.letters)} {Y : R.OMap u v} {S S' : Finset W.Atom}
    (f : W.Atom → W.Atom) (hf : ∀ a ∈ S, f a ∈ S' ∧ ocut R a.1 Y = rcut laws (f a).1 Y ∧ ocut R a.1 Y ≠ 0)
    (hsurj : ∀ b ∈ S', ∃ a ∈ S, f a = b) :
    ocut R (atomSum W S) Y = rcut laws (atomSum W S') Y := by
  unfold atomSum
  rw [ocut_finsum_left, rcut_finsum_left]
  refine Finset.sum_nbij f (fun a ha => (hf a ha).1) ?_ ?_ (fun a ha => (hf a ha).2.1)
  · intro a₁ h₁ a₂ h₂ h12
    have e1 := (hf a₁ h₁).2.1
    have e2 := (hf a₂ h₂).2.1
    rw [h12] at e1
    exact eq_of_ocut_eq (hf a₁ h₁).2.2 (e1.trans e2.symm)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := hsurj b hb
    exact ⟨a, ha, rfl⟩

end AtomSum

/-! ### Two cuts of `𝒞` cutting a map alike -/

/-- **A nonzero right cut of a map by a cut of `𝒞` determines the cut.** -/
theorem eq_of_rcut_eq_printedCut {u v : List (Fin R.letters)} {f : R.OMap u v} {e e' : R.Reg → L.K}
    (he : IsPrintedCut W T e) (he' : IsPrintedCut W T e') (hne : rcut laws e f ≠ 0)
    (h : rcut laws e f = rcut laws e' f) : e = e' := by
  by_contra hee
  apply hne
  calc rcut laws e f = rcut laws e (rcut laws e f) := by
        rw [rcut_rcut he.1.1.1 he.1.1.1, he.2.2.1]
    _ = rcut laws e (rcut laws e' f) := by rw [← h]
    _ = rcut laws (R.prod e' e) f := rcut_rcut he'.1.1.1 he.1.1.1 f
    _ = 0 := by rw [printedCut_orth he' he (Ne.symm hee), rcut_zero_left]

/-- **A nonzero left cut of a map by a cut of `𝒞` determines the cut.** -/
theorem eq_of_ocut_eq_printedCut {u v : List (Fin R.letters)} {f : R.OMap u v} {e e' : R.Reg → L.K}
    (he : IsPrintedCut W T e) (he' : IsPrintedCut W T e') (hne : ocut R e f ≠ 0)
    (h : ocut R e f = ocut R e' f) : e = e' := by
  by_contra hee
  apply hne
  calc ocut R e f = ocut R e (ocut R e f) := by rw [ocut_ocut laws, he.2.2.1]
    _ = ocut R e (ocut R e' f) := by rw [← h]
    _ = ocut R (R.prod e e') f := ocut_ocut laws _ _ f
    _ = 0 := by rw [printedCut_orth he he' hee, ocut_zero_left]

/-! ### One piece -/

section OnePiece

variable [Fintype W.Atom] {Q : TestStrand T} {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)
  {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
  (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) (hAvT : ∀ z, Av z → TestScalar W T z)
  {Q' Qr : Fin p → R.Reg → L.K} (hS : ∀ a, PieceSupports laws Av (rd a) (Q' a) (Qr a))
  (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
  (hn : ∀ i a, Q.Nat i (rd a))

omit [Fintype W.Atom] in
include laws in
theorem minimalAvail_starIdem (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z) {k : R.Reg → L.K}
    (hk : R.MinimalAvail Av k) : R.star k = k ∧ R.prod k k = k :=
  ⟨star_eq_of_centralIdem laws (hAv k hk.1).1 (hAv k hk.1).2, (hAv k hk.1).2⟩

include hCh hW snake hR hrd hra hAv hmul hAvT hS hreach in
/-- The right end of a piece lies above a minimal realisable projection reached through it. -/
theorem minimal_le_rightSupp {a : Fin p} {k₀ k₁ : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀)
    (hk₁ : R.MinimalAvail Av k₁) (hY : ocut R k₀ (rd a) = rcut laws k₁ (rd a)) (hne : rcut laws k₁ (rd a) ≠ 0) :
    R.prod k₁ (Ch.rightSupp a) = k₁ := by
  have hAvS : ∀ z, Av z → W.Scalar z := fun z hz => (hAvT z hz).1
  have hk₁T := hAvT k₁ hk₁.1
  obtain ⟨hks, hkk⟩ := minimalAvail_starIdem (laws := laws) hAv hk₁
  rw [← atomSum_atomsUnder hk₁T.1 hks hkk]
  refine atomSum_prod_of_le fun b hb => ?_
  have hb' : R.prod k₁ b.1 = b.1 := by
    rw [prod_comm_of_central hk₁T.1.1]
    exact mem_atomsUnder.1 hb
  obtain ⟨e, -, he⟩ := cut_reached_of_le_minimal hAv hmul hAvS hS hW hreach hk₀ hk₁ hY hne b hb'
  exact LocalCharts.prod_rightSupp_of_reach hCh hW snake hR hrd hra he

include hCh hW snake hR hrd hAv hmul hAvT hS hreach in
/-- The left end of a piece lies above a minimal realisable projection live at it. -/
theorem minimal_le_leftSupp {a : Fin p} {k₀ k₁ : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀)
    (hk₁ : R.MinimalAvail Av k₁) (hY : ocut R k₀ (rd a) = rcut laws k₁ (rd a)) (hne : rcut laws k₁ (rd a) ≠ 0) :
    R.prod (Ch.leftSupp a) k₀ = k₀ := by
  have hAvS : ∀ z, Av z → W.Scalar z := fun z hz => (hAvT z hz).1
  have hk₀T := hAvT k₀ hk₀.1
  obtain ⟨hks, hkk⟩ := minimalAvail_starIdem (laws := laws) hAv hk₀
  have hls : R.IsCentral (Ch.leftSupp a) := (LocalCharts.scalar_leftSupp (Ch := Ch) hW hR hrd a).1
  rw [prod_comm_of_central hls, ← atomSum_atomsUnder hk₀T.1 hks hkk]
  refine atomSum_prod_of_le fun b hb => ?_
  have hb' : R.prod k₀ b.1 = b.1 := by
    rw [prod_comm_of_central hk₀T.1.1]
    exact mem_atomsUnder.1 hb
  obtain ⟨e', he', -⟩ := cut_reach_of_le_minimal hAv hmul hAvS hS hreach hk₀ hk₁ hY hne b hb'
  exact LocalCharts.prod_leftSupp_of_reach hCh hW snake hR hrd he'

include hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach hn in
/-- **One piece: a cut of `𝒞` goes to a cut of `𝒞`** (Lemma 15.74, proof): for minimal realisable `k₀`, `k₁` with
`k₀ Y = Y k₁ ≠ 0` and a cut `e ≤ k₀` of `𝒞` there is a cut `ẽ ≤ k₁` of `𝒞` with `e Y = Y ẽ`. -/
theorem printedCut_reach_piece {a : Fin p} {k₀ k₁ : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀)
    (hk₁ : R.MinimalAvail Av k₁) (hY : ocut R k₀ (rd a) = rcut laws k₁ (rd a)) (hne : rcut laws k₁ (rd a) ≠ 0)
    {e : R.Reg → L.K} (he : IsPrintedCutUnder W T k₀ e) :
    ∃ e', IsPrintedCutUnder W T k₁ e' ∧ ocut R e (rd a) = rcut laws e' (rd a) := by
  classical
  have hAvS : ∀ z, Av z → W.Scalar z := fun z hz => (hAvT z hz).1
  have hk₀T := hAvT k₀ hk₀.1
  have hk₁T := hAvT k₁ hk₁.1
  have hk₀c : R.IsCentral k₀ := hk₀T.1.1
  have hk₁c : R.IsCentral k₁ := hk₁T.1.1
  have hec : R.IsCentral e := he.1.1.1.1
  -- the atom reached from an atom
  let ψ : W.Atom → W.Atom := fun α => (W.reach rd a α).getD α
  have hψ : ∀ α : W.Atom, R.prod k₀ α.1 = α.1 → W.reach rd a α = some (ψ α) ∧ R.prod k₁ (ψ α).1 = (ψ α).1 := by
    intro α hα
    obtain ⟨β, hβ, hβk⟩ := cut_reach_of_le_minimal hAv hmul hAvS hS hreach hk₀ hk₁ hY hne α hα
    have : ψ α = β := by simp only [ψ, hβ, Option.getD_some]
    rw [this]
    exact ⟨hβ, hβk⟩
  have hek₀ : ∀ α : W.Atom, R.prod α.1 e = α.1 → R.prod k₀ α.1 = α.1 := by
    intro α hα
    rw [prod_comm_of_central hk₀c, ← hα, R.prod_assoc laws, prod_comm_of_central hec, he.2]
  have hrel : ∀ α : W.Atom, R.prod α.1 e = α.1 →
      ocut R α.1 (rd a) = rcut laws (ψ α).1 (rd a) ∧ ocut R α.1 (rd a) ≠ 0 := by
    intro α hα
    obtain ⟨h1, h2⟩ := W.reach_some (hψ α (hek₀ α hα)).1
    exact ⟨h2, h1⟩
  let S := atomsUnder W e
  let S' := S.image ψ
  have hS'k : ∀ β ∈ S', R.prod β.1 k₁ = β.1 := by
    intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
    rw [← prod_comm_of_central hk₁c]
    exact (hψ α (hek₀ α (mem_atomsUnder.1 hα))).2
  have heY : ocut R e (rd a) = rcut laws (atomSum W S') (rd a) := by
    conv_lhs => rw [← atomSum_atomsUnder he.1.1.1 he.1.2.1 he.1.2.2.1]
    refine ocut_atomSum_eq_rcut ψ (fun α hα => ?_) (fun β hβ => ?_)
    · obtain ⟨h1, h2⟩ := hrel α (mem_atomsUnder.1 hα)
      exact ⟨Finset.mem_image_of_mem ψ hα, h1, h2⟩
    · obtain ⟨α, hα, h⟩ := Finset.mem_image.1 hβ
      exact ⟨α, hα, h⟩
  have hk₁e' : R.prod k₁ (atomSum W S') = atomSum W S' := prod_atomSum_of_le hk₁c hS'k
  have he'T : TestScalar W T (atomSum W S') :=
    testScalar_of_carried_right (Ch := Ch) hW hrd hri hra a (fun i => hn i a) he.1.1 (scalar_atomSum hW S') heY hk₁T
      hk₁e' (minimal_le_rightSupp hCh hW snake hR hrd hra hAv hmul hAvT hS hreach hk₀ hk₁ hY hne)
  refine ⟨atomSum W S', ⟨⟨he'T, star_atomSum S', atomSum_idem S', ?_, ?_⟩, hk₁e'⟩, heY⟩
  · -- the sum is not zero
    obtain ⟨α, hα⟩ := exists_atom_le_printedCut he.1
    have hm : ψ α ∈ S' := Finset.mem_image_of_mem ψ (mem_atomsUnder.2 hα)
    intro h0
    have h1 := (atom_le_atomSum_iff (ψ α) S').2 hm
    rw [h0, prod_zero_right'] at h1
    exact (ψ α).2.2.2.2.1 h1.symm
  · -- minimality: a projection of `𝒞` below the sum is carried back below `e`
    intro z hz hzs hzz hez
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    right
    have hzc : R.IsCentral z := hz.1.1
    let Z := atomsUnder W z
    have hZS' : Z ⊆ S' := by
      intro β hβ
      have hβz : R.prod β.1 z = β.1 := mem_atomsUnder.1 hβ
      refine (atom_le_atomSum_iff β S').1 ?_
      calc R.prod β.1 (atomSum W S') = R.prod (R.prod β.1 z) (atomSum W S') := by rw [hβz]
        _ = R.prod β.1 (R.prod (atomSum W S') z) := by
            rw [R.prod_assoc laws, prod_comm_of_central hzc]
        _ = β.1 := by rw [hez, hβz]
    let pre := S.filter fun α => ψ α ∈ Z
    have hbY : ocut R (atomSum W pre) (rd a) = rcut laws z (rd a) := by
      conv_rhs => rw [← atomSum_atomsUnder hz.1 hzs hzz]
      refine ocut_atomSum_eq_rcut ψ (fun α hα => ?_) (fun β hβ => ?_)
      · obtain ⟨hαS, hαZ⟩ := Finset.mem_filter.1 hα
        obtain ⟨h1, h2⟩ := hrel α (mem_atomsUnder.1 hαS)
        exact ⟨hαZ, h1, h2⟩
      · obtain ⟨α, hα, h⟩ := Finset.mem_image.1 (hZS' hβ)
        exact ⟨α, Finset.mem_filter.2 ⟨hα, h ▸ hβ⟩, h⟩
    have hpreS : ∀ α ∈ pre, R.prod α.1 e = α.1 := fun α hα =>
      mem_atomsUnder.1 (Finset.mem_filter.1 hα).1
    have hbk₀ : R.prod (atomSum W pre) k₀ = atomSum W pre := atomSum_prod_of_le fun α hα => by
      rw [← prod_comm_of_central hk₀c]
      exact hek₀ α (hpreS α hα)
    have hbT : TestScalar W T (atomSum W pre) :=
      testScalar_of_carried_left hCh hW snake hR hrd a (fun i => hn i a) hz (scalar_atomSum hW pre) hbY hk₀T hbk₀
        (minimal_le_leftSupp hCh hW snake hR hrd hAv hmul hAvT hS hreach hk₀ hk₁ hY hne)
    have heb : R.prod e (atomSum W pre) = atomSum W pre := prod_atomSum_of_le hec hpreS
    rcases he.1.2.2.2.2 _ hbT (star_atomSum pre) (atomSum_idem pre) heb with hb0 | hbe
    · -- the carried projection is not zero, as `z` is not
      exfalso
      apply hz0
      rw [← atomSum_atomsUnder hz.1 hzs hzz]
      have hZ : Z = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun β hβ => ?_
        obtain ⟨α, hα, h⟩ := Finset.mem_image.1 (hZS' hβ)
        have hαp : α ∈ pre := Finset.mem_filter.2 ⟨hα, h ▸ hβ⟩
        have h1 := (atom_le_atomSum_iff α pre).2 hαp
        rw [hb0, prod_zero_right'] at h1
        exact α.2.2.2.2.1 h1.symm
      show atomSum W Z = 0
      rw [hZ, atomSum_empty]
    · -- the carried projection is `e`, so every atom reached from `e` lies below `z`
      have hS'Z : S' ⊆ Z := by
        intro β hβ
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
        have hαp : α ∈ pre := by
          refine (atom_le_atomSum_iff α pre).1 ?_
          rw [hbe]
          exact mem_atomsUnder.1 hα
        exact (Finset.mem_filter.1 hαp).2
      rw [← atomSum_atomsUnder hz.1 hzs hzz]
      show atomSum W Z = atomSum W S'
      rw [Finset.Subset.antisymm hZS' hS'Z]

include hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach hn in
/-- **One piece: every cut of `𝒞` below `k₁` is reached from a cut of `𝒞` below `k₀`** (Lemma 15.74, proof). -/
theorem printedCut_reached_piece {a : Fin p} {k₀ k₁ : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀)
    (hk₁ : R.MinimalAvail Av k₁) (hY : ocut R k₀ (rd a) = rcut laws k₁ (rd a)) (hne : rcut laws k₁ (rd a) ≠ 0)
    {e' : R.Reg → L.K} (he' : IsPrintedCutUnder W T k₁ e') :
    ∃ e, IsPrintedCutUnder W T k₀ e ∧ ocut R e (rd a) = rcut laws e' (rd a) := by
  have hAvS : ∀ z, Av z → W.Scalar z := fun z hz => (hAvT z hz).1
  have hk₀T := hAvT k₀ hk₀.1
  obtain ⟨hk₀s, hk₀k₀⟩ := minimalAvail_starIdem (laws := laws) hAv hk₀
  have hk₁c : R.IsCentral k₁ := (hAvT k₁ hk₁.1).1.1
  obtain ⟨β, hβ⟩ := exists_atom_le_printedCut he'.1
  have hβk : R.prod k₁ β.1 = β.1 := by
    rw [prod_comm_of_central hk₁c, ← hβ, R.prod_assoc laws, prod_comm_of_central he'.1.1.1.1, he'.2]
  obtain ⟨α, hαk, hαβ⟩ := cut_reached_of_le_minimal hAv hmul hAvS hS hW hreach hk₀ hk₁ hY hne β hβk
  obtain ⟨c, hc, hαc⟩ := exists_printedCut_ge_atom hk₀T hk₀s hk₀k₀ α
    (by rw [← prod_comm_of_central hk₀T.1.1]; exact hαk)
  obtain ⟨c', hc', hcc'⟩ :=
    printedCut_reach_piece hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach hn hk₀ hk₁ hY hne hc
  refine ⟨c, hc, ?_⟩
  suffices hce : c' = e' by rw [hcc', hce]
  obtain ⟨hlive, hαY⟩ := W.reach_some hαβ
  have hcc : R.IsCentral c := hc.1.1.1.1
  have hc'c : R.IsCentral c' := hc'.1.1.1.1
  have hβc' : R.prod β.1 c' = β.1 := by
    rcases atom_prod_cases β hc'.1.1.1 hc'.1.2.1 hc'.1.2.2.1 with h | h
    · exact h
    · exfalso
      apply hlive
      calc ocut R α.1 (rd a) = ocut R c (ocut R α.1 (rd a)) := by
            rw [ocut_ocut laws, prod_comm_of_central hcc, hαc]
        _ = rcut laws β.1 (rcut laws c' (rd a)) := by rw [hαY, ← rcut_ocut laws hcc, hcc']
        _ = 0 := by rw [rcut_rcut hc'c β.2.1.1, prod_comm_of_central hc'c, h, rcut_zero_left]
  by_contra hne'
  have h0 := printedCut_orth he'.1 hc'.1 (Ne.symm hne')
  apply β.2.2.2.2.1
  calc β.1 = R.prod (R.prod β.1 e') c' := by rw [hβ, hβc']
    _ = 0 := by rw [R.prod_assoc laws, h0, prod_zero_right']

/-! ### A string -/

include hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach hn in
/-- **Along a string from `k₀` to `k` every cut of `𝒞` below `k₀` goes to a cut of `𝒞` below `k`.** -/
theorem printedCut_trm_of_runsFrom {k : R.Reg → L.K} :
    ∀ (U : List (Fin p)) (k₀ : R.Reg → L.K), R.MinimalAvail Av k₀ → PieceStringRuns laws Av rd k₀ U k →
      ∀ e, IsPrintedCutUnder W T k₀ e →
        ∃ e', IsPrintedCutUnder W T k e' ∧ ocut R e (readerWord laws rd U) = rcut laws e' (readerWord laws rd U)
  | [], k₀, _, hU, e, he =>
    ⟨e, by rw [← show k₀ = k from hU]; exact he, (rcut_oid_nil (laws := laws) he.1.1.1.1).symm⟩
  | a :: U, k₀, hk₀, hU, e, he => by
    obtain ⟨k₁, hk₁, hY, hne, hU'⟩ := hU
    obtain ⟨e₁, he₁, h1⟩ :=
      printedCut_reach_piece hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach hn hk₀ hk₁ hY hne he
    obtain ⟨e', he', h2⟩ := printedCut_trm_of_runsFrom U k₁ hk₁ hU' e₁ he₁
    refine ⟨e', he', ?_⟩
    show ocut R e (otensor laws (rd a) (readerWord laws rd U)) =
      rcut laws e' (otensor laws (rd a) (readerWord laws rd U))
    rw [← otensor_ocut_left laws he.1.1.1.1, h1,
      otensor_rcut_left laws he₁.1.1.1.1 _ _ (obimod_readerWord_of laws hrd U).1, h2, otensor_rcut_right]

include hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach hn in
/-- **Along a string from `k₀` to `k` every cut of `𝒞` below `k` is reached from a cut of `𝒞` below `k₀`.** -/
theorem printedCut_trm_reached_of_runsFrom {k : R.Reg → L.K} :
    ∀ (U : List (Fin p)) (k₀ : R.Reg → L.K), R.MinimalAvail Av k₀ → PieceStringRuns laws Av rd k₀ U k →
      ∀ e', IsPrintedCutUnder W T k e' →
        ∃ e, IsPrintedCutUnder W T k₀ e ∧ ocut R e (readerWord laws rd U) = rcut laws e' (readerWord laws rd U)
  | [], k₀, _, hU, e', he' =>
    ⟨e', by rw [show k₀ = k from hU]; exact he', (rcut_oid_nil (laws := laws) he'.1.1.1.1).symm⟩
  | a :: U, k₀, hk₀, hU, e', he' => by
    obtain ⟨k₁, hk₁, hY, hne, hU'⟩ := hU
    obtain ⟨e₁, he₁, h2⟩ := printedCut_trm_reached_of_runsFrom U k₁ hk₁ hU' e' he'
    obtain ⟨e, he, h1⟩ :=
      printedCut_reached_piece hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach hn hk₀ hk₁ hY hne he₁
    refine ⟨e, he, ?_⟩
    show ocut R e (otensor laws (rd a) (readerWord laws rd U)) =
      rcut laws e' (otensor laws (rd a) (readerWord laws rd U))
    rw [← otensor_ocut_left laws he.1.1.1.1, h1,
      otensor_rcut_left laws he₁.1.1.1.1 _ _ (obimod_readerWord_of laws hrd U).1, h2, otensor_rcut_right]

include hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach in
/-- **A cut of `𝒞` below `k₀` cuts the readers of a string from `k₀` to a nonzero map.** -/
theorem ocut_readerWord_ne_zero_of_printedCut {k k₀ : R.Reg → L.K} {U : List (Fin p)}
    (hk₀ : R.MinimalAvail Av k₀) (hU : PieceStringRuns laws Av rd k₀ U k) {e : R.Reg → L.K}
    (he : IsPrintedCutUnder W T k₀ e) : ocut R e (readerWord laws rd U) ≠ 0 := by
  have hAvS : ∀ z, Av z → W.Scalar z := fun z hz => (hAvT z hz).1
  obtain ⟨α, hα⟩ := exists_atom_le_printedCut he.1
  have hαk : R.prod k₀ α.1 = α.1 := by
    rw [prod_comm_of_central (hAvT k₀ hk₀.1).1.1, ← hα, R.prod_assoc laws, prod_comm_of_central he.1.1.1.1, he.2]
  obtain ⟨β, ht, -⟩ := trm_of_runsFrom hAv hmul hAvS hS hreach U k₀ hk₀ hU α hαk
  have hne := ocut_readerWord_ne_zero_of_trm hCh hW snake hR hrd hri hra α U β ht
  intro h0
  apply hne
  rw [← hα, ← ocut_ocut laws, h0]
  exact ocut_zero _

end OnePiece

section Printed

open SymPlGH.Evaluation.Odd.Overlap (sgn)

variable [Fintype W.Atom] {Q : TestStrand T} {V : VerShared R laws} {base' : Fin V.pieces → Fin R.letters}
  {rd' : R.PieceReaders base'} {Ch : W.LocalCharts rd'}

/-- **Lemma 15.74 ((T1) cuts go to cuts) at the cuts of `𝒞`.** Let the pieces carry their two end projections `Q' a`,
`Q a` among the realisable central projections `Av` (closed under products, lying in the algebra `𝒞` of the cuts), let
the tests of `𝒞` pass the readers of the pieces through their strand, let `k₀` be minimal realisable and let the
string `T₁ = U` run from `k₀` to `k`. Then for every cut `e ≤ k₀` of `𝒞` there is exactly one cut `ẽ ≤ k` of `𝒞`
with `e T₁ = T₁ ẽ ≠ 0`; `e ↦ ẽ` is a bijection from the cuts below `k₀` onto the cuts below `k`; and for one piece
`a`, a cut `e` of `𝒞` below its left end projection and every atom `α` of the scalars below `e`, there is an atom `α̃`
with `α Y = Y α̃ ≠ 0`, and the closure of an operator of the cut piece, with the vector `x` at `α`, by the cups of the
piece from the left is a vector at `α` of the empty string whose transport to `α̃` is read, in the coordinates carried
from `α`, as the trace of the matrix of `x` in the signed coordinates `ρ` at `α`. -/
theorem lemma_15_74_printedCut (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hb : R.StandardBends)
    (hR : W.ReaderLaws rd') (hrd : ∀ a, R.OBimod laws (rd' a)) (hri : ∀ a, ocomp laws (rd' a) (rd' a) = rd' a)
    (hra : ∀ a, oadj laws (rd' a) = rd' a)
    {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) (hAvT : ∀ z, Av z → TestScalar W T z)
    {Q' Qr : Fin V.pieces → R.Reg → L.K} (hS : ∀ a, PieceSupports laws Av (rd' a) (Q' a) (Qr a))
    (hn : ∀ i a, Q.Nat i (rd' a))
    {k₀ k : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀) {U : List (Fin V.pieces)}
    (hU : PieceStringRuns laws Av rd' k₀ U k) :
    (∀ e, IsPrintedCutUnder W T k₀ e →
      ∃! e', IsPrintedCutUnder W T k e' ∧
        ocut R e (readerWord laws rd' U) = rcut laws e' (readerWord laws rd' U) ∧
        rcut laws e' (readerWord laws rd' U) ≠ 0) ∧
    (∃ φ : {e // IsPrintedCutUnder W T k₀ e} ≃ {e' // IsPrintedCutUnder W T k e'},
      ∀ e, ocut R e.1 (readerWord laws rd' U) = rcut laws (φ e).1 (readerWord laws rd' U) ∧
        rcut laws (φ e).1 (readerWord laws rd' U) ≠ 0) ∧
    ∀ (a : Fin V.pieces) (e : R.Reg → L.K), IsPrintedCut W T e → R.prod (Q' a) e = e →
      ∀ α : W.Atom, R.prod α.1 e = α.1 →
      ∃ α' : W.Atom, ocut R α.1 (rd' a) = rcut laws α'.1 (rd' a) ∧ rcut laws α'.1 (rd' a) ≠ 0 ∧
        ∀ {ρ : W.AtomReading Ch.ty V.spin V.parity α} (_hρ : ρ.Laws)
          {x : R.OMap [] (W.wword (([] ++ [a] ++ []).map Ch.ty))} (_hx : W.NeutralAt α (U := []) x),
          W.NeutralAt α (U := []) (W.midTraceP Ch.ty [] [a] [] (ocut R α.1 (W.unitWord ([a].map Ch.ty))) x) ∧
          (carriedReading Ch [a] ρ α').op []
              (tpAlong Ch [a] (U := [])
                (W.midTraceP Ch.ty [] [a] [] (ocut R α.1 (W.unitWord ([a].map Ch.ty))) x)) () () =
            Matrix.trace (ρ.op ([] ++ [a] ++ []) x) := by
  have hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd' a) ≠ 0 → W.reach rd' a e ≠ none :=
    fun a e hne => LocalCharts.reach_live_of_chart hCh hW snake hb hR hrd a (hri a) (hra a) e hne
  have hAvS : ∀ z, Av z → W.Scalar z := fun z hz => (hAvT z hz).1
  have hex : ∀ e, IsPrintedCutUnder W T k₀ e →
      ∃! e', IsPrintedCutUnder W T k e' ∧
        ocut R e (readerWord laws rd' U) = rcut laws e' (readerWord laws rd' U) ∧
        rcut laws e' (readerWord laws rd' U) ≠ 0 := by
    intro e he
    obtain ⟨e', he', heq⟩ :=
      printedCut_trm_of_runsFrom hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach hn U k₀ hk₀ hU e he
    have hne : rcut laws e' (readerWord laws rd' U) ≠ 0 :=
      heq ▸ ocut_readerWord_ne_zero_of_printedCut hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach hk₀ hU he
    refine ⟨e', ⟨he', heq, hne⟩, fun e'' h'' => ?_⟩
    exact (eq_of_rcut_eq_printedCut he'.1 h''.1.1 hne (heq.symm.trans h''.2.1)).symm
  refine ⟨hex, ?_, ?_⟩
  · let f : {e // IsPrintedCutUnder W T k₀ e} → {e' // IsPrintedCutUnder W T k e'} :=
      fun e => ⟨(hex e.1 e.2).exists.choose, (hex e.1 e.2).exists.choose_spec.1⟩
    have hf : ∀ e, ocut R e.1 (readerWord laws rd' U) = rcut laws (f e).1 (readerWord laws rd' U) ∧
        rcut laws (f e).1 (readerWord laws rd' U) ≠ 0 := fun e => (hex e.1 e.2).exists.choose_spec.2
    have hbij : Function.Bijective f := by
      refine ⟨fun e₁ e₂ h12 => ?_, fun e' => ?_⟩
      · have h1 := hf e₁
        have h2 := hf e₂
        rw [h12] at h1
        exact Subtype.ext (eq_of_ocut_eq_printedCut e₁.2.1 e₂.2.1 (h1.1 ▸ h1.2) (h1.1.trans h2.1.symm))
      · obtain ⟨e, he, heq⟩ := printedCut_trm_reached_of_runsFrom hCh hW snake hR hrd hri hra hAv hmul hAvT hS
          hreach hn U k₀ hk₀ hU e'.1 e'.2
        have hne : rcut laws e'.1 (readerWord laws rd' U) ≠ 0 :=
          heq ▸ ocut_readerWord_ne_zero_of_printedCut hCh hW snake hR hrd hri hra hAv hmul hAvT hS hreach hk₀ hU he
        refine ⟨⟨e, he⟩, Subtype.ext ?_⟩
        exact (hex e he).unique (hex e he).exists.choose_spec ⟨e'.2, heq, hne⟩
    exact ⟨Equiv.ofBijective f hbij, hf⟩
  · intro a e he hQe α hα
    have hQc : R.IsCentral (Q' a) := (hAv _ (hS a).left_avail).1
    have hαQ : R.prod (Q' a) α.1 = α.1 := by
      rw [← hα, ← R.prod_assoc laws, prod_comm_of_central hQc, R.prod_assoc laws, hQe]
    exact (lemma_15_74_core hCh hW snake hb hR hrd hri hra hAv hmul hAvS hS hk₀ hU).2.2 a α hαQ

end Printed

end SymPlGH.Paper.Section15Steps
