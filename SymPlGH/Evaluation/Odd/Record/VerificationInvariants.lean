module

public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.VerificationNatural
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn

/-!
# The diagrams of the verification category are bimodule maps between the neutral objects

Lemma 15.16 (the verification category: actual projections, structure maps,
composites, tensor products and adjoints), Lemma 15.17 (the component `e`; its two actions agree).

For generators that are opened bimodule maps compressed by the grade-zero projections
(`VGens.Laws`), every diagram read without a cut is a bimodule map (`obimod_phys`) and compressed
(`compressed_phys`). For a self-adjoint central idempotent `e` that passes the letters, the reading cut
by `e` is the cut of the uncut reading (`phys_cut`); hence it is a bimodule map, compressed and cut by
`e` (`obimod_phys_cut`, `compressed_phys_cut`, `ocut_phys_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ## The bimodule property is linear -/

/-- The unit reading is additive. -/
theorem atUnit_add {V Y : Type} (A : RegAlgebra R.Reg L.K) (f g : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) :
    atUnit A (f + g) = atUnit A f + atUnit A g := by
  ext p q; simp [atUnit, mul_add, Finset.sum_add_distrib]

/-- The unit reading commutes with scalar multiplication. -/
theorem atUnit_smul {V Y : Type} (A : RegAlgebra R.Reg L.K) (c : L.K)
    (f : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) : atUnit A (c • f) = c • atUnit A f := by
  ext p q; simp only [atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

section Bimod

variable {laws}

/-- Bimodule maps are closed under addition. -/
theorem obimod_add {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) : R.OBimod laws (f + g) := by
  refine ⟨fun x => ?_, fun x => ?_, fun z => ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_add, hf.1 x, hg.1 x]
  · rw [atUnit_add, Matrix.mul_add, Matrix.add_mul, hf.2.1 x, hg.2.1 x]
  · rw [atUnit_add, Matrix.add_mul, Matrix.mul_add, hf.2.2 z, hg.2.2 z]

/-- Bimodule maps are closed under scalar multiplication. -/
theorem obimod_smul {u v : List (Fin R.letters)} (c : L.K) {f : R.OMap u v} (hf : R.OBimod laws f) :
    R.OBimod laws (c • f) := by
  refine ⟨fun x => ?_, fun x => ?_, fun z => ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, hf.1 x]
  · rw [atUnit_smul, Matrix.mul_smul, Matrix.smul_mul, hf.2.1 x]
  · rw [atUnit_smul, Matrix.smul_mul, Matrix.mul_smul, hf.2.2 z]

/-- Zero is a bimodule map. -/
theorem obimod_zero {u v : List (Fin R.letters)} : R.OBimod laws (0 : R.OMap u v) := by
  have h0 : atUnit (R.regAlgebra laws) (0 : R.OMap u v) = 0 := by ext; simp [atUnit]
  refine ⟨fun x => ?_, fun x => ?_, fun z => ?_⟩
  · rw [Matrix.zero_mul, Matrix.mul_zero]
  · rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  · rw [h0, Matrix.mul_zero, Matrix.zero_mul]

end Bimod

/-- **The laws of the generators**: the grade-zero projections are self-adjoint idempotent bimodule
maps, the passages and the further generators are bimodule maps, the further generators are
compressed, and the scales of the letter algebras are nonzero and fixed by the conjugation. -/
structure VGens.Laws (G : VGens R) : Prop where
  proj_bimod : ∀ a, R.OBimod laws (G.proj a)
  proj_idem : ∀ a, ocomp laws (G.proj a) (G.proj a) = G.proj a
  proj_adj : ∀ a, oadj laws (G.proj a) = G.proj a
  /-- The range of the grade-zero projection is closed under the product of the letter algebra (Lemma 15.17). -/
  proj_mul : ∀ a, ocomp laws (projWord laws G.proj [a])
      (ocomp laws (letterMul laws a) (projWord laws G.proj [a, a])) =
    ocomp laws (letterMul laws a) (projWord laws G.proj [a, a])
  /-- The grade-zero projection leaves the copairing of the letter algebra invariant (Lemma 15.17). -/
  proj_copair : ∀ a, ocomp laws (otensor laws (G.proj a) (oid laws [G.base a, R.dual (G.base a)]))
      (ocomp laws (oadj laws (letterMul laws (base := G.base) a)) (ocup laws (G.base a))) =
    ocomp laws (otensor laws (oid laws [G.base a, R.dual (G.base a)]) (G.proj a))
      (ocomp laws (oadj laws (letterMul laws (base := G.base) a)) (ocup laws (G.base a)))
  pass_bimod : ∀ a b, R.OBimod laws (G.pass a b)
  val_bimod : ∀ k, R.OBimod laws (G.val k)
  val_compressed : ∀ k, R.Compressed laws G.proj (G.val k)
  /-- The scales are nonzero. -/
  scale_ne : ∀ a, G.scale a ≠ 0 := by intro a; exact one_ne_zero
  /-- The scales are real: the conjugation fixes them. -/
  scale_conj : ∀ a, R.conj (G.scale a) = G.scale a := by intro a; exact map_one _

variable {G : VGens R} {laws} (hG : G.Laws laws)
include hG

omit hG in
/-- The letter product of a piece is a bimodule map. -/
theorem obimod_letterMul (a : Fin G.pieces) : R.OBimod laws (letterMul laws (base := G.base) a) :=
  obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
    (obimod_otensor (obimod_ocap laws _) (obimod_oid laws _)))

omit hG in
/-- The letter unit of a piece is a bimodule map. -/
theorem obimod_letterUnit (a : Fin G.pieces) : R.OBimod laws (letterUnit laws (base := G.base) a) :=
  obimod_ocast _ _ (obimod_ocup laws _)

/-- The symmetry of two pieces is a bimodule map. -/
theorem obimod_symm (a c : Fin G.pieces) : R.OBimod laws (RecordDatum.symm laws G.pass a c) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (hG.pass_bimod _ _))
    (obimod_ocast _ _ (obimod_otensor (hG.pass_bimod _ _) (obimod_oid laws _))))

/-- The compression of a bimodule map is a bimodule map. -/
theorem obimod_compress {U V : List (Fin G.pieces)} {f : R.OMap (R.jflat G.base U) (R.jflat G.base V)}
    (hf : R.OBimod laws f) : R.OBimod laws (compress laws G.proj f) :=
  obimod_ocomp (obimod_projWord laws _ hG.proj_bimod V)
    (obimod_ocomp hf (obimod_projWord laws _ hG.proj_bimod U))

/-- **Uncut diagrams are bimodule maps.** -/
theorem obimod_phys : ∀ {U V : List (Fin G.pieces)} (d : VDiag G U V),
    R.OBimod laws (d.phys laws R.unit)
  | _, _, .id U => obimod_ocut (isCentral_unit laws) (obimod_projWord laws _ hG.proj_bimod U)
  | _, _, .mul a => obimod_ocut (isCentral_unit laws) (obimod_smul _ (obimod_compress hG (obimod_letterMul a)))
  | _, _, .unit a => obimod_ocut (isCentral_unit laws) (obimod_smul _ (obimod_compress hG (obimod_letterUnit a)))
  | _, _, .symm a c => obimod_ocut (isCentral_unit laws) (obimod_compress hG (obimod_symm hG a c))
  | _, _, .gen k => obimod_ocut (isCentral_unit laws) (hG.val_bimod k)
  | _, _, .comp g f => obimod_ocomp (obimod_phys g) (obimod_phys f)
  | _, _, .tensor f g => obimod_ocast _ _ (obimod_otensor (obimod_phys f) (obimod_phys g))
  | _, _, .adj f => obimod_oadj laws (obimod_phys f)

omit hG in
/-- The cut by the unit of a compressed map is compressed. -/
theorem compressed_ocut_unit {U V : List (Fin G.pieces)} {f : R.OMap (R.jflat G.base U) (R.jflat G.base V)}
    (hf : R.Compressed laws G.proj f) : R.Compressed laws G.proj (ocut R R.unit f) := by
  rw [ocut_unit laws]; exact hf

/-- A multiple of a compression is compressed. -/
theorem compressed_smul_compress {U V : List (Fin G.pieces)} (c : L.K)
    (f : R.OMap (R.jflat G.base U) (R.jflat G.base V)) : R.Compressed laws G.proj (c • compress laws G.proj f) := by
  show compress laws G.proj (c • compress laws G.proj f) = c • compress laws G.proj f
  rw [compress_smul]
  exact congrArg (c • ·) (compressed_compress laws G.proj hG.proj_bimod hG.proj_idem f)

/-- **Uncut diagrams are compressed.** -/
theorem compressed_phys : ∀ {U V : List (Fin G.pieces)} (d : VDiag G U V),
    R.Compressed laws G.proj (d.phys laws R.unit)
  | _, _, .id U => compressed_ocut_unit (compressed_projWord laws _ hG.proj_bimod hG.proj_idem U)
  | _, _, .mul a => compressed_ocut_unit (compressed_smul_compress hG _ _)
  | _, _, .unit a => compressed_ocut_unit (compressed_smul_compress hG _ _)
  | _, _, .symm a c => compressed_ocut_unit (compressed_compress laws _ hG.proj_bimod hG.proj_idem _)
  | _, _, .gen k => compressed_ocut_unit (hG.val_compressed k)
  | _, _, .comp g f => compressed_ocomp laws _ hG.proj_bimod hG.proj_idem (compressed_phys g)
      (compressed_phys f)
  | _, _, .tensor f g => compressed_otensor laws _ hG.proj_bimod (obimod_phys hG f) (obimod_phys hG g)
      (compressed_phys f) (compressed_phys g)
  | _, _, .adj f => compressed_oadj laws _ hG.proj_bimod hG.proj_idem hG.proj_adj (compressed_phys f)

variable (G) in
/-- **The cut passes the ranges of the letter algebras** (Lemma 15.17): on the range of the grade-zero
projection of every word of pieces, the left cut by `e` is the right cut. -/
def PassesWords (e : R.Reg → L.K) : Prop :=
  ∀ U : List (Fin G.pieces), PassesOn (R.leftMul e) (wordPassage (R.refPassage laws) (R.jflat G.base U))
    (atUnit (R.regAlgebra laws) (projWord laws G.proj U))

omit hG in
/-- A compressed map is fixed by the projection of its source, read at the unit. -/
theorem atUnit_eq_mul_projWord {U V : List (Fin G.pieces)} {f : R.OMap (R.jflat G.base U) (R.jflat G.base V)}
    (hP : ocomp laws (projWord laws G.proj U) (projWord laws G.proj U) = projWord laws G.proj U)
    (hf : R.Compressed laws G.proj f) :
    atUnit (R.regAlgebra laws) f = atUnit (R.regAlgebra laws) f * atUnit (R.regAlgebra laws) (projWord laws G.proj U) := by
  have hf' : compress laws G.proj f = f := hf
  have e1 : ocomp laws f (projWord laws G.proj U) = f := by
    conv_lhs => rw [← hf']
    unfold compress
    rw [← ocomp_assoc, ← ocomp_assoc, hP]
    exact hf'
  conv_lhs => rw [← e1]
  exact atUnit_compNode _ _ _

variable {e : R.Reg → L.K} (he : R.IsCentral e) (hee : R.prod e e = e) (hes : R.star e = e)
  (hep : PassesWords (laws := laws) G e)
include he hee hes hep

/-- **The reading cut by `e` is the cut of the uncut reading.** -/
theorem phys_cut : ∀ {U V : List (Fin G.pieces)} (d : VDiag G U V),
    d.phys laws e = ocut R e (d.phys laws R.unit)
  | _, _, .id U => by
    change ocut R e _ = ocut R e (ocut R R.unit _); rw [ocut_unit laws]
  | _, _, .mul a => by
    change ocut R e _ = ocut R e (ocut R R.unit _); rw [ocut_unit laws]
  | _, _, .unit a => by
    change ocut R e _ = ocut R e (ocut R R.unit _); rw [ocut_unit laws]
  | _, _, .symm a c => by
    change ocut R e _ = ocut R e (ocut R R.unit _); rw [ocut_unit laws]
  | _, _, .gen k => by
    change ocut R e _ = ocut R e (ocut R R.unit _); rw [ocut_unit laws]
  | _, _, .comp g f => by
    change ocomp laws (g.phys laws e) (f.phys laws e) =
      ocut R e (ocomp laws (g.phys laws R.unit) (f.phys laws R.unit))
    rw [phys_cut g, phys_cut f, ← ocut_ocomp,
      ocomp_ocut_right laws he _ _ (obimod_phys hG g).1 (obimod_phys hG g).2.1, ocut_ocut laws, hee]
  | _, _, .tensor (U := U) f g => by
    change ocast R _ _ (otensor laws (f.phys laws e) (g.phys laws e)) =
      ocut R e (ocast R _ _ (otensor laws (f.phys laws R.unit) (g.phys laws R.unit)))
    rw [phys_cut f, phys_cut g, otensor_ocut_left laws he,
      otensor_ocut_right_on laws he _ (hep U) _ _ (atUnit_eq_mul_projWord (laws := laws) (U := U)
        (projWord_idem laws _ hG.proj_bimod hG.proj_idem U) (compressed_phys hG f)) (obimod_phys hG f).2.1,
      ocut_ocut laws, hee, ocut_ocast]
  | _, _, .adj f => by
    change oadj laws (f.phys laws e) = ocut R e (oadj laws (f.phys laws R.unit))
    rw [phys_cut f, oadj_ocut laws he _ (obimod_phys hG f).2.1, hes]

/-- The physical map of a diagram cut by `e` is a bimodule map. -/
theorem obimod_phys_cut {U V : List (Fin G.pieces)} (d : VDiag G U V) :
    R.OBimod laws (d.phys laws e) := by
  rw [phys_cut hG he hee hes hep d]; exact obimod_ocut he (obimod_phys hG d)

/-- The physical map of a diagram cut by `e` is compressed. -/
theorem compressed_phys_cut {U V : List (Fin G.pieces)} (d : VDiag G U V) :
    R.Compressed laws G.proj (d.phys laws e) := by
  rw [phys_cut hG he hee hes hep d]
  exact compressed_ocut laws _ hG.proj_bimod he (compressed_phys hG d)

/-- The physical map of a diagram cut by `e` is fixed by the cut by `e`. -/
theorem ocut_phys_cut {U V : List (Fin G.pieces)} (d : VDiag G U V) :
    ocut R e (d.phys laws e) = d.phys laws e := by
  rw [phys_cut hG he hee hes hep d, ocut_ocut laws, hee]

end SymPlGH.Evaluation.Odd.Record
