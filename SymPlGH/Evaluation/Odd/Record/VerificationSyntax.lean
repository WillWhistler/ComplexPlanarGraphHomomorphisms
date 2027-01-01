module

public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Algebra.RelationLift

/-!
# The diagrams of the verification category and their two readings

Theorem 13.32 and Lemma 15.16 (the faithful symmetric `*`-functor `ω` into super Hilbert spaces),
Lemma 15.17 (the letter algebras are the matrix superalgebras `End(S_a)`).

The generators of the verification category on words of pieces are the identities (the
grade-zero projections), the product, unit and symmetry of the letter algebras, and a family of
further states and maps (`VGens`, used for the block states and the densities of Theorem 15.20).
A diagram (`VDiag`) is a word in them under composition, tensor product and adjoint. It has two
readings:

* the physical reading `VDiag.phys` as an opened map, cut by a central element `z`, with the
  product of a piece multiplied by its scale and its unit divided by it (`VDiag.phys_mul`,
  `VDiag.phys_unit`; Lemma 15.17);
* the fibre reading `VDiag.omega` in the coordinates of `End(S_a)`: the matrix product `siteMul`,
  the unit `siteUnit`, the graded exchange `siteSwap`, the Kronecker product, the conjugate
  transpose, and a given matrix for every further generator.

The actual maps are the span of the physical readings (`genSpan`). It contains the generators and
is closed under composition, tensor product and adjoint (`genSpan_comp`, `genSpan_tensor`,
`genSpan_adj`). When the two readings have the same linear relations (`SameRelations`, the content
of Theorem 13.32 with Lemma 15.17 on the diagrams), a linear `ω` on complex readings sends each
physical reading to its fibre reading (`exists_omega`), and it is a faithful monoidal `*`-functor
on the actual maps (`omega_comp_of`, `omega_tensor_of`, `omega_adj_of`, `omega_faithful_span_of`).

Under a support some pieces may be cut to zero (Lemma 15.17 reads the letter algebras on every verifying component
under its supports). The diagrams on the live pieces (`VDiag.LiveIn`: every word of the diagram consists of live
pieces) carry the relations (`SameRelationsOn`), and the fibre reading on the live pieces (`VDiag.omegaOn`, zero on
the other diagrams) is again multiplicative, monoidal and a `*`-reading. When the diagrams off the live pieces read
zero, a linear `ω` sends every physical reading to it (`exists_omega_on`); the functor laws hold for any such
compositional reading (`omega_comp_ofR`, `omega_tensor_ofR`, `omega_adj_ofR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet WordSiteIdx SiteMatrix siteKron siteAdj
  siteSwap siteMul siteUnit parityOp)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The generators of the verification category** (Section 15): the pieces over physical letters
with their spin dimensions and parities, the grade-zero projections, the supplied passages, and a
family of further maps between words of pieces with their readings in the coordinates of
`End(S_a)`. -/
structure VGens (R : RecordDatum L) where
  pieces : ℕ
  base : Fin pieces → Fin R.letters
  spin : Fin pieces → ℕ
  parity : Fin pieces → ℕ → ZMod 2
  proj : R.LetterProjections base
  pass : R.Passages base
  /-- The further generators. -/
  idx : Type
  src : idx → List (Fin pieces)
  tgt : idx → List (Fin pieces)
  /-- Their physical values. -/
  val : ∀ k, R.OMap (R.jflat base (src k)) (R.jflat base (tgt k))
  /-- Their fibre values. -/
  wval : ∀ k, SiteMatrix ℂ (pieceSites spin parity) (src k) (tgt k)
  /-- The scale of the letter algebra of a piece: its product is `scale a` times the physical product and its unit
  the physical unit divided by `scale a` (Lemma 15.17: with the product multiplied by `d_B^(1/2)` and the unit
  divided by `d_B^(1/2)`). It is one at a piece whose range is a corner of its letter, and at a support it is the
  square root of the ratio of the opened trace form on the range to the standard form of the block. -/
  scale : Fin pieces → L.K := fun _ => 1

variable (G : VGens R)

/-- **A diagram of the verification category**: a word in the generators under composition,
tensor product and adjoint. -/
inductive VDiag : List (Fin G.pieces) → List (Fin G.pieces) → Type
  | id (U : List (Fin G.pieces)) : VDiag U U
  | mul (a : Fin G.pieces) : VDiag [a, a] [a]
  | unit (a : Fin G.pieces) : VDiag [] [a]
  | symm (a c : Fin G.pieces) : VDiag [a, c] [c, a]
  | gen (k : G.idx) : VDiag (G.src k) (G.tgt k)
  | comp {U V W : List (Fin G.pieces)} : VDiag V W → VDiag U V → VDiag U W
  | tensor {U V U' V' : List (Fin G.pieces)} : VDiag U V → VDiag U' V' → VDiag (U ++ U') (V ++ V')
  | adj {U V : List (Fin G.pieces)} : VDiag U V → VDiag V U

variable {G} (laws : R.Laws)

/-- **The physical reading** of a diagram, every generator cut by `z`. -/
def VDiag.phys (z : R.Reg → L.K) :
    ∀ {U V : List (Fin G.pieces)}, VDiag G U V → R.OMap (R.jflat G.base U) (R.jflat G.base V)
  | _, _, .id U => ocut R z (projWord laws G.proj U)
  | _, _, .mul a => ocut R z (G.scale a • compress laws G.proj (letterMul laws a))
  | _, _, .unit a => ocut R z ((G.scale a)⁻¹ • compress laws G.proj (letterUnit laws a))
  | _, _, .symm a c => ocut R z (compress laws G.proj (RecordDatum.symm laws G.pass a c))
  | _, _, .gen k => ocut R z (G.val k)
  | _, _, .comp g f => ocomp laws (g.phys z) (f.phys z)
  | _, _, .tensor (U := U) (V := V) (U' := U') (V' := V') f g =>
      ocast R (jflat_append G.base U U').symm (jflat_append G.base V V').symm
        (otensor laws (f.phys z) (g.phys z))
  | _, _, .adj f => oadj laws (f.phys z)

/-- **The fibre reading** of a diagram in the coordinates of `End(S_a)`. -/
def VDiag.omega :
    ∀ {U V : List (Fin G.pieces)}, VDiag G U V → SiteMatrix ℂ (pieceSites G.spin G.parity) U V
  | _, _, .id _ => 1
  | _, _, .mul a => siteMul (S := pieceSites G.spin G.parity) a
  | _, _, .unit a => siteUnit (S := pieceSites G.spin G.parity) a
  | _, _, .symm a c => siteSwap (S := pieceSites G.spin G.parity) a c
  | _, _, .gen k => G.wval k
  | _, _, .comp g f => g.omega * f.omega
  | _, _, .tensor f g => siteKron f.omega g.omega
  | _, _, .adj f => siteAdj (starRingEnd ℂ) f.omega

/-- **The actual maps**: the span of the physical readings of the diagrams. -/
def genSpan (z : R.Reg → L.K) (U V : List (Fin G.pieces)) :
    Submodule L.K (R.OMap (R.jflat G.base U) (R.jflat G.base V)) :=
  Submodule.span L.K (Set.range (VDiag.phys laws (G := G) z (U := U) (V := V)))

/-- The physical map of a diagram is in the generated span. -/
theorem phys_mem_genSpan (z : R.Reg → L.K) {U V : List (Fin G.pieces)} (d : VDiag G U V) :
    d.phys laws z ∈ genSpan laws z U V :=
  Submodule.subset_span ⟨d, rfl⟩

/-! ## Linearity of the operations -/

section Linearity

variable {u v w u' v' : List (Fin R.letters)}

/-- The composition of opened maps as a bilinear map. -/
def ocompL : R.OMap v w →ₗ[L.K] R.OMap u v →ₗ[L.K] R.OMap u w :=
  Expr.compNodeL (R.regAlgebra laws)

/-- The linear composition is the composition. -/
theorem ocompL_apply (g : R.OMap v w) (f : R.OMap u v) : ocompL laws g f = ocomp laws g f := rfl

/-- The extension at the unit is linear. -/
def leftExtendL {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] :
    Matrix (R.Reg × V) (R.Reg × Y) L.K →ₗ[L.K] Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K where
  toFun := leftExtend (R.regAlgebra laws)
  map_add' X X' := by
    ext p q
    simp only [leftExtend, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext p q
    simp only [leftExtend, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Reindexing the output and input letters of an opened map is linear. -/
def reindexL {V V' Y Y' : Type} (eV : V' ≃ V) (eY : Y' ≃ Y) :
    Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K →ₗ[L.K]
      Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K where
  toFun M := M.submatrix (Equiv.prodCongr (Equiv.refl _) eV) (Equiv.prodCongr (Equiv.refl _) eY)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The tensor product of opened maps as a bilinear map. -/
def otensorL : R.OMap u v →ₗ[L.K] R.OMap u' v' →ₗ[L.K] R.OMap (u ++ u') (v ++ v') :=
  (Expr.tensorConjL (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)).compr₂
    ((reindexL (appendEquiv R.letterDim v v') (appendEquiv R.letterDim u u')).comp
      (leftExtendL laws))

/-- The linear tensor product is the tensor product. -/
theorem otensorL_apply (f : R.OMap u v) (g : R.OMap u' v') :
    otensorL laws f g = otensor laws f g := rfl

/-- Transport is additive. -/
theorem ocast_add {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (f g : R.OMap u v) : ocast R hu hv (f + g) = ocast R hu hv f + ocast R hu hv g := by
  subst hu hv; rfl

/-- Transport commutes with scalar multiplication. -/
theorem ocast_smul {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (c : L.K)
    (f : R.OMap u v) : ocast R hu hv (c • f) = c • ocast R hu hv f := by
  subst hu hv; rfl

/-- The transport of zero is zero. -/
theorem ocast_zero {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') :
    ocast R hu hv (0 : R.OMap u v) = 0 := by
  subst hu hv; rfl

/-- The adjoint is additive. -/
theorem oadj_add (f g : R.OMap u v) : oadj laws (f + g) = oadj laws f + oadj laws g := by
  ext p q
  simp only [oadj, leftExtend, atUnit, RecordDatum.adj, Matrix.of_apply, Matrix.add_apply,
    Matrix.map_apply, Matrix.transpose_apply, mul_add, Finset.sum_add_distrib, map_add]

/-- The adjoint is conjugate-linear. -/
theorem oadj_smul (c : L.K) (f : R.OMap u v) : oadj laws (c • f) = R.conj c • oadj laws f := by
  ext p q
  simp only [oadj, leftExtend, atUnit, RecordDatum.adj, Matrix.of_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The adjoint of zero is zero. -/
theorem oadj_zero : oadj laws (0 : R.OMap u v) = 0 := by
  simpa using oadj_smul laws (0 : L.K) (0 : R.OMap u v)

/-- The cut is additive. -/
theorem ocut_add {u v : List (Fin R.letters)} (z : R.Reg → L.K) (f g : R.OMap u v) :
    ocut R z (f + g) = ocut R z f + ocut R z g := by
  ext p q; simp [ocut, mul_add, Finset.sum_add_distrib]

/-- The cut commutes with scalar multiplication. -/
theorem ocut_smul {u v : List (Fin R.letters)} (z : R.Reg → L.K) (c : L.K) (f : R.OMap u v) :
    ocut R z (c • f) = c • ocut R z f := by
  ext p q; simp only [ocut, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The cut of zero is zero. -/
theorem ocut_zero {u v : List (Fin R.letters)} (z : R.Reg → L.K) : ocut R z (0 : R.OMap u v) = 0 := by
  ext p q; simp [ocut]

variable {laws}

/-- Composition is additive on the right. -/
theorem ocomp_add_right {u v w : List (Fin R.letters)} (g : R.OMap v w) (f f' : R.OMap u v) :
    ocomp laws g (f + f') = ocomp laws g f + ocomp laws g f' := (ocompL laws g).map_add f f'

/-- Composition is additive on the left. -/
theorem ocomp_add_left {u v w : List (Fin R.letters)} (g g' : R.OMap v w) (f : R.OMap u v) :
    ocomp laws (g + g') f = ocomp laws g f + ocomp laws g' f := LinearMap.map_add₂ (ocompL laws) g g' f

/-- Composition is linear on the right under scalars. -/
theorem ocomp_smul_right {u v w : List (Fin R.letters)} (c : L.K) (g : R.OMap v w) (f : R.OMap u v) :
    ocomp laws g (c • f) = c • ocomp laws g f := (ocompL laws g).map_smul c f

/-- Composition is linear on the left under scalars. -/
theorem ocomp_smul_left {u v w : List (Fin R.letters)} (c : L.K) (g : R.OMap v w) (f : R.OMap u v) :
    ocomp laws (c • g) f = c • ocomp laws g f := LinearMap.map_smul₂ (ocompL laws) c g f

/-- The tensor product is additive on the right. -/
theorem otensor_add_right {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g g' : R.OMap u' v') :
    otensor laws f (g + g') = otensor laws f g + otensor laws f g' := (otensorL laws f).map_add g g'

/-- The tensor product is additive on the left. -/
theorem otensor_add_left {u v u' v' : List (Fin R.letters)} (f f' : R.OMap u v) (g : R.OMap u' v') :
    otensor laws (f + f') g = otensor laws f g + otensor laws f' g := LinearMap.map_add₂ (otensorL laws) f f' g

/-- The tensor product is linear on the right under scalars. -/
theorem otensor_smul_right {u v u' v' : List (Fin R.letters)} (c : L.K) (f : R.OMap u v) (g : R.OMap u' v') :
    otensor laws f (c • g) = c • otensor laws f g := (otensorL laws f).map_smul c g

/-- The tensor product is linear on the left under scalars. -/
theorem otensor_smul_left {u v u' v' : List (Fin R.letters)} (c : L.K) (f : R.OMap u v) (g : R.OMap u' v') :
    otensor laws (c • f) g = c • otensor laws f g := LinearMap.map_smul₂ (otensorL laws) c f g

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- Compression is additive. -/
theorem compress_add (Q : R.LetterProjections base) {U V : List (Fin p)}
    (f g : R.OMap (R.jflat base U) (R.jflat base V)) :
    compress laws Q (f + g) = compress laws Q f + compress laws Q g := by
  unfold compress
  rw [ocomp_add_left, ocomp_add_right]

/-- Compression commutes with scalar multiplication. -/
theorem compress_smul (Q : R.LetterProjections base) {U V : List (Fin p)} (c : L.K)
    (f : R.OMap (R.jflat base U) (R.jflat base V)) :
    compress laws Q (c • f) = c • compress laws Q f := by
  unfold compress
  rw [ocomp_smul_left, ocomp_smul_right]

end Linearity

/-- The physical reading of the product of a piece: its scale times the cut of the compressed product of its
letter. -/
theorem VDiag.phys_mul (z : R.Reg → L.K) (a : Fin G.pieces) :
    (VDiag.mul (G := G) a).phys laws z = G.scale a • ocut R z (compress laws G.proj (letterMul laws a)) :=
  ocut_smul z _ _

/-- The physical reading of the unit of a piece: the cut of the compressed unit of its letter divided by the
scale. -/
theorem VDiag.phys_unit (z : R.Reg → L.K) (a : Fin G.pieces) :
    (VDiag.unit (G := G) a).phys laws z = (G.scale a)⁻¹ • ocut R z (compress laws G.proj (letterUnit laws a)) :=
  ocut_smul z _ _

/-! ## Closure of the actual maps -/

section Closure

variable (z : R.Reg → L.K)

/-- A bilinear map sending pairs of generators into a submodule sends pairs of span elements into
it. -/
theorem bilin_mem_of_span {M N P : Type*} [AddCommGroup M] [Module L.K M] [AddCommGroup N]
    [Module L.K N] [AddCommGroup P] [Module L.K P] (B : M →ₗ[L.K] N →ₗ[L.K] P) {s : Set M}
    {t : Set N} {W : Submodule L.K P} (h : ∀ x ∈ s, ∀ y ∈ t, B x y ∈ W) {x : M} {y : N}
    (hx : x ∈ Submodule.span L.K s) (hy : y ∈ Submodule.span L.K t) : B x y ∈ W := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' => exact h x hx' y hy'
    | zero => simp
    | add y y' _ _ h1 h2 => rw [map_add]; exact W.add_mem h1 h2
    | smul c y _ h1 => rw [map_smul]; exact W.smul_mem c h1
  | zero => simp
  | add x x' _ _ h1 h2 => rw [map_add, LinearMap.add_apply]; exact W.add_mem h1 h2
  | smul c x _ h1 => rw [map_smul, LinearMap.smul_apply]; exact W.smul_mem c h1

/-- The generated span is closed under composition. -/
theorem genSpan_comp {U V W : List (Fin G.pieces)}
    {f : R.OMap (R.jflat G.base U) (R.jflat G.base V)} {g : R.OMap (R.jflat G.base V) (R.jflat G.base W)}
    (hf : f ∈ genSpan laws z U V) (hg : g ∈ genSpan laws z V W) :
    ocomp laws g f ∈ genSpan laws z U W := by
  rw [← ocompL_apply]
  refine bilin_mem_of_span (ocompL laws) ?_ hg hf
  rintro _ ⟨e, rfl⟩ _ ⟨d, rfl⟩
  exact phys_mem_genSpan laws z (.comp e d)

/-- The generated span is closed under transported tensor products. -/
theorem genSpan_tensor {U V U' V' : List (Fin G.pieces)}
    {f : R.OMap (R.jflat G.base U) (R.jflat G.base V)}
    {g : R.OMap (R.jflat G.base U') (R.jflat G.base V')}
    (hf : f ∈ genSpan laws z U V) (hg : g ∈ genSpan laws z U' V') :
    ocast R (jflat_append G.base U U').symm (jflat_append G.base V V').symm (otensor laws f g) ∈
      genSpan laws z (U ++ U') (V ++ V') := by
  let C : R.OMap (R.jflat G.base U ++ R.jflat G.base U') (R.jflat G.base V ++ R.jflat G.base V')
      →ₗ[L.K] R.OMap (R.jflat G.base (U ++ U')) (R.jflat G.base (V ++ V')) :=
    { toFun := ocast R (jflat_append G.base U U').symm (jflat_append G.base V V').symm
      map_add' := ocast_add _ _
      map_smul' := ocast_smul _ _ }
  change ((otensorL laws).compr₂ C) f g ∈ _
  refine bilin_mem_of_span _ ?_ hf hg
  rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
  exact phys_mem_genSpan laws z (.tensor d e)

/-- The generated span is closed under adjoints. -/
theorem genSpan_adj {U V : List (Fin G.pieces)} {f : R.OMap (R.jflat G.base U) (R.jflat G.base V)}
    (hf : f ∈ genSpan laws z U V) : oadj laws f ∈ genSpan laws z V U := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨d, rfl⟩ := hx; exact phys_mem_genSpan laws z (.adj d)
  | zero => rw [oadj_zero]; exact Submodule.zero_mem _
  | add x y _ _ h1 h2 => rw [oadj_add]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 => rw [oadj_smul]; exact Submodule.smul_mem _ _ h1

end Closure

/-! ## Site matrices -/

section Sites

variable {S : SiteAlphabet} {X Y X' Y' : List (Fin S.types)}

/-- The site Kronecker product with zero on the left is zero. -/
theorem siteKron_zero_left (g : SiteMatrix ℂ S X' Y') :
    siteKron (0 : SiteMatrix ℂ S X Y) g = 0 := by
  unfold siteKron; rw [Matrix.zero_kronecker]; rfl

/-- The site Kronecker product with zero on the right is zero. -/
theorem siteKron_zero_right (f : SiteMatrix ℂ S X Y) :
    siteKron f (0 : SiteMatrix ℂ S X' Y') = 0 := by
  unfold siteKron; rw [Matrix.kronecker_zero]; rfl

/-- The site Kronecker product is additive on the left. -/
theorem siteKron_add_left (f f' : SiteMatrix ℂ S X Y) (g : SiteMatrix ℂ S X' Y') :
    siteKron (f + f') g = siteKron f g + siteKron f' g := by
  unfold siteKron; rw [Matrix.add_kronecker]; rfl

/-- The site Kronecker product is additive on the right. -/
theorem siteKron_add_right (f : SiteMatrix ℂ S X Y) (g g' : SiteMatrix ℂ S X' Y') :
    siteKron f (g + g') = siteKron f g + siteKron f g' := by
  unfold siteKron; rw [Matrix.kronecker_add]; rfl

/-- The site Kronecker product is linear on the left under scalars. -/
theorem siteKron_smul_left (c : ℂ) (f : SiteMatrix ℂ S X Y) (g : SiteMatrix ℂ S X' Y') :
    siteKron (c • f) g = c • siteKron f g := by
  unfold siteKron; rw [Matrix.smul_kronecker]; rfl

/-- The site Kronecker product is linear on the right under scalars. -/
theorem siteKron_smul_right (c : ℂ) (f : SiteMatrix ℂ S X Y) (g : SiteMatrix ℂ S X' Y') :
    siteKron f (c • g) = c • siteKron f g := by
  unfold siteKron; rw [Matrix.kronecker_smul]; rfl

/-- The site adjoint of zero is zero. -/
theorem siteAdj_zero : siteAdj (starRingEnd ℂ) (0 : SiteMatrix ℂ S X Y) = 0 := by
  ext; simp [siteAdj]

/-- The site adjoint is additive. -/
theorem siteAdj_add (f f' : SiteMatrix ℂ S X Y) :
    siteAdj (starRingEnd ℂ) (f + f') = siteAdj (starRingEnd ℂ) f + siteAdj (starRingEnd ℂ) f' := by
  ext; simp [siteAdj]

/-- The site adjoint is conjugate-linear. -/
theorem siteAdj_smul (c : ℂ) (f : SiteMatrix ℂ S X Y) :
    siteAdj (starRingEnd ℂ) (c • f) = starRingEnd ℂ c • siteAdj (starRingEnd ℂ) f := by
  ext; simp [siteAdj]

end Sites

/-! ## The fibre on the actual maps -/

section Fibre

variable (z : R.Reg → L.K)

/-- **The two readings have the same linear relations** (Theorem 13.32 with Lemma 15.17 on the
diagrams): a complex combination of the physical readings of diagrams vanishes exactly when the
same combination of their fibre readings vanishes. -/
def SameRelations : Prop :=
  ∀ (U V : List (Fin G.pieces)) (s : Finset (VDiag G U V)) (c : VDiag G U V → ℂ),
    ∑ d ∈ s, c d • cplx (d.phys laws z) = 0 ↔ ∑ d ∈ s, c d • d.omega = 0

variable {laws z}

/-! ### The diagrams on the live pieces -/

/-- **The diagrams on live pieces** (Lemma 15.17: the letter algebras are read under their supports): every word of
the diagram, at every generator, consists of pieces satisfying `live`. -/
def VDiag.LiveIn (live : Fin G.pieces → Prop) : ∀ {U V : List (Fin G.pieces)}, VDiag G U V → Prop
  | _, _, .id U => ∀ p ∈ U, live p
  | _, _, .mul a => live a
  | _, _, .unit a => live a
  | _, _, .symm a c => live a ∧ live c
  | _, _, .gen k => (∀ p ∈ G.src k, live p) ∧ ∀ p ∈ G.tgt k, live p
  | _, _, .comp g f => g.LiveIn live ∧ f.LiveIn live
  | _, _, .tensor f g => f.LiveIn live ∧ g.LiveIn live
  | _, _, .adj f => f.LiveIn live

/-- A diagram on pieces satisfying a predicate is on pieces satisfying every weaker predicate. -/
theorem VDiag.LiveIn.mono {live live' : Fin G.pieces → Prop} (h : ∀ p, live p → live' p) :
    ∀ {U V : List (Fin G.pieces)} {d : VDiag G U V}, d.LiveIn live → d.LiveIn live'
  | _, _, .id _, hd => fun p hp => h p (hd p hp)
  | _, _, .mul _, hd => h _ hd
  | _, _, .unit _, hd => h _ hd
  | _, _, .symm _ _, hd => ⟨h _ hd.1, h _ hd.2⟩
  | _, _, .gen _, hd => ⟨fun p hp => h p (hd.1 p hp), fun p hp => h p (hd.2 p hp)⟩
  | _, _, .comp g f, hd => ⟨VDiag.LiveIn.mono h (d := g) hd.1, VDiag.LiveIn.mono h (d := f) hd.2⟩
  | _, _, .tensor f g, hd => ⟨VDiag.LiveIn.mono h (d := f) hd.1, VDiag.LiveIn.mono h (d := g) hd.2⟩
  | _, _, .adj f, hd => VDiag.LiveIn.mono h (d := f) hd

/-- A diagram on live pieces has live source and target words. -/
theorem VDiag.LiveIn.words {live : Fin G.pieces → Prop} :
    ∀ {U V : List (Fin G.pieces)} {d : VDiag G U V}, d.LiveIn live → (∀ p ∈ U, live p) ∧ ∀ p ∈ V, live p
  | _, _, .id _, h => ⟨h, h⟩
  | _, _, .mul a, h => by
    have ha : live a := h
    exact ⟨by simp [ha], by simp [ha]⟩
  | _, _, .unit a, h => by
    have ha : live a := h
    exact ⟨by simp, by simp [ha]⟩
  | _, _, .symm a c, h => by
    have ha : live a := h.1
    have hc : live c := h.2
    exact ⟨by simp [ha, hc], by simp [ha, hc]⟩
  | _, _, .gen _, h => h
  | _, _, .comp _ _, h => ⟨(VDiag.LiveIn.words h.2).1, (VDiag.LiveIn.words h.1).2⟩
  | _, _, .tensor _ _, h => by
    have h1 := VDiag.LiveIn.words h.1
    have h2 := VDiag.LiveIn.words h.2
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · exact h1.1 p hp
      · exact h2.1 p hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact h1.2 p hp
      · exact h2.2 p hp
  | _, _, .adj f, h => ⟨(VDiag.LiveIn.words (d := f) h).2, (VDiag.LiveIn.words (d := f) h).1⟩

variable (laws z) in
/-- **The two readings have the same linear relations on the live diagrams** (Theorem 13.32 with Lemma 15.17 under
the supports): `SameRelations` for combinations of diagrams on live pieces. -/
def SameRelationsOn (live : Fin G.pieces → Prop) : Prop :=
  ∀ (U V : List (Fin G.pieces)) (s : Finset (VDiag G U V)) (c : VDiag G U V → ℂ), (∀ d ∈ s, d.LiveIn live) →
    (∑ d ∈ s, c d • cplx (d.phys laws z) = 0 ↔ ∑ d ∈ s, c d • d.omega = 0)

/-- The same relations imply the same relations on any set of live pieces. -/
theorem SameRelations.on (h : SameRelations laws (G := G) z) (live : Fin G.pieces → Prop) :
    SameRelationsOn laws z live :=
  fun U V s c _ => h U V s c

/-- Every diagram is on live pieces when every piece is live. -/
theorem VDiag.liveIn_of_forall {live : Fin G.pieces → Prop} (h : ∀ p, live p) :
    ∀ {U V : List (Fin G.pieces)} (d : VDiag G U V), d.LiveIn live
  | _, _, .id _ => fun p _ => h p
  | _, _, .mul a => h a
  | _, _, .unit a => h a
  | _, _, .symm a c => ⟨h a, h c⟩
  | _, _, .gen _ => ⟨fun p _ => h p, fun p _ => h p⟩
  | _, _, .comp g f => ⟨VDiag.liveIn_of_forall h g, VDiag.liveIn_of_forall h f⟩
  | _, _, .tensor f g => ⟨VDiag.liveIn_of_forall h f, VDiag.liveIn_of_forall h g⟩
  | _, _, .adj f => VDiag.liveIn_of_forall h f

/-- When every piece is live, the same relations on the live diagrams are the same relations. -/
theorem SameRelationsOn.of_forall {live : Fin G.pieces → Prop} (h : SameRelationsOn laws (G := G) z live)
    (hl : ∀ p, live p) : SameRelations laws (G := G) z :=
  fun U V s c => h U V s c fun d _ => VDiag.liveIn_of_forall hl d

/-- The same relations on the live diagrams for a weaker liveness. -/
theorem SameRelationsOn.mono {live live' : Fin G.pieces → Prop} (h : SameRelationsOn laws (G := G) z live)
    (hl : ∀ p, live' p → live p) : SameRelationsOn laws (G := G) z live' := by
  have key : ∀ {U V : List (Fin G.pieces)} (d : VDiag G U V), d.LiveIn live' → d.LiveIn live := by
    intro U V d
    induction d with
    | id U => exact fun h p hp => hl p (h p hp)
    | mul a => exact fun h => hl a h
    | unit a => exact fun h => hl a h
    | symm a c => exact fun h => ⟨hl a h.1, hl c h.2⟩
    | gen k => exact fun h => ⟨fun p hp => hl p (h.1 p hp), fun p hp => hl p (h.2 p hp)⟩
    | comp g f ihg ihf => exact fun h => ⟨ihg h.1, ihf h.2⟩
    | tensor f g ihf ihg => exact fun h => ⟨ihf h.1, ihg h.2⟩
    | adj f ih => exact fun h => ih h
  exact fun U V s c hs => h U V s c fun d hd => key d (hs d hd)

open Classical in
/-- **The fibre reading on the live pieces**: the fibre reading of a diagram on live pieces, zero on the others
(whose physical readings vanish under a support that kills the dead pieces). -/
def VDiag.omegaOn (live : Fin G.pieces → Prop) {U V : List (Fin G.pieces)} (d : VDiag G U V) :
    SiteMatrix ℂ (pieceSites G.spin G.parity) U V :=
  if d.LiveIn live then d.omega else 0

/-- On a diagram live in `live`, the restricted fibre is the fibre. -/
theorem VDiag.omegaOn_of_liveIn {live : Fin G.pieces → Prop} {U V : List (Fin G.pieces)} {d : VDiag G U V}
    (h : d.LiveIn live) : d.omegaOn live = d.omega := by
  classical
  simp [VDiag.omegaOn, h]

/-- On a diagram not live in `live`, the restricted fibre is zero. -/
theorem VDiag.omegaOn_of_not {live : Fin G.pieces → Prop} {U V : List (Fin G.pieces)} {d : VDiag G U V}
    (h : ¬ d.LiveIn live) : d.omegaOn live = 0 := by
  classical
  simp [VDiag.omegaOn, h]

/-- The restricted fibre of a composite is the product of the restricted fibres. -/
theorem VDiag.omegaOn_comp (live : Fin G.pieces → Prop) {U V W : List (Fin G.pieces)} (g : VDiag G V W)
    (f : VDiag G U V) : (VDiag.comp g f).omegaOn live = g.omegaOn live * f.omegaOn live := by
  by_cases hg : g.LiveIn live
  · by_cases hf : f.LiveIn live
    · rw [VDiag.omegaOn_of_liveIn (d := VDiag.comp g f) ⟨hg, hf⟩, VDiag.omegaOn_of_liveIn hg,
        VDiag.omegaOn_of_liveIn hf]
      rfl
    · rw [VDiag.omegaOn_of_not (d := VDiag.comp g f) fun h => hf h.2, VDiag.omegaOn_of_not hf, Matrix.mul_zero]
  · rw [VDiag.omegaOn_of_not (d := VDiag.comp g f) fun h => hg h.1, VDiag.omegaOn_of_not hg, Matrix.zero_mul]

/-- The restricted fibre of a tensor product is the site Kronecker product. -/
theorem VDiag.omegaOn_tensor (live : Fin G.pieces → Prop) {U V U' V' : List (Fin G.pieces)} (f : VDiag G U V)
    (g : VDiag G U' V') : (VDiag.tensor f g).omegaOn live = siteKron (f.omegaOn live) (g.omegaOn live) := by
  by_cases hf : f.LiveIn live
  · by_cases hg : g.LiveIn live
    · rw [VDiag.omegaOn_of_liveIn (d := VDiag.tensor f g) ⟨hf, hg⟩, VDiag.omegaOn_of_liveIn hf,
        VDiag.omegaOn_of_liveIn hg]
      rfl
    · rw [VDiag.omegaOn_of_not (d := VDiag.tensor f g) fun h => hg h.2, VDiag.omegaOn_of_not hg,
        siteKron_zero_right]
  · rw [VDiag.omegaOn_of_not (d := VDiag.tensor f g) fun h => hf h.1, VDiag.omegaOn_of_not hf, siteKron_zero_left]

/-- The restricted fibre of an adjoint is the site adjoint. -/
theorem VDiag.omegaOn_adj (live : Fin G.pieces → Prop) {U V : List (Fin G.pieces)} (f : VDiag G U V) :
    (VDiag.adj f).omegaOn live = siteAdj (starRingEnd ℂ) (f.omegaOn live) := by
  by_cases hf : f.LiveIn live
  · rw [VDiag.omegaOn_of_liveIn (d := VDiag.adj f) hf, VDiag.omegaOn_of_liveIn hf]
    rfl
  · rw [VDiag.omegaOn_of_not (d := VDiag.adj f) hf, VDiag.omegaOn_of_not hf, siteAdj_zero]

/-- The complex image is additive. -/
theorem cplx_add {u v : List (Fin R.letters)} (f g : R.OMap u v) : cplx (f + g) = cplx f + cplx g := by
  ext; simp [cplx]

/-- The complex image commutes with scalars through the complex embedding. -/
theorem cplx_smul {u v : List (Fin R.letters)} (c : L.K) (f : R.OMap u v) :
    cplx (c • f) = L.complexEmbedding c • cplx f := by
  ext; simp [cplx]

/-- The complex image of zero is zero. -/
theorem cplx_zero {u v : List (Fin R.letters)} : cplx (0 : R.OMap u v) = 0 := by
  ext; simp [cplx]

variable (ω : ∀ U V : List (Fin G.pieces),
  R.OMapC (R.jflat G.base U) (R.jflat G.base V) →ₗ[ℂ] SiteMatrix ℂ (pieceSites G.spin G.parity) U V)

/-- A statement additive in each of two arguments, semilinear for the complex embedding, holds on
spans when it holds on generators. -/
theorem two_span_induction {M N : Type*} [AddCommGroup M] [Module L.K M] [AddCommGroup N]
    [Module L.K N] {s : Set M} {t : Set N} (F : M → N → Prop)
    (h0l : ∀ y, F 0 y) (h0r : ∀ x, F x 0)
    (haddl : ∀ x x' y, F x y → F x' y → F (x + x') y)
    (haddr : ∀ x y y', F x y → F x y' → F x (y + y'))
    (hsmull : ∀ (c : L.K) x y, F x y → F (c • x) y)
    (hsmulr : ∀ (c : L.K) x y, F x y → F x (c • y))
    (h : ∀ x ∈ s, ∀ y ∈ t, F x y) {x : M} {y : N}
    (hx : x ∈ Submodule.span L.K s) (hy : y ∈ Submodule.span L.K t) : F x y := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' => exact h x hx' y hy'
    | zero => exact h0r x
    | add y y' _ _ h1 h2 => exact haddr x y y' h1 h2
    | smul c y _ h1 => exact hsmulr c x y h1
  | zero => exact h0l y
  | add x x' _ _ h1 h2 => exact haddl x x' y h1 h2
  | smul c x _ h1 => exact hsmull c x y h1

section Reading

/-! ### The fibre at a compositional reading of the diagrams -/

variable {ω}
variable {r : ∀ {U V : List (Fin G.pieces)}, VDiag G U V → SiteMatrix ℂ (pieceSites G.spin G.parity) U V}

end Reading

variable {ω}
variable (hω : ∀ U V (d : VDiag G U V), ω U V (cplx (d.phys laws z)) = d.omega)
include hω

end Fibre

end SymPlGH.Evaluation.Odd.Record
