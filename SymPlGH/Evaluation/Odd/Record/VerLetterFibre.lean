module

public import SymPlGH.Evaluation.Odd.Record.VerSymm
public import SymPlGH.Evaluation.Odd.Record.SameRelationsFibre

/-!
# The fibre on the diagrams of the verification data

Theorem 13.32 (the faithful symmetric `*`-functor `ω`), Lemma 15.17
(the letter algebras are the matrix superalgebras `End(S_a)`), Lemma 15.24 (the algebraic realization is
chosen before the representatives of Theorem 15.20).

`LetterFibre` is `DiagramFibre` without the reading of the further generators: a linear map on complex
readings that is a monoidal `*`-functor on the diagrams, reads the identities, products, units and
symmetries of the letter algebras of the live pieces (the product multiplied by the scale of the piece and the unit
divided by it) as the coordinate structure maps of `End(S_a)`, and is injective on the
span of the diagrams. With the reading of the further generators on live pieces it is a `DiagramFibre`
(`DiagramFibre.ofLetterFibre`).

`VWord.LetterCoords ω` (Lemma 15.17 in coordinates): unitary coordinates of the fibre of each letter by the
matrix units of `End(S_a)`, in which the parity of the fibre is the parity of the sites and the product and
unit of the letter algebra are those of `End(S_a)`. From the unitary super fibre of the ranges
(`VWord.exists_unitarySuperFibre`) and such coordinates, the coordinate reading `VWord.Phi` descends to the
complex readings of the opened maps (`VWord.thetaL`) and is a `LetterFibre`
(`VWord.exists_letterFibre`), reading each further generator as the coordinate reading of its diagram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx WordSiteIdx SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit)
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open scoped Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {G : VGens R} (z : R.Reg → L.K)

/-- **A fibre on the structure diagrams** (Theorem 13.32 with Lemma 15.17): `DiagramFibre` without the
reading of the further generators. -/
structure LetterFibre where
  map : ∀ U V : List (Fin G.pieces),
    R.OMapC (R.jflat G.base U) (R.jflat G.base V) →ₗ[ℂ] SiteMatrix ℂ (pieceSites G.spin G.parity) U V
  map_comp : ∀ {U V W : List (Fin G.pieces)} (f : VDiag G U V) (g : VDiag G V W),
    map U W (cplx (ocomp laws (g.phys laws z) (f.phys laws z))) =
      map V W (cplx (g.phys laws z)) * map U V (cplx (f.phys laws z))
  map_tensor : ∀ {U V U' V' : List (Fin G.pieces)} (f : VDiag G U V) (g : VDiag G U' V'),
    map (U ++ U') (V ++ V') (cplx (ocast R (jflat_append G.base U U').symm (jflat_append G.base V V').symm
      (otensor laws (f.phys laws z) (g.phys laws z)))) =
      siteKron (map U V (cplx (f.phys laws z))) (map U' V' (cplx (g.phys laws z)))
  map_adj : ∀ {U V : List (Fin G.pieces)} (f : VDiag G U V),
    map V U (cplx (oadj laws (f.phys laws z))) = siteAdj (starRingEnd ℂ) (map U V (cplx (f.phys laws z)))
  map_id : ∀ U, (∀ p ∈ U, ocut R z (G.proj p) ≠ 0) → map U U (cplx (ocut R z (projWord laws G.proj U))) = 1
  map_mul : ∀ a, ocut R z (G.proj a) ≠ 0 →
    map [a, a] [a] (cplx (ocut R z (G.scale a • compress laws G.proj (letterMul laws a)))) =
      siteMul (S := pieceSites G.spin G.parity) a
  map_unit : ∀ a, ocut R z (G.proj a) ≠ 0 →
    map [] [a] (cplx (ocut R z ((G.scale a)⁻¹ • compress laws G.proj (letterUnit laws a)))) =
      siteUnit (S := pieceSites G.spin G.parity) a
  map_symm : ∀ a c, ocut R z (G.proj a) ≠ 0 → ocut R z (G.proj c) ≠ 0 →
    map [a, c] [c, a] (cplx (ocut R z (compress laws G.proj (RecordDatum.symm laws G.pass a c)))) =
      siteSwap (S := pieceSites G.spin G.parity) a c
  injective : ∀ {U V : List (Fin G.pieces)} (w : R.OMapC (R.jflat G.base U) (R.jflat G.base V)),
    w ∈ cspan (laws := laws) (G := G) z U V → map U V w = 0 → w = 0

variable {laws z}

/-- **A fibre on the structure diagrams reading the further generators on live pieces by their fibre values is a
fibre on the diagrams.** -/
def DiagramFibre.ofLetterFibre (Φ : LetterFibre laws (G := G) z)
    (hgen : ∀ k, (∀ p ∈ G.src k, ocut R z (G.proj p) ≠ 0) → (∀ p ∈ G.tgt k, ocut R z (G.proj p) ≠ 0) →
      Φ.map (G.src k) (G.tgt k) (cplx (ocut R z (G.val k))) = G.wval k) :
    DiagramFibre laws (G := G) z where
  map := Φ.map
  map_comp := Φ.map_comp
  map_tensor := Φ.map_tensor
  map_adj := Φ.map_adj
  map_id := Φ.map_id
  map_mul := Φ.map_mul
  map_unit := Φ.map_unit
  map_symm := Φ.map_symm
  map_gen := hgen
  injective := Φ.injective

namespace VWord

section Theta

variable (laws) in
/-- The value at the unit of a complex opened map. -/
def atC {u v : List (Fin R.letters)} :
    R.OMapC u v →ₗ[ℂ] Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) ℂ where
  toFun X := Matrix.of fun p q => ∑ t, L.complexEmbedding ((R.regAlgebra laws).unit t) * X p ((t, q.1), q.2)
  map_add' X Y := by ext p q; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext p q; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable (laws) in
/-- The left extension of a complex matrix to an opened map. -/
def lxC {u v : List (Fin R.letters)} :
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) ℂ →ₗ[ℂ] R.OMapC u v where
  toFun X := Matrix.of fun p q => ∑ t, L.complexEmbedding ((R.regAlgebra laws).mul p.1 (q.1.1, t)) * X (t, p.2) (q.1.2, q.2)
  map_add' X Y := by ext p q; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext p q; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The complex unit reading of the complex image is the complex unit value. -/
theorem atC_cplx {u v : List (Fin R.letters)} (f : R.OMap u v) : atC laws (cplx f) = R.unitValC laws f := by
  ext p q
  simp [atC, unitValC, atUnit, cplx, map_sum, map_mul]

/-- The complex image of a left linear map is the extension of its complex unit reading. -/
theorem cplx_eq_lxC {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftLinear f) :
    cplx f = lxC laws (atC laws (cplx f)) := by
  conv_lhs => rw [R.eq_leftExtend_atUnit laws hf]
  rw [atC_cplx]
  ext p q
  simp [lxC, unitValC, leftExtend, cplx, map_sum, map_mul]

variable {D : VComponent laws}

/-- Every member of the complex span is the extension of its complex unit reading. -/
theorem cspan_eq_lxC {U V : List (Fin D.G.pieces)} {w : R.OMapC (R.jflat D.G.base U) (R.jflat D.G.base V)}
    (hw : w ∈ cspan (laws := laws) (G := D.G) D.e U V) : w = lxC laws (atC laws w) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    exact cplx_eq_lxC (obimod_phys_cut D.hG D.he D.hee D.hes D.hep d).1
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, map_add, ← h1, ← h2]
  | smul c x _ h1 => rw [map_smul, map_smul, ← h1]

variable (D) in
/-- The matrix of a map of the verification category. -/
def matV (U V : List (Fin D.G.pieces)) :
    ((⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) →ₗ[ℂ] Matrix (R.Reg × WordIdx R.letterDim (R.jflat D.G.base V))
      (R.Reg × WordIdx R.letterDim (R.jflat D.G.base U)) ℂ :=
  (Chains.BimCat.matLinear (D.obj U) (D.obj V)).comp (D.homSpan U V).subtype

/-- The matrix map of a pair of words is injective. -/
theorem matV_injective (U V : List (Fin D.G.pieces)) : Function.Injective (matV D U V) :=
  fun _ _ h => Subtype.ext (Chains.BimCat.mat_injective h)

/-- The matrix of a diagram is the complex unit reading of its physical map. -/
theorem matV_ofDiag {U V : List (Fin D.G.pieces)} (d : VDiag D.G U V) :
    matV D U V (ofDiag d) = atC laws (cplx (d.phys laws D.e)) := by
  rw [atC_cplx]; rfl

variable (D) in
/-- **The descent of complex readings to maps of the verification category**: the value at the unit,
projected onto the matrices of the maps along a chosen complement. -/
def thetaL (U V : List (Fin D.G.pieces)) :
    R.OMapC (R.jflat D.G.base U) (R.jflat D.G.base V) →ₗ[ℂ] ((⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) :=
  (LinearMap.linearProjOfIsCompl _ (matV D U V) (matV_injective U V)
    (Submodule.exists_isCompl (LinearMap.range (matV D U V))).choose_spec).comp (atC laws)

/-- The complex unit reading of a member of the complex span is in the range of the matrix map. -/
theorem atC_mem_range {U V : List (Fin D.G.pieces)} {w : R.OMapC (R.jflat D.G.base U) (R.jflat D.G.base V)}
    (hw : w ∈ cspan (laws := laws) (G := D.G) D.e U V) : atC laws w ∈ LinearMap.range (matV D U V) := by
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨d, rfl⟩ := hx; exact ⟨ofDiag d, matV_ofDiag d⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

/-- The fibre lift is injective on the complex span. -/
theorem thetaL_injective {U V : List (Fin D.G.pieces)} {w : R.OMapC (R.jflat D.G.base U) (R.jflat D.G.base V)}
    (hw : w ∈ cspan (laws := laws) (G := D.G) D.e U V) (h0 : thetaL D U V w = 0) : w = 0 := by
  obtain ⟨x, hx⟩ := atC_mem_range hw
  have hx0 : x = 0 := by
    rw [thetaL, LinearMap.comp_apply, ← hx, LinearMap.linearProjOfIsCompl_apply_left] at h0
    exact h0
  rw [cspan_eq_lxC hw, ← hx, hx0, map_zero, map_zero]

end Theta

section Coords

variable {D : VComponent laws} {H : CrossingLaws D} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H))

/-- **Coordinates of the letters as matrix superalgebras** (Section 15): unitary coordinates of the fibre
of each letter by the matrix units of `End(S_a)`, in which the parity of the fibre is the parity of the
sites, and the product and the unit of the letter algebra are those of `End(S_a)`. -/
structure LetterCoords where
  Wa : ∀ a : Fin D.G.pieces, Matrix (SiteIdx (sites D) a) (Fin (nn ω [a])) ℂ
  unitary : ∀ a, (Wa a)ᴴ * Wa a = 1 ∧ Wa a * (Wa a)ᴴ = 1
  parity : ∀ a, Wa a * ω.γ (X H [a]) * (Wa a)ᴴ = siteSign a
  mul : ∀ a, Phi ω Wa (ofDiag (.mul a : VDiag D.G [a, a] [a])) = siteMul (S := sites D) a
  unit : ∀ a, Phi ω Wa (ofDiag (.unit a : VDiag D.G [] [a])) = siteUnit (S := sites D) a

variable {ω}

end Coords

variable {D : VComponent laws}

end VWord

end SymPlGH.Evaluation.Odd.Record
