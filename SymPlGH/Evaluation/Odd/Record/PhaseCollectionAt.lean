module

public import SymPlGH.Evaluation.Odd.Record.PhaseField
public import SymPlGH.Evaluation.Odd.Record.PhaseProgramStatement
public import SymPlGH.Evaluation.Odd.Record.PhaseLiveSitesAt
public import SymPlGH.Evaluation.Odd.Record.SiteRingMaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The actual collection of the phase data at a member

See Section 15.

A diagram system at a member of the phase calculation (`PhaseComp.DiagramSystem`) is a family of actual maps closed
under composition, tensor product and adjoint, containing the cut structure maps, of whole finite type, whose fibre
images have their entries in the field of the block coefficients. A diagram block (`PhaseComp.DiagramBlock`) is a
block whose density on live pieces is the fibre image of a diagram up to a nonzero scalar of that field.

For an injective embedding `j : L′ → ℂ` whose image contains the field of the block coefficients, the fibre images of
the diagrams have all their entries in the image of `j`. Read back through `j⁻¹` (`readBack`), the multiples of these
images by nonzero scalars of `L′` (`DiagramSystem.phaseActual`) are closed under the operations of the fibre, carried
back along the injective ring map `j`, and have the finite type of the diagrams. The collection of the phase data at
the member (`DiagramSystem.phaseCollection`) lives in its live alphabet (`PhaseComp.liveAlphabet`): on words of live
pieces it is `phaseActual` with zero, carried to that alphabet; on the other words it is their only tensor.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix SiteTensor siteKron siteAdj siteSwap siteMul siteUnit
  siteTrace parityOp sgn ActualCollection)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section ReadBack

variable {L' : ExactFieldPresentation} (j : L'.K →+* ℂ)

/-- A complex matrix read back in `L′` through `j⁻¹`. -/
def readBack {m n : Type} (M : Matrix m n ℂ) : Matrix m n L'.K := M.map (Function.invFun j)

variable {j}

/-- Reading back a complex matrix with entries in the range of `j` and mapping by `j` recovers it.
-/
theorem map_readBack {m n : Type} (M : Matrix m n ℂ) (hM : ∀ y x, M y x ∈ j.range) :
    (readBack j M).map j = M := by
  ext y x
  simp only [readBack, Matrix.map_apply]
  obtain ⟨c, hc⟩ := hM y x
  rw [← hc, Function.leftInverse_invFun (RingHom.injective j)]

end ReadBack

section MapLemmas

variable {L' : ExactFieldPresentation} (j : L'.K →+* ℂ) {S : Overlap.SiteAlphabet}

/-- Mapping by `j` commutes with the site Kronecker product. -/
theorem map_siteKron {X Y X' Y' : List (Fin S.types)} (f : SiteMatrix L'.K S X Y)
    (g : SiteMatrix L'.K S X' Y') : (siteKron f g).map j = siteKron (f.map j) (g.map j) :=
  map_siteKron_ringHom j f g

/-- Mapping by `j` turns the site adjoint for a conjugation compatible with `j` into the complex
site adjoint. -/
theorem map_siteAdj (conj' : L'.K →+* L'.K) (hconj : ∀ z, j (conj' z) = star (j z))
    {X Y : List (Fin S.types)} (f : SiteMatrix L'.K S X Y) :
    (siteAdj conj' f).map j = siteAdj (starRingEnd ℂ) (f.map j) :=
  map_siteAdj_ringHom j conj' (starRingEnd ℂ) (fun z => by rw [starRingEnd_apply]; exact hconj z) f

/-- Mapping by `j` preserves the site swap. -/
theorem map_siteSwap (t t' : Fin S.types) : (siteSwap (𝕜 := L'.K) t t').map j = siteSwap t t' :=
  map_siteSwap_ringHom j t t'

/-- Mapping by `j` preserves the site product. -/
theorem map_siteMul (t : Fin S.types) : (siteMul (𝕜 := L'.K) t).map j = siteMul t :=
  map_siteMul_ringHom j t

/-- Mapping by `j` preserves the site unit. -/
theorem map_siteUnit (t : Fin S.types) : (siteUnit (𝕜 := L'.K) t).map j = siteUnit t :=
  map_siteUnit_ringHom j t

/-- Mapping by `j` preserves the site trace. -/
theorem map_siteTrace (t : Fin S.types) : (siteTrace (𝕜 := L'.K) t).map j = siteTrace t :=
  map_siteTrace_ringHom j t

/-- Mapping by `j` preserves the parity operator. -/
theorem map_parityOp (X : List (Fin S.types)) : (parityOp (𝕜 := L'.K) (S := S) X).map j = parityOp X :=
  map_parityOp_ringHom j X

end MapLemmas

namespace PhaseComp

variable {S : VerShared R laws} {A : PhaseAction S} (C : PhaseComp A)

/-- **A diagram system at a member** (Theorem 15.22: words in a fixed finite list of tensors; Lemmas 15.17 and 15.24):
actual maps closed under composition, tensor product and adjoint and containing the structure maps cut by the member,
of whole finite type, whose fibre images have their entries in the field of the block coefficients. -/
structure DiagramSystem where
  /-- The diagrams from `U` to `W`. -/
  dg : ∀ U W : List (Fin S.pieces), Set (R.OMap (A.nw U) (A.nw W))
  dg_actual : ∀ {U W} (f : R.OMap (A.nw U) (A.nw W)), f ∈ dg U W → f ∈ C.actual U W
  dg_comp : ∀ {U V W} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw V) (A.nw W)),
    f ∈ dg U V → g ∈ dg V W → ocomp laws g f ∈ dg U W
  dg_tensor : ∀ {U V U' V'} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw U') (A.nw V')),
    f ∈ dg U V → g ∈ dg U' V' →
      ocast R (A.nw_append U U').symm (A.nw_append V V').symm (otensor laws f g) ∈ dg (U ++ U') (V ++ V')
  dg_adj : ∀ {U V} (f : R.OMap (A.nw U) (A.nw V)), f ∈ dg U V → oadj laws f ∈ dg V U
  dg_id : ∀ U, ocut R C.comp (A.projWord U) ∈ dg U U
  dg_mul : ∀ a, ocut R C.comp (A.mul a) ∈ dg [a, a] [a]
  dg_unit : ∀ a, ocut R C.comp (A.unit a) ∈ dg [] [a]
  dg_symm : ∀ a c, ocut R C.comp (A.symm a c) ∈ dg [a, c] [c, a]
  /-- **Whole finite type** (for Lemma 15.23): finitely many projective rays between every two words. -/
  dg_finiteType : ∀ U W, (SymPlGH.projectiveRay ℂ '' (cplx '' dg U W)).Finite
  /-- The fibre entries of the diagrams lie in the field of the block coefficients (for Lemma 15.23). -/
  dg_omega : ∀ U W f, f ∈ dg U W → ∀ y x, C.omega U W (cplx f) y x ∈ blockScalarField L S.blockCoeff

variable {C} in
/-- **A diagram block** (Theorem 15.20: each block density is an actual neutral state up to a scalar): when its pieces
are live, the graded density of the block spinor is the fibre image of a diagram up to a nonzero scalar of the field
of the block coefficients. -/
abbrev DiagramBlock (D : C.DiagramSystem) (k : Fin S.blockCount) : Prop :=
  C.LiveWord (S.blockSites k) → ∃ g ∈ D.dg [] (S.blockSites k), ∃ κ : ℂ, κ ≠ 0 ∧
    κ ∈ blockScalarField L S.blockCoeff ∧ C.omega [] (S.blockSites k) (cplx g) =
      κ • spinorDensity (spin := S.spin) (parity := S.parity) (S.blockSites k) fun s => S.blockCoeff k (wordIdxNats s)

/-- **The fibre image of the trace of a live letter is the standard trace of its site**: the adjoint of the cut unit,
read by the `*`-functor. -/
theorem omega_trace_unit (a : Fin S.pieces) (ha : C.Live a) :
    C.omega [a] [] (cplx (oadj laws (ocut R C.comp (A.unit a)))) = siteTrace (S := pieceSites S.spin S.parity) a := by
  rw [C.omega_adj _ (C.unit_mem a), C.omega_unit a ha]
  ext y x
  simp [siteAdj, siteUnit, siteTrace, Matrix.transpose_apply]

variable {C}

/-- A site tensor of the live alphabet on a word with a dead piece is the only one of its type. -/
theorem liveTensor_eq_of_not {L' : ExactFieldPresentation} {U W : List (Fin S.pieces)}
    (h : ¬ (C.LiveWord U ∧ C.LiveWord W)) (f g : SiteTensor L' C.liveAlphabet U W) : f = g := by
  ext y x
  by_cases hU : C.LiveWord U
  · have hW : ¬ C.LiveWord W := fun hW => h ⟨hU, hW⟩
    have := PhaseComp.isEmpty_liveIdx hW
    exact isEmptyElim y
  · have := PhaseComp.isEmpty_liveIdx hU
    exact isEmptyElim x

namespace DiagramSystem

variable (D : C.DiagramSystem) {L' : ExactFieldPresentation} (conj' : L'.K →+* L'.K)
  (j : L'.K →+* ℂ) (hinj : Function.Injective j) (hconj : ∀ z, j (conj' z) = star (j z))
  (hj : ∀ z, L'.complexEmbedding z = j z)
  (hfield : (blockScalarField L S.blockCoeff : Set ℂ) ⊆ Set.range j)

/-- The fibre entries of a diagram lie in the image of `j`. -/
theorem diagram_entries_mem (hfield : (blockScalarField L S.blockCoeff : Set ℂ) ⊆ Set.range j)
    {U W : List (Fin S.pieces)} {f : R.OMap (A.nw U) (A.nw W)} (hf : f ∈ D.dg U W) :
    ∀ y x, C.omega U W (cplx f) y x ∈ j.range := fun y x =>
  hfield (D.dg_omega U W f hf y x)

/-- The actual tensors of the phase data: nonzero multiples of the fibre images of diagrams, read
back in `L′`. -/
def phaseActual (U W : List (Fin S.pieces)) : Set (SiteTensor L' (pieceSites S.spin S.parity) U W) :=
  {f | ∃ c : L'.K, c ≠ 0 ∧ ∃ g ∈ D.dg U W, f = c • readBack j (C.omega U W (cplx g))}

include hfield in
/-- The complex image of `c` times the read-back fibre of an actual map is `j c` times the fibre. -/
theorem map_phaseActual_mem {U W : List (Fin S.pieces)} (c : L'.K)
    {g : R.OMap (A.nw U) (A.nw W)} (hg : g ∈ D.dg U W) :
    (c • readBack j (C.omega U W (cplx g))).map j = j c • C.omega U W (cplx g) := by
  ext y x
  have := congrFun (congrFun (map_readBack _ (D.diagram_entries_mem j hfield hg)) y) x
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul] at this ⊢
  rw [this]

include hinj hfield in
/-- A site tensor whose complex image is a nonzero multiple of the fibre of an actual map is in the
actual collection. -/
theorem mem_phaseActual_of_map {U W : List (Fin S.pieces)}
    (f : SiteTensor L' (pieceSites S.spin S.parity) U W) (c : L'.K) (hc : c ≠ 0)
    {g : R.OMap (A.nw U) (A.nw W)} (hg : g ∈ D.dg U W)
    (h : f.map j = j c • C.omega U W (cplx g)) : f ∈ D.phaseActual j U W := by
  refine ⟨c, hc, g, hg, Matrix.map_injective hinj ?_⟩
  show f.map j = (c • readBack j (C.omega U W (cplx g))).map j
  rw [h, D.map_phaseActual_mem j hfield c hg]

include hinj hfield in
/-- Two diagrams on one complex ray give fibre images on one ray over `L′`. -/
theorem ray_readBack_eq {U W : List (Fin S.pieces)} {g g' : R.OMap (A.nw U) (A.nw W)}
    (hg : g ∈ D.dg U W) (hg' : g' ∈ D.dg U W)
    (h : SymPlGH.projectiveRay ℂ (cplx g) = SymPlGH.projectiveRay ℂ (cplx g')) :
    SymPlGH.projectiveRay L'.K (readBack j (C.omega U W (cplx g))) =
      SymPlGH.projectiveRay L'.K (readBack j (C.omega U W (cplx g'))) := by
  classical
  obtain ⟨u, hu⟩ := Submodule.span_singleton_eq_span_singleton.mp h
  have hω : C.omega U W (cplx g') = (u : ℂ) • C.omega U W (cplx g) := by
    rw [← hu, Units.smul_def, map_smul]
  by_cases hz : C.omega U W (cplx g) = 0
  · have hz' : C.omega U W (cplx g') = 0 := by rw [hω, hz, smul_zero]
    rw [hz, hz']
  · obtain ⟨y, x, hyx⟩ : ∃ y x, C.omega U W (cplx g) y x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hz (Matrix.ext hc)
    have hu' : (u : ℂ) = C.omega U W (cplx g') y x / C.omega U W (cplx g) y x := by
      rw [hω, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, div_self hyx, mul_one]
    obtain ⟨a, ha⟩ : (u : ℂ) ∈ j.fieldRange := by
      rw [hu']
      exact Subfield.div_mem _
        (RingHom.mem_fieldRange.mpr (RingHom.mem_range.mp (D.diagram_entries_mem j hfield hg' y x)))
        (RingHom.mem_fieldRange.mpr (RingHom.mem_range.mp (D.diagram_entries_mem j hfield hg y x)))
    have hane : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ha
      exact u.ne_zero ha.symm
    have hrb : readBack j (C.omega U W (cplx g')) = a • readBack j (C.omega U W (cplx g)) := by
      apply Matrix.map_injective hinj
      show (readBack j (C.omega U W (cplx g'))).map j = (a • readBack j (C.omega U W (cplx g))).map j
      rw [map_readBack _ (D.diagram_entries_mem j hfield hg'), D.map_phaseActual_mem j hfield a hg, ha, hω]
    rw [hrb]
    exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hane) _).symm

include hinj hfield in
/-- The actual collection is closed under composition. -/
theorem phaseActual_comp {U W X : List (Fin S.pieces)} {f : SiteTensor L' (pieceSites S.spin S.parity) U W}
    {g : SiteTensor L' (pieceSites S.spin S.parity) W X} (hf : f ∈ D.phaseActual j U W)
    (hg : g ∈ D.phaseActual j W X) : g * f ∈ D.phaseActual j U X := by
  obtain ⟨c₁, hc₁, f₁, hf₁, rfl⟩ := hf
  obtain ⟨c₂, hc₂, g₁, hg₁, rfl⟩ := hg
  refine D.mem_phaseActual_of_map j hinj hfield _ (c₂ * c₁) (mul_ne_zero hc₂ hc₁)
    (D.dg_comp f₁ g₁ hf₁ hg₁) ?_
  rw [Matrix.map_mul, D.map_phaseActual_mem j hfield c₂ hg₁, D.map_phaseActual_mem j hfield c₁ hf₁,
    C.omega_comp f₁ g₁ (D.dg_actual _ hf₁) (D.dg_actual _ hg₁), map_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

include hinj hfield in
/-- The actual collection is closed under site Kronecker products. -/
theorem phaseActual_tensor {U W U' W' : List (Fin S.pieces)} {f : SiteTensor L' (pieceSites S.spin S.parity) U W}
    {g : SiteTensor L' (pieceSites S.spin S.parity) U' W'} (hf : f ∈ D.phaseActual j U W)
    (hg : g ∈ D.phaseActual j U' W') : siteKron f g ∈ D.phaseActual j (U ++ U') (W ++ W') := by
  obtain ⟨c₁, hc₁, f₁, hf₁, rfl⟩ := hf
  obtain ⟨c₂, hc₂, g₁, hg₁, rfl⟩ := hg
  refine D.mem_phaseActual_of_map j hinj hfield _ (c₁ * c₂) (mul_ne_zero hc₁ hc₂)
    (D.dg_tensor f₁ g₁ hf₁ hg₁) ?_
  rw [map_siteKron, D.map_phaseActual_mem j hfield c₁ hf₁, D.map_phaseActual_mem j hfield c₂ hg₁,
    C.omega_tensor f₁ g₁ (D.dg_actual _ hf₁) (D.dg_actual _ hg₁), map_mul]
  ext y x
  simp [siteKron, Matrix.kroneckerMap_apply]
  ring

include hinj hfield hconj in
/-- The actual collection is closed under the site adjoint. -/
theorem phaseActual_adj {U W : List (Fin S.pieces)} {f : SiteTensor L' (pieceSites S.spin S.parity) U W}
    (hf : f ∈ D.phaseActual j U W) : siteAdj conj' f ∈ D.phaseActual j W U := by
  obtain ⟨c, hc, g, hg, rfl⟩ := hf
  refine D.mem_phaseActual_of_map j hinj hfield _ (conj' c) ((map_ne_zero conj').mpr hc)
    (D.dg_adj g hg) ?_
  rw [map_siteAdj j conj' hconj, D.map_phaseActual_mem j hfield c hg,
    C.omega_adj g (D.dg_actual _ hg), hconj]
  ext y x
  simp [siteAdj]

/-- The actual collection is closed under nonzero scalar multiples. -/
theorem phaseActual_smul {U W : List (Fin S.pieces)} (c' : L'.K) (hc' : c' ≠ 0)
    {f : SiteTensor L' (pieceSites S.spin S.parity) U W} (hf : f ∈ D.phaseActual j U W) :
    c' • f ∈ D.phaseActual j U W := by
  obtain ⟨c, hc, g, hg, rfl⟩ := hf
  exact ⟨c' * c, mul_ne_zero hc' hc, g, hg, by rw [smul_smul]⟩

include hinj hfield in
/-- The identity of a live word is in the actual collection. -/
theorem phaseActual_id {U : List (Fin S.pieces)} (hU : C.LiveWord U) :
    (1 : SiteTensor L' (pieceSites S.spin S.parity) U U) ∈ D.phaseActual j U U :=
  D.mem_phaseActual_of_map j hinj hfield _ 1 one_ne_zero (D.dg_id U) (by
    rw [map_one j, one_smul, C.omega_id U hU]
    exact Matrix.map_one j (map_zero j) (map_one j))

include hinj hfield in
/-- The site swap of two live pieces is in the actual collection. -/
theorem phaseActual_swap {a c : Fin S.pieces} (ha : C.Live a) (hc : C.Live c) :
    siteSwap (S := pieceSites S.spin S.parity) a c ∈ D.phaseActual j [a, c] [c, a] :=
  D.mem_phaseActual_of_map j hinj hfield _ 1 one_ne_zero (D.dg_symm a c) (by
    rw [map_one j, one_smul, C.omega_symm a c ha hc, map_siteSwap])

include hinj hfield in
/-- The site product of a live piece is in the actual collection. -/
theorem phaseActual_mul {a : Fin S.pieces} (ha : C.Live a) :
    siteMul (S := pieceSites S.spin S.parity) a ∈ D.phaseActual j [a, a] [a] :=
  D.mem_phaseActual_of_map j hinj hfield _ 1 one_ne_zero (D.dg_mul a) (by
    rw [map_one j, one_smul, C.omega_mul a ha, map_siteMul])

include hinj hfield in
/-- The site unit of a live piece is in the actual collection. -/
theorem phaseActual_unit {a : Fin S.pieces} (ha : C.Live a) :
    siteUnit (S := pieceSites S.spin S.parity) a ∈ D.phaseActual j [] [a] :=
  D.mem_phaseActual_of_map j hinj hfield _ 1 one_ne_zero (D.dg_unit a) (by
    rw [map_one j, one_smul, C.omega_unit a ha, map_siteUnit])

include hinj hfield in
/-- The site trace of a live piece is in the actual collection. -/
theorem phaseActual_trace {a : Fin S.pieces} (ha : C.Live a) :
    siteTrace (S := pieceSites S.spin S.parity) a ∈ D.phaseActual j [a] [] :=
  D.mem_phaseActual_of_map j hinj hfield _ 1 one_ne_zero
    (D.dg_adj _ (D.dg_unit a)) (by rw [map_one j, one_smul, C.omega_trace_unit a ha, map_siteTrace])

include hinj hfield in
/-- Every member of the actual collection commutes with the parity operators. -/
theorem phaseActual_even {U W : List (Fin S.pieces)} {f : SiteTensor L' (pieceSites S.spin S.parity) U W}
    (hf : f ∈ D.phaseActual j U W) :
    f * parityOp (S := pieceSites S.spin S.parity) U = parityOp (S := pieceSites S.spin S.parity) W * f := by
  obtain ⟨c, hc, g, hg, rfl⟩ := hf
  have hev := C.omega_even g (D.dg_actual _ hg)
  have hm := D.map_phaseActual_mem j hfield c hg
  ext y x
  apply hinj
  have e := congrFun (congrFun hev y) x
  erw [Matrix.mul_apply, Matrix.mul_apply] at e ⊢
  simp only [map_sum, map_mul]
  have hent : ∀ a b, j ((c • readBack j (C.omega U W (cplx g))) a b) = j c * C.omega U W (cplx g) a b :=
    fun a b => by
      have := congrFun (congrFun hm a) b
      simpa [Matrix.map_apply] using this
  have hpar : ∀ (X : List (Fin S.pieces)) a b,
      j (parityOp (𝕜 := L'.K) (S := pieceSites S.spin S.parity) X a b) =
        parityOp (𝕜 := ℂ) (S := pieceSites S.spin S.parity) X a b := fun X a b => by
    have := congrFun (congrFun (map_parityOp j (S := pieceSites S.spin S.parity) X) a) b
    simpa [Matrix.map_apply] using this
  simp only [hent, hpar]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

include hinj hfield in
/-- The actual collection between two words has finitely many projective rays. -/
theorem phaseActual_finite (U W : List (Fin S.pieces)) :
    (SymPlGH.projectiveRay L'.K '' D.phaseActual j U W).Finite := by
  classical
  let F : Submodule ℂ (R.OMapC (A.nw U) (A.nw W)) →
      Submodule L'.K (SiteTensor L' (pieceSites S.spin S.parity) U W) := fun r =>
    if h : ∃ g ∈ D.dg U W, SymPlGH.projectiveRay ℂ (cplx g) = r then
      SymPlGH.projectiveRay L'.K (readBack j (C.omega U W (cplx h.choose))) else ⊥
  refine ((D.dg_finiteType U W).image F).subset ?_
  rintro _ ⟨f, ⟨c, hc, g, hg, rfl⟩, rfl⟩
  refine ⟨SymPlGH.projectiveRay ℂ (cplx g), ⟨cplx g, ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
  have hex : ∃ g' ∈ D.dg U W, SymPlGH.projectiveRay ℂ (cplx g') =
      SymPlGH.projectiveRay ℂ (cplx g) := ⟨g, hg, rfl⟩
  simp only [F]
  split_ifs with h
  · rw [D.ray_readBack_eq j hinj hfield h.choose_spec.1 hg h.choose_spec.2]
    exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) _).symm
  · exact absurd hex h

/-! ## The collection in the live alphabet -/

open Classical in
/-- **The actual tensors of the phase data in the live alphabet** (Section 15): on words of live
pieces, zero and the tensors of `phaseActual` carried to the live alphabet; every tensor on a word with a dead piece,
which has no coordinates there. -/
def phaseActualLive (U W : List (Fin S.pieces)) : Set (SiteTensor L' C.liveAlphabet U W) :=
  if h : C.LiveWord U ∧ C.LiveWord W then
    {f | f = 0 ∨ ∃ g ∈ D.phaseActual j U W, f = PhaseComp.liveMat h.1 h.2 g}
  else Set.univ

/-- On live words, the live collection consists of zero and the live matrices of the actual
collection. -/
theorem mem_phaseActualLive {U W : List (Fin S.pieces)} (hU : C.LiveWord U) (hW : C.LiveWord W)
    {f : SiteTensor L' C.liveAlphabet U W} :
    f ∈ D.phaseActualLive j U W ↔ f = 0 ∨ ∃ g ∈ D.phaseActual j U W, f = PhaseComp.liveMat hU hW g := by
  classical
  unfold phaseActualLive
  rw [dite_eq_left (show C.LiveWord U ∧ C.LiveWord W from ⟨hU, hW⟩)]
  rfl

/-- On words that are not both live, the live collection contains every tensor. -/
theorem mem_phaseActualLive_of_not {U W : List (Fin S.pieces)} (h : ¬ (C.LiveWord U ∧ C.LiveWord W))
    (f : SiteTensor L' C.liveAlphabet U W) : f ∈ D.phaseActualLive j U W := by
  classical
  unfold phaseActualLive
  rw [dite_eq_right h]
  trivial

include hinj hconj hj hfield in
/-- **The actual collection of the phase data** (Section 15), in the live alphabet of the
member. -/
def phaseCollection : ActualCollection L' C.liveAlphabet conj' where
  actual := D.phaseActualLive j
  conj_embedding := fun z => by rw [hj, hj]; exact hconj z
  id_mem := fun U => by
    by_cases hU : C.LiveWord U
    · exact (D.mem_phaseActualLive j hU hU).2 (Or.inr ⟨1, D.phaseActual_id j hinj hfield hU,
        (PhaseComp.liveMat_one hU).symm⟩)
    · exact D.mem_phaseActualLive_of_not j (fun h => hU h.1) _
  comp_mem := by
    intro U W X f g hf hg
    by_cases hUX : C.LiveWord U ∧ C.LiveWord X
    swap
    · exact D.mem_phaseActualLive_of_not j hUX _
    refine (D.mem_phaseActualLive j hUX.1 hUX.2).2 ?_
    by_cases hW : C.LiveWord W
    swap
    · left
      have := PhaseComp.isEmpty_liveIdx hW
      ext z x
      simp [Matrix.mul_apply]
    rcases (D.mem_phaseActualLive j hUX.1 hW).1 hf with rfl | ⟨f₀, hf₀, rfl⟩
    · left
      exact Matrix.mul_zero _
    rcases (D.mem_phaseActualLive j hW hUX.2).1 hg with rfl | ⟨g₀, hg₀, rfl⟩
    · left
      exact Matrix.zero_mul _
    right
    exact ⟨g₀ * f₀, D.phaseActual_comp j hinj hfield hf₀ hg₀,
      (PhaseComp.liveMat_mul hUX.1 hW hUX.2 f₀ g₀).symm⟩
  tensor_mem := by
    intro U W U' W' f g hf hg
    by_cases h : C.LiveWord (U ++ U') ∧ C.LiveWord (W ++ W')
    swap
    · exact D.mem_phaseActualLive_of_not j h _
    have hU := PhaseComp.LiveWord.left h.1
    have hU' := PhaseComp.LiveWord.right h.1
    have hW := PhaseComp.LiveWord.left h.2
    have hW' := PhaseComp.LiveWord.right h.2
    refine (D.mem_phaseActualLive j h.1 h.2).2 ?_
    rcases (D.mem_phaseActualLive j hU hW).1 hf with rfl | ⟨f₀, hf₀, rfl⟩
    · left
      ext y x
      simp [siteKron]
    rcases (D.mem_phaseActualLive j hU' hW').1 hg with rfl | ⟨g₀, hg₀, rfl⟩
    · left
      ext y x
      simp [siteKron]
    right
    exact ⟨siteKron f₀ g₀, D.phaseActual_tensor j hinj hfield hf₀ hg₀,
      (PhaseComp.liveMat_siteKron hU hW hU' hW' h.1 h.2 f₀ g₀).symm⟩
  adj_mem := by
    intro U W f hf
    by_cases h : C.LiveWord W ∧ C.LiveWord U
    swap
    · exact D.mem_phaseActualLive_of_not j h _
    refine (D.mem_phaseActualLive j h.1 h.2).2 ?_
    rcases (D.mem_phaseActualLive j h.2 h.1).1 hf with rfl | ⟨f₀, hf₀, rfl⟩
    · left
      ext y x
      simp [siteAdj]
    right
    exact ⟨siteAdj conj' f₀, D.phaseActual_adj conj' j hinj hconj hfield hf₀,
      (PhaseComp.liveMat_siteAdj conj' h.2 h.1 f₀).symm⟩
  smul_mem := by
    intro U W c f hc hf
    by_cases h : C.LiveWord U ∧ C.LiveWord W
    swap
    · exact D.mem_phaseActualLive_of_not j h _
    refine (D.mem_phaseActualLive j h.1 h.2).2 ?_
    rcases (D.mem_phaseActualLive j h.1 h.2).1 hf with rfl | ⟨f₀, hf₀, rfl⟩
    · left
      exact smul_zero c
    right
    exact ⟨c • f₀, D.phaseActual_smul j c hc hf₀, (PhaseComp.liveMat_smul h.1 h.2 c f₀).symm⟩
  swap_mem := fun a c => by
    by_cases h : C.LiveWord [a, c] ∧ C.LiveWord [c, a]
    swap
    · exact D.mem_phaseActualLive_of_not j h _
    exact (D.mem_phaseActualLive j h.1 h.2).2 (Or.inr ⟨_, D.phaseActual_swap j hinj hfield (h.1 a (by simp))
      (h.1 c (by simp)), (PhaseComp.liveMat_siteSwap h.1 h.2).symm⟩)
  mul_mem := fun a => by
    by_cases h : C.LiveWord [a, a] ∧ C.LiveWord [a]
    swap
    · exact D.mem_phaseActualLive_of_not j h _
    exact (D.mem_phaseActualLive j h.1 h.2).2 (Or.inr ⟨_, D.phaseActual_mul j hinj hfield (h.2 a (by simp)),
      (PhaseComp.liveMat_siteMul h.1 h.2).symm⟩)
  unit_mem := fun a => by
    by_cases h : C.LiveWord [] ∧ C.LiveWord [a]
    swap
    · exact D.mem_phaseActualLive_of_not j h _
    exact (D.mem_phaseActualLive j h.1 h.2).2 (Or.inr ⟨_, D.phaseActual_unit j hinj hfield (h.2 a (by simp)),
      (PhaseComp.liveMat_siteUnit h.1 h.2).symm⟩)
  trace_mem := fun a => by
    by_cases h : C.LiveWord [a] ∧ C.LiveWord []
    swap
    · exact D.mem_phaseActualLive_of_not j h _
    exact (D.mem_phaseActualLive j h.1 h.2).2 (Or.inr ⟨_,
      D.phaseActual_trace j hinj hfield (h.1 a (by simp)),
      (PhaseComp.liveMat_siteTrace h.1 h.2).symm⟩)
  even := by
    intro U W f hf
    by_cases h : C.LiveWord U ∧ C.LiveWord W
    swap
    · exact PhaseComp.liveTensor_eq_of_not h _ _
    rcases (D.mem_phaseActualLive j h.1 h.2).1 hf with rfl | ⟨f₀, hf₀, rfl⟩
    · ext y x
      change ∑ w, (0 : SiteTensor L' C.liveAlphabet U W) y w * (parityOp U : SiteTensor L' C.liveAlphabet U U) w x =
        ∑ w, (parityOp W : SiteTensor L' C.liveAlphabet W W) y w * (0 : SiteTensor L' C.liveAlphabet U W) w x
      simp
    exact PhaseComp.liveMat_even h.1 h.2 f₀ (D.phaseActual_even j hinj hfield hf₀)
  finite := by
    intro U W
    by_cases h : C.LiveWord U ∧ C.LiveWord W
    swap
    · refine (Set.finite_singleton (SymPlGH.projectiveRay L'.K (0 : SiteTensor L' C.liveAlphabet U W))).subset ?_
      rintro _ ⟨f, -, rfl⟩
      rw [PhaseComp.liveTensor_eq_of_not h f 0]
      rfl
    let F : Submodule L'.K (SiteTensor L' (pieceSites S.spin S.parity) U W) →
        Submodule L'.K (SiteTensor L' C.liveAlphabet U W) :=
      Submodule.map (PhaseComp.liveMatₗ (L' := L') h.1 h.2)
    refine (((D.phaseActual_finite j hinj hfield U W).image F).union
      (Set.finite_singleton (SymPlGH.projectiveRay L'.K (0 : SiteTensor L' C.liveAlphabet U W)))).subset ?_
    rintro _ ⟨f, hf, rfl⟩
    rcases (D.mem_phaseActualLive j h.1 h.2).1 hf with rfl | ⟨f₀, hf₀, rfl⟩
    · right
      rfl
    · left
      refine ⟨SymPlGH.projectiveRay L'.K f₀, ⟨f₀, hf₀, rfl⟩, ?_⟩
      show Submodule.map _ (Submodule.span L'.K {f₀}) = Submodule.span L'.K {_}
      rw [Submodule.map_span, Set.image_singleton]
      rfl


end DiagramSystem

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
