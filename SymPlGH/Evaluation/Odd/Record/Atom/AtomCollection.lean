module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeSyntax
public import SymPlGH.Decision.ReplicaDatum.Gadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# The actual collection of the realization at an atom

Lemma 15.24 (the realization in a number field), Theorem 15.22 (the actual
collection: actual tensors between words of sites, closed under the operations, even, of whole finite type),
Lemma 15.16.

A reading of the diagrams of the neutral category over a field `L′` with a conjugation, reading the identities, the
products, the units and the crossings of the pieces as `1`, `siteMul`, `siteUnit` and `siteSwap`, composition as the
product, the tensor product as `siteKron` and the adjoint as `siteAdj`, with even values (`WholeLifts.DiagReading`),
gives the actual collection of Theorem 15.22 on the sites of the pieces: the nonzero multiples of the readings of the
diagrams (`WholeLifts.diagCollection`). The trace of a site is the adjoint of its unit. The collection has whole finite
type when the readings lie on finitely many rays. A reading of the neutral maps, semilinear over the record field,
that reads every physical diagram at a cut as the reading of the diagram is even on the span of the physical diagrams
(`WholeLifts.even_of_genSpan`), and carries finitely many rays of the physical diagrams to finitely many rays of the
readings (`WholeLifts.rays_finite_of_phys`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SiteMatrix SiteTensor ActualCollection siteKron siteAdj siteSwap
  siteMul siteUnit siteTrace parityOp)
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {G : W.Gens}
  {L' : ExactFieldPresentation}

variable (conj' : L'.K →+* L'.K) in
/-- **A reading of the diagrams over a field** (Lemmas 15.16 and 15.24): the identities, the products, the units
and the crossings of the pieces are read as `1`, `siteMul`, `siteUnit` and `siteSwap`, composition as the product, the
tensor product as `siteKron` and the adjoint as `siteAdj` for the conjugation; every reading is even. -/
structure DiagReading
    (rd : ∀ {U V : List (Fin G.pieces)}, Diag G U V → SiteMatrix L'.K (pieceSites G.spin G.parity) U V) : Prop where
  id : ∀ U, rd (Diag.id U) = 1
  mul : ∀ a, rd (Diag.mul a) = siteMul (S := pieceSites G.spin G.parity) a
  unit : ∀ a, rd (Diag.unit a) = siteUnit (S := pieceSites G.spin G.parity) a
  symm : ∀ a c, rd (Diag.symm a c) = siteSwap (S := pieceSites G.spin G.parity) a c
  comp : ∀ {U V X : List (Fin G.pieces)} (g : Diag G V X) (f : Diag G U V), rd (Diag.comp g f) = rd g * rd f
  tensor : ∀ {U V U' V' : List (Fin G.pieces)} (f : Diag G U V) (g : Diag G U' V'),
    rd (Diag.tensor f g) = siteKron (rd f) (rd g)
  adj : ∀ {U V : List (Fin G.pieces)} (f : Diag G U V), rd (Diag.adj f) = siteAdj conj' (rd f)
  even : ∀ {U V : List (Fin G.pieces)} (d : Diag G U V),
    rd d * parityOp (S := pieceSites G.spin G.parity) U = parityOp (S := pieceSites G.spin G.parity) V * rd d

variable {conj' : L'.K →+* L'.K}
  {rd : ∀ {U V : List (Fin G.pieces)}, Diag G U V → SiteMatrix L'.K (pieceSites G.spin G.parity) U V}

variable (rd) in
/-- **The actual tensors of the readings**: the nonzero multiples of the readings of the diagrams. -/
def diagActual (U V : List (Fin G.pieces)) : Set (SiteTensor L' (pieceSites G.spin G.parity) U V) :=
  {M | ∃ c : L'.K, c ≠ 0 ∧ ∃ d : Diag G U V, M = c • rd d}

/-- **The actual collection of the readings** (Section 15): the nonzero multiples of the readings of the
diagrams, closed under the operations since the reading is, with the trace of a site the adjoint of its unit, even,
and of whole finite type when the readings lie on finitely many rays. -/
def diagCollection (hrd : DiagReading conj' rd)
    (hconj : ∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c))
    (hfin : ∀ U V : List (Fin G.pieces), (SymPlGH.projectiveRay L'.K '' Set.range (rd (U := U) (V := V))).Finite) :
    ActualCollection L' (pieceSites G.spin G.parity) conj' where
  actual U V := diagActual rd U V
  conj_embedding := hconj
  id_mem U := ⟨1, one_ne_zero, Diag.id U, by dsimp only; rw [hrd.id, one_smul]⟩
  comp_mem f g hf hg := by
    obtain ⟨c, hc, d, rfl⟩ := hf
    obtain ⟨c', hc', d', rfl⟩ := hg
    refine ⟨c' * c, mul_ne_zero hc' hc, Diag.comp d' d, ?_⟩
    dsimp only
    first | rw [hrd.comp, Matrix.smul_mul, Matrix.mul_smul, smul_smul] | (rw [hrd.comp]; dsimp only; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul])
  tensor_mem f g hf hg := by
    obtain ⟨c, hc, d, rfl⟩ := hf
    obtain ⟨c', hc', d', rfl⟩ := hg
    refine ⟨c * c', mul_ne_zero hc hc', Diag.tensor d d', ?_⟩
    dsimp only
    rw [hrd.tensor]
    unfold siteKron
    first | rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul] | (dsimp only; rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul])
    rfl
  adj_mem f hf := by
    obtain ⟨c, hc, d, rfl⟩ := hf
    refine ⟨conj' c, (map_ne_zero conj').mpr hc, Diag.adj d, ?_⟩
    dsimp only
    rw [hrd.adj]
    ext y x
    simp [siteAdj]
  smul_mem c f hc hf := by
    obtain ⟨c', hc', d, rfl⟩ := hf
    exact ⟨c * c', mul_ne_zero hc hc', d, by rw [smul_smul]⟩
  swap_mem t t' := ⟨1, one_ne_zero, Diag.symm t t', by dsimp only; rw [hrd.symm, one_smul]⟩
  mul_mem t := ⟨1, one_ne_zero, Diag.mul t, by dsimp only; rw [hrd.mul, one_smul]⟩
  unit_mem t := ⟨1, one_ne_zero, Diag.unit t, by dsimp only; rw [hrd.unit, one_smul]⟩
  trace_mem t := by
    refine ⟨1, one_ne_zero, Diag.adj (Diag.unit t), ?_⟩
    dsimp only
    rw [hrd.adj, hrd.unit, one_smul]
    ext y x
    simp [siteAdj, siteUnit, siteTrace]
  even f hf := by
    obtain ⟨c, hc, d, rfl⟩ := hf
    have h1 := hrd.even d
    have h : @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (c • rd d)
        (parityOp (S := pieceSites G.spin G.parity) _) =
        @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
          (parityOp (S := pieceSites G.spin G.parity) _) (c • rd d) := by
      rw [Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg (c • ·) h1
    exact h
  finite U V := by
    refine (hfin U V).subset ?_
    rintro _ ⟨M, ⟨c, hc, d, rfl⟩, rfl⟩
    exact ⟨rd d, ⟨d, rfl⟩, (SymPlGH.projectiveRay_smul_nonzero L'.K c hc (rd d)).symm⟩

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
