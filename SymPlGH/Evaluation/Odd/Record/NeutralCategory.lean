module

public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Phase.ThreeCycle

/-!
# The actual neutral maps of the verification data as a category

Lemma 15.17 (the symmetric verification category), Lemma 15.16
(the fibre `ω`).

For verification data `V` of a record datum, `V.NMor U W` are the actual neutral maps between words of
pieces, with composition, tensor product, adjoint, the identity, the letter algebra structure and the
cabled symmetry (`NMor.comp`, `NMor.tensor`, `NMor.adj`, `NMor.id`, `NMor.mul`, `NMor.unit`,
`NMor.symm`), and `NMor.ω` the reading by the fibre, with its laws (`NMor.ω_comp`, …); the identity, the letter
algebra structure and the symmetry read as their coordinate maps on the live pieces (`NMor.ω_id`, `NMor.ω_mul`,
`NMor.ω_unit`, `NMor.ω_symm`), a piece cut to zero by the component reading as zero. The sums over the site
coordinates of words of at most three letters split letter by letter (`sum_wordSiteIdx_three`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit)
open RecordDatum
open scoped BigOperators

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **Actual neutral maps** from `U` to `W`. -/
def NMor (U W : List (Fin V.pieces)) : Type :=
  {f : R.OMap (R.jflat V.base U) (R.jflat V.base W) // f ∈ V.actual U W}

variable {V}

/-- The reading of an actual neutral map by the fibre. -/
def NMor.ω {U W : List (Fin V.pieces)} (f : V.NMor U W) :
    SiteMatrix ℂ (pieceSites V.spin V.parity) U W :=
  V.omega U W (cplx f.1)

/-- Composition (`g ∘ f`). -/
def NMor.comp {U W X : List (Fin V.pieces)} (g : V.NMor W X) (f : V.NMor U W) : V.NMor U X :=
  ⟨ocomp laws g.1 f.1, V.comp_mem f.1 g.1 f.2 g.2⟩

/-- Tensor product. -/
def NMor.tensor {U W U' W' : List (Fin V.pieces)} (f : V.NMor U W) (g : V.NMor U' W') :
    V.NMor (U ++ U') (W ++ W') :=
  ⟨ocast R (jflat_append V.base U U').symm (jflat_append V.base W W').symm (otensor laws f.1 g.1),
    V.tensor_mem f.1 g.1 f.2 g.2⟩

/-- Adjoint. -/
def NMor.adj {U W : List (Fin V.pieces)} (f : V.NMor U W) : V.NMor W U :=
  ⟨oadj laws f.1, V.adj_mem f.1 f.2⟩

variable (V)

/-- The identity of a word (the grade-zero projection cut by `e`). -/
def NMor.id (U : List (Fin V.pieces)) : V.NMor U U :=
  ⟨ocut R V.comp (projWord laws V.proj U), V.id_mem U⟩

/-- The product of a letter algebra. -/
def NMor.mul (a : Fin V.pieces) : V.NMor [a, a] [a] :=
  ⟨ocut R V.comp (compress laws V.proj (letterMul laws a)), V.mul_mem a⟩

/-- The unit of a letter algebra. -/
def NMor.unit (a : Fin V.pieces) : V.NMor [] [a] :=
  ⟨ocut R V.comp (compress laws V.proj (letterUnit laws a)), V.unit_mem a⟩

/-- The cabled symmetry of two letter algebras. -/
def NMor.symm (a c : Fin V.pieces) : V.NMor [a, c] [c, a] :=
  ⟨ocut R V.comp (compress laws V.proj (RecordDatum.symm laws V.pass a c)), V.symm_mem a c⟩

variable {V}

/-- The fibre of a composite of neutral maps is the product of their fibres. -/
theorem NMor.ω_comp {U W X : List (Fin V.pieces)} (g : V.NMor W X) (f : V.NMor U W) :
    (g.comp f).ω = g.ω * f.ω :=
  V.omega_comp f.1 g.1 f.2 g.2

/-- The fibre of a tensor product of neutral maps is the site Kronecker product of their fibres. -/
theorem NMor.ω_tensor {U W U' W' : List (Fin V.pieces)} (f : V.NMor U W) (g : V.NMor U' W') :
    (f.tensor g).ω = siteKron f.ω g.ω :=
  V.omega_tensor f.1 g.1 f.2 g.2

/-- The fibre of the adjoint of a neutral map is the conjugate site adjoint of its fibre. -/
theorem NMor.ω_adj {U W : List (Fin V.pieces)} (f : V.NMor U W) :
    f.adj.ω = siteAdj (starRingEnd ℂ) f.ω :=
  V.omega_adj f.1 f.2

/-- The identity of a word of live pieces reads as the identity. -/
theorem NMor.ω_id (U : List (Fin V.pieces)) (hU : V.LiveWord U) : (NMor.id V U).ω = 1 := V.omega_id U hU

/-- The fibre of the neutral product at a live piece is the site product. -/
theorem NMor.ω_mul (a : Fin V.pieces) (ha : V.Live a) :
    (NMor.mul V a).ω = siteMul (S := pieceSites V.spin V.parity) a :=
  V.omega_mul a ha

/-- The fibre of the neutral unit at a live piece is the site unit. -/
theorem NMor.ω_unit (a : Fin V.pieces) (ha : V.Live a) :
    (NMor.unit V a).ω = siteUnit (S := pieceSites V.spin V.parity) a :=
  V.omega_unit a ha

/-- The fibre of the neutral symmetry of two live pieces is the site swap. -/
theorem NMor.ω_symm (a c : Fin V.pieces) (ha : V.Live a) (hc : V.Live c) :
    (NMor.symm V a c).ω = siteSwap (S := pieceSites V.spin V.parity) a c :=
  V.omega_symm a c ha hc

/-- A word of one live piece is a word of live pieces. -/
theorem liveWord_single {a : Fin V.pieces} (ha : V.Live a) : V.LiveWord [a] :=
  (V.toComp.liveWord_singleton_iff a).2 ha

/-- `ω` is faithful. -/
theorem NMor.ω_injective {U W : List (Fin V.pieces)} {f g : V.NMor U W} (h : f.ω = g.ω) : f = g := by
  have hsub : (f.1 - g.1) ∈ V.actual U W := Submodule.sub_mem _ f.2 g.2
  have hω : V.omega U W (cplx (f.1 - g.1)) = 0 := by
    have : cplx (f.1 - g.1) = cplx f.1 - cplx g.1 := by
      ext i j; simp [cplx, Matrix.map_apply]
    rw [this, map_sub]
    exact sub_eq_zero.mpr h
  exact Subtype.ext (sub_eq_zero.mp (V.omega_faithful _ hsub hω))

section SiteEntries

variable {S : Overlap.SiteAlphabet}

/-- A sum over the site indices of `t :: w` splits into a sum over the site of `t` and over the site
indices of `w`. -/
theorem sum_wordSiteIdx_cons (t : Fin S.types) (w : List (Fin S.types))
    {β : Type} [AddCommMonoid β] (f : Overlap.WordSiteIdx S (t :: w) → β) : ∑ j, f j = ∑ x, ∑ r, f (x, r) :=
  Fintype.sum_prod_type f

/-- A sum over the site indices of the empty word is its value at the unique index. -/
theorem sum_wordSiteIdx_nil {β : Type} [AddCommMonoid β] (f : Overlap.WordSiteIdx S [] → β) : ∑ j, f j = f () :=
  Fintype.sum_unique f

/-- A sum over the site indices of a three-letter word is a triple sum over the three sites. -/
theorem sum_wordSiteIdx_three (t t' t'' : Fin S.types)
    (f : Overlap.WordSiteIdx S [t, t', t''] → ℂ) :
    ∑ j, f j = ∑ x, ∑ y, ∑ u, f (x, (y, (u, ()))) := by
  rw [sum_wordSiteIdx_cons]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_wordSiteIdx_cons]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_wordSiteIdx_cons]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_wordSiteIdx_nil]

/-- A sum over the site indices of a two-letter word is a double sum over the two sites. -/
theorem sum_wordSiteIdx_two (t t' : Fin S.types)
    (f : Overlap.WordSiteIdx S [t, t'] → ℂ) :
    ∑ j, f j = ∑ x, ∑ y, f (x, (y, ())) := by
  rw [sum_wordSiteIdx_cons]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_wordSiteIdx_cons]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_wordSiteIdx_nil]

end SiteEntries

end VerificationData

end SymPlGH.Evaluation.Odd.Record
