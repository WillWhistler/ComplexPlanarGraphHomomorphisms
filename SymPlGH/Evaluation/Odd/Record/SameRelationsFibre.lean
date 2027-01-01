module

public import SymPlGH.Evaluation.Odd.Record.VerificationLinear

/-!
# The same relations from a faithful fibre on the diagrams

Lemma 15.16 (the faithful symmetric `*`-functor `ω` into super Hilbert spaces),
Lemma 15.17 (the letter algebras are the matrix superalgebras `End(S_Y)`).

The physical and the coordinate readings of the diagrams of the verification category on the live pieces (the pieces
whose letter algebra the support does not cut to zero) have the same linear relations (`SameRelationsOn`) as soon
as some linear map `Φ` on complex readings is a monoidal `*`-functor on the diagrams, reads the structure maps of
the live pieces (the product multiplied by the scale of the piece and the unit divided by it) as the coordinate
structure maps of the matrix superalgebras and the further generators on live pieces as their coordinate values,
and is injective on the complex span of the diagrams (`sameRelationsOn_of_fibre`; when every piece is live,
`SameRelations`, `sameRelations_of_fibre`). Then `Φ` sends every diagram on the live pieces to its coordinate
reading (`fibre_phys_eq_omega`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {G : VGens R}
  (z : R.Reg → L.K)

/-- **A fibre on the diagrams** (Lemma 15.16 with Lemma 15.17): a linear map on complex readings that is a
monoidal `*`-functor on the readings of the diagrams, reads the identities, the products, units and
symmetries of the letter algebras (the product multiplied by the scale of the piece and the unit divided by it)
as the coordinate structure maps of the matrix superalgebras `End(S_a)`
and the further generators as their coordinate values, and is injective on the complex span of the
diagrams. -/
structure DiagramFibre where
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
  map_gen : ∀ k, (∀ p ∈ G.src k, ocut R z (G.proj p) ≠ 0) → (∀ p ∈ G.tgt k, ocut R z (G.proj p) ≠ 0) →
    map (G.src k) (G.tgt k) (cplx (ocut R z (G.val k))) = G.wval k
  injective : ∀ {U V : List (Fin G.pieces)} (w : R.OMapC (R.jflat G.base U) (R.jflat G.base V)),
    w ∈ cspan (laws := laws) (G := G) z U V → map U V w = 0 → w = 0

variable {laws z}

/-- **A fibre on the diagrams reads every diagram on the live pieces as its coordinate reading**, a piece being
live when the support does not cut its letter algebra to zero. -/
theorem fibre_phys_eq_omega (Φ : DiagramFibre laws (G := G) z) :
    ∀ {U V : List (Fin G.pieces)} (d : VDiag G U V), d.LiveIn (fun p => ocut R z (G.proj p) ≠ 0) →
      Φ.map U V (cplx (d.phys laws z)) = d.omega
  | _, _, .id U, h => Φ.map_id U h
  | _, _, .mul a, h => Φ.map_mul a h
  | _, _, .unit a, h => Φ.map_unit a h
  | _, _, .symm a c, h => Φ.map_symm a c h.1 h.2
  | _, _, .gen k, h => Φ.map_gen k h.1 h.2
  | _, _, .comp g f, h => by
    change Φ.map _ _ (cplx (ocomp laws (g.phys laws z) (f.phys laws z))) = g.omega * f.omega
    rw [Φ.map_comp, fibre_phys_eq_omega Φ g h.1, fibre_phys_eq_omega Φ f h.2]
  | _, _, .tensor f g, h => by
    change Φ.map _ _ (cplx (ocast R _ _ (otensor laws (f.phys laws z) (g.phys laws z)))) =
      siteKron f.omega g.omega
    rw [Φ.map_tensor, fibre_phys_eq_omega Φ f h.1, fibre_phys_eq_omega Φ g h.2]
  | _, _, .adj f, h => by
    change Φ.map _ _ (cplx (oadj laws (f.phys laws z))) = siteAdj (starRingEnd ℂ) f.omega
    rw [Φ.map_adj, fibre_phys_eq_omega Φ f h]

end SymPlGH.Evaluation.Odd.Record
