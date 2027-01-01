module

public import SymPlGH.Evaluation.Odd.Record.PositionMapCupSum
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAct
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws
public import SymPlGH.Evaluation.Odd.Record.PositionImageProducts
public import SymPlGH.Evaluation.Odd.Record.RecordPlaceSelectors
public import SymPlGH.Evaluation.Odd.Record.CentralIdem

/-!
# The laws of the selectors at the bend datum from the position projections (Lemma 15.17)

Lemma 15.17 (the positions of `Z` at the two ends of a letter; the `Z` controls are
commuting orthogonal projections), Lemma 15.17 (the copy unit of a pair acts as the projection onto `Y_(ij)`).

For the position map `M = (c R)†` of a code `J` into the centre `Z` (`c R` the scaled reading of the position map of the
centre into `J`), a coisometric family `u_a` of points of `Z` and position projections `P_a = c R u_a` self-adjoint in
the second index of the copairing of `J`, the mapped copairing is `∑_a u_a(z) P_a(x)` (`copairMap_adjoint_positions`);
the same holds for a map built on the points, `M(z, h') = ∑_a u_a(z) m_a(h')`, whose rows read through the copairing
give the positions (`copairMap_of_rows`). Whenever the mapped copairing splits so, the selector
`∑_x γ_i(e_x) γ_j(∑_z (copairMap M)(z, x) e_z)` at the slots `i` of `J` and `j_k` of `Z` is `∑_a γ_i(P_a) γ_(j_k)(u_a)`.
At the bend datum, with lifts `a_c` of the images `γ_i(P_c)` and `b_(k, c)` of the images
`γ_(j_k)(u_c)` to the field, the selectors are `∑_c a_c b_(k, c)` (`ResolvedChargedData.bendWire_selector_eq`), and
the laws of the `a_c` and `b_(k, c)` give the laws of the selectors: self-adjoint idempotents summing to `c₀` under a
central `c₀` (`ResolvedChargedData.bendWire_selector_laws`). Lifted images of orthogonal idempotents of a code at one
slot are orthogonal idempotents (`ResolvedChargedData.bendWire_prod_codeImage_orth`), lifted images of vectors summing
to the unit sum to the unit (`ResolvedChargedData.bendWire_sum_codeImage_unit`), and the selectors of the place form,
`g_k := a_(σ k)` for a bijection `σ` of the blocks onto the places, are self-adjoint idempotents summing to `c₀` under
every `c₀` (`ResolvedChargedData.bendWire_placeSelector_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker Matrix

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}

end Frame

section Bend

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}

/-- **The product of the bend datum read in `ℂ` is the product of the frame.** -/
theorem ResolvedChargedData.emb_bendWire_prod (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd)
    (E : X.ExtendedReaders) (z z' : (X.bendWireDatum E false).Reg → X.L.K) (t : (X.bendWireDatum E false).Reg) :
    X.L.complexEmbedding ((X.bendWireDatum E false).prod z z' t) =
      vecProd (Cd.compMul R.ι) (fun p => X.L.complexEmbedding (z p)) (fun q => X.L.complexEmbedding (z' q)) t := by
  simp only [RecordDatum.prod, vecProd, map_sum, map_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have e : X.L.complexEmbedding ((X.bendWireDatum E false).mul t (p, q)) = Cd.compMul R.ι t (p, q) :=
    X.emb_mul_eq t p q
  rw [e]

/-- **Lifted images of orthogonal idempotents of a code at one slot are orthogonal idempotents of the bend datum**
(Lemmas 13.19 and 15.17). -/
theorem ResolvedChargedData.bendWire_prod_codeImage_orth
    (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders) {s : σ}
    (i : Fin (Fintype.card (Cd.X s))) {ι : Type} [DecidableEq ι] (P : ι → (F.code s).H → ℂ)
    (hP : ∀ a b, (F.code s).m *ᵥ (fun p => P a p.1 * P b p.2) = if a = b then P a else 0)
    (a : ι → (X.bendWireDatum E false).Reg → X.L.K)
    (ha : ∀ e t, X.L.complexEmbedding (a e t) = codeImage R s i (P e) t) (e e' : ι) :
    (X.bendWireDatum E false).prod (a e) (a e') = if e = e' then a e else 0 := by
  funext t
  apply X.L.complexEmbedding.injective
  rw [X.emb_bendWire_prod E]
  have h1 : ∀ e, (fun p : Fin k => X.L.complexEmbedding (a e p)) = codeImage R s i (P e) :=
    fun e => funext fun p => ha e p
  rw [h1 e, h1 e', show Cd.compMul R.ι = R.toSlotFrame.mul from rfl, vecProd_codeImage_orth R s i P hP e e']
  split_ifs
  · exact (ha e t).symm
  · exact (map_zero X.L.complexEmbedding).symm

/-- **Lifted images of vectors summing to the unit of a code sum to the unit of the bend datum.** -/
theorem ResolvedChargedData.bendWire_sum_codeImage_unit
    (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders) {s : σ}
    (i : Fin (Fintype.card (Cd.X s))) {ι : Type} [Fintype ι] (P : ι → (F.code s).H → ℂ)
    (hη : ∑ e, P e = fun h => (F.code s).η h ()) (a : ι → (X.bendWireDatum E false).Reg → X.L.K)
    (ha : ∀ e t, X.L.complexEmbedding (a e t) = codeImage R s i (P e) t) :
    ∑ e, a e = (X.bendWireDatum E false).unit := by
  funext t
  apply X.L.complexEmbedding.injective
  have hu : X.L.complexEmbedding ((X.bendWireDatum E false).unit t) = R.toSlotFrame.unit t := (X.unitVecC_eq t).symm
  rw [hu, ← codeImage_unit R s i, ← hη, ← codeImage_sum]
  simp only [Finset.sum_apply, map_sum]
  exact (Finset.sum_congr rfl fun e _ => ha e t).trans (Finset.sum_apply (M := fun _ => ℂ) t Finset.univ _).symm

/-- **The selectors at the places of the centre at the bend datum** (Lemma 15.17): for position
vectors `P_c` of a code, orthogonal idempotents summing to its unit, self-adjoint lifts `a_c`
of their images at the slot of a piece and a bijection `σ` from the blocks of a vacuum onto the places, the selectors
`g_k := a_(σ k)` are self-adjoint idempotents summing to `c₀` under every `c₀`. -/
theorem ResolvedChargedData.bendWire_placeSelector_laws
    (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders) {s : σ}
    (i : Fin (Fintype.card (Cd.X s))) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : ι → (F.code s).H → ℂ)
    (hP : ∀ a b, (F.code s).m *ᵥ (fun p => P a p.1 * P b p.2) = if a = b then P a else 0)
    (hη : ∑ e, P e = fun h => (F.code s).η h ()) (a : ι → (X.bendWireDatum E false).Reg → X.L.K)
    (ha : ∀ e t, X.L.complexEmbedding (a e t) = codeImage R s i (P e) t)
    (has : ∀ e, (X.bendWireDatum E false).star (a e) = a e) (σ' : κ → ι) (hσ : Function.Bijective σ')
    (c₀ : (X.bendWireDatum E false).Reg → X.L.K) :
    (∀ k, (X.bendWireDatum E false).star (a (σ' k)) = a (σ' k)) ∧
      (∀ k, (X.bendWireDatum E false).prod (a (σ' k)) (a (σ' k)) = a (σ' k)) ∧
      (X.bendWireDatum E false).prod c₀ (∑ k, a (σ' k)) = c₀ := by
  refine RecordDatum.placeSelector_laws a σ' hσ has (X.bendWire_prod_codeImage_orth E i P hP a ha) ?_
  rw [X.bendWire_sum_codeImage_unit E i P hη a ha]
  exact (X.bendWireDatum E false).prod_unit_right' (X.bendWireDatum_laws E false) c₀

end Bend

end SymPlGH.Evaluation.Odd.Record
