module

public import SymPlGH.Evaluation.Odd.Record.NeutralLetterClosure
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerRank
public import SymPlGH.Evaluation.Odd.Record.RouteCompose
public import SymPlGH.Evaluation.Odd.Overlap.Programs.SiteKronLaws

/-!
# The neutral trace law and the rank of an actual idempotent at a member

Lemma 15.17 (positive traces of actual projections on neutral objects are one scalar at every simple block of
`R` under `h`, and the contractions are ordinary positive traces), Lemma 15.24 (the dimension of a neutral object of
verifying dimension `l` over `e` is `l dim(e R)`; the two realisations on the corner and the rank of the corner
projection).

At a member `C` of the phase calculation whose live letters have the dimension law of Lemma 15.24 at the unit
(`tr 1_a = (dim S_a)^2 dim(e R)`):

* `PhaseComp.trace_ω_closeLast`: the fibre reads the closure of the last letter as the partial trace: `tr ω(f) =
  tr ω((1_U ⊗ ev_a)(f ⊗ 1_a)(1_U ⊗ coev_a))`, the cup and cap of `H_a` being the Hilbert–Schmidt pairing.
* `PhaseComp.trace_atUnit_eq`: **the neutral trace law**: for every actual endomorphism `f` of a word of read pieces,
  `tr f = tr ω(f) · dim(e R)` at the unit (in `ℂ`), by induction on the word: the closure of the last letter keeps
  both traces (`trace_atUnit_closeLast`, `trace_ω_closeLast`), and on the empty word an actual map is the scalar
  `ω(f)` on `e` (`trace_atUnit_nil`).
* `PhaseComp.rank_atUnit_idem`: **the rank of an actual idempotent**: `rank P = rank ω(P) · dim(e R)` at the unit, the
  three matrices being idempotent, so that their ranks are their traces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAppendEquiv WordSiteIdx)
open SymPlGH.Evaluation.Odd.Overlap.KronLaws (reassoc reassoc_eq_cast)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The trace against `B ⊗ 1` is the trace of `B` against the partial trace**, for any identification `J` of the
indices with pairs. -/
theorem trace_mul_kron_one {K ι κ ν : Type*} [CommSemiring K] [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq κ]
    (J : ι × κ ≃ ν) (A N : Matrix ν ν K) (B : Matrix ι ι K)
    (hA : ∀ a y b y', A (J (a, y)) (J (b, y')) = B a b * if y = y' then 1 else 0) :
    Matrix.trace (A * N) = Matrix.trace (B * Matrix.of fun a b => ∑ y, N (J (a, y)) (J (b, y))) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [← J.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, ← J.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [hA, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The identity in coordinates split by an equivalence with a product. -/
theorem one_apply_of_equiv_prod {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] (e : α ≃ β × γ)
    (k k' : α) : (1 : Matrix β β ℂ) (e k).1 (e k').1 * (1 : Matrix γ γ ℂ) (e k).2 (e k').2 =
      (1 : Matrix α α ℂ) k k' := by
  simp only [Matrix.one_apply, ite_zero_mul_ite_zero, mul_one, ← Prod.ext_iff, EmbeddingLike.apply_eq_iff_eq]

namespace PhaseComp

open VerificationData (sum_wordSiteIdx_cons sum_wordSiteIdx_nil)

variable {S : VerShared R laws} {A : PhaseAction S} {C : PhaseComp A}

/-- The sites of the pieces. -/
local notation "𝕊" => pieceSites S.spin S.parity

/-! ## The fibre of the closure of the last letter -/

variable (S) in
/-- The coordinates of `U a a` read from those of `U a` and a last coordinate of `a`. -/
def siteLastIdx (U : List (Fin S.pieces)) (a : Fin S.pieces) :
    WordSiteIdx 𝕊 (U ++ [a]) × WordSiteIdx 𝕊 [a] ≃
      WordSiteIdx 𝕊 (U ++ [a, a]) :=
  ((Equiv.prodCongr (siteAppendEquiv 𝕊 U [a]) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.prodCongr (Equiv.refl _) (siteAppendEquiv 𝕊 [a] [a]).symm).trans (siteAppendEquiv 𝕊 U [a, a]).symm)

/-- Splitting the last-site index of `U ++ [a]` at `U` gives its parts on `U` and `[a, a]`. -/
theorem siteAppendEquiv_siteLastIdx (U : List (Fin S.pieces)) (a : Fin S.pieces)
    (k : WordSiteIdx 𝕊 (U ++ [a])) (y : WordSiteIdx 𝕊 [a]) :
    siteAppendEquiv 𝕊 U [a, a] (siteLastIdx S U a (k, y)) =
      ((siteAppendEquiv 𝕊 U [a] k).1, (siteAppendEquiv 𝕊 [a] [a]).symm ((siteAppendEquiv 𝕊 U [a] k).2, y)) := by
  simp [siteLastIdx]

/-- Reassociating the last-site index of `U ++ [a]` gives the expected pair of indices. -/
theorem reassoc_siteLastIdx (U : List (Fin S.pieces)) (a : Fin S.pieces)
    (k : WordSiteIdx 𝕊 (U ++ [a])) (y : WordSiteIdx 𝕊 [a]) :
    reassoc (S := 𝕊) U [a] [a] (siteLastIdx S U a (k, y)) = (siteAppendEquiv 𝕊 (U ++ [a]) [a]).symm (k, y) := by
  show (siteAppendEquiv 𝕊 (U ++ [a]) [a]).symm ((siteAppendEquiv 𝕊 U [a]).symm
      ((siteAppendEquiv 𝕊 U [a, a] (siteLastIdx S U a (k, y))).1,
        (siteAppendEquiv 𝕊 [a] [a] (siteAppendEquiv 𝕊 U [a, a] (siteLastIdx S U a (k, y))).2).1),
      (siteAppendEquiv 𝕊 [a] [a] (siteAppendEquiv 𝕊 U [a, a] (siteLastIdx S U a (k, y))).2).2) = _
  rw [siteAppendEquiv_siteLastIdx]
  simp

/-- The fibre of a map along equalities of its words. -/
theorem NMor.ω_recast_apply {U U' W W' : List (Fin S.pieces)} (hU : U = U') (hW : W = W') (f : C.NMor U W)
    (i : WordSiteIdx 𝕊 W') (j : WordSiteIdx 𝕊 U') :
    (NMor.recast hU hW f).ω i j =
      f.ω (cast (congrArg (WordSiteIdx 𝕊) hW.symm) i)
        (cast (congrArg (WordSiteIdx 𝕊) hU.symm) j) := by
  subst hU hW
  rfl

/-- Recasting a neutral endomorphism along an equality of words preserves the trace of its fibre. -/
theorem NMor.trace_ω_recast {U U' : List (Fin S.pieces)} (h : U = U') (f : C.NMor U U) :
    Matrix.trace (NMor.recast h h f).ω = Matrix.trace f.ω := by
  subst h
  rfl

/-- **`f ⊗ 1_a` in the coordinates of the last letter** is `ω(f) ⊗ 1`. -/
theorem NMor.ω_recast_tensor_id_apply {U : List (Fin S.pieces)} {a : Fin S.pieces} (ha : C.Live a)
    (f : C.NMor (U ++ [a]) (U ++ [a])) (k : WordSiteIdx 𝕊 (U ++ [a]))
    (y : WordSiteIdx 𝕊 [a]) (k' : WordSiteIdx 𝕊 (U ++ [a]))
    (y' : WordSiteIdx 𝕊 [a]) :
    (NMor.recast (List.append_assoc U [a] [a]) (List.append_assoc U [a] [a]) (f.tensor (NMor.id C [a]))).ω
        (siteLastIdx S U a (k, y)) (siteLastIdx S U a (k', y')) = f.ω k k' * if y = y' then 1 else 0 := by
  have h1 : ∀ (k : WordSiteIdx 𝕊 (U ++ [a])) (y : WordSiteIdx 𝕊 [a]),
      cast (congrArg (WordSiteIdx 𝕊) (List.append_assoc U [a] [a]).symm) (siteLastIdx S U a (k, y)) =
        (siteAppendEquiv 𝕊 (U ++ [a]) [a]).symm (k, y) := fun k y => by
    rw [← reassoc_eq_cast (S := 𝕊) U [a] [a]]
    exact reassoc_siteLastIdx U a k y
  rw [NMor.ω_recast_apply, h1, h1, NMor.ω_tensor, NMor.ω_id [a] (liveWord_single ha)]
  unfold siteKron
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

/-- **The partial trace of the cup after the cap is the identity of the letter** (the Hilbert–Schmidt pairing). -/
theorem NMor.sum_coev_mul_ev {a : Fin S.pieces} (ha : C.Live a) (x₁ x₂ : WordSiteIdx 𝕊 [a]) :
    ∑ y, ((NMor.coev C a).ω * (NMor.ev C a).ω) ((siteAppendEquiv 𝕊 [a] [a]).symm (x₁, y))
        ((siteAppendEquiv 𝕊 [a] [a]).symm (x₂, y)) =
      (1 : Matrix (WordSiteIdx 𝕊 [a]) (WordSiteIdx 𝕊 [a]) ℂ) x₁ x₂ := by
  obtain ⟨x, ⟨⟩⟩ := x₁
  obtain ⟨x', ⟨⟩⟩ := x₂
  have e : ∀ u v : Overlap.SiteIdx 𝕊 a,
      (siteAppendEquiv 𝕊 [a] [a]).symm ((u, ()), (v, ())) = (u, (v, ())) := fun _ _ => rfl
  rw [sum_wordSiteIdx_cons]
  simp only [e, Matrix.mul_apply, NMor.ω_coev a ha, NMor.ω_ev a ha]
  rw [Finset.sum_eq_single (x.2, x.1) (fun b _ hb => ?_) (by simp)]
  · by_cases h : x = x'
    · subst h
      simp
    · have h' : ¬ (x'.2 = x.2 ∧ x'.1 = x.1) := fun e => h (Prod.ext e.2.symm e.1.symm)
      simp [h, h']
  · have h' : ¬ (x.2 = b.1 ∧ x.1 = b.2) := fun e => hb (Prod.ext e.1.symm e.2.symm)
    simp [h']

/-- **The partial trace over the last letter of `(1_U ⊗ coev_a)(1_U ⊗ ev_a)` is the identity.** -/
theorem NMor.ptr_id_tensor_coev_mul_ev {U : List (Fin S.pieces)} (hU : C.LiveWord U) {a : Fin S.pieces}
    (ha : C.Live a) :
    (Matrix.of fun k k' => ∑ y, (((NMor.id C U).tensor (NMor.coev C a)).ω *
      ((NMor.id C U).tensor (NMor.ev C a)).ω) (siteLastIdx S U a (k, y)) (siteLastIdx S U a (k', y))) = 1 := by
  have hN : ((NMor.id C U).tensor (NMor.coev C a)).ω * ((NMor.id C U).tensor (NMor.ev C a)).ω =
      siteKron (1 : SiteMatrix ℂ 𝕊 U U) ((NMor.coev C a).ω * (NMor.ev C a).ω) := by
    rw [NMor.ω_tensor, NMor.ω_tensor, NMor.ω_id U hU, siteKron_mul_siteKron_gen, Matrix.one_mul]
  ext k k'
  rw [hN, Matrix.of_apply]
  have hJ : ∀ y, siteKron (1 : SiteMatrix ℂ 𝕊 U U) ((NMor.coev C a).ω * (NMor.ev C a).ω)
      (siteLastIdx S U a (k, y)) (siteLastIdx S U a (k', y)) =
      (1 : Matrix (WordSiteIdx 𝕊 U) (WordSiteIdx 𝕊 U) ℂ) (siteAppendEquiv 𝕊 U [a] k).1 (siteAppendEquiv 𝕊 U [a] k').1 *
        ((NMor.coev C a).ω * (NMor.ev C a).ω) ((siteAppendEquiv 𝕊 [a] [a]).symm ((siteAppendEquiv 𝕊 U [a] k).2, y))
          ((siteAppendEquiv 𝕊 [a] [a]).symm ((siteAppendEquiv 𝕊 U [a] k').2, y)) := by
    intro y
    unfold siteKron
    rw [Matrix.submatrix_apply, siteAppendEquiv_siteLastIdx, siteAppendEquiv_siteLastIdx, Matrix.kroneckerMap_apply]
  simp only [hJ]
  rw [← Finset.mul_sum, NMor.sum_coev_mul_ev ha]
  exact one_apply_of_equiv_prod (siteAppendEquiv 𝕊 U [a]) k k'

/-- **The fibre reads the closure of the last letter as the partial trace**: `tr ω(closeLast f) = tr ω(f)`. -/
theorem trace_ω_closeLast {U : List (Fin S.pieces)} (hU : C.LiveWord U) {a : Fin S.pieces} (ha : C.Live a)
    (f : C.NMor (U ++ [a]) (U ++ [a])) : Matrix.trace (C.closeLast U a f).ω = Matrix.trace f.ω := by
  unfold closeLast
  rw [NMor.trace_ω_recast, NMor.ω_comp, NMor.ω_comp, Matrix.trace_mul_comm, Matrix.mul_assoc,
    trace_mul_kron_one (siteLastIdx S U a) _ _ f.ω (NMor.ω_recast_tensor_id_apply ha f),
    NMor.ptr_id_tensor_coev_mul_ev hU ha, Matrix.mul_one]

/-! ## The trace law and the rank law -/

/-- **The neutral trace law** (Section 15): at a member whose live letters have the dimension law
`tr 1_a = (dim S_a)^2 dim(e R)` at the unit, every actual endomorphism `f` of a word of read pieces has
`tr f = tr ω(f) · dim(e R)` at the unit, read in `ℂ`. -/
theorem trace_atUnit_eq (hA : A.Laws) (hs : R.Snake) (hb : R.StandardBends)
    (hdim : ∀ a, C.Live a → Matrix.trace (atUnit (R.regAlgebra laws) (NMor.id C [a]).1) =
      ((S.spin a : ℕ) : L.K) ^ 2 * Matrix.trace (R.leftMul C.comp))
    (U : List (Fin S.pieces)) (hU : C.LiveWord U) (f : C.NMor U U) :
    L.complexEmbedding (Matrix.trace (atUnit (R.regAlgebra laws) f.1)) =
      Matrix.trace f.ω * L.complexEmbedding (Matrix.trace (R.leftMul C.comp)) := by
  induction U using List.reverseRecOn with
  | nil =>
    rw [trace_atUnit_nil hA f]
    congr 1
    exact (sum_wordSiteIdx_nil _).symm
  | append_singleton U a ih =>
    have hU' : C.LiveWord U := hU.left
    have ha : C.Live a := (C.liveWord_singleton_iff a).1 hU.right
    rw [← trace_atUnit_closeLast hA hs hb hU' ha (hdim a ha) f, ih hU' (C.closeLast U a f),
      trace_ω_closeLast hU' ha f]

/-- **The rank of an actual idempotent at a member** (Lemmas 15.17 and 15.24): at a member whose
live letters have the dimension law `tr 1_a = (dim S_a)^2 dim(e R)` at the unit, an actual idempotent `P` of a word of
read pieces has `rank P = rank ω(P) · dim(e R)` at the unit, `dim(e R)` being the rank of the left multiplication by
`e`. -/
theorem rank_atUnit_idem (hA : A.Laws) (hs : R.Snake) (hb : R.StandardBends)
    (hdim : ∀ a, C.Live a → Matrix.trace (atUnit (R.regAlgebra laws) (NMor.id C [a]).1) =
      ((S.spin a : ℕ) : L.K) ^ 2 * Matrix.trace (R.leftMul C.comp))
    {U : List (Fin S.pieces)} (hU : C.LiveWord U) (P : C.NMor U U) (hP : P.comp P = P) :
    (atUnit (R.regAlgebra laws) P.1).rank = P.ω.rank * (R.leftMul C.comp).rank := by
  have h1 : atUnit (R.regAlgebra laws) P.1 * atUnit (R.regAlgebra laws) P.1 = atUnit (R.regAlgebra laws) P.1 := by
    conv_rhs => rw [← hP]
    show _ = atUnit (R.regAlgebra laws) (ocomp laws P.1 P.1)
    unfold ocomp
    rw [atUnit_compNode]
  have h2 : P.ω * P.ω = P.ω := by rw [← NMor.ω_comp, hP]
  have h3 : R.leftMul C.comp * R.leftMul C.comp = R.leftMul C.comp := by
    rw [R.leftMul_mul_leftMul laws, C.comp_idem]
  have htr := trace_atUnit_eq hA hs hb hdim U hU P
  rw [trace_eq_rank_of_idem _ h1, trace_eq_rank_of_idem _ h2, trace_eq_rank_of_idem _ h3, map_natCast,
    map_natCast] at htr
  exact_mod_cast htr

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
