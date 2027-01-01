module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeAlgebraicReading
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite
public import SymPlGH.Evaluation.Odd.Record.VerificationLinear
public import SymPlGH.Evaluation.Odd.Record.Cap.CapDeletion

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diagrams of generators at an atom: actual, on finitely many rays, read in a subfield

Lemma 17.24 (the maps physical at fixed leg values between two words lie on finitely many rays; a cut on
the exterior keeps this), Lemmas 15.16 and 15.17 (the actual maps at a member: cuts of physical maps, closed
under composition, tensor product and adjoint), Lemma 15.24 (the diagrams in the syntax of the
finitely many generators), Theorem 15.20.

The actual neutral diagrams at an atom (`WholeLifts.actDiag`, the neutral maps that are the cut by the atom of one
physical bimodule map) contain zero and are closed under composition and tensor product (`zero_mem_actDiag`,
`ocomp_mem_actDiag`, `otensor_mem_actDiag`): the cuts by the atom at a join collapse, `(e T') (e T) = e (T' T)`, and on
the second factor of a tensor product the cut passes to the outside because the first factor, being neutral, absorbs
the range projection of its source. The cut of a map physical together with its adjoint is an actual neutral diagram
whose adjoint is one (`ocut_mem_actDiag_pair`). So when the generators cut by the atom and their adjoints are actual
neutral diagrams, every diagram of the generators read at the atom is one together with its adjoint
(`Diag.phys_mem_actDiag`), and the readings at the atom of the diagrams between two words lie on finitely many rays
(`rays_finite_diag_phys`): each is the cut of a single physical map, not a linear combination.

The fibre reading of a diagram has its entries in a conjugation-stable subfield of `ℂ` containing the entries of the
values of the generators (`Diag.omega_mem_subfield`): the products and units have entries `0` and `1`, the crossings
`0` and signs. So a lawful reading at the atom that reads the generators as their values reads every diagram with
entries in such a subfield (`AtomReading.omega_phys_mem_subfield`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q}

/-! ### The adjoint of a cast -/

/-- The adjoint of a map carried along equalities of its words is the adjoint carried the other way. -/
alias oadj_ocast_eq := SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.oadj_ocast'

/-! ### Closure of the actual neutral diagrams -/

/-- Zero is an actual neutral diagram. -/
theorem zero_mem_actDiag (e : R.Reg → L.K) (U U' : List W.T) :
    (0 : R.OMap (W.wword U) (W.wword U')) ∈ W.actDiag CL X e U U' :=
  ⟨neutralMap_zero, 0, PinHolds.zero, obimod_zero, (ocut_zero e).symm⟩

/-- **An actual neutral diagram carried along equalities of its words is one.** -/
theorem actDiag_of_heq {e : R.Reg → L.K} {U₁ U₁' U₂ U₂' : List W.T} (h1 : U₁ = U₂) (h2 : U₁' = U₂')
    {f : R.OMap (W.wword U₁) (W.wword U₁')} {g : R.OMap (W.wword U₂) (W.wword U₂')} (hfg : HEq f g)
    (hf : f ∈ W.actDiag CL X e U₁ U₁') : g ∈ W.actDiag CL X e U₂ U₂' := by
  subst h1 h2
  cases eq_of_heq hfg
  exact hf

/-- **The composite of actual neutral diagrams at an atom is one** (Lemmas 13.28 and 15.16): the cut at the join
collapses, `(e T') (e T) = e (T' T)`, the physical map `T'` being a bimodule map. -/
theorem ocomp_mem_actDiag (hW : W.Laws) {e : W.Atom} {U V V' : List W.T} {f : R.OMap (W.wword U) (W.wword V)}
    {g : R.OMap (W.wword V) (W.wword V')} (hf : f ∈ W.actDiag CL X e.1 U V) (hg : g ∈ W.actDiag CL X e.1 V V') :
    ocomp laws g f ∈ W.actDiag CL X e.1 U V' := by
  obtain ⟨hfN, T, hT, hTb, rfl⟩ := hf
  obtain ⟨hgN, T', hT', hT'b, rfl⟩ := hg
  refine ⟨neutralMap_ocomp hW hfN hgN, ocomp laws T' T, opinHolds_ocomp hT' hT, obimod_ocomp hT'b hTb, ?_⟩
  rw [← ocut_ocomp, ocomp_ocut_right laws e.2.1.1 T' T hT'b.1 hT'b.2.1, ocut_ocut laws, e.2.2.2.1]

/-- **The tensor product of actual neutral diagrams at an atom is one** (Lemmas 13.28 and 15.16): the cut on the second
factor passes to the outside, the first factor being neutral and so absorbing the range projection of its source
(`otensor_ocut_right_of_proj`), and the two cuts collapse. -/
theorem otensor_mem_actDiag (hW : W.Laws) {e : W.Atom} {U V U' V' : List W.T} {f : R.OMap (W.wword U) (W.wword V)}
    {g : R.OMap (W.wword U') (W.wword V')} (hf : f ∈ W.actDiag CL X e.1 U V) (hg : g ∈ W.actDiag CL X e.1 U' V') :
    ocast R (W.wword_append U U').symm (W.wword_append V V').symm (otensor laws f g) ∈
      W.actDiag CL X e.1 (U ++ U') (V ++ V') := by
  obtain ⟨hfN, T, hT, hTb, rfl⟩ := hf
  obtain ⟨hgN, T', hT', hT'b, rfl⟩ := hg
  refine ⟨neutralMap_otensor hW hfN hgN, ocast R (W.wword_append U U').symm (W.wword_append V V').symm
    (otensor laws T T'), opinHolds_ocast _ _ (opinHolds_otensor hT hT'), obimod_ocast _ _ (obimod_otensor hTb hT'b),
    ?_⟩
  rw [ocut_ocast]
  congr 1
  rw [otensor_ocut_right_of_proj hW e.2.1 hfN.1 (ocomp_projWord_of_neutral hW hfN) T' hT'b.1,
    otensor_ocut_left laws e.2.1.1, ocut_ocut laws, e.2.2.2.1]

/-- **The cut of a map physical with its adjoint** (Lemmas 13.28 and 15.16): when `T` and `T^†` are physical bimodule
maps and the cut `e T` is neutral, `e T` and its adjoint `e T^†` are actual neutral diagrams. -/
theorem ocut_mem_actDiag_pair (hW : W.Laws) (e : W.Atom) {U U' : List W.T} {T : R.OMap (W.wword U) (W.wword U')}
    (hT : OPinAdj CL X T) (hTb : R.OBimod laws T) (hN : W.NeutralMap (ocut R e.1 T)) :
    ocut R e.1 T ∈ W.actDiag CL X e.1 U U' ∧ oadj laws (ocut R e.1 T) ∈ W.actDiag CL X e.1 U' U := by
  refine ⟨⟨hN, T, hT.1, hTb, rfl⟩, ⟨neutralMap_oadj hW hN, oadj laws T, hT.2, obimod_oadj laws hTb, ?_⟩⟩
  rw [oadj_ocut laws e.2.1.1 T hTb.2.1, e.2.2.1]

/-! ### The diagrams of generators -/

section Diagrams

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd} {G : W.Gens}

/-- **The diagrams of generators read at an atom are actual neutral diagrams together with their
adjoints** (Lemmas 13.28 and 15.16), when the generators cut by the atom and their adjoints are: the
products, units, crossings and range
projections of the whole letters are cuts of maps physical with their adjoints (`WholeLifts.Actual`), and composition,
tensor product and adjoint keep the property, the cuts collapsing at the joins. -/
theorem Diag.phys_mem_actDiag (hA : W.Actual CL X Ch) (hW : W.Laws) (hG : G.Laws) (e : W.Atom)
    (hgen : ∀ k, ocut R e.1 (G.val k) ∈ W.actDiag CL X e.1 ((G.src k).map G.ty) ((G.tgt k).map G.ty) ∧
      oadj laws (ocut R e.1 (G.val k)) ∈ W.actDiag CL X e.1 ((G.tgt k).map G.ty) ((G.src k).map G.ty)) :
    ∀ {U V : List (Fin G.pieces)} (d : Diag G U V),
      d.phys e.1 ∈ W.actDiag CL X e.1 (U.map G.ty) (V.map G.ty) ∧
        oadj laws (d.phys e.1) ∈ W.actDiag CL X e.1 (V.map G.ty) (U.map G.ty)
  | _, _, .id U => ocut_mem_actDiag_pair hW e
      (OPinAdj.of_selfAdj (opinHolds_projWord_of_actual hA _) (oadj_projWord hW _)) (obimod_projWord hW _)
      (neutralMap_phys hW hG e.2.1 (Diag.id U))
  | _, _, .mul a => ocut_mem_actDiag_pair hW e (OPinAdj.ocast _ _ ⟨hA.mul _, hA.mul_adj _⟩)
      (obimod_ocast _ _ (hW.obimod_mul _)) (neutralMap_phys hW hG e.2.1 (Diag.mul a))
  | _, _, .unit a => ocut_mem_actDiag_pair hW e (OPinAdj.ocast _ _ ⟨hA.unit _, hA.unit_adj _⟩)
      (obimod_ocast _ _ (hW.obimod_unit _)) (neutralMap_phys hW hG e.2.1 (Diag.unit a))
  | _, _, .symm a c => ocut_mem_actDiag_pair hW e (OPinAdj.ocast _ _ ⟨hA.cross _ _, hA.cross_adj _ _⟩)
      (obimod_ocast _ _ (hW.obimod_cross _ _)) (neutralMap_phys hW hG e.2.1 (Diag.symm a c))
  | _, _, .gen k => hgen k
  | _, _, .comp g f => by
    have hf := Diag.phys_mem_actDiag hA hW hG e hgen f
    have hg := Diag.phys_mem_actDiag hA hW hG e hgen g
    refine ⟨ocomp_mem_actDiag hW hf.1 hg.1, ?_⟩
    simp only [Diag.phys]
    rw [oadj_ocomp]
    exact ocomp_mem_actDiag hW hg.2 hf.2
  | _, _, .tensor f g => by
    have hf := Diag.phys_mem_actDiag hA hW hG e hgen f
    have hg := Diag.phys_mem_actDiag hA hW hG e hgen g
    have hfb := obimod_phys hW hG e.2.1.1 f
    have hgb := obimod_phys hW hG e.2.1.1 g
    refine ⟨actDiag_of_heq (List.map_append ..).symm (List.map_append ..).symm
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm) (otensor_mem_actDiag hW hf.1 hg.1), ?_⟩
    simp only [Diag.phys]
    rw [oadj_ocast_eq, oadj_otensor laws _ _ hfb.2.2 hgb.2.1]
    exact actDiag_of_heq (List.map_append ..).symm (List.map_append ..).symm
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm) (otensor_mem_actDiag hW hf.2 hg.2)
  | _, _, .adj f => by
    have hf := Diag.phys_mem_actDiag hA hW hG e hgen f
    refine ⟨hf.2, ?_⟩
    simp only [Diag.phys]
    rw [oadj_oadj laws _ (obimod_phys hW hG e.2.1.1 f).1]
    exact hf.1

/-- **The readings at an atom of the diagrams of generators between two words lie on finitely many rays** (Lemma 17.24,
the fixed-boundary finiteness; Lemma 15.17): each is an actual neutral diagram (`Diag.phys_mem_actDiag`), the cut by the
atom of one map physical at fixed leg values, and these lie on finitely many rays (`rays_finite_actDiag`). -/
theorem rays_finite_diag_phys {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (hA : W.Actual CL X Ch) (hW : W.Laws) (hG : G.Laws) (e : W.Atom)
    (hgen : ∀ k, ocut R e.1 (G.val k) ∈ W.actDiag CL X e.1 ((G.src k).map G.ty) ((G.tgt k).map G.ty) ∧
      oadj laws (ocut R e.1 (G.val k)) ∈ W.actDiag CL X e.1 ((G.tgt k).map G.ty) ((G.src k).map G.ty))
    (U V : List (Fin G.pieces)) :
    (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := G) e.1 (U := U) (V := V)))).Finite :=
  (W.rays_finite_actDiag C top finite hX e.1 (U.map G.ty) (V.map G.ty)).subset
    (Set.image_mono (Set.image_mono (Set.range_subset_iff.mpr fun d =>
      (Diag.phys_mem_actDiag hA hW hG e hgen d).1)))

end Diagrams

/-! ### The fibre readings in a subfield -/

section Field

variable {G : W.Gens}

/-- **The fibre reading of a diagram has its entries in a conjugation-stable subfield** containing the entries of the
values of the generators (Section 15): the identities, products and units have entries `0` and `1`, the crossings `0`
and signs, and products, tensor products and adjoints stay in the subfield. -/
theorem Diag.omega_mem_subfield (F : Subfield ℂ) (hconj : ∀ x ∈ F, starRingEnd ℂ x ∈ F)
    (hgen : ∀ k y x, G.wval k y x ∈ F) :
    ∀ {U V : List (Fin G.pieces)} (d : Diag G U V) (y x), d.omega y x ∈ F
  | _, _, .id U, y, x => by
    change (1 : SiteMatrix ℂ (pieceSites G.spin G.parity) U U) y x ∈ F
    rw [Matrix.one_apply]; split_ifs
    · exact F.one_mem
    · exact F.zero_mem
  | _, _, .mul a, y, x => by
    change siteMul (𝕜 := ℂ) (S := pieceSites G.spin G.parity) a y x ∈ F
    simp only [siteMul, Matrix.of_apply]; split_ifs
    · exact F.one_mem
    · exact F.zero_mem
  | _, _, .unit a, y, x => by
    change siteUnit (𝕜 := ℂ) (S := pieceSites G.spin G.parity) a y x ∈ F
    simp only [siteUnit, Matrix.of_apply]; split_ifs
    · exact F.one_mem
    · exact F.zero_mem
  | _, _, .symm a c, y, x => by
    change siteSwap (𝕜 := ℂ) (S := pieceSites G.spin G.parity) a c y x ∈ F
    simp only [siteSwap, Matrix.of_apply]; split_ifs
    · exact sgn_mem F _
    · exact F.zero_mem
  | _, _, .gen k, y, x => hgen k y x
  | _, _, .comp g f, y, x => by
    change ∑ w, g.omega y w * f.omega w x ∈ F
    exact F.sum_mem fun w _ => F.mul_mem (Diag.omega_mem_subfield F hconj hgen g y w)
      (Diag.omega_mem_subfield F hconj hgen f w x)
  | _, _, .tensor f g, y, x => by
    simp only [Diag.omega, siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    exact F.mul_mem (Diag.omega_mem_subfield F hconj hgen f _ _) (Diag.omega_mem_subfield F hconj hgen g _ _)
  | _, _, .adj f, y, x => by
    change starRingEnd ℂ (f.omega x y) ∈ F
    exact hconj _ (Diag.omega_mem_subfield F hconj hgen f x y)

/-- **A lawful reading at an atom reading the generators as their values reads every diagram in the subfield**
(Lemma 15.16): the reading of a diagram is its fibre reading (`Diag.omega_phys_of_gens`), whose entries lie in a
conjugation-stable subfield containing the entries of the values (`Diag.omega_mem_subfield`). -/
theorem AtomReading.omega_phys_mem_subfield (hW : W.Laws) (hG : G.Laws) {e : W.Atom}
    {ρ : W.AtomReading G.ty G.spin G.parity e} (hρ : ρ.Laws)
    (hgen : ∀ k, ρ.omega (G.src k) (G.tgt k) (cplx ((Diag.gen (G := G) k).phys e.1)) = G.wval k)
    (F : Subfield ℂ) (hconj : ∀ x ∈ F, starRingEnd ℂ x ∈ F) (hF : ∀ k y x, G.wval k y x ∈ F)
    {U V : List (Fin G.pieces)} (d : Diag G U V) (y x) : ρ.omega U V (cplx (d.phys e.1)) y x ∈ F := by
  rw [Diag.omega_phys_of_gens hW hG hρ hgen d]
  exact Diag.omega_mem_subfield F hconj hF d y x

end Field

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
