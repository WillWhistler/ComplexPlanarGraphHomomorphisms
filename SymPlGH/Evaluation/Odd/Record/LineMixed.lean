module

public import SymPlGH.Evaluation.Odd.Record.LineRealized
public import SymPlGH.Decision.Spaces.Pair.NativeTuples

@[expose] public section

attribute [local simp] Function.swap

/-!
# The products of two expressions on a twisted line are actual up to scale (Section 44)

Section 44 (every expression on the full powers is a single actual supported map up to scale; in particular `u u^*`,
for the normalization of Section 43, is the restriction of an actual bimodule projection on the whole output word) and
Section 43.

As the column projection `U U^*` of one expression (`realProj_of_realized`), the product `U'^* U` of two expressions on
one line is read through the regular coordinates of the record, as the product of the record matrix of `U` with the
adjoint of that of `U'`:

* `BimCat.lineCoord_eq_mat_mul`, `BimCat.mat_adj_comp_lineCoord₂`: `u u'^† = U U'ᴴ` for the coordinate matrices `U`,
  `U'` of two maps from one line in a family expanding every element of the reference in its trace form;
* `openedRegCoord_dictionary₂`, `regCoord_dictionary₂`: **the transport to the opened carriers of `U'^* U` is the
  compression of the product of the regular coordinates of `U` with the adjoint of those of `U'`**;
* `ReadWords.exists_actual_of_extBase₂`: the product of two maps into words with projection letters vanishes or is
  actual up to scale when the product of their readings on the base words does or is;
* `realMixed_of_realized`: **the products of two expressions on one line vanish or are realized actual maps up to
  scale** (`TwistLines.RealMixed`) when the record matrices of the expressions are realized by members with no leg.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K} {M N : BimCat F}

/-- The coordinate matrix of a map from a line is its matrix times the trace pairing of the orthonormal basis with the
family. -/
theorem lineCoord_eq_mat_mul (u : lineObj F a ⟶ M) {ι' : Type*} (e : ι' → K) :
    lineCoord u e = mat u * Matrix.of fun j i => F.τ (F.b j * e i) := by
  ext m i
  rw [← lineCoord_b u, Matrix.mul_apply]
  have h := congrFun (left_mulVec_expand M (e i) (mat u *ᵥ unitVec F)) m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [lineCoord, Matrix.of_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- **The product of a map from a line with the adjoint of another in another orthonormal basis** of the reference:
`u u'^† = U U'ᴴ` for the coordinate matrices `U`, `U'` in a family `e` expanding every element in the trace form. -/
theorem mat_adj_comp_lineCoord₂ (u : lineObj F a ⟶ M) (u' : lineObj F a ⟶ N) {ι' : Type*} [Fintype ι'] (e : ι' → K)
    (span : ∀ x : K, ∑ i, F.τ (star (e i) * x) • e i = x) :
    mat (adj u' ≫ u) = lineCoord u e * (lineCoord u' e)ᴴ := by
  have hPP : (Matrix.of fun j i => F.τ (F.b j * e i)) * (Matrix.of fun j i => F.τ (F.b j * e i))ᴴ =
      (1 : Matrix (Fin F.k) (Fin F.k) ℂ) := by
    ext j j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have e1 : ∀ i, star (F.τ (F.b j' * e i)) = F.τ (star (e i) * F.b j') := fun i => by
      rw [← F.trace_star, star_mul, F.sa]
    simp only [e1]
    rw [← F.orthonormal j j']
    conv_rhs => rw [← span (F.b j')]
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  rw [mat_comp, mat_adj, lineCoord_eq_mat_mul u e, lineCoord_eq_mat_mul u' e, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (Matrix.of fun j i => F.τ (F.b j * e i))ᴴ, hPP, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {L₀ : Type} {read₀ : L₀ → BimCat F} {act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F)))}
  {L : Type} {B : L → BimCat F} {β : L → Word L₀}

/-- **The product of two maps into words with projection letters vanishes or is actual up to scale when the product
of their readings on the base words does or is** (Section 44): the actual maps of the words with projection letters
are the actual maps of their base words between the isometries into the base words. -/
theorem exists_actual_of_extBase₂ {j : ∀ a, B a ⟶ Words.real read₀ (β a)}
    (hj : ∀ a, j a ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (j a) = 𝟙 _)
    (hp : ∀ a, (InducedCategory.homMk ((BimCat.bimMonoidalDagger (F := F)).adjoint (j a) ≫ j a) :
      @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈ act₀.actual)
    {Lo : BimCat F} {y y' : Word (L ⊕ ProjLetter act₀)} {w w' : Word L₀}
    (hw : baseWord (Sum.elim β ProjLetter.base) y = w) (hw' : baseWord (Sum.elim β ProjLetter.base) y' = w')
    (u : Lo ⟶ Words.real (extRead act₀ B) y) (u' : Lo ⟶ Words.real (extRead act₀ B) y')
    (h : (InducedCategory.homMk (BimCat.adj (extBase j hw' u') ≫ extBase j hw u) :
        @Quiver.Hom (Words read₀) _ w' w) = 0 ∨
      ∃ c : ℂ, c ≠ 0 ∧ c • (InducedCategory.homMk (BimCat.adj (extBase j hw' u') ≫ extBase j hw u) :
        @Quiver.Hom (Words read₀) _ w' w) ∈ act₀.actual) :
    BimCat.adj u' ≫ u = 0 ∨ ∃ (A : @Quiver.Hom (Words (extRead act₀ B)) _ y' y) (c : ℂ),
      A ∈ (extAct B β j hj hp).actual ∧ BimCat.adj u' ≫ u = c • A.hom := by
  subst hw hw'
  have hU : extBase j rfl u = u ≫ extJ j y := by
    rw [extBase, eqToHom_refl, Category.comp_id]
  have hU' : extBase j rfl u' = u' ≫ extJ j y' := by
    rw [extBase, eqToHom_refl, Category.comp_id]
  have hJ : extJ j y ≫ BimCat.adj (extJ j y) = 𝟙 _ := extJ_iso hj y
  have hJ' : extJ j y' ≫ BimCat.adj (extJ j y') = 𝟙 _ := extJ_iso hj y'
  have key : BimCat.adj u' ≫ u =
      extJ j y' ≫ (BimCat.adj (u' ≫ extJ j y') ≫ u ≫ extJ j y) ≫ BimCat.adj (extJ j y) := by
    rw [Pair.BimWordRealization.adj_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hJ', hJ, Category.comp_id]
  rw [hU, hU'] at h
  rcases h with h0 | ⟨c, hc, hcf⟩
  · left
    have h0' : BimCat.adj (u' ≫ extJ j y') ≫ u ≫ extJ j y = 0 := congrArg InducedCategory.Hom.hom h0
    rw [key, h0', Limits.zero_comp, Limits.comp_zero]
  · right
    refine ⟨InducedCategory.homMk (extJ j y' ≫ (c • (BimCat.adj (u' ≫ extJ j y') ≫ u ≫ extJ j y)) ≫
      BimCat.adj (extJ j y)), c⁻¹, ⟨_, hcf, rfl⟩, ?_⟩
    change BimCat.adj u' ≫ u = c⁻¹ • (extJ j y' ≫ (c • (BimCat.adj (u' ≫ extJ j y') ≫ u ≫ extJ j y)) ≫
      BimCat.adj (extJ j y))
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact key

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- Reading back two products read through equivalences, the product of the first with the adjoint of the second is
the conjugate of the product of their second factors. -/
theorem reindex_reindex_symm_mul_conjTranspose₂ {m₁ m₁' n₁ m₂ m₂' n₂ k k' : Type} [Fintype n₁] [Fintype n₂]
    [Fintype k] [Fintype k'] (e₁ : m₁ ≃ m₂) (e₁' : m₁' ≃ m₂') (e₂ : n₁ ≃ n₂) (W : Matrix m₂ k ℂ)
    (C : Matrix k n₂ ℂ) (W' : Matrix m₂' k' ℂ) (C' : Matrix k' n₂ ℂ) :
    Matrix.reindex e₁ e₁' (Matrix.reindex e₁.symm e₂.symm (W * C) * (Matrix.reindex e₁'.symm e₂.symm (W' * C'))ᴴ) =
      W * (C * C'ᴴ) * W'ᴴ := by
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix]
  simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id, Matrix.conjTranspose_mul, Matrix.mul_assoc]

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim} {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  {S : SlotPlacementData D F (Rp := Rp)} (m : PlacementMatch S B)

/-- **The transport to the opened carriers of the product of a map from a line into the opened carrier of a word with
the adjoint of another is the compression of the product of their regular coordinates** (the points of the basis
columns expand the corner in its trace form). -/
theorem openedRegCoord_dictionary₂ (h_vv : V * Vᴴ = 1) (w w' : List (Fin D.letters))
    {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (U : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Fine.wordOpen R hV hp P pass (m.word w))
    (U' : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Fine.wordOpen R hV hp P pass (m.word w')) :
    ∃ hb : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (m.word w'))
        (Fine.wordData R hV hp P pass (m.word w))
        (m.reindex w' w (openedRegCoord m w U * (openedRegCoord m w' U')ᴴ)),
      BimCat.adj U' ≫ U = Fine.OpenedCarrierData.cmpHom _ hb := by
  have hmat : Fine.OpenedCarrierData.openedMat (BimCat.adj U' ≫ U) =
      openedCoord (m.word w) U * (openedCoord (m.word w') U')ᴴ :=
    BimCat.mat_adj_comp_lineCoord₂ U U' _ (Fine.cornerPoint_span R hV h_vv)
  have hre : m.reindex w' w (openedRegCoord m w U * (openedRegCoord m w' U')ᴴ) =
      (Fine.wordData R hV hp P pass (m.word w)).W * Fine.OpenedCarrierData.openedMat (BimCat.adj U' ≫ U) *
        (Fine.wordData R hV hp P pass (m.word w')).Wᴴ := by
    rw [hmat]
    exact reindex_reindex_symm_mul_conjTranspose₂ (n₁ := D.Reg × WordIdx D.letterDim []) _ _ (Equiv.prodPUnit D.Reg)
      _ _ _ _
  have hb : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (m.word w'))
      (Fine.wordData R hV hp P pass (m.word w))
      (m.reindex w' w (openedRegCoord m w U * (openedRegCoord m w' U')ᴴ)) := by
    rw [hre]
    exact Fine.OpenedCarrierData.isBimMat_uncompress _
  refine ⟨hb, ?_⟩
  apply BimCat.mat_injective
  refine Eq.trans ?_ (Fine.OpenedCarrierData.mat_cmpHom _ hb).symm
  rw [hre, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Fine.OpenedCarrierData.W_iso, Matrix.one_mul, Matrix.mul_assoc,
    Fine.OpenedCarrierData.W_iso, Matrix.mul_one]

/-- **The transport to the opened carriers of the product of a map from a line into the reading of a word with the
adjoint of another is the compression of the product of their regular coordinates.** -/
theorem regCoord_dictionary₂ (h_vv : V * Vᴴ = 1) (w w' : List (Fin D.letters))
    {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (u : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Words.real (Fine.letterRead R hV hp P pass) (m.word w))
    (u' : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Words.real (Fine.letterRead R hV hp P pass) (m.word w')) :
    ∃ hb : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (m.word w'))
        (Fine.wordData R hV hp P pass (m.word w)) (m.reindex w' w (regCoord m w u * (regCoord m w' u')ᴴ)),
      Fine.wordTransport R hV hp P pass (BimCat.adj u' ≫ u) = Fine.OpenedCarrierData.cmpHom _ hb := by
  obtain ⟨hb, h⟩ := openedRegCoord_dictionary₂ m h_vv w w' (u ≫ (Fine.wordIso R hV hp P pass (m.word w)).hom)
    (u' ≫ (Fine.wordIso R hV hp P pass (m.word w')).hom)
  refine ⟨hb, ?_⟩
  rw [← h, Fine.wordTransport, Pair.BimWordRealization.adj_comp, Fine.adj_wordIso]
  simp only [Category.assoc]

variable {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (Tl : Pair.TwistLines (Dc.ext rl h₀) (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)))
  (recLetter : Bool → Fin D.letters)
  (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))
  {mm : ℕ} {ll : Fin mm → Tl.Gl} {lw : Fin mm → List Bool}
  {lst : ∀ i, BimCat.lineObj (Fine.cornerRefFrobenius hV) (Tl.aut (ll i)) ⟶
    (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj (lw i))}

/-- **The products of two expressions on one line vanish or are actual up to scale when the record matrices of the
expressions are realized** (Section 44: every expression on the full powers is a single actual supported map up to
scale): the hypothesis `RealMixed` of the table, from the realization of the product of the record matrix of one
expression with the adjoint of that of the other, the bridge to the actual maps of the frame bank
(`PlacementMatch.actual_of_realized`) and the isometries of the words into their base words. -/
theorem realMixed_of_realized (h_vv : V * Vᴴ = 1) (hadj : Rp.AdjointClosed)
    (hR : ∀ (g : Tl.Gl) (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g),
      S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter e.wd)))
        (recM m Tl recLetter hletter e)) :
    Tl.RealMixed (m := mm) (ll := ll) (lw := lw) (lst := lst) := by
  intro g e e'
  have hobtain := regCoord_dictionary₂ m h_vv (recWord recLetter e.wd) (recWord recLetter e'.wd)
    (exprBase m Tl recLetter hletter e) (exprBase m Tl recLetter hletter e')
  obtain ⟨hb, hdict⟩ := hobtain
  have hT := ((hR g e').adjoint sort S R hadj).comp sort S R (hR g e)
  have hf := m.actual_of_realized R hV hp pass hT hb
    (InducedCategory.homMk (BimCat.adj (exprBase m Tl recLetter hletter e') ≫ exprBase m Tl recLetter hletter e))
    hdict
  have hx := ReadWords.exists_actual_of_extBase₂ (fun a => (rl a).iso) (fun a => (rl a).proj)
    (baseWord_ext m rl h₀ recLetter hletter e.wd) (baseWord_ext m rl h₀ recLetter hletter e'.wd) e.ev e'.ev hf
  exact hx

end SymPlGH.Evaluation.Odd.Record
