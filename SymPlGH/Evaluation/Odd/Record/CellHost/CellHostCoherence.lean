module

public import SymPlGH.Evaluation.Odd.Record.RealizedStructural
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.TransportUnbend
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The associativity, right unit and Frobenius laws of the realized host of the cell (Lemma 15.17)

Lemma 15.17 (a code is realized in the opened word of the letters of its realization, special
dagger Frobenius by flattening), Lemmas 13.19, 13.25, 15.16 and 15.17.

In the words of the wire the comparisons of the realization words of `U (V W)` with `(U V) W` and of `U` with `U 𝟙`
through the append isomorphisms transport to the matrices of the bijections of the coordinates of the base words
(`cellTransportE_assocWordIso`, `cellTransportE_unitWordIso`). The coordinates of a juxtaposed record word of the cell,
read on the base word of the juxtaposed list through the comparison of the coordinates, are the coordinates of the
record word of the juxtaposed list (`appendIdx_wireEquiv`). Hence the realization of a map after the inverse associator
or the inverse right unitor is the realization of the map along the identification of the record words
(`realNatAt_associator_inv`, `realNatAt_rightUnitor_inv`), and the opened tensor product of realizations in
coordinates transported along identifications of words is the realization of the tensor product
(`otensor_realNatAt_cast`). With the laws of the code over the alphabet the realized host of a code on a word has a
right unit on the range of its projection (`cellHost_mul_unit`), is associative (`cellHost_assoc`) and satisfies the
Frobenius law (`cellHost_frobenius`), each along the identification of the juxtaposed record words.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### The coordinates of words juxtaposed in two ways -/

section JuxtaposedCoords

variable {n : ℕ} {dim : Fin n → ℕ}

/-- **The coordinates of `x (y w)` and `(x y) w` read through bijections of the coordinates of juxtaposed words**: the
reassociation of the coordinates of the parts. -/
theorem appendEquiv_assoc_coords {x y w : List (Fin n)} {A B Cc AB BC ABC ABC' : Type} (eA : WordIdx dim x ≃ A)
    (eB : WordIdx dim y ≃ B) (eC : WordIdx dim w ≃ Cc) (wAB : AB ≃ A × B) (wBC : BC ≃ B × Cc) (wA : ABC ≃ A × BC)
    (wC : ABC' ≃ AB × Cc) :
    (((appendEquiv dim x (y ++ w)).trans (eA.prodCongr (((appendEquiv dim y w).trans (eB.prodCongr eC)).trans
        wBC.symm))).trans wA.symm).trans (wA.trans (((Equiv.refl A).prodCongr wBC).trans
          ((Equiv.prodAssoc A B Cc).symm.trans ((wAB.symm.prodCongr (Equiv.refl Cc)).trans wC.symm)))) =
      (Equiv.cast (congrArg (WordIdx dim) (List.append_assoc x y w).symm)).trans
        (((appendEquiv dim (x ++ y) w).trans ((((appendEquiv dim x y).trans (eA.prodCongr eB)).trans
          wAB.symm).prodCongr eC)).trans wC.symm) := by
  refine Equiv.ext fun z => ?_
  simp only [Equiv.trans_apply, Equiv.cast_apply, appendEquiv_append_assoc, Equiv.prodCongr_apply, Prod.map,
    Equiv.apply_symm_apply, Equiv.prodAssoc_symm_apply, Equiv.coe_refl, id]

/-- **The coordinates of `x` and `x 𝟙` read through bijections of the coordinates of juxtaposed words.** -/
theorem appendEquiv_nil_coords {x : List (Fin n)} {A AN : Type} (eA : WordIdx dim x ≃ A) (e₀ : WordIdx dim [] ≃ Unit)
    (wN : AN ≃ A × Unit) :
    eA.trans ((Equiv.prodPUnit A).symm.trans wN.symm) =
      (Equiv.cast (congrArg (WordIdx dim) (List.append_nil x).symm)).trans
        (((appendEquiv dim x []).trans (eA.prodCongr e₀)).trans wN.symm) := by
  refine Equiv.ext fun z => ?_
  simp only [Equiv.trans_apply, Equiv.cast_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodPUnit_symm_apply]
  rw [appendEquiv_append_nil]

end JuxtaposedCoords

/-! ### Chains of matrices of bijections beside the reference -/

section BijectionChains

variable {K A P Q PQ APQ AP APQ' : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype P]
  [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype PQ] [DecidableEq PQ] [Fintype APQ] [DecidableEq APQ]
  [Fintype AP] [DecidableEq AP] [Fintype APQ'] [DecidableEq APQ']

/-- **The comparison of `a (b c)` with `(a b) c` through matrices of bijections**: the comparisons of the juxtaposed
coordinates, the left tensor rule through a unitary passage and the inverse reassociation compose to the matrix of the
composite bijection. -/
theorem one_kronecker_assoc_chain (c : Matrix (A × K) (K × A) ℂ) (hc : cᴴ * c = 1) (e₁ : APQ ≃ A × PQ)
    (e₂ : PQ ≃ P × Q) (e₄ : AP ≃ A × P) (e₅ : APQ' ≃ AP × Q)
    {M₁ : Matrix (K × (A × PQ)) (K × APQ) ℂ} {M₂ : Matrix (K × (A × (P × Q))) (K × (A × PQ)) ℂ}
    {M₃ : Matrix (K × ((A × P) × Q)) (K × (A × (P × Q))) ℂ} {M₄ : Matrix (K × (AP × Q)) (K × ((A × P) × Q)) ℂ}
    {M₅ : Matrix (K × APQ') (K × (AP × Q)) ℂ} (h₁ : M₁ = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv e₁)
    (h₂ : M₂ = ltensorMat c ((1 : Matrix K K ℂ) ⊗ₖ ofEquiv e₂))
    (h₃ : M₃ = ((1 : Matrix K K ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat A P Q)ᴴ)ᴴ)
    (h₄ : M₄ = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv (e₄.symm.prodCongr (Equiv.refl Q)))
    (h₅ : M₅ = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv e₅.symm) :
    M₅ * M₄ * M₃ * M₂ * M₁ = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv (e₁.trans (((Equiv.refl _).prodCongr e₂).trans
      ((Equiv.prodAssoc _ _ _).symm.trans ((e₄.symm.prodCongr (Equiv.refl _)).trans e₅.symm)))) := by
  subst h₁ h₂ h₃ h₄ h₅
  rw [Matrix.mul_assoc _ _ (ltensorMat _ _), assoc_ltensorMat_ofEquiv c hc e₂]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, ofEquiv_trans]
  rfl

/-- **The comparison of `a` with `a 𝟙` through matrices of bijections.** -/
theorem one_kronecker_unit_chain (e : AP ≃ A × Unit) {M₁ : Matrix (K × (A × Unit)) (K × A) ℂ}
    {M₂ : Matrix (K × AP) (K × (A × Unit)) ℂ}
    (h₁ : M₁ = ((1 : Matrix K K ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat A)ᴴ)
    (h₂ : M₂ = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv e.symm) :
    M₂ * M₁ = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv ((Equiv.prodPUnit A).symm.trans e.symm) := by
  subst h₁ h₂
  rw [conjTranspose_kronecker, conjTranspose_one, Fine.conjTranspose_rightUnitorMat, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, ofEquiv_trans]

end BijectionChains

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L}

/-- Composing `g` with a map cast along its target is composing the cast of `g` with the map. -/
theorem ocomp_ocast_target_rfl (laws : Rr.Laws) {u v v' w : List (Fin Rr.letters)} (hv : v = v') (g : Rr.OMap v' w)
    (f : Rr.OMap u v) : ocomp laws g (ocast Rr rfl hv f) = ocomp laws (ocast Rr hv.symm rfl g) f := by
  subst hv
  rfl

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

/-! ### The comparisons of the realization words in the wire -/

section WordIsos

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.RngY Notation.EWY Notation.BWY Notation.YB Notation.PcY Notation.JCY_2 Notation.ExtCY_2
  Notation.WAY Notation.crWord Notation.crLetter


set_option maxHeartbeats 240000 in
/-- **The inverse right unitor of a word with a unitary isometry transports to the adjoint of the unit map.** -/
theorem cellTransportE_rightUnitor_inv {u : EWY} (hu : (JCY) u) :
    cellTransportE Y (ρ_ u).inv = ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
      CodeFamily.Carrier.rightUnitorMat (Fine.wordTy (YB) ((BWY) u)))ᴴ := by
  have e1 := extHom_id_of_coiso (fun a => ((RngY) a).j) (u := u ⊗ 𝟙_ (EWY)) (hu.tensor _ (extCoiso_empty _))
  have e := extHom_rightUnitor_inv_comp (fun a => ((RngY) a).j) (𝟙 (u ⊗ 𝟙_ (EWY)))
  rw [Category.comp_id, e1] at e
  erw [Category.comp_id] at e
  unfold cellTransportE
  rw [e]
  exact Fine.mat_wordTransport_rightUnitor_inv Y.O.res (PcY) _ ((BWY) u)

/-- **The right whiskering by a word with a unitary isometry transports to the right tensor rule.** -/
theorem cellTransportE_whiskerRight {X u v : EWY} (hX : (JCY) X) (φ : u ⟶ v) :
    cellTransportE Y (φ ▷ X) = Fine.rtensor ((BWY) X) (cellTransportE Y φ) := by
  rw [← MonoidalCategory.tensorHom_id, cellTransportE_tensorHom, cellTransportE_id_of_coiso Y hX, ltensor_one_cell,
    Matrix.one_mul]

/-- The right tensor rule of the identity beside the matrix of a bijection. -/
theorem rtensor_one_kronecker_ofEquiv {u v : Word (ShoreCharged ⊕ Bool)} (w : Word (ShoreCharged ⊕ Bool))
    (e : Fine.wordTy (YB) u ≃ Fine.wordTy (YB) v) :
    Fine.rtensor w ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv e) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (e.prodCongr (Equiv.refl (Fine.wordTy (YB) w))) := by
  show rtensorMat _ _ = _
  rw [rtensorMat_one_kron, ← ofEquiv_prod, ofEquiv_refl]

/-- **The comparison of the realization words of `U (V W)` and `(U V) W`** in the words of the wire transports to the
matrix of the bijection of the coordinates of the base words: the comparisons of the juxtaposed words and the
reassociation of the pairs of coordinates. -/
theorem cellTransportE_assocWordIso (a b c : List Bool) :
    cellTransportE Y (Detectors.Alpha.Realized.assocWordIso (D := ExtCY) a b c) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (((WAY) a (b ++ c)).trans
        (((Equiv.refl _).prodCongr ((WAY) b c)).trans ((Equiv.prodAssoc _ _ _).symm.trans
          ((((WAY) a b).symm.prodCongr (Equiv.refl _)).trans ((WAY) (a ++ b) c).symm)))) := by
  have h2 : cellTransportE Y ((ExtCY).wordObj a ◁ ((ExtCY).appendIso b c).hom) =
      ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((BWY) ((ExtCY).wordObj a))) Y.O.sort Y.O.res.ι)
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((WAY) b c)) :=
    (cellTransportE_whiskerLeft Y (crWord a) _).trans ((congrArg (Fine.ltensor Y.O.res (PcY) _)
      (cellTransportE_appendIso_hom Y b c)).trans (ltensor_eq_ltensorMat Y _ _))
  have h4 : cellTransportE Y (((ExtCY).appendIso a b).inv ▷ (ExtCY).wordObj c) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (((WAY) a b).symm.prodCongr (Equiv.refl _)) :=
    (cellTransportE_whiskerRight Y (crWord c) _).trans ((congrArg (Fine.rtensor _)
      (cellTransportE_appendIso_inv Y a b)).trans (rtensor_one_kronecker_ofEquiv Y _ _))
  have c1 := cellTransportE_comp Y ((ExtCY).appendIso a (b ++ c)).hom
    (((ExtCY).wordObj a ◁ ((ExtCY).appendIso b c).hom) ≫ (α_ _ _ _).inv ≫
      (((ExtCY).appendIso a b).inv ▷ (ExtCY).wordObj c) ≫ ((ExtCY).appendIso (a ++ b) c).inv)
  have c2 := cellTransportE_comp Y ((ExtCY).wordObj a ◁ ((ExtCY).appendIso b c).hom)
    ((α_ _ _ _).inv ≫ (((ExtCY).appendIso a b).inv ▷ (ExtCY).wordObj c) ≫ ((ExtCY).appendIso (a ++ b) c).inv)
  have c3 := cellTransportE_comp Y (α_ ((ExtCY).wordObj a) ((ExtCY).wordObj b) ((ExtCY).wordObj c)).inv
    ((((ExtCY).appendIso a b).inv ▷ (ExtCY).wordObj c) ≫ ((ExtCY).appendIso (a ++ b) c).inv)
  have c4 := cellTransportE_comp Y (((ExtCY).appendIso a b).inv ▷ (ExtCY).wordObj c)
    ((ExtCY).appendIso (a ++ b) c).inv
  exact c1.trans ((congrArg (· * _) (c2.trans (congrArg (· * _) (c3.trans (congrArg (· * _) c4))))).trans
    (one_kronecker_assoc_chain _ (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) ((BWY) ((ExtCY).wordObj a)))).1
      _ _ _ _ (cellTransportE_appendIso_hom Y a (b ++ c)) h2
      (cellTransportE_associator_inv Y (crWord a) (crWord b) (crWord c)) h4
      (cellTransportE_appendIso_inv Y (a ++ b) c)))

/-- **The comparison of the realization words of `U` and `U 𝟙`** in the words of the wire transports to the matrix of
the bijection of the coordinates of the base words. -/
theorem cellTransportE_unitWordIso (a : List Bool) :
    cellTransportE Y (Detectors.Alpha.Realized.unitWordIso (D := ExtCY) a) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((Equiv.prodPUnit _).symm.trans ((WAY) a []).symm) := by
  exact (cellTransportE_comp Y (ρ_ ((ExtCY).wordObj a)).inv ((ExtCY).appendIso a []).inv).trans
    (one_kronecker_unit_chain _ (cellTransportE_rightUnitor_inv Y (crWord a)) (cellTransportE_appendIso_inv Y a []))

end WordIsos

section Realize

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY_2
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw

/-! ### The coordinates of juxtaposed record words of the cell -/

/-- The coordinates of the record word of a list starting with the wire: the coordinates of the letter and of the rest
of the list. -/
theorem wireEquiv_cons_false (l : List Bool) (i : Fin ((Rn).letterDim (cw false)))
    (w : WordIdx (Rn).letterDim (l.map (cw))) :
    wireEquiv Y N R' X E (false :: l) ((i, w) : WordIdx (Rn).letterDim ((false :: l).map (cw))) =
      ((X.cellWireCoord R' E false i, wireEquiv Y N R' X E l w) : Fine.wordTy (YB) (wireBase Y (false :: l))) :=
  cast_prod_mk_snd _ _ _ _

/-- The coordinates of the record word of a list starting with the dual wire: the coordinates of the letter and of the
rest of the list. -/
theorem wireEquiv_cons_true (l : List Bool) (i : Fin ((Rn).letterDim (cw true)))
    (w : WordIdx (Rn).letterDim (l.map (cw))) :
    wireEquiv Y N R' X E (true :: l) ((i, w) : WordIdx (Rn).letterDim ((true :: l).map (cw))) =
      ((X.cellWireCoord R' E true i, wireEquiv Y N R' X E l w) : Fine.wordTy (YB) (wireBase Y (true :: l))) :=
  cast_prod_mk_snd _ _ _ _

set_option maxHeartbeats 240000 in
/-- **The coordinates of a juxtaposed record word of the cell** (Lemma 13.19): read on the base word of the juxtaposed
list through the comparison of the coordinates, they are the coordinates of the record word of the juxtaposed list. -/
theorem appendIdx_wireEquiv : ∀ l l' : List Bool,
    (RecordDatum.appendIdx (wireEquiv Y N R' X E l) (wireEquiv Y N R' X E l')).trans ((WAY) l l').symm =
      (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (List.map_append (f := cw) (l₁ := l) (l₂ := l')).symm)).trans
        (wireEquiv Y N R' X E (l ++ l'))
  | [], _ => Equiv.ext fun _ => rfl
  | b :: l, l' => Equiv.ext fun z => by
    obtain ⟨i, z⟩ := z
    have ih := Equiv.congr_fun (appendIdx_wireEquiv l l') z
    have hc : cast (congrArg (WordIdx (Rn).letterDim) (List.map_append (f := cw) (l₁ := b :: l) (l₂ := l')).symm)
        ((i, z) : WordIdx (Rn).letterDim ((b :: l).map (cw) ++ l'.map (cw))) =
        ((i, cast (congrArg (WordIdx (Rn).letterDim) (List.map_append (f := cw) (l₁ := l) (l₂ := l')).symm) z) :
          WordIdx (Rn).letterDim ((b :: (l ++ l')).map (cw))) :=
      cast_prod_mk_snd _ _ _ _
    simp only [Equiv.trans_apply, Equiv.cast_apply] at ih ⊢
    rw [hc]
    cases b
    · show ((WAY) (false :: l) l').symm (wireEquiv Y N R' X E (false :: l) (i, _),
          wireEquiv Y N R' X E l' _) = wireEquiv Y N R' X E (false :: (l ++ l')) (i, _)
      exact (congrArg (fun x => ((WAY) (false :: l) l').symm (x, wireEquiv Y N R' X E l' _))
        (wireEquiv_cons_false Y N R' X E l i _)).trans ((congrArg (Prod.mk _) ih).trans
          (wireEquiv_cons_false Y N R' X E (l ++ l') i _).symm)
    · show ((WAY) (true :: l) l').symm (wireEquiv Y N R' X E (true :: l) (i, _),
          wireEquiv Y N R' X E l' _) = wireEquiv Y N R' X E (true :: (l ++ l')) (i, _)
      exact (congrArg (fun x => ((WAY) (true :: l) l').symm (x, wireEquiv Y N R' X E l' _))
        (wireEquiv_cons_true Y N R' X E l i _)).trans ((congrArg (Prod.mk _) ih).trans
          (wireEquiv_cons_true Y N R' X E (l ++ l') i _).symm)

/-! ### The realization along identifications of words -/

/-- **The realization along an identification of record words** is the realization in the transported
coordinates. -/
theorem ocast_realNatAt {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual)
    {x y x' y' : List (Fin (Rn).letters)} (hx : x = x') (hy : y = y')
    (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    RecordDatum.ocast (Rn) hx hy (realNatAt Y N R' X E hK hO g hg ex ey) =
      realNatAt Y N R' X E hK hO g hg ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans ex)
        ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy.symm)).trans ey) :=
  RecordDatum.ocast_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO)
    hx hy ex ey _

/-- **The opened tensor product of realizations in coordinates transported along identifications of words** is the
realization of the tensor product in the coordinates of the juxtaposed words. -/
theorem otensor_realNatAt_cast {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {h : U' ⟶ W'}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) {x y x' y' : List (Fin (Rn).letters)}
    {ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U)}
    {ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)}
    {ex' : WordIdx (Rn).letterDim x' ≃ Fine.wordTy (YB) ((CBaseY) U')}
    {ey' : WordIdx (Rn).letterDim y' ≃ Fine.wordTy (YB) ((CBaseY) W')}
    (hx : x = cellWord Y N R' X E U) (hy : y = cellWord Y N R' X E W) (hx' : x' = cellWord Y N R' X E U')
    (hy' : y' = cellWord Y N R' X E W')
    (hex : ex = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx)).trans (cellWordEquiv Y N R' X E U))
    (hey : ey = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy)).trans (cellWordEquiv Y N R' X E W))
    (hex' : ex' = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx')).trans (cellWordEquiv Y N R' X E U'))
    (hey' : ey' = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy')).trans (cellWordEquiv Y N R' X E W')) :
    RecordDatum.otensor (RLaws) (realNatAt Y N R' X E hK hO g hg ex ey) (realNatAt Y N R' X E hK hO h hh ex' ey') =
      realNatAt Y N R' X E hK hO (g ⊗ₘ h) (actual_tensorHom_cell Y hg hh)
        ((RecordDatum.appendIdx ex ex').trans ((WAY) ((AlphY).rword U) ((AlphY).rword U')).symm)
        ((RecordDatum.appendIdx ey ey').trans ((WAY) ((AlphY).rword W) ((AlphY).rword W')).symm) := by
  subst hx hy hx' hy' hex hey hex' hey'
  exact otensor_realNat_eq_realNatAt Y N R' X E hK hO hg hh

/-- The coordinates of the juxtaposed record words of two words, read on the base word of the tensor product, are the
coordinates of the record word of the tensor product transported along the identification of the record words. -/
theorem appendIdx_cellWordEquiv (U U' : Detectors.Alpha.AWords (LObjY)) :
    (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U')).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword U')).symm =
      (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (List.map_append (f := cw) (l₁ := (AlphY).rword U)
        (l₂ := (AlphY).rword U')).symm)).trans (cellWordEquiv Y N R' X E (U ⊗ U')) :=
  appendIdx_wireEquiv Y N R' X E _ _

/-! ### The realization after the inverse associator and the inverse right unitor -/

/-- **The realization of a map whose realization is a comparison of words followed by the realization of another
map**, when the comparison transports to the matrix of a bijection, is the realization of the other map in the
coordinates moved by the bijection. -/
theorem realNatAt_comp_wordIso {U U' W : Detectors.Alpha.AWords (LObjY)} {g : U' ⟶ W} {g' : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (hg' : g'.hom ∈ (EActY).actual)
    (Ψ : (ExtCY).wordObj ((AlphY).rword U) ⟶ (ExtCY).wordObj ((AlphY).rword U'))
    (hr : (AlphY).realize g'.hom = Ψ ≫ (AlphY).realize g.hom)
    (τ : Fine.wordTy (YB) ((CBaseY) U) ≃ Fine.wordTy (YB) ((CBaseY) U'))
    (hΨ : cellTransportE Y Ψ = (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv τ) {x z : List (Fin (Rn).letters)}
    (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ez : WordIdx (Rn).letterDim z ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    realNatAt Y N R' X E hK hO g' hg' ex ez = realNatAt Y N R' X E hK hO g hg (ex.trans τ) ez := by
  have hCT : (CTY) g' = (CTY) g * ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv τ) :=
    (congrArg (cellTransportE Y) hr).trans ((cellTransportE_comp Y Ψ _).trans
      (congrArg (cellTransportE Y ((AlphY).realize g.hom) * ·) hΨ))
  have hf' : MatOverL X.L ((CTY) g * ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv τ)) :=
    hCT ▸ realNat_overL Y N R' X hO hg'
  exact (RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) rfl rfl hCT _ hf').trans
    (RecordDatum.recordWordRealizeAtL_mul_ofEquiv (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) _ _ _ (realNat_overL Y N R' X hO hg) hf')

/-- **The realization of a map after the inverse associator** is the realization of the map along the identification
of the juxtaposed record words, in the coordinates of the juxtaposed words. -/
theorem realNatAt_associator_inv {U V W Z : Detectors.Alpha.AWords (LObjY)} {g : (U ⊗ V) ⊗ W ⟶ Z}
    (hg : g.hom ∈ (EActY).actual) (hg' : ((α_ U V W).inv ≫ g).hom ∈ (EActY).actual) {z : List (Fin (Rn).letters)}
    (ez : WordIdx (Rn).letterDim z ≃ Fine.wordTy (YB) ((CBaseY) Z)) :
    realNatAt Y N R' X E hK hO ((α_ U V W).inv ≫ g) hg'
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
          ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E V) (cellWordEquiv Y N R' X E W)).trans
            ((WAY) ((AlphY).rword V) ((AlphY).rword W)).symm)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword V ++ (AlphY).rword W)).symm) ez =
      RecordDatum.ocast (Rn) (List.append_assoc _ _ _) rfl (realNatAt Y N R' X E hK hO g hg
        ((RecordDatum.appendIdx ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
            (cellWordEquiv Y N R' X E V)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword V)).symm)
          (cellWordEquiv Y N R' X E W)).trans ((WAY) ((AlphY).rword U ++ (AlphY).rword V) ((AlphY).rword W)).symm)
        ez) :=
  (realNatAt_comp_wordIso Y N R' X E hK hO hg hg'
    (Detectors.Alpha.Realized.assocWordIso (D := ExtCY) ((AlphY).rword U) ((AlphY).rword V) ((AlphY).rword W))
    (Detectors.Alpha.Realized.realize_associator_inv_comp (AlphY) g.hom) _ (cellTransportE_assocWordIso Y _ _ _)
    _ ez).trans
    ((RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) (appendEquiv_assoc_coords _ _ _ _ _ _ _) rfl rfl _ _).trans
      (ocast_realNatAt Y N R' X E hK hO g hg (List.append_assoc _ _ _) rfl _ ez).symm)

/-- **The realization of a map after the inverse right unitor** is the realization of the map along the identification
of the record word juxtaposed with the empty word. -/
theorem realNatAt_rightUnitor_inv {U Z : Detectors.Alpha.AWords (LObjY)} {g : U ⊗ 𝟙_ _ ⟶ Z}
    (hg : g.hom ∈ (EActY).actual) (hg' : ((ρ_ U).inv ≫ g).hom ∈ (EActY).actual) {z : List (Fin (Rn).letters)}
    (ez : WordIdx (Rn).letterDim z ≃ Fine.wordTy (YB) ((CBaseY) Z)) :
    RecordDatum.ocast (Rn) (List.append_nil (cellWord Y N R' X E U)) rfl (realNatAt Y N R' X E hK hO g hg
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E (𝟙_ _))).trans
          ((WAY) ((AlphY).rword U) []).symm) ez) =
      realNatAt Y N R' X E hK hO ((ρ_ U).inv ≫ g) hg' (cellWordEquiv Y N R' X E U) ez :=
  ((ocast_realNatAt Y N R' X E hK hO g hg (List.append_nil _) rfl _ ez).trans
    (RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) (appendEquiv_nil_coords _ _ _).symm rfl rfl _ _)).trans
    (realNatAt_comp_wordIso Y N R' X E hK hO hg hg'
      (Detectors.Alpha.Realized.unitWordIso (D := ExtCY) ((AlphY).rword U))
      (Detectors.Alpha.Realized.realize_rightUnitor_inv_comp (AlphY) g.hom) _ (cellTransportE_unitWordIso Y _)
      _ ez).symm

/-! ### The laws of the realized host -/

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- The product of the realized host is the scale `a` times the realization of the unscaled product. -/
theorem cellHostMul_eq : cellHostMul Y N R' X E hK hO K =
    X.ι K.a_field.choose • realNatAt Y N R' X E hK hO mu (CellWordCode.hmu K)
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U) :=
  rfl

/-- **The realized product after the realized projection beside the realized product**, in the coordinates of the
juxtaposed record words. -/
theorem otensor_cellHostMul_cellHostE :
    RecordDatum.otensor (RLaws) (cellHostMul Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K) =
      X.ι K.a_field.choose • realNatAt Y N R' X E hK hO (mu ⊗ₘ e)
        (actual_tensorHom_cell Y (CellWordCode.hmu K) (CellWordCode.he K))
        ((RecordDatum.appendIdx ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
            (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
          (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U ++ (AlphY).rword U) ((AlphY).rword U)).symm)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) :=
  (otensor_smul_left (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·)
    (otensor_realNatAt_cast Y N R' X E hK hO (CellWordCode.hmu K) (CellWordCode.he K)
      List.map_append.symm rfl rfl rfl (appendIdx_cellWordEquiv Y N R' X E U U)
      (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)))

/-- **The realized projection beside a realization in coordinates transported along identifications of words**, in the
coordinates of the juxtaposed record words. -/
theorem otensor_cellHostE_realNatAt {V W : Detectors.Alpha.AWords (LObjY)} {f : V ⟶ W}
    (hf : f.hom ∈ (EActY).actual) {x' y' : List (Fin (Rn).letters)}
    {ex' : WordIdx (Rn).letterDim x' ≃ Fine.wordTy (YB) ((CBaseY) V)}
    {ey' : WordIdx (Rn).letterDim y' ≃ Fine.wordTy (YB) ((CBaseY) W)}
    (hx' : x' = cellWord Y N R' X E V) (hy' : y' = cellWord Y N R' X E W)
    (hex' : ex' = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx')).trans (cellWordEquiv Y N R' X E V))
    (hey' : ey' = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy')).trans (cellWordEquiv Y N R' X E W)) :
    RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (realNatAt Y N R' X E hK hO f hf ex' ey') =
      realNatAt Y N R' X E hK hO (e ⊗ₘ f) (actual_tensorHom_cell Y (CellWordCode.he K) hf)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ex').trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword V)).symm)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ey').trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword W)).symm) :=
  otensor_realNatAt_cast Y N R' X E hK hO (CellWordCode.he K) hf rfl rfl hx' hy'
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) hex' hey'

/-- **The unit of the realized host is a right unit**, on the range of the projection: `m (e ⊗ u) = e`, along the
identification of the host word juxtaposed with the empty word. -/
theorem cellHost_mul_unit :
    RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO K)
        (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostUnit Y N R' X E hK hO K)) =
      RecordDatum.ocast (Rn) (List.append_nil _).symm rfl (cellHostE Y N R' X E hK hO K) := by
  have hg' : ((ρ_ U).inv ≫ (e ⊗ₘ u) ≫ mu).hom ∈ (EActY).actual :=
    (congrArg (fun f => f.hom ∈ (EActY).actual) (CellWordCode.mul_unit K)).mpr (CellWordCode.he K)
  have h1 : RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostUnit Y N R' X E hK hO K) =
      X.ι K.b_field.choose • realNatAt Y N R' X E hK hO (e ⊗ₘ u)
        (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.hu K))
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E (𝟙_ _))).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword (𝟙_ _))).symm)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) :=
    (otensor_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.b_field.choose • ·)
      (otensor_realNat_eq_realNatAt Y N R' X E hK hO (CellWordCode.he K) (CellWordCode.hu K)))
  have h2 := (ocomp_realNatAt Y N R' X E hK hO (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.hu K))
      (CellWordCode.hmu K) ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E (𝟙_ _))).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword (𝟙_ _))).symm)
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U))
  have h3 := realNatAt_rightUnitor_inv Y N R' X E hK hO
    ((EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.hu K)) (CellWordCode.hmu K)) hg'
    (cellWordEquiv Y N R' X E U)
  have h4 : realNatAt Y N R' X E hK hO ((ρ_ U).inv ≫ (e ⊗ₘ u) ≫ mu) hg' (cellWordEquiv Y N R' X E U)
      (cellWordEquiv Y N R' X E U) = cellHostE Y N R' X E hK hO K :=
    realNatAt_congr Y N R' X E hK hO (CellWordCode.mul_unit K) hg' (CellWordCode.he K) _ _
  refine (congrArg (RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO K)) h1).trans ?_
  refine ((ocomp_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.b_field.choose • ·)
    ((ocomp_smul_left (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·) h2)))).trans ?_
  exact ((smul_smul _ _ _).trans ((congrArg (· • _) ((mul_comm _ _).trans (cellHost_ab Y N R' X K))).trans
    (one_smul _ _))).trans ((RecordDatum.ocast_ocast_symm (List.append_nil _).symm rfl _).symm.trans
      (congrArg (RecordDatum.ocast (Rn) _ _) (h3.trans h4)))

/-- **The realized host is associative**: `m (m ⊗ e) = m (e ⊗ m)` along the reassociation of the juxtaposed host
words. -/
theorem cellHost_assoc :
    RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO K)
        (RecordDatum.otensor (RLaws) (cellHostMul Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K)) =
      RecordDatum.ocast (Rn) (List.append_assoc _ _ _).symm rfl
        (RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO K)
          (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K))) := by
  have hG : ((e ⊗ₘ mu) ≫ mu).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.hmu K)) (CellWordCode.hmu K)
  have hL : ((mu ⊗ₘ e) ≫ mu).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.hmu K) (CellWordCode.he K)) (CellWordCode.hmu K)
  have hαG : ((α_ U U U).hom ≫ (e ⊗ₘ mu) ≫ mu).hom ∈ (EActY).actual :=
    (congrArg (fun f => f.hom ∈ (EActY).actual) (CellWordCode.mul_assoc K)).mp hL
  have hαG' : ((α_ U U U).inv ≫ (α_ U U U).hom ≫ (e ⊗ₘ mu) ≫ mu).hom ∈ (EActY).actual :=
    (congrArg (fun f => f.hom ∈ (EActY).actual) (Iso.inv_hom_id_assoc (α_ U U U) ((e ⊗ₘ mu) ≫ mu))).mpr hG
  have hTR : RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K) =
      X.ι K.a_field.choose • realNatAt Y N R' X E hK hO (e ⊗ₘ mu)
        (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.hmu K))
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
            (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U ++ (AlphY).rword U)).symm)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) :=
    (otensor_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·)
      (otensor_cellHostE_realNatAt Y N R' X E hK hO K (CellWordCode.hmu K) List.map_append.symm rfl
        (appendIdx_cellWordEquiv Y N R' X E U U) (Equiv.ext fun _ => rfl)))
  have hR := ocomp_realNatAt Y N R' X E hK hO (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.hmu K))
    (CellWordCode.hmu K)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
        (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U ++ (AlphY).rword U)).symm)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U)
  have hLc := ocomp_realNatAt Y N R' X E hK hO (actual_tensorHom_cell Y (CellWordCode.hmu K) (CellWordCode.he K))
    (CellWordCode.hmu K) ((RecordDatum.appendIdx ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
        (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
      (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U ++ (AlphY).rword U) ((AlphY).rword U)).symm)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U)
  have hA := realNatAt_associator_inv Y N R' X E hK hO hαG hαG' (cellWordEquiv Y N R' X E U)
  have hB : realNatAt Y N R' X E hK hO ((α_ U U U).inv ≫ (α_ U U U).hom ≫ (e ⊗ₘ mu) ≫ mu) hαG'
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
          (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword U ++ (AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U) =
      realNatAt Y N R' X E hK hO ((e ⊗ₘ mu) ≫ mu) hG
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
          (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword U ++ (AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U) :=
    realNatAt_congr Y N R' X E hK hO (Iso.inv_hom_id_assoc (α_ U U U) ((e ⊗ₘ mu) ≫ mu)) hαG' hG _ _
  have hC : realNatAt Y N R' X E hK hO ((mu ⊗ₘ e) ≫ mu) hL
      ((RecordDatum.appendIdx ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
          (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
        (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U ++ (AlphY).rword U) ((AlphY).rword U)).symm)
      (cellWordEquiv Y N R' X E U) =
      realNatAt Y N R' X E hK hO ((α_ U U U).hom ≫ (e ⊗ₘ mu) ≫ mu) hαG
      ((RecordDatum.appendIdx ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
          (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
        (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U ++ (AlphY).rword U) ((AlphY).rword U)).symm)
      (cellWordEquiv Y N R' X E U) :=
    realNatAt_congr Y N R' X E hK hO (CellWordCode.mul_assoc K) hL hαG _ _
  refine (congrArg (RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO K))
    (otensor_cellHostMul_cellHostE Y N R' X E hK hO K)).trans ?_
  refine ((ocomp_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·)
    ((ocomp_smul_left (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·) hLc)))).trans ?_
  refine (congrArg (fun T => X.ι K.a_field.choose • X.ι K.a_field.choose • T) (hC.trans
    ((RecordDatum.ocast_ocast_symm (List.append_assoc _ _ _).symm rfl _).symm.trans
      (congrArg (RecordDatum.ocast (Rn) _ _)
      ((hA.symm.trans hB)))))).trans ?_
  refine Eq.trans ?_ (congrArg (RecordDatum.ocast (Rn) _ _) (congrArg (RecordDatum.ocomp (RLaws)
    (cellHostMul Y N R' X E hK hO K)) hTR).symm)
  refine Eq.trans ?_ (congrArg (RecordDatum.ocast (Rn) _ _) ((ocomp_smul_right (laws := RLaws) _ _ _).trans
    (congrArg (X.ι K.a_field.choose • ·) ((ocomp_smul_left (laws := RLaws) _ _ _).trans
      (congrArg (X.ι K.a_field.choose • ·) hR)))).symm)
  exact (congrArg (_ • ·) (ocast_smul _ _ _ _).symm).trans
    (ocast_smul _ _ _ _).symm

/-- **The Frobenius law of the realized host**: `(m ⊗ e)(e ⊗ m†) = m† m`, along the reassociation of the juxtaposed
host words. -/
theorem cellHost_frobenius :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (cellHostMul Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K))
        (RecordDatum.ocast (Rn) rfl (List.append_assoc _ _ _).symm
          (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)
            (RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO K)))) =
      RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO K))
        (cellHostMul Y N R' X E hK hO K) := by
  have hma : ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint mu).hom ∈ (EActY).actual :=
    (EActY).adjoint_mem (CellWordCode.hmu K)
  have hT : ((mu ⊗ₘ e)).hom ∈ (EActY).actual := actual_tensorHom_cell Y (CellWordCode.hmu K) (CellWordCode.he K)
  have hαT : ((α_ U U U).inv ≫ (mu ⊗ₘ e)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) hT
  have hS : (e ⊗ₘ (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint mu).hom ∈ (EActY).actual :=
    actual_tensorHom_cell Y (CellWordCode.he K) hma
  have hadj : RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO K) =
      (Rn).conj (X.ι K.a_field.choose) • realNatAt Y N R' X E hK hO
        ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint mu) hma (cellWordEquiv Y N R' X E U)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) :=
    (oadj_smul (RLaws) _ _).trans (congrArg ((Rn).conj (X.ι K.a_field.choose) • ·)
      (oadj_realNatAt Y N R' X E hK hO (CellWordCode.hmu K) hma _ _))
  have hTR : RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)
      (RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO K)) =
      (Rn).conj (X.ι K.a_field.choose) • realNatAt Y N R' X E hK hO
        (e ⊗ₘ (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint mu) hS
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
            (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U ++ (AlphY).rword U)).symm) :=
    (congrArg (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)) hadj).trans
      ((otensor_smul_right (laws := RLaws) _ _ _).trans (congrArg ((Rn).conj (X.ι K.a_field.choose) • ·)
        (otensor_cellHostE_realNatAt Y N R' X E hK hO K hma rfl List.map_append.symm (Equiv.ext fun _ => rfl)
          (appendIdx_cellWordEquiv Y N R' X E U U))))
  have hA := realNatAt_associator_inv Y N R' X E hK hO hT hαT
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
  have hF := ocomp_realNatAt Y N R' X E hK hO hS hαT
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
        (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U ++ (AlphY).rword U)).symm)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
  have hM := ocomp_realNatAt Y N R' X E hK hO (CellWordCode.hmu K) hma
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
  have hcode := realNatAt_congr Y N R' X E hK hO (CellWordCode.frobenius K) ((EActY).comp_mem hS hαT)
    ((EActY).comp_mem (CellWordCode.hmu K) hma)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
  refine (RecordDatum.ocomp_ocast_target_rfl (RLaws) _ _ _).trans ?_
  refine (congrArg₂ (RecordDatum.ocomp (RLaws)) ((congrArg (RecordDatum.ocast (Rn) _ rfl)
    (otensor_cellHostMul_cellHostE Y N R' X E hK hO K)).trans ((ocast_smul _ _ _ _).trans
      (congrArg (X.ι K.a_field.choose • ·) hA.symm))) hTR).trans ?_
  refine ((ocomp_smul_left (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·)
    ((ocomp_smul_right (laws := RLaws) _ _ _).trans (congrArg ((Rn).conj (X.ι K.a_field.choose) • ·)
      (hF.trans hcode))))).trans ?_
  refine Eq.trans ?_ (congrArg₂ (RecordDatum.ocomp (RLaws)) hadj (cellHostMul_eq Y N R' X E hK hO K)).symm
  refine Eq.trans ?_ ((ocomp_smul_left (laws := RLaws) _ _ _).trans (congrArg ((Rn).conj (X.ι K.a_field.choose) • ·)
    ((ocomp_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·) hM)))).symm
  exact (smul_smul _ _ _).trans ((congrArg (· • _) (mul_comm _ _)).trans (smul_smul _ _ _).symm)

end Realize

end RNatCell

end SymPlGH.Evaluation.Odd.Record
