module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitConj
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCupsRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realization at the record of the maps of the words of the wire of the cell (Section 15)

Lemma 15.17 (the realization at the record; the base change), Lemma 15.16 (the cups and caps of the
wire), Lemmas 13.19 and 13.25 and Section 15.

A map `A : W(l) → W(l')` of the words of two lists of the letters `W`, `Wᵛ` of the cell is realized at the record
(`realWire`) through its transport to the openings of the base words, in the coordinates of the record words of the
lists. The realization is the realization of every map of words over the alphabet of the cell whose realization is
`A` (`ocast_realNat_eq_realWire`). It is a functor (`realWire_comp`, `realWire_id`), linear over the field of the
record (`realWire_smul`), and takes the products of maps through the comparisons `W(l m) ≅ W(l) W(m)` to opened tensor
products (`realWire_tensor`). The cup `𝟙 → Wᵛ W` and the adjoint of the cap `W Wᵛ → 𝟙` of the wire are realized as the
opened cups of the letters `Wᵛ` and `W` (`realWire_cup`, `realWire_capAdj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- An opened map along two identifications of its words is the map along the composite identifications. -/
theorem ocast_ocast' {u v u' v' u'' v'' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (hu' : u' = u'')
    (hv' : v' = v'') (f : R.OMap u v) :
    ocast R hu' hv' (ocast R hu hv f) = ocast R (hu.trans hu') (hv.trans hv') f := by
  subst hu hv hu' hv'
  rfl

/-- The opened tensor product of two maps along identifications of their words. -/
theorem otensor_ocast_ocast {u v u' v' x y x' y' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (hx : x = x') (hy : y = y') (f : R.OMap u v) (g : R.OMap x y) :
    otensor laws (ocast R hu hv f) (ocast R hx hy g) =
      ocast R (congrArg₂ (· ++ ·) hu hx) (congrArg₂ (· ++ ·) hv hy) (otensor laws f g) := by
  subst hu hv hx hy
  rfl

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors.Alpha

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

open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.ExtCY_2 Notation.EDagY Notation.crWord Notation.RY Notation.Cfc Notation.EWY

/-! ### The transport of maps of the words of the wire -/

/-- The transport of a map conjugated by identifications of words is over the field when that of the conjugate is. -/
theorem overL_of_eqToHom_conj {u u' v v' : EWY} (a : u = u') (b : v' = v) (f : u' ⟶ v')
    (h : MatOverL X.L (cellTransportE Y (eqToHom a ≫ f ≫ eqToHom b))) : MatOverL X.L (cellTransportE Y f) := by
  subst a b
  simpa using h

/-- The transport of a map conjugated by identifications of words commutes with the left multiplications of the
reference when that of the conjugate does. -/
theorem leftLin_of_eqToHom_conj {u u' v v' : EWY} (a : u = u') (b : v' = v) (f : u' ⟶ v')
    (h : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (cellTransportE Y (eqToHom a ≫ f ≫ eqToHom b))) :
    LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (cellTransportE Y f) := by
  subst a b
  simpa using h

/-- The map of the reading at the pair of an actual map of words of the wire is actual. -/
theorem wireOf_actual {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (hA : A ∈ (EActY).actual) :
    (wireOf (Y := Y) A).hom.hom ∈ (EActY).actual :=
  (EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _) ((EActY).comp_mem hA (ReadWords.eqToHom_mem (EActY) _))

include hO in
/-- **The transport of an actual map of words of the wire is over the field of the record.** -/
theorem wire_overL {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (hA : A ∈ (EActY).actual) :
    MatOverL X.L (cellTransportE Y A) := by
  have h := realNat_overL Y N R' X hO (g := (wireOf (Y := Y) A).hom) (wireOf_actual Y hA)
  rw [cellTransport_eq_cellTransportE, realize_wireOf] at h
  exact overL_of_eqToHom_conj Y N R' X _ _ A h

/-- **The transport of an actual map of words of the wire commutes with the left multiplications of the
reference.** -/
theorem wire_leftLin {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (hA : A ∈ (EActY).actual) :
    LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (cellTransportE Y A) := by
  have h := realNat_leftLin Y (g := (wireOf (Y := Y) A).hom) (wireOf_actual Y hA)
  rw [cellTransport_eq_cellTransportE, realize_wireOf] at h
  exact leftLin_of_eqToHom_conj Y _ _ A h

/-! ### The realization of maps of the words of the wire -/

/-- **The realization at the record of an actual map of the words of two lists of the wire**
(Lemma 15.17): its transport
to the openings of the base words, realized over the whole old reference between the record words of the lists. -/
def realWire {l l' : List Bool} (A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l') (hA : A ∈ (EActY).actual) :
    (Rn).OMap (l.map (cw)) (l'.map (cw)) :=
  realMat Y N R' X E hK hO (cellTransportE Y A) (wire_overL Y N R' X hO hA)

/-- The realization of a map of the words of the wire depends only on the map. -/
theorem realWire_congr {l l' : List Bool} {A A' : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (h : A = A')
    (hA : A ∈ (EActY).actual) (hA' : A' ∈ (EActY).actual) :
    realWire Y N R' X E hK hO A hA = realWire Y N R' X E hK hO A' hA' := by
  subst h
  rfl

/-- **The realization of a map of words over the alphabet of the cell is the realization of its realization in the
words of the wire**, along the identifications of the realization lists. -/
theorem ocast_realNat_eq_realWire {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual)
    {l l' : List Bool} (hU : (AlphY).rword U = l) (hW : (AlphY).rword W = l')
    (A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l') (hA : A ∈ (EActY).actual)
    (hr : (AlphY).realize g.hom =
      eqToHom (congrArg (ExtCY).wordObj hU) ≫ A ≫ eqToHom (congrArg (ExtCY).wordObj hW).symm) :
    RecordDatum.ocast (Rn) (congrArg (List.map (cw)) hU) (congrArg (List.map (cw)) hW)
        (realNat Y N R' X E hK hO g hg) = realWire Y N R' X E hK hO A hA := by
  subst hU hW
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hr
  exact realMat_congr Y N R' X E hK hO (congrArg (cellTransportE Y) hr) (realNat_overL Y N R' X hO hg)
    (wire_overL Y N R' X hO hA)

/-- **The realization of a map of words over the alphabet of the cell is the realization of its realization in the
words of the wire.** -/
theorem realNat_eq_realWire {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual)
    (A : (ExtCY).wordObj ((AlphY).rword U) ⟶ (ExtCY).wordObj ((AlphY).rword W)) (hA : A ∈ (EActY).actual)
    (hr : (AlphY).realize g.hom = A) :
    realNat Y N R' X E hK hO g hg = realWire Y N R' X E hK hO A hA :=
  realMat_congr Y N R' X E hK hO (congrArg (cellTransportE Y) hr) (realNat_overL Y N R' X hO hg)
    (wire_overL Y N R' X hO hA)

/-- **The realization of a map of the words of the wire is the realization of its map at the pair**, along the
identifications of the realization lists. -/
theorem ocast_realNat_wireOf {l l' : List Bool} (A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l')
    (hA : A ∈ (EActY).actual) :
    RecordDatum.ocast (Rn) (congrArg (List.map (cw)) (rword_pairWire Y l))
        (congrArg (List.map (cw)) (rword_pairWire Y l'))
        (realNat Y N R' X E hK hO (wireOf (Y := Y) A).hom (wireOf_actual Y hA)) =
      realWire Y N R' X E hK hO A hA :=
  ocast_realNat_eq_realWire Y N R' X E hK hO _ _ (rword_pairWire Y l) (rword_pairWire Y l') A hA
    (realize_wireOf A)

/-- **The realization of the words of the wire is a functor**: composites go to opened composites. -/
theorem realWire_comp {l l' l'' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'}
    {B : (ExtCY).wordObj l' ⟶ (ExtCY).wordObj l''} (hA : A ∈ (EActY).actual) (hB : B ∈ (EActY).actual)
    (hAB : A ≫ B ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (A ≫ B) hAB =
      RecordDatum.ocomp (RLaws) (realWire Y N R' X E hK hO B hB) (realWire Y N R' X E hK hO A hA) := by
  have e := cellTransportE_comp Y A B
  have hBA : MatOverL X.L (cellTransportE Y B * cellTransportE Y A) := e ▸ wire_overL Y N R' X hO hAB
  unfold realWire
  rw [ocomp_realMat Y N R' X E hK hO (wire_leftLin Y hA) (wire_leftLin Y hB) _ _ hBA]
  exact realMat_congr Y N R' X E hK hO e _ _

/-- **The realization of the identity of the word of a list is the opened identity.** -/
theorem realWire_id (l : List Bool) (h : 𝟙 ((ExtCY).wordObj l) ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (𝟙 ((ExtCY).wordObj l)) h = RecordDatum.oid (RLaws) (l.map (cw)) :=
  (realMat_congr Y N R' X E hK hO (cellTransportE_id_of_coiso Y (crWord l)) _ MatOverL.one).trans
    (realMat_one Y N R' X E hK hO l)

/-- **The realization of the words of the wire is linear over the field of the record.** -/
theorem realWire_smul {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (hA : A ∈ (EActY).actual)
    (c : X.L.K) (hcA : X.L.complexEmbedding c • A ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (X.L.complexEmbedding c • A) hcA = c • realWire Y N R' X E hK hO A hA := by
  have e := cellTransportE_smul Y (X.L.complexEmbedding c) A
  have hcf : MatOverL X.L (X.L.complexEmbedding c • cellTransportE Y A) := e ▸ wire_overL Y N R' X hO hcA
  unfold realWire
  rw [realMat_congr Y N R' X E hK hO e _ hcf]
  exact RecordDatum.recordWordRealizeAtL_smul (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO)
    _ _ c (wire_overL Y N R' X hO hA) hcf

/-- **The realization of a multiple of a map by the value of an element of the field of the record.** -/
theorem realWire_smul' {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (hA : A ∈ (EActY).actual)
    (c : X.L.K) {a : ℂ} (ha : X.L.complexEmbedding c = a) (haA : a • A ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (a • A) haA = c • realWire Y N R' X E hK hO A hA := by
  subst ha
  exact realWire_smul Y N R' X E hK hO hA c haA

/-- The comparison of juxtaposed words carried along identifications of lists. -/
theorem appendIso_conj_eqToHom {a b a' b' l m l' m' : List Bool} (ha : a = l) (hb : b = m) (ha' : a' = l')
    (hb' : b' = m') (A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l') (B : (ExtCY).wordObj m ⟶ (ExtCY).wordObj m') :
    ((ExtCY).appendIso a b).hom ≫
        ((eqToHom (congrArg (ExtCY).wordObj ha) ≫ A ≫ eqToHom (congrArg (ExtCY).wordObj ha').symm) ⊗ₘ
          (eqToHom (congrArg (ExtCY).wordObj hb) ≫ B ≫ eqToHom (congrArg (ExtCY).wordObj hb').symm)) ≫
        ((ExtCY).appendIso a' b').inv =
      eqToHom (congrArg (ExtCY).wordObj (congrArg₂ (· ++ ·) ha hb)) ≫
        (((ExtCY).appendIso l m).hom ≫ (A ⊗ₘ B) ≫ ((ExtCY).appendIso l' m').inv) ≫
          eqToHom (congrArg (ExtCY).wordObj (congrArg₂ (· ++ ·) ha' hb')).symm := by
  subst ha hb ha' hb'
  simp

set_option maxHeartbeats 4200000

/-- **The realization takes products through the comparisons of juxtaposed words to opened tensor products**
(Lemmas 15.17 and 13.25): the map `W(l m) ≅ W(l) W(m) → W(l') W(m') ≅ W(l' m')` of a product is realized as the
opened tensor product of the realizations, along the identifications of the record words of the juxtaposed lists. -/
theorem realWire_tensor {l m l' m' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'}
    {B : (ExtCY).wordObj m ⟶ (ExtCY).wordObj m'} (hA : A ∈ (EActY).actual) (hB : B ∈ (EActY).actual)
    (hT : ((ExtCY).appendIso l m).hom ≫ (A ⊗ₘ B) ≫ ((ExtCY).appendIso l' m').inv ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (((ExtCY).appendIso l m).hom ≫ (A ⊗ₘ B) ≫ ((ExtCY).appendIso l' m').inv) hT =
      RecordDatum.ocast (Rn) List.map_append.symm List.map_append.symm
        (RecordDatum.otensor (RLaws) (realWire Y N R' X E hK hO A hA) (realWire Y N R' X E hK hO B hB)) := by
  have hg := actual_tensorHom_cell Y (wireOf_actual Y hA) (wireOf_actual Y hB)
  have hU := congrArg₂ (· ++ ·) (rword_pairWire Y l) (rword_pairWire Y m)
  have hW := congrArg₂ (· ++ ·) (rword_pairWire Y l') (rword_pairWire Y m')
  have hr : (AlphY).realize ((wireOf (Y := Y) A).hom ⊗ₘ (wireOf (Y := Y) B).hom).hom =
      eqToHom (congrArg (ExtCY).wordObj hU) ≫
        (((ExtCY).appendIso l m).hom ≫ (A ⊗ₘ B) ≫ ((ExtCY).appendIso l' m').inv) ≫
          eqToHom (congrArg (ExtCY).wordObj hW).symm := by
    have ht := Detectors.Alpha.Realized.realize_tensor (AlphY) (wireOf (Y := Y) A).hom.hom
      (wireOf (Y := Y) B).hom.hom
    exact ht.trans ((congrArg₂ (fun f g => ((ExtCY).appendIso _ _).hom ≫ (f ⊗ₘ g) ≫ ((ExtCY).appendIso _ _).inv)
      (realize_wireOf A) (realize_wireOf B)).trans (appendIso_conj_eqToHom Y (rword_pairWire Y l) (rword_pairWire Y m)
      (rword_pairWire Y l') (rword_pairWire Y m') A B))
  have e1 := ocast_realNat_eq_realWire Y N R' X E hK hO _ hg hU hW _ hT hr
  have e2 : RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (wireOf (Y := Y) A).hom (wireOf_actual Y hA))
      (realNat Y N R' X E hK hO (wireOf (Y := Y) B).hom (wireOf_actual Y hB)) =
      RecordDatum.ocast (Rn) (List.map_append (f := cw) (l₁ := (AlphY).rword ((RY).wire l).obj)
          (l₂ := (AlphY).rword ((RY).wire m).obj))
        (List.map_append (f := cw) (l₁ := (AlphY).rword ((RY).wire l').obj)
          (l₂ := (AlphY).rword ((RY).wire m').obj)) (realNat Y N R' X E hK hO _ hg) := by
    have h1 := appendIdx_cellWordEquiv Y N R' X E ((RY).wire l).obj ((RY).wire m).obj
    have h2 := appendIdx_cellWordEquiv Y N R' X E ((RY).wire l').obj ((RY).wire m').obj
    exact (otensor_realNat_eq_realNatAt Y N R' X E hK hO (wireOf_actual Y hA) (wireOf_actual Y hB)).trans
      ((congrArg₂ (fun ex ey => realNatAt Y N R' X E hK hO _ hg ex ey) h1 h2).trans
        (ocast_realNatAt Y N R' X E hK hO _ hg List.map_append List.map_append _ _).symm)
  have e3 := ocast_realNat_wireOf Y N R' X E hK hO A hA
  have e4 := ocast_realNat_wireOf Y N R' X E hK hO B hB
  rw [← e3, ← e4, RecordDatum.otensor_ocast_ocast, e2, RecordDatum.ocast_ocast', RecordDatum.ocast_ocast']
  exact e1.symm

set_option maxHeartbeats 400000

set_option maxHeartbeats 500000

/-- The coordinates of the record word of the cup of the wire of the cell are the coordinates of its charged
letters. -/
theorem cellWordEquiv_cupWord :
    cellWordEquiv Y N R' X E ((FreeMonoidalCategory.of (Sum.inl true) : Detectors.Alpha.AWords (LObjY)) ⊗
      FreeMonoidalCategory.of (Sum.inl false)) = cellCupCoord N R' X E := by
  ext ⟨i, j, u⟩
  change wireEquiv Y N R' X E (true :: [false]) (i, (j, u)) = _
  rw [wireEquiv_cons_true, wireEquiv_cons_false]
  rfl

set_option maxHeartbeats 400000

set_option maxHeartbeats 500000

/-- The coordinates of the record word of the adjoint cap of the wire of the cell are the coordinates of its charged
letters. -/
theorem cellWordEquiv_capWord :
    cellWordEquiv Y N R' X E ((FreeMonoidalCategory.of (Sum.inl false) : Detectors.Alpha.AWords (LObjY)) ⊗
      FreeMonoidalCategory.of (Sum.inl true)) = cellCupDualCoord N R' X E := by
  ext ⟨i, j, u⟩
  change wireEquiv Y N R' X E (false :: [true]) (i, (j, u)) = _
  rw [wireEquiv_cons_false, wireEquiv_cons_true]
  rfl

set_option maxHeartbeats 400000

/-- **The cup `𝟙 → Wᵛ W` of the wire of the cell as a map of the words of the wire.** -/
abbrev cupWire : (ExtCY).wordObj [] ⟶ (ExtCY).wordObj [true, false] :=
  (ExtCY).cup ≫ ((ExtCY).Wd ◁ (ρ_ (ExtCY).W).inv)

/-- **The adjoint of the cap `W Wᵛ → 𝟙` of the wire of the cell as a map of the words of the wire.** -/
abbrev capAdjWire : (ExtCY).wordObj [] ⟶ (ExtCY).wordObj [false, true] :=
  (EDagY).adjoint (ExtCY).cap ≫ ((ExtCY).W ◁ (ρ_ (ExtCY).Wd).inv)

/-- The realization of the adjoint of the cap of the wire of the cell in the one-letter words. -/
theorem realize_cellCapW_adj :
    (AlphY).realize ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCapW Y)).hom = capAdjWire Y :=
  realize_cup_eq (d := EDagY) ((EDagY).adjoint (ExtCY).cap)

/-- **The cup of the wire of the cell is realized as the opened cup of the letter `Wᵛ`** (Lemma 15.16). -/
theorem realWire_cup (h : cupWire Y ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (cupWire Y) h = RecordDatum.ocup (RLaws) (cw true) := by
  have hr : (AlphY).realize (cellCupW Y).hom =
      eqToHom (congrArg (ExtCY).wordObj (rfl : (AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))) = [])) ≫
        cupWire Y ≫ eqToHom (congrArg (ExtCY).wordObj (rfl : (AlphY).rword
          ((FreeMonoidalCategory.of (Sum.inl true) : Detectors.Alpha.AWords (LObjY)) ⊗
            FreeMonoidalCategory.of (Sum.inl false)) = [true, false])).symm := by
    simp only [eqToHom_refl, Category.id_comp]
    exact (realize_cellCupW Y).trans (Category.comp_id _).symm
  refine (ocast_realNat_eq_realWire Y N R' X E hK hO (cellCupW Y) (ExtCY).cup_actual rfl rfl (cupWire Y) h
    hr).symm.trans ?_
  exact (congrArg (fun ey => realNatAt Y N R' X E hK hO (cellCupW Y) (ExtCY).cup_actual
    (cellWordEquiv Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY)))) ey)
    (cellWordEquiv_cupWord Y N R' X E)).trans (realNatAt_cellCupW Y N R' X E hK hO)

/-- **The adjoint of the cap of the wire of the cell is realized as the opened cup of the letter `W`** (Lemma 15.16). -/
theorem realWire_capAdj (h : capAdjWire Y ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (capAdjWire Y) h = RecordDatum.ocup (RLaws) (cw false) := by
  have hr : (AlphY).realize ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCapW Y)).hom =
      eqToHom (congrArg (ExtCY).wordObj (rfl : (AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))) = [])) ≫
        capAdjWire Y ≫ eqToHom (congrArg (ExtCY).wordObj (rfl : (AlphY).rword
          ((FreeMonoidalCategory.of (Sum.inl false) : Detectors.Alpha.AWords (LObjY)) ⊗
            FreeMonoidalCategory.of (Sum.inl true)) = [false, true])).symm := by
    simp only [eqToHom_refl, Category.id_comp]
    exact (realize_cellCapW_adj Y).trans (Category.comp_id _).symm
  refine (ocast_realNat_eq_realWire Y N R' X E hK hO
    ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCapW Y))
    ((EActY).adjoint_mem (ExtCY).cap_actual) rfl rfl (capAdjWire Y) h hr).symm.trans ?_
  exact (congrArg (fun ey => realNatAt Y N R' X E hK hO
    ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCapW Y)) ((EActY).adjoint_mem (ExtCY).cap_actual)
    (cellWordEquiv Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY)))) ey)
    (cellWordEquiv_capWord Y N R' X E)).trans (realNatAt_cellCapW_adj Y N R' X E hK hO)

/-- The genuine dual of the letter `Wᵛ` of the cell is the letter `W`. -/
theorem dual_cellWireLetter_true : (Rn).dual (cw true) = cw false := rfl

/-- The genuine dual of the letter `W` of the cell is the letter `Wᵛ`. -/
theorem dual_cellWireLetter_false : (Rn).dual (cw false) = cw true := rfl

end RNatCell

set_option maxHeartbeats 200000

end SymPlGH.Evaluation.Odd.Record
