module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumTab
public import SymPlGH.Decision.Compile.Bal.OddCol.DecValue
public import SymPlGH.Decision.Compile.Bal.OddCol.DecNative

/-!
# The decoded values of the graded table at the cut letters lie in the native span (Theorem 44.4)

Sections 43 and 44 and Theorem 44.4 (the unit, its adjoint, the free
presentations and the decoding are native on the ambient legs): at a column word of a line expression of the table and
the tested word, the value of the decoding of the graded table at the cut letters (`cutTab`) is the decoding of the
column table on the flat column of the image of the column under a natural map, so it lies in the span of the mixed
replica reads at the digit exponents of the native two-port tables (`cutTab_decVal_mem`).

* `read_eqToHom_conj`: readings do not see identifications of equal objects;
* `cutTab_decComp_nat`: the map of the decoding is a realized map.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum
open SymPlGH.Decision.Compile.Bal.OrdPal (posRep)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v u' v'

/-! ### Readings of identified objects -/

section Read

/-- **Readings do not see identifications of equal objects.** -/
theorem read_eqToHom_conj (Db : BalData) {X X' Y Y' : BalObj Db.A} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) :
    Db.flatCat.read (eqToHom hX.symm ≫ f ≫ eqToHom hY) = Db.flatCat.read f := by
  subst hX
  subst hY
  simp

/-- **Readings of identified objects act alike on columns**: the sizes and the reading of a map between equal objects
are those of the identified map. -/
theorem fmul_read_conj (Db : BalData) {X X' Y Y' : BalObj Db.A} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) (v : FM) :
    fmul (Db.flatCat.osz Y) (Db.flatCat.osz X) 1 (Db.flatCat.read f) v =
      fmul (Db.flatCat.osz Y') (Db.flatCat.osz X') 1 (Db.flatCat.read (eqToHom hX.symm ≫ f ≫ eqToHom hY)) v := by
  subst hX
  subst hY
  simp

/-- A map conjugated by two identifications acts on identified vectors as the conjugated map. -/
theorem mulVec_conj {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    {A B A' B' : BimCat F} (t₁ : A ≅ B) (t₀ : A' ≅ B') (M : A ⟶ A') {h : B ⟶ B'}
    (hh : h = t₁.inv ≫ M ≫ t₀.hom) (v : A.bim.ι → ℂ) :
    mat h *ᵥ (mat t₁.hom *ᵥ v) = mat t₀.hom *ᵥ (mat M *ᵥ v) := by
  subst hh
  rw [Matrix.mulVec_mulVec, ← mat_comp, Iso.hom_inv_id_assoc, mat_comp, ← Matrix.mulVec_mulVec]

/-- The flat column of a realized carrier word, unfolded. -/
theorem flat_eq_flatX (Db : BalData) {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw]
    [Linear ℂ Cw] [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
    {D : ChainData dw act} {Gw : BimFunctor dw Db.F} (L : CarrierLetters Db D Gw) (T : List Bool)
    (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) : L.flat T v = flatX Db (L.bw T) (mat (L.tau T).hom *ᵥ v) := rfl

end Read

/-! ### The value of the decoding, unfolded -/

section DecValDef

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

/-- **The value of the decoding**, unfolded: the decoding slot on the reading of the map of the decoding at the
column. -/
theorem GradTab.decVal_def (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (hci : T.CutIns) (rℓ : ℕ) (Mℓ cv : FM)
    (lx ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p q : List T.br.I)
    (P : T.AnsPaths ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc)
      ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))
    (u : (T.ansSrc P).ι) (v : (T.ansTgt P).ι)
    (g : real (gl R D) ((T.ansSrc P).P u) ⟶ real (gl R D) ((T.ansTgt P).P v)) :
    T.decVal hz hci rℓ Mℓ cv lx ly i k p q P u v g =
      fmul rℓ ((BalData.flatCat (extData G R D hz O)).osz (real (gl (woR G R D z O) (woD G R D z O)) (rnest ly))) 1 Mℓ
        (fmul ((BalData.flatCat (extData G R D hz O)).osz (real (gl (woR G R D z O) (woD G R D z O)) (rnest ly)))
          ((BalData.flatCat (extData G R D hz O)).osz (real (gl (woR G R D z O) (woD G R D z O)) (rnest lx))) 1
          ((BalData.flatCat (extData G R D hz O)).read (T.preMap hci lx i k p P u (T.srcS P u) ≫
            T.br.Db i ◁ (extCast G R D z O ((extΦ G R D z O).map g) ▷
              ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)) ≫
            T.postMap hci ly i k q P v (T.tgtS P v))) cv) := rfl

end DecValDef

/-! ### The decoded values at the cut letters -/

section Decoded

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (NZc : CLu Od UB → Prop) [DecidablePred NZc] (eJ : inp.ι ≃ {t // NZc t})
  (Rz : ∀ y, LcN Od G₀ e R D z Gs gc inp (natCarrier I) UB (eJ y).1 ≅
    natLetter Od G₀ e R D z (natCarrier I) (gOb Od e R D Gs gc inp (brObs Od UB))
      (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (hRz : ∀ y, (natRangesDagger Od).adjoint (Rz y).hom = (Rz y).inv)
  (hz₀ : ∀ t, ¬ NZc t → 𝟙 (LcN Od G₀ e R D z Gs gc inp (natCarrier I) UB t) = 0)
  (hEq : mapGens (gΨ Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) (brObs Od UB)
      (natCarrierIso I) (natCarrierIso_unitary I)) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp (fun b => I.Gw.obj (I.D.letter b)) (brObs Od UB))
      (symMoveGens e R D (listedGens Gs)) =
    listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od UB))) Gs))
  (grade : inp.ι → Fin gc.Φ.n → ℤ) (hvG : ∀ y, inp.v y = normStr gc.Φ (grade y))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)

local notation "TT" => cutTab Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) UB
  (natCarrierIso I) (natCarrierIso_unitary I) NZc eJ Rz hRz hz₀ hEq grade hvG
local notation "HC" => cutTabCutIns Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) UB
  (natCarrierIso I) (natCarrierIso_unitary I) NZc eJ Rz hRz hz₀ hEq grade hvG
local notation "OO" => natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "NB" => GNat Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) (brObs Od UB)
  (natCarrierIso I) (natCarrierIso_unitary I)

local notation "WR" => real (gl (woR (tcSymReal Od G₀ e) R D z (OO)) (woD (tcSymReal Od G₀ e) R D z (OO)))

/-- The word of carrier letters of the codes of a nonempty carrier word is the carrier word. -/
theorem carrierWord_codes_ofOuter (T : List Bool) (hT : T ≠ []) :
    carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes T) = T.map fun b => some (.inl b) := by
  have hne : (LL).codes T ≠ [] := by simpa [CarrierLetters.codes] using hT
  unfold carrierWord
  rw [ite_eq_right hne]
  simp only [CarrierLetters.codes, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  cases b <;> simp [ofOuter]

/-- The right-nested word of a carrier word read in the letters of the original problem is the carrier word. -/
theorem real_rnest_map_inl : ∀ T : List Bool, WR (rnest (T.map fun b => some (.inl b))) = (LL).bw T
  | [] => rfl
  | [b] => by cases b <;> rfl
  | b :: b' :: T => by
    have ih := real_rnest_map_inl (b' :: T)
    calc WR (rnest ((b :: b' :: T).map fun b => some (.inl b)))
        = woD (tcSymReal Od G₀ e) R D z (OO) b ⊗ WR (rnest ((b' :: T).map fun b => some (.inl b))) := rfl
      _ = woD (tcSymReal Od G₀ e) R D z (OO) b ⊗ (LL).bw (b' :: T) := by rw [ih]
      _ = (LL).bw (b :: b' :: T) := by cases b <;> rfl

/-- **The word of carrier letters of the codes of a carrier word reads the carrier word.** -/
theorem real_rnest_carrierWord (T : List Bool) :
    WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes T))) = (LL).bw T := by
  rcases T with _ | ⟨b, T⟩
  · rfl
  · rw [carrierWord_codes_ofOuter Od G₀ e R D z Gs gc inp I UB hz hO2 (b :: T) (List.cons_ne_nil _ _)]
    exact real_rnest_map_inl Od G₀ e R D z Gs gc inp I UB hz hO2 (b :: T)

/-- **The map of the decoding is a realized map** (Section 44): the map before the tested block, the reading of a
map of the shape beside the bridge letters and the strand, and the map after the tested block are realized maps. -/
theorem cutTab_decComp_nat (lx ly : List (Option (Bool ⊕ Empty))) (i k : (TT).br.I) (p q : List (TT).br.I)
    (P : (TT).AnsPaths ((GradRd.cutLsI (TT).br (Cut.flatW (rnest lx)) i k p).map (HC).ιc)
      ((GradRd.cutLsI (TT).br (Cut.flatW (rnest ly)) i k q).map (HC).ιc))
    (u : ((TT).ansSrc P).ι) (v : ((TT).ansTgt P).ι)
    (g : real (gl R D) (((TT).ansSrc P).P u) ⟶ real (gl R D) (((TT).ansTgt P).P v)) :
    NB ((TT).preMap (HC) lx i k p P u ((TT).srcS P u) ≫
      (TT).br.Db i ◁ (extCast (tcSymReal Od G₀ e) R D z (OO) ((extΦ (tcSymReal Od G₀ e) R D z (OO)).map g) ▷
        ((Spaces.Graded.strS (TT).gc.ltr P.PM.last).V ⊗ (TT).br.Db' k)) ≫
      (TT).postMap (HC) ly i k q P v ((TT).tgtS P v)) := by
  have hP : MapClosed (NB) := NatB.map_closed
  have hD := hP.dag_closed
  have hT : (TT).CompIn (NB) := cutTab_compIn Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b))
    UB (natCarrierIso I) (natCarrierIso_unitary I) NZc eJ Rz hRz hz₀ hEq grade hvG
  have h1 : NB ((TT).preMap (HC) lx i k p P u ((TT).srcS P u)) := (TT).preMap_closed (HC) hP hT lx i k p P u _
  have h2 : NB (extCast (tcSymReal Od G₀ e) R D z (OO) ((extΦ (tcSymReal Od G₀ e) R D z (OO)).map g)) :=
    natB_extΦ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
      (natCarrierIso I) (natCarrierIso_unitary I) g
  have h3 : NB ((TT).postMap (HC) ly i k q P v ((TT).tgtS P v)) := (TT).postMap_closed (HC) hP hT ly i k q P v _
  exact hD.comp h1 (hD.comp (hD.whiskerLeft _ (hD.whiskerRight h2 _)) h3)

local notation "FC" => BalData.flatCat (extData (tcSymReal Od G₀ e) R D hz (OO))

/-- The size of the tested word read in the letters of the original problem. -/
theorem osz_testedW :
    (FC).osz (WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes (CarrierLetters.testedW I.cc))))) =
      szL (FC).dim (List.replicate (2 * 2 ^ (I.cc.1 + 1)) ((LL).cL false)) := by
  exact (congrArg (FC).osz (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2
    (CarrierLetters.testedW I.cc))).trans ((CarrierLetters.osz_bw (LL) (CarrierLetters.testedW I.cc)).trans
      (congrArg (szL (extData (tcSymReal Od G₀ e) R D hz (OO)).dimU) (CarrierLetters.codes_testedW (LL))))

/-- **A realized map from the column word of a line expression to the tested word acts on its flat column as a
natural map** (Section 44): when the map is the realization of a natural map through the identifications of the
carrier words, its reading at the flat column of the expression is the flat column of the image of the column. -/
theorem natMap_flat {g₁ : I.Tl.Gl} (e₁ : LineExpr I.tab g₁)
    (φ : WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes e₁.wd))) ⟶
      WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes (CarrierLetters.testedW I.cc)))))
    (f₀ : I.E.obj (I.D.wordObj e₁.wd) ⟶ I.E.obj (I.D.wordObj (CarrierLetters.testedW I.cc)))
    (hhom : BalObj.hom (eqToHom (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 e₁.wd).symm ≫ φ ≫
      eqToHom (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 (CarrierLetters.testedW I.cc))) =
      ((LL).tau e₁.wd).inv ≫ ((I.ψ (I.D.wordObj e₁.wd)).inv ≫ G₀.map f₀ ≫
        (I.ψ (I.D.wordObj (CarrierLetters.testedW I.cc))).hom) ≫ ((LL).tau (CarrierLetters.testedW I.cc)).hom) :
    fmul ((FC).osz (WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z
            ((LL).codes (CarrierLetters.testedW I.cc))))))
          ((FC).osz (WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes e₁.wd))))) 1 ((FC).read φ)
          ((LL).flat e₁.wd (I.col e₁)) =
      flatX (extData (tcSymReal Od G₀ e) R D hz (OO)) ((LL).bw (CarrierLetters.testedW I.cc))
        (mat ((LL).tau (CarrierLetters.testedW I.cc)).hom *ᵥ (mat ((I.ψ (I.D.wordObj e₁.wd)).inv ≫ G₀.map f₀ ≫
          (I.ψ (I.D.wordObj (CarrierLetters.testedW I.cc))).hom) *ᵥ I.col e₁)) := by
  have hX := real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 e₁.wd
  have hY := real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 (CarrierLetters.testedW I.cc)
  have k1 := fmul_read_conj (extData (tcSymReal Od G₀ e) R D hz (OO)) hX hY φ ((LL).flat e₁.wd (I.col e₁))
  have k2 := read_flatX (extData (tcSymReal Od G₀ e) R D hz (OO)) (eqToHom hX.symm ≫ φ ≫ eqToHom hY)
    (mat ((LL).tau e₁.wd).hom *ᵥ I.col e₁)
  have k3 := mulVec_conj ((LL).tau e₁.wd) ((LL).tau (CarrierLetters.testedW I.cc))
    ((I.ψ (I.D.wordObj e₁.wd)).inv ≫ G₀.map f₀ ≫ (I.ψ (I.D.wordObj (CarrierLetters.testedW I.cc))).hom) hhom
    (I.col e₁)
  exact k1.trans (k2.trans (congrArg (flatX (extData (tcSymReal Od G₀ e) R D hz (OO))
    ((LL).bw (CarrierLetters.testedW I.cc))) k3))

/-- **The decoding of a realized natural map at the flat column of an expression lies in the native span** (for
Theorem 44.4). -/
theorem natMap_decOf_mem {g₁ : I.Tl.Gl} (e₁ : LineExpr I.tab g₁)
    (φ : WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes e₁.wd))) ⟶
      WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes (CarrierLetters.testedW I.cc)))))
    (f₀ : I.E.obj (I.D.wordObj e₁.wd) ⟶ I.E.obj (I.D.wordObj (CarrierLetters.testedW I.cc)))
    (hf₀ : ∀ y, (Od.Xs y).Natural f₀)
    (hhom : BalObj.hom (eqToHom (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 e₁.wd).symm ≫ φ ≫
      eqToHom (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 (CarrierLetters.testedW I.cc))) =
      ((LL).tau e₁.wd).inv ≫ ((I.ψ (I.D.wordObj e₁.wd)).inv ≫ G₀.map f₀ ≫
        (I.ψ (I.D.wordObj (CarrierLetters.testedW I.cc))).hom) ≫ ((LL).tau (CarrierLetters.testedW I.cc)).hom) :
    fmul (litQ I.cc * litQ I.cc)
        ((FC).osz (WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes (CarrierLetters.testedW I.cc)))))) 1
        (LL).decOf
        (fmul ((FC).osz (WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z
            ((LL).codes (CarrierLetters.testedW I.cc))))))
          ((FC).osz (WR (rnest (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes e₁.wd))))) 1 ((FC).read φ)
          ((LL).flat e₁.wd (I.col e₁))) ∈
      Submodule.span ℂ (mixedReads I.N I.lam (posRep (3 + 1) I.q₀) (twoPortNative I.D₀)) := by
  have key := natMap_flat Od G₀ e R D z Gs gc inp I UB hz hO2 e₁ φ f₀ hhom
  have key' := key.trans (flat_eq_flatX (extData (tcSymReal Od G₀ e) R D hz (OO)) (LL)
    (CarrierLetters.testedW I.cc) (mat ((I.ψ (I.D.wordObj e₁.wd)).inv ≫ G₀.map f₀ ≫
      (I.ψ (I.D.wordObj (CarrierLetters.testedW I.cc))).hom) *ᵥ I.col e₁)).symm
  have hval := congrArg₂ (fun (n : ℕ) (t : FM) => fmul (litQ I.cc * litQ I.cc) n 1 (LL).decOf t)
    (osz_testedW Od G₀ e R D z Gs gc inp I UB hz hO2) key'
  exact (congrArg (· ∈ Submodule.span ℂ (mixedReads I.N I.lam (posRep (3 + 1) I.q₀) (twoPortNative I.D₀)))
    hval).mpr (CarrierLetters.decOf_flat_mem_span (I := I) (LL) e₁ f₀ hf₀)

/-- **The value of the decoding at the column of a line expression lies in the native span** (for Theorem 44.4):
at the column word of a line expression of the table and the tested word, with the decoding slot of the column
table and the flat column of the expression, the value of the decoding of the graded table at the cut letters. -/
theorem cutTab_decVal_mem {g₁ : I.Tl.Gl} (e₁ : LineExpr I.tab g₁) (i k : (TT).br.I) (p q : List (TT).br.I)
    (P : (TT).AnsPaths ((GradRd.cutLsI (TT).br (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z
        ((LL).codes e₁.wd)))) i k p).map (HC).ιc)
      ((GradRd.cutLsI (TT).br (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z
        ((LL).codes (CarrierLetters.testedW I.cc))))) i k q).map (HC).ιc))
    (u : ((TT).ansSrc P).ι) (v : ((TT).ansTgt P).ι)
    (g : real (gl R D) (((TT).ansSrc P).P u) ⟶ real (gl R D) (((TT).ansTgt P).P v)) :
    (TT).decVal hz (HC) (litQ I.cc * litQ I.cc) (LL).decOf ((LL).flat e₁.wd (I.col e₁))
        (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes e₁.wd))
        (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes (CarrierLetters.testedW I.cc))) i k p q P u v g ∈
      Submodule.span ℂ (mixedReads I.N I.lam (posRep (3 + 1) I.q₀) (twoPortNative I.D₀)) := by
  have hφ := cutTab_decComp_nat Od G₀ e R D z Gs gc inp I UB NZc eJ Rz hRz hz₀ hEq grade hvG
    (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes e₁.wd))
    (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes (CarrierLetters.testedW I.cc))) i k p q P u v g
  have hX := real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 e₁.wd
  have hY := real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 (CarrierLetters.testedW I.cc)
  have hD := (NatB.map_closed : MapClosed (NB)).dag_closed
  obtain ⟨f₀, hf₀, hhom⟩ := natB_carrier e R D I hz (gOb Od e R D Gs gc inp (brObs Od UB)) hO2 _
    (hD.comp (hD.eqToHom hX.symm) (hD.comp hφ (hD.eqToHom hY)))
  exact (congrArg (· ∈ Submodule.span ℂ (mixedReads I.N I.lam (posRep (3 + 1) I.q₀) (twoPortNative I.D₀)))
    ((TT).decVal_def hz (HC) (litQ I.cc * litQ I.cc) (LL).decOf ((LL).flat e₁.wd (I.col e₁))
      (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes e₁.wd))
      (carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes (CarrierLetters.testedW I.cc))) i k p q P u v g)).mpr
    (natMap_decOf_mem Od G₀ e R D z Gs gc inp I UB hz hO2 e₁ _ f₀ hf₀ hhom)

end Decoded

end SymPlGH.Decision.Compile.Bal.OddCol
