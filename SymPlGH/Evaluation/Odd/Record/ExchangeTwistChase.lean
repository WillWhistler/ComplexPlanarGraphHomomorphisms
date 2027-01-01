module

public import SymPlGH.Evaluation.Odd.Fine.BaseWordTwist
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossTwist
public import SymPlGH.Evaluation.Odd.Record.ExchangeShoreCarrier

/-!
# The slot conjugates of the range projection and of the passage at the second position (Lemmas 13.27 and 15.16)Lemmas

Lemmas 13.27 and 15.16: the data of a lift at a second
slot `b` are the slot conjugates of the data of the lift at the first slot `a`, when the twisted unitaries of the slot
exchange carry the isometries and the passages of the lift at `a` to those of the lift at `b`.

* `Fine.mat_slotConjHom`: **the slot conjugate of a member reading a map `f` has the matrix `B_v f B_uᴴ`**, `B` the
  slot action on the readings of the base words (`baseWordTwist`);
* `BimCat.TwistIso.comp_incl_comm`: an isometry `l₀` followed by `J`, intertwined with `lY` followed by `J'`;
* `BimCat.TwistIso.rangeProj_conj`: **the range projection of an intertwined isometry is carried along**:
  `B (j₀ᴴ j₀) Bᴴ = jYᴴ jY`; `BimCat.TwistIso.conj_of_comm`: `B f B'ᴴ = f'` from `B f = f' B'`;
* `BimCat.TwistIso.exchCross_comm`: **the supported passage of a passage `w` through a word is carried along**:
  `(j ⊗ 1)ᴴ (Y ◁ Jᴴ) w (J ▷ Y) (1 ⊗ j)`, when the twisted unitaries intertwine `j`, `J` and `w`;
* `restrict_conj_isometry`: a passage conjugated by an isometry `J` and restricted through `l J` is its restriction
  through `l`; `isometry_comp`: a composite of isometries is an isometry;
* `rangeLetter_proj`, `RangeActual.ofIncl`: the range letter `(rY.base, ι ≫ j_Y)` of an isometry `ι` into a range
  `rY` with range-actual range projection, and the range-actuality of `ι` from it;
* `baseReadPassage`, `RangeActual.baseRead`, `restrict_baseRead`: a passage through an object read in the base word of
  a range of it, its range-actuality, and its restriction through an isometry followed by the range;
* `LiftTwist.wordPassage_twist`: **the passages of two intertwined sub-objects through a word in the wire are
  intertwined** (the cable of `LiftTwist.letters_twist`);
* `RangeActual.swapLeft`: a passage range-actual for one range of the passing object is range-actual for another range
  joined to it by range-actual identities; `ExchProbe.ofId`: a range of the probe joined to the probe letter by a
  range-actual identity is a range of the probe for the padding;
* `exchPass_nonempty₁`, `exchPass_nonempty₂`: **the witnesses at the second position of the two passages of the probe
  through a carrier** (`ExchPass`; Lemma 15.16: `R₁ = (e_Y ⊗ e_P) B_P(T) (e_P ⊗ e_Y)` and
  `R₂ = (e_Y ⊗ e_P) B_Y(U)ᴴ (e_P ⊗ e_Y)`), from a passage of the probe through the realization word of the lift at the
  first position and a passage of that lift through the realization word of the probe, read in the base words
  (`exchR₁_related_cell`, `exchR₁_reads`, `exchR₂_related_cell`, `exchR₂_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat.TwistIso

open CategoryTheory MonoidalCategory Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

/-- **An isometry followed by a map, intertwined by twisted unitaries**: from `B J = J' U_W` and `U_W l₀ = lY R`,
`B (l₀ ≫ J) = (lY ≫ J') R`. -/
theorem comp_incl_comm {T₀ Y₀ W W' Z : BimCat F} (R : TwistIso a T₀ Y₀) (B : TwistIso a Z Z)
    (UW : Matrix W'.bim.ι W.bim.ι ℂ) {l₀ : T₀ ⟶ W} {lY : Y₀ ⟶ W'} {J : W ⟶ Z} {J' : W' ⟶ Z}
    (hJ : B.U * mat J = mat J' * UW) (hl : UW * mat l₀ = mat lY * R.U) :
    B.U * mat (l₀ ≫ J) = mat (lY ≫ J') * R.U := by
  rw [mat_comp, mat_comp, ← Matrix.mul_assoc, hJ, Matrix.mul_assoc, hl, ← Matrix.mul_assoc]

/-- **The range projection of an intertwined isometry is carried along**: from `B j₀ = jY R`,
`B (j₀ᴴ j₀) Bᴴ = jYᴴ jY`. -/
theorem rangeProj_conj {T₀ Y₀ Z : BimCat F} (R : TwistIso a T₀ Y₀) (B : TwistIso a Z Z) {j₀ : T₀ ⟶ Z}
    {jY : Y₀ ⟶ Z} (h : B.U * mat j₀ = mat jY * R.U) :
    B.U * mat (bimMonoidalDagger.adjoint j₀ ≫ j₀) * B.Uᴴ = mat (bimMonoidalDagger.adjoint jY ≫ jY) := by
  have h' := adj_comm R B h
  rw [mat_comp, mat_comp]
  change B.U * (mat j₀ * (mat j₀)ᴴ) * B.Uᴴ = mat jY * (mat jY)ᴴ
  calc B.U * (mat j₀ * (mat j₀)ᴴ) * B.Uᴴ = (B.U * mat j₀) * ((mat j₀)ᴴ * B.Uᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = mat jY * (R.U * (mat j₀)ᴴ) * B.Uᴴ := by rw [h]; simp only [Matrix.mul_assoc]
    _ = mat jY * (mat jY)ᴴ * (B.U * B.Uᴴ) := by rw [h']; simp only [Matrix.mul_assoc]
    _ = mat jY * (mat jY)ᴴ := by rw [B.mul_adj, Matrix.mul_one]

/-- **A twisted unitary conjugates intertwined maps**: from `B f = f' B'`, `B f B'ᴴ = f'`. -/
theorem conj_of_comm {X X' Y Y' : BimCat F} (u : TwistIso a X X') (v : TwistIso a Y Y') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (h : v.U * mat f = mat f' * u.U) : v.U * mat f * u.Uᴴ = mat f' := by
  rw [h, Matrix.mul_assoc, u.mul_adj, Matrix.mul_one]

/-- The identity is intertwined by a twisted unitary with itself. -/
theorem id_comm {X X' : BimCat F} (u : TwistIso a X X') : u.U * mat (𝟙 X) = mat (𝟙 X') * u.U := by
  rw [mat_id, mat_id, Matrix.mul_one, Matrix.one_mul]

/-- **The supported passage of a passage through a word is carried along** by twisted unitaries: from `B_T j₀ = jY R`,
`B_U J = J U_U` and `(U_U ⊗ R) w₀ = wY (R ⊗ U_U)`, the supported passages
`(j ⊗ 1)ᴴ ((Y ◁ Jᴴ) w (J ▷ Y)) (1 ⊗ j)` are intertwined by `B_T ⊗ B_U` and `B_U ⊗ B_T`. -/
theorem exchCross_comm {T₀ Y₀ Tb Ub UW : BimCat F} (R : TwistIso a T₀ Y₀) (BT : TwistIso a Tb Tb)
    (BU : TwistIso a Ub Ub) (FU : TwistIso a UW UW) {j₀ : T₀ ⟶ Tb} {jY : Y₀ ⟶ Tb} {JU : UW ⟶ Ub}
    {w₀ : T₀ ⊗ UW ⟶ UW ⊗ T₀} {wY : Y₀ ⊗ UW ⟶ UW ⊗ Y₀}
    (hT : BT.U * mat j₀ = mat jY * R.U) (hU : BU.U * mat JU = mat JU * FU.U)
    (hW : (FU.tensor R).U * mat w₀ = mat wY * (R.tensor FU).U) :
    (BU.tensor BT).U * mat (bimMonoidalDagger.adjoint (j₀ ⊗ₘ 𝟙 Ub) ≫
        ((T₀ ◁ bimMonoidalDagger.adjoint JU) ≫ w₀ ≫ (JU ▷ T₀)) ≫ (𝟙 Ub ⊗ₘ j₀)) =
      mat (bimMonoidalDagger.adjoint (jY ⊗ₘ 𝟙 Ub) ≫
        ((Y₀ ◁ bimMonoidalDagger.adjoint JU) ≫ wY ≫ (JU ▷ Y₀)) ≫ (𝟙 Ub ⊗ₘ jY)) * (BT.tensor BU).U := by
  have I1 : Intertwines (BT.tensor BU) (R.tensor BU) (bimMonoidalDagger.adjoint (j₀ ⊗ₘ 𝟙 Ub))
      (bimMonoidalDagger.adjoint (jY ⊗ₘ 𝟙 Ub)) :=
    adj_comm (R.tensor BU) (BT.tensor BU) (tensorHom_comm R BT BU BU hT (id_comm BU))
  have I2 : Intertwines (R.tensor BU) (R.tensor FU) (T₀ ◁ bimMonoidalDagger.adjoint JU)
      (Y₀ ◁ bimMonoidalDagger.adjoint JU) := by
    unfold Intertwines
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom]
    exact tensorHom_comm R R BU FU (id_comm R) (adj_comm FU BU hU)
  have I4 : Intertwines (FU.tensor R) (BU.tensor R) (JU ▷ T₀) (JU ▷ Y₀) := by
    unfold Intertwines
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id]
    exact tensorHom_comm FU BU R R hU (id_comm R)
  have I5 : Intertwines (BU.tensor R) (BU.tensor BT) (𝟙 Ub ⊗ₘ j₀) (𝟙 Ub ⊗ₘ jY) :=
    tensorHom_comm BU BU R BT (id_comm BU) hT
  exact I1.comp ((I2.comp ((show Intertwines (R.tensor FU) (FU.tensor R) w₀ wY from hW).comp I4)).comp I5)

end SymPlGH.Evaluation.Odd.Chains.BimCat.TwistIso

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Cancel

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **A passage conjugated by an isometry and restricted through it** is the restriction of the passage:
`(X ◁ l J) ((X ◁ Jᴴ) p (J ▷ X)) ((l J)ᴴ ▷ X) = (X ◁ l) p (lᴴ ▷ X)` when `J Jᴴ = 1`. -/
theorem restrict_conj_isometry {X W Z Z' : C} (l : Z ⟶ W) (J : W ⟶ Z') (hJ : J ≫ d.adjoint J = 𝟙 W)
    (p : X ⊗ W ⟶ W ⊗ X) :
    (X ◁ (l ≫ J)) ≫ ((X ◁ d.adjoint J) ≫ p ≫ (J ▷ X)) ≫ (d.adjoint (l ≫ J) ▷ X) =
      (X ◁ l) ≫ p ≫ (d.adjoint l ▷ X) := by
  rw [d.adjoint_comp, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc X J (d.adjoint J), hJ, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, ← comp_whiskerRight_assoc J (d.adjoint J) X, hJ, id_whiskerRight, Category.id_comp]

/-- **A composite of isometries is an isometry.** -/
theorem isometry_comp {X Y Z : C} (l : X ⟶ Y) (J : Y ⟶ Z) (hl : l ≫ d.adjoint l = 𝟙 X)
    (hJ : J ≫ d.adjoint J = 𝟙 Y) : (l ≫ J) ≫ d.adjoint (l ≫ J) = 𝟙 X := by
  rw [d.adjoint_comp, Category.assoc, reassoc_of% hJ, hl]

end Cancel

section Swap

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L₀ : Type} {read₀ : L₀ → C}
  {act₀ : ActualClass (ReadWords.dagger read₀ d)}

/-- **A passage range-actual for one range of the passing object is range-actual for another range of it**, joined to
the first by range-actual identities. -/
theorem RangeActual.swapLeft {X W : C} {rX rX' : ReadWords.RangeLetterData act₀ X}
    (rW : ReadWords.RangeLetterData act₀ W) (h₁ : RangeActual act₀ rX' rX (𝟙 X))
    (h₂ : RangeActual act₀ rX rX' (𝟙 X)) {p : X ⊗ W ⟶ W ⊗ X}
    (hp : RangeActual act₀ (rangeTensor _ rX rW) (rangeTensor _ rW rX) p) :
    RangeActual act₀ (rangeTensor _ rX' rW) (rangeTensor _ rW rX') p :=
  ((h₁.whiskerRight rW).comp (hp.comp (RangeActual.whiskerLeft rW h₂))).congr (by
    rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id])

end Swap

section Incl

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L₀ : Type} {read₀ : L₀ → C}
  {act₀ : ActualClass (ReadWords.dagger read₀ d)}

/-- **The range projection of an isometry `ι` into a range `rY` is actual on the base word of `rY`** when the range
projection of `ι` is range-actual (Lemma 15.8; the projection of `rangeLetter_ofRangeActual`, with the isometry
`ι ≫ j_Y` written out). -/
theorem rangeLetter_proj {X Y : C} (rY : ReadWords.RangeLetterData act₀ Y) (ι : X ⟶ Y)
    (h : RangeActual act₀ rY rY (d.adjoint ι ≫ ι)) :
    (InducedCategory.homMk (d.adjoint (ι ≫ rY.j) ≫ ι ≫ rY.j) :
      @Quiver.Hom (ReadWords.Words read₀) _ rY.base rY.base) ∈ act₀.actual := by
  have e : d.adjoint (ι ≫ rY.j) ≫ ι ≫ rY.j = d.adjoint rY.j ≫ (d.adjoint ι ≫ ι) ≫ rY.j := by
    rw [d.adjoint_comp]
    simp only [Category.assoc]
  change baseHom (d.adjoint (ι ≫ rY.j) ≫ ι ≫ rY.j) ∈ act₀.actual
  rw [e]
  exact h

/-- **An isometry `ι` into a range `rY` is range-actual from the range letter `(rY.base, ι ≫ j_Y)` to `rY`**
(`RangeActual.rangeι`, with the fields of the range letter written out). -/
theorem RangeActual.ofIncl {X Y : C} (rY : ReadWords.RangeLetterData act₀ Y) (ι : X ⟶ Y)
    (iso : (ι ≫ rY.j) ≫ d.adjoint (ι ≫ rY.j) = 𝟙 X)
    (proj : (InducedCategory.homMk (d.adjoint (ι ≫ rY.j) ≫ ι ≫ rY.j) :
      @Quiver.Hom (ReadWords.Words read₀) _ rY.base rY.base) ∈ act₀.actual) :
    RangeActual act₀ (⟨rY.base, ι ≫ rY.j, iso, proj⟩ : ReadWords.RangeLetterData act₀ X) rY ι :=
  proj

/-- **A passage through an object read in the base word of a range of it** (Lemmas 15.8 and 15.16):
`(X ◁ j_Wᴴ) p (j_W ▷ X)`
for a passage `p` of `X` through `W` and a range `rW` of `W`. -/
def baseReadPassage {X W : C} (rW : ReadWords.RangeLetterData act₀ W) (p : X ⊗ W ⟶ W ⊗ X) :
    X ⊗ Words.real read₀ rW.base ⟶ Words.real read₀ rW.base ⊗ X :=
  (X ◁ d.adjoint rW.j) ≫ p ≫ (rW.j ▷ X)

/-- **A passage range-actual for ranges of both objects is range-actual read in the base word of the second.** -/
theorem RangeActual.baseRead {X W : C} (rX : ReadWords.RangeLetterData act₀ X)
    (rW : ReadWords.RangeLetterData act₀ W) {p : X ⊗ W ⟶ W ⊗ X}
    (hp : RangeActual act₀ (rangeTensor _ rX rW) (rangeTensor _ rW rX) p) :
    RangeActual act₀ (rangeTensor _ rX (rangeBase _ rW.base)) (rangeTensor _ (rangeBase _ rW.base) rX)
      (baseReadPassage rW p) :=
  (RangeActual.whiskerLeft rX (RangeActual.adjoint_j rW)).comp (hp.comp ((RangeActual.j rW).whiskerRight rX))

/-- **A passage read in the base word of a range and restricted through an isometry `l` followed by the range** is
the restriction of the passage through `l` (`restrict_conj_isometry`). -/
theorem restrict_baseRead {X W Z : C} (rW : ReadWords.RangeLetterData act₀ W) (l : Z ⟶ W) (p : X ⊗ W ⟶ W ⊗ X) :
    (X ◁ (l ≫ rW.j)) ≫ baseReadPassage rW p ≫ (d.adjoint (l ≫ rW.j) ▷ X) = (X ◁ l) ≫ p ≫ (d.adjoint l ▷ X) :=
  restrict_conj_isometry d l rW.j rW.iso p

end Incl

section Probe

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))} {τ : Type}
  {Sh : ReadWords.Shores act' τ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read a)} {s : τ}

/-- **A range of the probe joined to the probe letter by a range-actual identity is a range of the probe for the
padding** (`Shores.rangeActual_chiL`, `Shores.rangeActual_chiMate`). -/
def ExchProbe.ofId (ha : Sh.ShoreActual s (Sh.rangeAct (Fine.pairOpenedAct R hV hp P pass B) rl))
    (hunit : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeUnit _)
      (rangeTensor _ (rl (.M s)) (rl (.Md s))) (Sh.sh s).S.A.unit)
    (rU : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read (.P s)))
    (hid : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rl (.P s)) rU (𝟙 _)) : ExchProbe B rl s where
  rU := rU
  chi := ((Sh.rangeActual_chiL rl s ha).comp (RangeActual.whiskerLeft (rl (.M s)) hid)).congr
    (by rw [MonoidalCategory.whiskerLeft_id]; exact Category.comp_id _)
  mate := ((Sh.rangeActual_chiMate rl s ha hunit).comp (RangeActual.whiskerRight hid (rl (.Md s)))).congr
    (by rw [MonoidalCategory.id_whiskerRight]; exact Category.comp_id _)

end Probe

section Witness

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P} {g : SlotPerm (F.slotCount sort)}
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))} {τ : Type}
  {Sh : ReadWords.Shores act' τ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read a)} {s : τ}
  (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)
  (hS : ∀ u, (F.slotExchange sort g ⊗ₖ (1 : Matrix (Fine.wordTy Y u) (Fine.wordTy Y u) ℂ)) ∈ B.mem u u)
  (U : ExchProbe B rl s) {Yb : BimCat (Fine.cornerRefFrobenius hV)} (W : ExchSite B g Yb)

local notation "rd" => Words.real (Fine.letterRead R hV hp P pass)

include hcard hA h_vv hS in
/-- **The witness at the second position of a passage of the probe through the realized lift** (Lemma 15.16, the first
passage, `R₁ = (e_Y ⊗ e_P) B_P(T) (e_P ⊗ e_Y)`): a passage `cPT = B_P(T)` of the probe through the realization word
of the lift at the first position, read in its base word and range-actual, restricts to a passage `F₀` of the probe
through the lift at the first position (`exchPass₁`); when `F₀` is unitary and natural for the product and the unit of
the probe, the supported relative passage `exchR₁` is related to it with the exchange erased and reads
`(P ◁ jY) B_P(T) (jYᴴ ▷ P)` (`exchR₁_related_cell`, `exchR₁_reads`). -/
theorem exchPass_nonempty₁ {cPT : Sh.read (.P s) ⊗ rd W.rT₀.base ⟶ rd W.rT₀.base ⊗ Sh.read (.P s)}
    (hPT : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ U.rU (rangeBase _ W.rT₀.base))
      (rangeTensor _ (rangeBase _ W.rT₀.base) U.rU) cPT)
    (hu : exchPass₁ s W.rT₀ cPT ≫ BimCat.bimMonoidalDagger.adjoint (exchPass₁ s W.rT₀ cPT) = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint (exchPass₁ s W.rT₀ cPT) ≫ exchPass₁ s W.rT₀ cPT = 𝟙 _)
    (hmul : MoritaDict.Rel (MoritaDict.tens (exchPass₁ s W.rT₀ cPT) (exchPass₁ s W.rT₀ cPT))
      (exchPass₁ s W.rT₀ cPT) (Sh.sh s).S.X.mulP (Sh.sh s).S.X.mulP)
    (hunit : MoritaDict.Rel (MoritaDict.unitDict W.T₀) (exchPass₁ s W.rT₀ cPT) (Sh.sh s).S.X.unitP
      (Sh.sh s).S.X.unitP) :
    Nonempty (ExchPass B g rl s U W
      ((Sh.read (.P s) ◁ W.jY) ≫ cPT ≫ (BimCat.bimMonoidalDagger.adjoint W.jY ▷ Sh.read (.P s)))) :=
  ⟨⟨exchPass₁ s W.rT₀ cPT, exchPass₁_actual s W.rT₀ hPT, hu, hmul, hunit, exchR₁ s g W.rT₀ U.rU cPT,
    exchR₁_related_cell s g W.rT₀ hcard hA h_vv hPT, exchR₁_reads s g W.rT₀ W.jY hS W.hb₀ W.hY hPT⟩⟩

include hcard hA h_vv hS in
/-- **The witness at the second position of the inverse of the passage of the realized lift through the probe**
(Lemma 15.16, the second passage, `R₂ = (e_Y ⊗ e_P) B_Y(U)ᴴ (e_P ⊗ e_Y)` with `B_Y(U)` the slot conjugate of
`B_{Y₀}(U)`): a passage `cTU = B_{Y₀}(U)` of the lift at the first position through the realization word of the probe,
read in its base word and range-actual, gives the inverse `F₀` of its restriction (`exchPass₂`); when `F₀` is unitary
and natural for the product and the unit of the probe, and the slot conjugate of the full member of `cTU` is the
supported passage `(jY ⊗ 1)ᴴ cYU (1 ⊗ jY)` of the carrier at the second position, the supported relative passage
`exchR₂` is related to `F₀` with the exchange erased and reads the inverse of the restriction of `cYU`
(`exchR₂_related_cell`, `exchR₂_reads`). -/
theorem exchPass_nonempty₂ {cTU : W.T₀ ⊗ rd U.rU.base ⟶ rd U.rU.base ⊗ W.T₀}
    (hTU : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ W.rT₀ (rangeBase _ U.rU.base))
      (rangeTensor _ (rangeBase _ U.rU.base) W.rT₀) cTU)
    (hu : exchPass₂ s U.rU cTU ≫ BimCat.bimMonoidalDagger.adjoint (exchPass₂ s U.rU cTU) = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint (exchPass₂ s U.rU cTU) ≫ exchPass₂ s U.rU cTU = 𝟙 _)
    (hmul : MoritaDict.Rel (MoritaDict.tens (exchPass₂ s U.rU cTU) (exchPass₂ s U.rU cTU)) (exchPass₂ s U.rU cTU)
      (Sh.sh s).S.X.mulP (Sh.sh s).S.X.mulP)
    (hunit : MoritaDict.Rel (MoritaDict.unitDict W.T₀) (exchPass₂ s U.rU cTU) (Sh.sh s).S.X.unitP
      (Sh.sh s).S.X.unitP)
    (hbB₀ : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (.tensor W.rT₀.base U.rU.base))
      (Fine.wordData R hV hp P pass (.tensor U.rU.base W.rT₀.base))
      (Fine.FrameBank.cmp (R := R) (exchB0 s W.rT₀ U.rU cTU)))
    {cYU : Yb ⊗ rd U.rU.base ⟶ rd U.rU.base ⊗ Yb}
    (hBY : (Fine.slotConjHom hV hp P pass g hbB₀).hom =
      BimCat.bimMonoidalDagger.adjoint (W.jY ⊗ₘ 𝟙 (rd U.rU.base)) ≫ cYU ≫ (𝟙 (rd U.rU.base) ⊗ₘ W.jY)) :
    Nonempty (ExchPass B g rl s U W (exchPass₂ s U.rU cYU)) :=
  ⟨⟨exchPass₂ s U.rU cTU, exchPass₂_actual s W.rT₀ hTU, hu, hmul, hunit, exchR₂ s g W.rT₀ U.rU cTU,
    exchR₂_related_cell s g W.rT₀ hcard hA h_vv hTU, exchR₂_reads s g W.rT₀ W.jY hS W.hb₀ W.hY W.isoY hTU hbB₀ hBY⟩⟩

end Witness

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} (h_vv : V * Vᴴ = 1) (g : SlotPerm (F.slotCount sort))
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}

include h_vv in
/-- **The slot conjugate of a member reading a map has the conjugated matrix** (Lemma 13.27): when the compression `G`
of a member reads `f` (`wordTransport f = cmpHom G`), the slot conjugate `slotConjHom g` has the matrix `B_v f B_uᴴ`,
`B` the slot actions on the readings of the base words. -/
theorem mat_slotConjHom {u v : Word L} {G : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hG : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v) G)
    {f : Words.real (letterRead R hV hp P pass) u ⟶ Words.real (letterRead R hV hp P pass) v}
    (e : wordTransport R hV hp P pass f = OpenedCarrierData.cmpHom G hG) :
    BimCat.mat (slotConjHom hV hp P pass g hG).hom =
      (baseWordTwist R hV hp h_vv g P pass v).U * BimCat.mat f * ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ := by
  have ef : f = (wordIso R hV hp P pass u).hom ≫ OpenedCarrierData.cmpHom G hG ≫ (wordIso R hV hp P pass v).inv := by
    have e' : (wordIso R hV hp P pass u).inv ≫ f ≫ (wordIso R hV hp P pass v).hom = OpenedCarrierData.cmpHom G hG :=
      e
    rw [← e']
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have tu := wordIso_twist R hV hp h_vv g P pass u
  have tv := wordIso_twist R hV hp h_vv g P pass v
  have iv : BimCat.mat (wordIso R hV hp P pass v).inv * BimCat.mat (wordIso R hV hp P pass v).hom = 1 := by
    rw [← BimCat.mat_comp, Iso.hom_inv_id, BimCat.mat_id]
  have vi : BimCat.mat (wordIso R hV hp P pass v).hom * BimCat.mat (wordIso R hV hp P pass v).inv = 1 := by
    rw [← BimCat.mat_comp, Iso.inv_hom_id, BimCat.mat_id]
  have tv' : BimCat.mat (wordIso R hV hp P pass v).inv * (carrierTwist R hV hp h_vv g (wordCar P v) (pass v)).U =
      (baseWordTwist R hV hp h_vv g P pass v).U * BimCat.mat (wordIso R hV hp P pass v).inv := by
    calc _ = BimCat.mat (wordIso R hV hp P pass v).inv * (carrierTwist R hV hp h_vv g (wordCar P v) (pass v)).U *
          (BimCat.mat (wordIso R hV hp P pass v).hom * BimCat.mat (wordIso R hV hp P pass v).inv) := by
          rw [vi, Matrix.mul_one]
      _ = BimCat.mat (wordIso R hV hp P pass v).inv *
          ((carrierTwist R hV hp h_vv g (wordCar P v) (pass v)).U * BimCat.mat (wordIso R hV hp P pass v).hom) *
          BimCat.mat (wordIso R hV hp P pass v).inv := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [tv, ← Matrix.mul_assoc, iv, Matrix.one_mul]
  have tu' : ((carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).U)ᴴ * BimCat.mat (wordIso R hV hp P pass u).hom =
      BimCat.mat (wordIso R hV hp P pass u).hom * ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ := by
    calc _ = ((carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).U)ᴴ * BimCat.mat (wordIso R hV hp P pass u).hom *
          ((baseWordTwist R hV hp h_vv g P pass u).U * ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ) := by
          rw [(baseWordTwist R hV hp h_vv g P pass u).mul_adj, Matrix.mul_one]
      _ = ((carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).U)ᴴ *
          (BimCat.mat (wordIso R hV hp P pass u).hom * (baseWordTwist R hV hp h_vv g P pass u).U) *
          ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← tu, ← Matrix.mul_assoc, (carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).adj_mul,
            Matrix.one_mul]
  change BimCat.mat ((wordIso R hV hp P pass u).hom ≫ _ ≫ (wordIso R hV hp P pass v).inv) = _
  rw [BimCat.mat_comp, BimCat.mat_comp, cmpHom_slotConj R hV hp h_vv g P pass hG, ef, BimCat.mat_comp,
    BimCat.mat_comp]
  simp only [Matrix.mul_assoc]
  rw [tu', ← Matrix.mul_assoc (BimCat.mat (wordIso R hV hp P pass v).inv), tv', Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Chains.BimCat.LiftTwist

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure ReadWords
open SymPlGH.Decision.Spaces (Word)

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}
  {L : Type} {read : L → BimCat F} {act : ActualClass (dagger read (bimMonoidalDagger (F := F)))}
  {D : ChainData (dagger read (bimMonoidalDagger (F := F))) act}
  {uL : ∀ b, TwistIso a (SymPlGH.Decision.Spaces.Words.real read (D.letter b))
    (SymPlGH.Decision.Spaces.Words.real read (D.letter b))}
  {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {UR : ∀ k, D.UnitRealization (S k)}
  {m : ℕ} {k₁ k₂ : Pk} {X₁ X₂ : Words read} {j₁ : X₁ ⟶ (S k₁).power m} {j₂ : X₂ ⟶ (S k₂).power m}
  (T : LiftTwist D uL UR m k₁ k₂ j₁ j₂)
  (iso₁ : j₁ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j₁ = 𝟙 X₁)
  (iso₂ : j₂ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j₂ = 𝟙 X₂)

/-- **The passages of the sub-objects through a word in the wire are intertwined** by the twisted unitaries of the
word and of the sub-objects: the cable of the intertwined passages through the letters (`letters_twist`,
`cablePassage_twist`). -/
theorem wordPassage_twist
    (c₁ : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j₁ ≫ j₁) ▷ D.letter b) ≫
      ((S k₁).powerPassage b m).map =
        ((S k₁).powerPassage b m).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j₁ ≫ j₁)))
    (c₂ : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j₂ ≫ j₂) ▷ D.letter b) ≫
      ((S k₂).powerPassage b m).map =
        ((S k₂).powerPassage b m).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j₂ ≫ j₂)))
    (W : List Bool) :
    ((wordTwist D D uL W).tensor (T.range iso₁ iso₂)).U *
        mat (D.cablePassage (fun b => ((S k₁).powerPassage b m).restrict j₁ iso₁ (c₁ b)) W).map.hom =
      mat (D.cablePassage (fun b => ((S k₂).powerPassage b m).restrict j₂ iso₂ (c₂ b)) W).map.hom *
        ((T.range iso₁ iso₂).tensor (wordTwist D D uL W)).U :=
  cablePassage_twist D D uL _ _ (T.range iso₁ iso₂) (fun b => T.letters_twist iso₁ iso₂ b c₁ c₂) W

end SymPlGH.Evaluation.Odd.Chains.BimCat.LiftTwist
