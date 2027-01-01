module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFullPassage
public import SymPlGH.Evaluation.Odd.Fine.WordFrameIncl

@[expose] public section

attribute [local simp] Function.swap

/-!
# The full-frame padded passage on the regular padded space (Lemma 15.16)

Lemma 15.16 (the padding: with `M := pW`, `H := Wᵛp` and `Z_T := M T H`, conjugating the padded
relative crossing by the two
presentations gives the ordinary unitary `D_L ⊗ Z_T → Z_T ⊗ D_L`), Section 15 (the realisation at the last pair of
slots), Lemma 13.28 (the cable transports the regular pattern).

Over the members of a frame bank opened by the slots before the last two, for ranges `Z` (the padded word `Z_T`) and
`D` (the cut probe) of actual projections, `J = J_u j_Z` the frame coordinates of `Z` (`rangeFrame`, an isometry,
`rangeFrame_isometry`) and the full members `E_T`, `N_T` of the range projection of `Z` and of a transported passage
`c : D ⊗ Z → Z ⊗ D`:

* `padRangeMember_mul_rangeFrame`: `E_T J = J`;
* `padPass_restrict`: **The restriction identity on the range of `E_T`** through an isometry `ι`, the restricted
  full-frame passage `c^A` of `Fine.rangePass` satisfies `c^A (1 ⊗ J_T) = (J_T ⊗ 1) c_T` with `J_T = ιᴴ J` an isometry
  (`restrictFrame_isometry`) and `c_T = P' c Pᴴ`, `P`, `P'` the free presentations of the cut of `D` (followed by the
  comparison of the base word of `D` with its opening): the full member of the passage, read through them, is `c`;
  `padPass_restrict_adj` is the adjoint form `(J_Tᴴ ⊗ 1) c^A = c_T (1 ⊗ J_Tᴴ)`;
* `padPass_restrict_unitary`: `c^A` is unitary when `c` is, from the Gram identities of `N_T`;
* `wordPadding_readSq`: `c_T` is the ordinary passage: the padded square of a passage of the probe letter, read
  through the padded presentations of `wordPadding`, is `P' [padPass χ χ' r] Pᴴ`;
* `Shores.chainPadding_readSq`, `Shores.chainPadding_restrict`: the same at a shore of shores on one wire, for the
  padded passage of the descended probe of the shore through a carrier read as a range and the padded presentations
  `Shores.chainPadding`, with the cut of the base word of `D` by the seed position.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces
open scoped Kronecker

section Members

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Frames.CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}

variable {Z D : BimCat (Fine.cornerRefFrobenius hV)}
  (rZ : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) Z)
  (rD : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) D)

/-- **The frame coordinates of a range**: the frame coordinates of its base word after its inclusion. -/
abbrev rangeFrame : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) Z.bim.ι ℂ :=
  Fine.wordFrameIncl R hV hp P pass rZ.base * BimCat.mat rZ.j

/-- The range letter is an isometry: its adjoint times it is the identity. -/
theorem rangeLetter_mat_adjoint_mul : BimCat.mat (BimCat.bimMonoidalDagger.adjoint rZ.j) * BimCat.mat rZ.j = 1 := by
  rw [← BimCat.mat_comp, rZ.iso, BimCat.mat_id]

/-- **The frame coordinates of a range are an isometry.** -/
theorem rangeFrame_isometry : (rangeFrame rZ)ᴴ * rangeFrame rZ = 1 := by
  rw [rangeFrame, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Fine.wordFrameIncl R hV hp P pass rZ.base)ᴴ, Fine.wordFrameIncl_isometry, Matrix.one_mul]
  exact rangeLetter_mat_adjoint_mul rZ

/-- **The frame coordinates of a range lie in the range of the full member of its range projection**: `E_T J = J`. -/
theorem padRangeMember_mul_rangeFrame : padRangeMember B rZ * rangeFrame rZ = rangeFrame rZ := by
  have h := Fine.fullMember_mul_wordFrameIncl (B := B) rZ.proj
  rw [rangeFrame, ← Matrix.mul_assoc]
  change Fine.fullMember R hV hp P pass B (baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j)) *
    Fine.wordFrameIncl R hV hp P pass rZ.base * BimCat.mat rZ.j = _
  rw [h]
  change Fine.wordFrameIncl R hV hp P pass rZ.base *
    BimCat.mat (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) * BimCat.mat rZ.j = _
  rw [BimCat.mat_comp, Matrix.mul_assoc, Matrix.mul_assoc, rangeLetter_mat_adjoint_mul rZ, Matrix.mul_one]

/-- **The restricted frame coordinates are an isometry**: `J_T = ιᴴ J` with `ι ιᴴ = E_T`. -/
theorem restrictFrame_isometry {K : Type} [Fintype K] {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ}
    (range : ι * ιᴴ = padRangeMember B rZ) : (ιᴴ * rangeFrame rZ)ᴴ * (ιᴴ * rangeFrame rZ) = 1 := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc ι, range,
    padRangeMember_mul_rangeFrame, rangeFrame_isometry]

variable {c : D ⊗ Z ⟶ Z ⊗ D}
  (hc : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rD rZ) (rangeTensor _ rZ rD) c)

include hc

/-- **The restricted full-frame passage reduces to the passage read through the free presentations** (Lemma 15.16):
on the range of `E_T` through an isometry `ι`, `c^A (1 ⊗ J_T) = (J_T ⊗ 1) (P' c Pᴴ)` with `J_T = ιᴴ J`, when the
left free presentation `P` of the cut is a coisometry. The full member of the passage, read through the free
presentations of the cut, is the passage: `N_T Πᴴ (1 ⊗ J) P = (J ⊗ 1) P' c` (`Fine.wordFrameIncl_tensor_left`,
`Fine.fullMember_mul_tensor`, `Fine.wordFrameIncl_tensor_right`). -/
theorem padPass_restrict {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ} (range : ι * ιᴴ = padRangeMember B rZ)
    (hPl : Fine.presentCut R hV hp (Fine.wordCar P rD.base) Z (pass rD.base)
        (rD.j ≫ (Fine.wordIso R hV hp P pass rD.base).hom) *
      (Fine.presentCut R hV hp (Fine.wordCar P rD.base) Z (pass rD.base)
        (rD.j ≫ (Fine.wordIso R hV hp P pass rD.base).hom))ᴴ = 1) :
    Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι *
        ((1 : Matrix (Fine.wordTy Y rD.base) (Fine.wordTy Y rD.base) ℂ) ⊗ₖ (ιᴴ * rangeFrame rZ)) =
      ((ιᴴ * rangeFrame rZ) ⊗ₖ (1 : Matrix (Fine.wordTy Y rD.base) (Fine.wordTy Y rD.base) ℂ)) *
        (Fine.presentCutRight R hV hp (Fine.wordCar P rD.base) Z (pass rD.base)
            (rD.j ≫ (Fine.wordIso R hV hp P pass rD.base).hom) * Fine.balMat c *
          (Fine.presentCut R hV hp (Fine.wordCar P rD.base) Z (pass rD.base)
            (rD.j ≫ (Fine.wordIso R hV hp P pass rD.base).hom))ᴴ) :=
  Fine.rangePass_present
    ((congrArg (fun X => padPassMember B rZ rD c * X)
        (Fine.wordFrameIncl_tensor_left rD.j rZ.j (rangeTensor _ rD rZ).j rfl).symm).trans
      ((Fine.fullMember_mul_tensor (rangeTensor _ rD rZ).j (rangeTensor _ rZ rD).j c hc
          (rangeTensor _ rD rZ).iso).trans
        (congrArg (fun X => X * BimCat.mat c)
          (Fine.wordFrameIncl_tensor_right rD.j rZ.j (rangeTensor _ rZ rD).j rfl))))
    hPl (padRangeMember_mul_rangeFrame rZ) range

omit hc in
include hc in
/-- **The restricted full-frame passage is unitary** (Lemma 15.16: the padded passage is unitary on all of
`D_L ⊗ Z_T`), when `c` is, from the Gram identities of `N_T`. -/
theorem padPass_restrict_unitary (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1) (h_vv : V * Vᴴ = 1)
    (uc : c ≫ BimCat.bimMonoidalDagger.adjoint c = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint c ≫ c = 𝟙 _)
    (hL : BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ (rangeTensor _ rD rZ).j =
      Words.real (Fine.letterRead R hV hp P pass) rD.base ◁ (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j))
    (hR : BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rZ rD).j ≫ (rangeTensor _ rZ rD).j =
      (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ Words.real (Fine.letterRead R hV hp P pass) rD.base)
    {K : Type} [Fintype K] [DecidableEq K] {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = padRangeMember B rZ) :
    (Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι)ᴴ *
        Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι = 1 ∧
      Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι *
        (Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι)ᴴ = 1 :=
  Fine.rangePass_unitary
    (SymPlGH.Evaluation.Frames.CodeFamily.cablePass_unitary _ fun i => (Fine.wordCar P rD.base).magic (sort i)).1
    (padRangeMember_mul_self hcard hA h_vv) (padPassMember_gram hcard hA h_vv hc uc hL)
    (padPassMember_cogram hcard hA h_vv hc uc hR) iso range

end Members

section Padding

open ReadWords Detectors

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Frames.CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : Fine.CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {D : BimCat (Fine.cornerRefFrobenius hV)}
  (pP : Fine.CPass R V P) (ι : D ⟶ Fine.FO R hV hp P pP)
  {z : 𝟙_ (BimCat (Fine.cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (Fine.cornerRefFrobenius hV))}
  {L : Type} {read : L → BimCat (Fine.cornerRefFrobenius hV)} {m h x : L}

/-- **The ordinary passage is the padded passage read through the free presentations of the cut** (Lemma 15.16,
the padding: conjugating the padded relative crossing by the two presentations gives the ordinary unitary): for a
passage `F` of the probe letter through a word `A`, the padded square read through the padded presentations of
`wordPadding` is `P' [padPass χ χ' F] Pᴴ`, `P`, `P'` the left and the right free presentations of the cut beside the
padded word `(M ⊗ A) ⊗ H`. -/
theorem wordPadding_readSq (χ : D ⊗ read m ⟶ read m ⊗ read x)
    (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _) (χ' : read h ⊗ D ⟶ read x ⊗ read h)
    (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (Fine.FO R hV hp P pP)) (pF : UnitCommutes z (Fine.FO R hV hp P pP))
    (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
    (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
    (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g)
    {A : Words read} (Fm : @Quiver.Hom (Words read) _ (Word.tensor (.letter x) A) (Word.tensor A (.letter x))) :
    SymPlGH.Evaluation.Frames.Coord.mat
        ((Fine.wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.readSq Fm) =
      Fine.presentCutRight R hV hp P ((read m ⊗ Words.real read A) ⊗ read h) pP ι *
        Fine.balMat (Chains.padPass BimCat.bimMonoidalDagger χ χ'
          (show read x ⊗ Words.real read A ⟶ Words.real read A ⊗ read x from Fm.hom)) *
        (Fine.presentCut R hV hp P ((read m ⊗ Words.real read A) ⊗ read h) pP ι)ᴴ := by
  show Fine.presentCutRight R hV hp P ((read m ⊗ Words.real read A) ⊗ read h) pP ι *
      Fine.matBalR (padRightMap BimCat.bimMonoidalDagger χ' (read m) (Words.real read A)) *
      BimCat.mat ((read m ◁ (show read x ⊗ Words.real read A ⟶ Words.real read A ⊗ read x from Fm.hom)) ▷
        read h) *
      (Fine.presentCut R hV hp P ((read m ⊗ Words.real read A) ⊗ read h) pP ι *
        Fine.matBalL (padLeftMap BimCat.bimMonoidalDagger χ (Words.real read A) (read h)))ᴴ =
    Fine.presentCutRight R hV hp P ((read m ⊗ Words.real read A) ⊗ read h) pP ι *
      (Fine.matBalR (padRightMap BimCat.bimMonoidalDagger χ' (read m) (Words.real read A)) *
        BimCat.mat ((read m ◁ (show read x ⊗ Words.real read A ⟶ Words.real read A ⊗ read x from Fm.hom)) ▷
          read h) *
        (Fine.matBalL (padLeftMap BimCat.bimMonoidalDagger χ (Words.real read A) (read h)))ᴴ) *
      (Fine.presentCut R hV hp P ((read m ⊗ Words.real read A) ⊗ read h) pP ι)ᴴ
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Padding

section Shores

open ReadWords

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Frames.CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))} {τ : Type}
  (Sh : ReadWords.Shores act' τ)
  (rl : ∀ a, ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read a)) (s : τ)
  (ha : Sh.ShoreActual s (Sh.rangeAct (Fine.pairOpenedAct R hV hp P pass B) rl))
  (hunit : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeUnit _)
    (rangeTensor _ (rl (.M s)) (rl (.Md s))) (Sh.sh s).S.A.unit)

/-- **The padded square of a shore is the padded passage read through the free presentations of the cut** (Lemma 15.16,
the padding): `c_T = P' [padPass χ χ' F] Pᴴ` for the padded presentations `Shores.chainPadding`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.chainPadding_readSq (hsd : (Sh.sh s).S.A.SnakeDual)
    {A : Words Sh.read}
    (Fm : @Quiver.Hom (Words Sh.read) _ (Word.tensor (.letter (.P s)) A) (Word.tensor A (.letter (.P s))))
    (ι' : (Sh.sh s).S.X.DF.obj ⟶ Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base))
    (iso : ι' ≫ BimCat.adj ι' = 𝟙 _)
    (range : BimCat.adj ι' ≫ ι' =
      unitLeft (Sh.sh s).S.G.p (Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)))
    (pF : UnitCommutes (Sh.sh s).S.G.p
      (Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base))) :
    SymPlGH.Evaluation.Frames.Coord.mat
        ((Sh.chainPadding R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) s ι' iso range pF
          hsd).toPaddingData.readSq Fm) =
      Fine.presentCutRight R hV hp (Fine.wordCar P (rl (.D s)).base)
          ((Sh.read (.M s) ⊗ Words.real Sh.read A) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base) ι' *
        Fine.balMat (show (Sh.sh s).S.X.DF.obj ⊗ ((Sh.read (.M s) ⊗ Words.real Sh.read A) ⊗ Sh.read (.Md s)) ⟶
            ((Sh.read (.M s) ⊗ Words.real Sh.read A) ⊗ Sh.read (.Md s)) ⊗ (Sh.sh s).S.X.DF.obj from
          Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
            (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fm.hom) *
        (Fine.presentCut R hV hp (Fine.wordCar P (rl (.D s)).base)
          ((Sh.read (.M s) ⊗ Words.real Sh.read A) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base) ι')ᴴ :=
  wordPadding_readSq R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) ι' (read := Sh.read)
    (m := .M s) (h := .Md s) (x := .P s) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (Chains.evMate (Sh.sh s).S.X.chiL)
    (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF (Sh.sh s).S.M_supp
    (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.liftEA s).whiskerLeft_injective (Sh.liftEA_evNorm s) e)
    (fun e => (Sh.liftEA s).whiskerRight_md_injective (Sh.liftEA_evNorm s) e) Fm

include ha hunit in
/-- **The reduction at a shore: the restricted full-frame padded passage reduces to the ordinary passage** (Lemma 15.16,
the padding): for a passage `F` of the descended probe of the shore through a carrier `T` read as a range,
range-actual, and the cut `ι'` of the base word of `D` by the seed position (the comparison of `j_D` with the
opening), the restricted full-frame passage `c^A` of the padded passage satisfies `c^A (1 ⊗ J_T) = (J_T ⊗ 1) c_T`,
`J_T = ιᴴ J`, `c_T = P' [padPass χ χ' F] Pᴴ` the padded square of `F` read through the padded presentations of the
shore (`wordPadding_readSq`). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.chainPadding_restrict
    {T : BimCat (Fine.cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) T)
    (Fm : Sh.read (.P s) ⊗ T ⟶ T ⊗ Sh.read (.P s))
    (hr : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.P s)) rT)
      (rangeTensor _ rT (rl (.P s))) Fm)
    (ι' : (Sh.sh s).S.X.DF.obj ⟶ Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base))
    (hι : (rl (.D s)).j ≫ (Fine.wordIso R hV hp P pass (rl (.D s)).base).hom = ι')
    (iso : ι' ≫ BimCat.adj ι' = 𝟙 _)
    (range : BimCat.adj ι' ≫ ι' =
      unitLeft (Sh.sh s).S.G.p (Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)))
    (pF : UnitCommutes (Sh.sh s).S.G.p
      (Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)))
    {K : Type} [Fintype K] [DecidableEq K]
    {ιE : Matrix (F.Tup sort × Fine.wordTy Y (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))).base) K ℂ}
    (rangeE : ιE * ιEᴴ = padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s)))) :
    Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
        (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
          (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
            (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fm)) ιE *
        ((1 : Matrix (Fine.wordTy Y (rl (.D s)).base) (Fine.wordTy Y (rl (.D s)).base) ℂ) ⊗ₖ
          (ιEᴴ * rangeFrame (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))))) =
      ((ιEᴴ * rangeFrame (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s)))) ⊗ₖ
          (1 : Matrix (Fine.wordTy Y (rl (.D s)).base) (Fine.wordTy Y (rl (.D s)).base) ℂ)) *
        (Fine.presentCutRight R hV hp (Fine.wordCar P (rl (.D s)).base)
            ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base) ι' *
          Fine.balMat (show (Sh.sh s).S.X.DF.obj ⊗ ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) ⟶
              ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) ⊗ (Sh.sh s).S.X.DF.obj from
            Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
              (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fm) *
          (Fine.presentCut R hV hp (Fine.wordCar P (rl (.D s)).base)
            ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base) ι')ᴴ) := by
  have hZ : unitLeft (Sh.sh s).S.G.p ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) = 𝟙 _ := by
    rw [← unitLeft_whiskerRight, ← unitLeft_whiskerRight]
    change (unitLeft (Sh.sh s).S.G.p (Sh.sh s).S.A.M ▷ T) ▷ (Sh.sh s).S.A.Md = _
    rw [(Sh.sh s).S.M_supp, id_whiskerRight, id_whiskerRight]
    rfl
  have hPl : Fine.presentCut R hV hp (Fine.wordCar P (rl (.D s)).base)
        ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base)
        ((rl (.D s)).j ≫ (Fine.wordIso R hV hp P pass (rl (.D s)).base).hom) *
      (Fine.presentCut R hV hp (Fine.wordCar P (rl (.D s)).base)
        ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base)
        ((rl (.D s)).j ≫ (Fine.wordIso R hV hp P pass (rl (.D s)).base).hom))ᴴ = 1 := by
    rw [hι]
    exact (Fine.presentCut_unitary R hV hp (Fine.wordCar P (rl (.D s)).base) _ (pass (rl (.D s)).base) ι' iso range
      pF hZ).1
  have h8 := SymPlGH.Evaluation.Odd.Record.padPass_restrict
    (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
    (Sh.rangeActual_padPass rl s ha hunit rT hr) rangeE hPl
  rw [hι] at h8
  exact h8

end Shores

end SymPlGH.Evaluation.Odd.Record
