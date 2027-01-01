module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjVector
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireSeed
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The seed tensor of a word in the wire at the cell is an opening (Section 15)

Section 15 (the seed `v` of `W` is the opening of the literal state `w`, the dual seed at `Wᵛ`; the units
and the seed are fed, all transparent), Lemma 15.16, Lemma 15.17
(the base change: the realisation `F_B(f) = 1_B ⊗ f` at the last pair of slots).

* `realize_rstate_wire`: over the realized alphabet of the detectors the product state of the word of a list
  realizes as the seed tensor `wordSeed` of the list; so it is natural for every total-zero lift
  (`realize_rstate_wire_natural`).
* At the cell of a support pair: the seed reads as `1 ⊗ w` (`cellRead_seed`), the dual seed and every seed tensor are
  actual and read as openings `1 ⊗ G` (`cellRead_dualSeed`, `cellRead_wordSeed`); a map whose realization is actual
  and reads as an opening transports to that opening (`cellTransport_of_read`). For the seed tensor `cellWireSeed l`
  of the word of a list: it is natural for the word passage of every lift of the cell (`cellWireSeed_natural`), and
  its transport is fixed by the conjugation by every unitary of the reference (`cellWireSeed_kronConj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section WireSeedRealized

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)

/-- **The product state of the word of a list, realized, is the seed tensor of the list.** -/
theorem rstate_rincl_wire : ∀ l : List Bool,
    (liftAlphabet real ru X hru fix).rstate (wire (lobj X) l) ≫ (liftAlphabet real ru X hru fix).rincl
      (wire (lobj X) l) = wordSeed D ((liftAlphabet real ru X hru fix).rword (wire (lobj X) l))
  | [] => Category.comp_id _
  | b :: l => by
    rw [rincl_wire_cons]
    change ((λ_ (𝟙_ C)).inv ≫ (wireState D b ⊗ₘ (liftAlphabet real ru X hru fix).rstate (wire (lobj X) l))) ≫
        (D.letter b ◁ (liftAlphabet real ru X hru fix).rincl (wire (lobj X) l)) =
      (λ_ (𝟙_ C)).inv ≫ (wireState D b ⊗ₘ wordSeed D ((liftAlphabet real ru X hru fix).rword (wire (lobj X) l)))
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, rstate_rincl_wire l]

/-- **The realization of the product state of the word of a list is the seed tensor of the list.** -/
theorem realize_rstate_wire (l : List Bool) :
    (liftAlphabet real ru X hru fix).realize (U := FreeMonoidalCategory.unit)
      ((liftAlphabet real ru X hru fix).rstate (wire (lobj X) l)) =
      wordSeed D ((liftAlphabet real ru X hru fix).rword (wire (lobj X) l)) := by
  unfold Realized.realize
  change d.adjoint (𝟙 (𝟙_ C)) ≫ _ = _
  rw [d.adjoint_id, Category.id_comp]
  exact rstate_rincl_wire real ru X hru fix l

omit [D.FamilyLaws S] in
/-- **Induction along the seed tensors**: a property of the states of the words holding at the unit and stable under
the product with the state of a wire holds at every seed tensor. -/
theorem wordSeed_induction {Pr : ∀ T : List Bool, (𝟙_ C ⟶ D.wordObj T) → Prop} (h0 : Pr [] (𝟙 _))
    (hc : ∀ (b : Bool) (T : List Bool) (s : 𝟙_ C ⟶ D.wordObj T), Pr T s →
      Pr (b :: T) ((λ_ (𝟙_ C)).inv ≫ (wireState D b ⊗ₘ s))) :
    ∀ T : List Bool, Pr T (wordSeed D T)
  | [] => h0
  | b :: T => hc b T _ (wordSeed_induction h0 hc T)

end WireSeedRealized

section Openings

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The product of two openings is the opening of the product. -/
theorem opening_mul_opening {A B E : Type} [Fintype B] (G : Matrix E B ℂ) (H : Matrix B A ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ G) * ((1 : Matrix X X ℂ) ⊗ₖ H) = (1 : Matrix X X ℂ) ⊗ₖ (G * H) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- The identity is an opening. -/
theorem exists_one_eq_one_kron {A : Type} [Fintype A] [DecidableEq A] :
    ∃ G : Matrix A A ℂ, (1 : Matrix (X × A) (X × A) ℂ) = (1 : Matrix X X ℂ) ⊗ₖ G :=
  ⟨1, Matrix.one_kronecker_one.symm⟩

/-- **A cup, an adjoint state beside a letter and a unitor of openings compose to an opening**: the reading of the dual
seed from the readings of the cup, the seed and the right unitor. -/
theorem opening_dual {Za Ya Ya' Yr Ye : Type} [Fintype Za] [DecidableEq Za] [Fintype Ya] [DecidableEq Ya]
    [Fintype Ya'] [DecidableEq Ya'] [Fintype Yr] [DecidableEq Yr] [Fintype Ye] [DecidableEq Ye]
    {c : Matrix (Za × X) (X × Za) ℂ} (hc : cᴴ * c = 1)
    {Rc : Matrix (X × (Za × Ya)) (X × Ye) ℂ} {Rw : Matrix (X × (Za × Ya')) (X × (Za × Ya)) ℂ}
    {Rs : Matrix (X × Ya) (X × Ya') ℂ} {Rρ : Matrix (X × Yr) (X × (Za × Ya')) ℂ}
    {Rρi : Matrix (X × (Za × Ya')) (X × Yr) ℂ} {cp : Matrix (Za × Ya) Ye ℂ} {w : Matrix Ya Ya' ℂ}
    {Q : Matrix Yr (Za × Ya') ℂ}
    (ec : Rc = (1 : Matrix X X ℂ) ⊗ₖ cp) (es : Rs = (1 : Matrix X X ℂ) ⊗ₖ w) (ew : Rw = ltensorMat c Rsᴴ)
    (eρ : Rρ = Rρiᴴ) (eρi : Rρi = ((1 : Matrix X X ℂ) ⊗ₖ Q)ᴴ) :
    ∃ G : Matrix Yr Ye ℂ, (Rρ * Rw) * Rc = (1 : Matrix X X ℂ) ⊗ₖ G := by
  subst ec es ew eρ eρi
  rw [conjTranspose_conjTranspose, conjTranspose_one_kron, Frames.ltensorMat_one_kron c hc, opening_mul_opening,
    opening_mul_opening]
  exact ⟨_, rfl⟩

/-- **A state beside a seed tensor after the inverse unitor, all openings, is an opening**: the reading of the seed
tensor of a word with a first letter. -/
theorem opening_cons {Yv Yu Yv' Yu' Yl : Type} [Fintype Yv] [DecidableEq Yv] [Fintype Yu] [DecidableEq Yu]
    [Fintype Yv'] [DecidableEq Yv'] [Fintype Yu'] [DecidableEq Yu'] [Fintype Yl] [DecidableEq Yl]
    {c : Matrix (Yv × X) (X × Yv) ℂ} (hc : cᴴ * c = 1)
    {RT : Matrix (X × (Yv × Yv')) (X × (Yu × Yu')) ℂ} {Rh : Matrix (X × Yv') (X × Yu') ℂ}
    {Rg : Matrix (X × Yv) (X × Yu) ℂ} {Rl : Matrix (X × (Yu × Yu')) (X × Yl) ℂ}
    {H : Matrix Yv' Yu' ℂ} {G : Matrix Yv Yu ℂ} {L : Matrix Yl (Yu × Yu') ℂ}
    (eT : RT = ltensorMat c Rh * rtensorMat Rg Yu') (eh : Rh = (1 : Matrix X X ℂ) ⊗ₖ H)
    (eg : Rg = (1 : Matrix X X ℂ) ⊗ₖ G) (el : Rl = ((1 : Matrix X X ℂ) ⊗ₖ L)ᴴ) :
    ∃ G' : Matrix (Yv × Yv') Yl ℂ, RT * Rl = (1 : Matrix X X ℂ) ⊗ₖ G' := by
  subst eT eh eg el
  rw [conjTranspose_one_kron, Frames.ltensorMat_one_kron c hc, Frames.rtensorMat_one_kron, opening_mul_opening,
    opening_mul_opening]
  exact ⟨_, rfl⟩

end Openings

/-- **A member opened by the slots before the last two with an opening at the last two compresses to the opening.** -/
theorem cmp_of_pairOpened {σ : Type} [Fintype σ] [DecidableEq σ] {F : Frames.CodeFamily σ} {n : ℕ}
    {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya]
    [Fintype Yb] [DecidableEq Yb] {Mb : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (Fine.lastTwo sort) × Yb) (F.Tup (Fine.lastTwo sort) × Ya) ℂ} (hpo : Fine.PairOpened sort Mb f)
    {G : Matrix Yb Ya ℂ} (hf : f = (1 : Matrix (F.Tup (Fine.lastTwo sort)) (F.Tup (Fine.lastTwo sort)) ℂ) ⊗ₖ G) :
    FrameBank.cmp (R := R) Mb = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ G := by
  subst hf
  rw [hpo.eq_lastPairOpen, ← (Fine.pairOpened_one_kron G sort).eq_lastPairOpen]
  exact FrameBank.cmp_one_kron _

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Decision.Spaces


open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.AlphY Notation.CRY_2 Notation.RngY
  Notation.JCY_2 Notation.BWY Notation.YB Notation.PBY Notation.TUPY Notation.EWY Notation.FRY Notation.WTY

/-! The readings at the cell used below, with the data of the cell. -/

open scoped Notation.CRcomp Notation.CRadj Notation.CRtens_CRid_etc Notation.CRwl Notation.CPmagic Notation.CLcoiso
  Notation.CWcoiso Notation.CTY Notation.CBaseY Notation.BBY Notation.JRY Notation.PUY Notation.CRluw

/-- **The seed of the wire transported to the base words is the opened literal state** (Section 15): the unit comparison
followed by the opening of the literal `w`. -/
theorem cell_extHom_seed :
    ReadWords.extHom (fun a => ((RngY) a).j) (ExtCY).seed =
      (InducedCategory.homMk ((unitCarrierIso Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PUY)).hom ≫
        carrierHom Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
          (OuterOpening.hom_unitC_of_literal Y.M.L1 Y.M.w_literal) (PUY) (cpass_whole Y.O.res Y.M.L1) ≫ 𝟙 _) :
        @Quiver.Hom (ReadWords.Words (JRY)) _ Word.empty (Word.letter (Sum.inl ShoreCharged.V))) := by
  apply InducedCategory.hom_ext
  calc (ReadWords.extHom (fun a => ((RngY) a).j) (ExtCY).seed).hom
      = BimCat.bimMonoidalDagger.adjoint (𝟙 _) ≫
          (𝟙 _ ≫ Y.M.shoreSeed Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.L1) ≫
            𝟙 _) ≫ 𝟙 _ := rfl
    _ = Y.M.shoreSeed Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.L1) := by
        rw [BimCat.bimMonoidalDagger.adjoint_id, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
    _ = _ := (seed_eq_unitState Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.L1
          (cpass_whole Y.O.res Y.M.L1) (PUY) _ _).trans (congrArg _ (Category.comp_id _).symm)

/-- **The seed of the wire reads at the cell as the identity of the points beside the literal `w`**
(Section 15: the seed
is the opening of the literal state `w`). -/
theorem cellRead_seed : (CRY) (ExtCY).seed = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ Y.M.w := by
  unfold cellRead
  rw [cell_extHom_seed Y]
  exact Fine.pairRead_wordHom (fun s => (Y.O.full s).le) (cellLastTwo_ne Y)
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) (B := BBY) (u := .empty)
    (v := .letter (Sum.inl ShoreCharged.V)) (OuterOpening.hom_unitC_of_literal Y.M.L1 Y.M.w_literal)
    ((jointFrameData Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.positive Y.conj Y.keep
      Y.roots).bank_opening Y.O.sort Y.hw)

/-- **The dual seed of the wire is actual and reads at the cell as an opening** (Lemma 15.16): the cup followed by
the adjoint seed, both openings beside the points. -/
theorem cellRead_dualSeed : dualSeed (ExtCY) ∈ (EActY).actual ∧
    ∃ G, (CRY) (dualSeed (ExtCY)) = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ G := by
  have hs := (EActY).adjoint_mem (ExtCY).seed_actual
  have hw := (EActY).whiskerLeft_mem (ExtCY).Wd hs
  have hri : (ρ_ (ExtCY).Wd).inv ∈ (EActY).actual := (AlphY).ι_actual (Sum.inl true)
  have hr : (ρ_ (ExtCY).Wd).hom ∈ (EActY).actual := (EActY).rightUnitor_mem _
  have hwr := (EActY).comp_mem hw hr
  refine ⟨(EActY).comp_mem (ExtCY).cup_actual hwr, ?_⟩
  have eρ : (CRY) (ρ_ (ExtCY).Wd).hom = ((CRY) (ρ_ (ExtCY).Wd).inv)ᴴ :=
    (congrArg (CRY) (LiftDagger.adjoint_rightUnitor_inv (d := EDagY) _).symm).trans ((CRadj) hri)
  have ew := ((CRwl) ((CLcoiso) true) hs).trans (congrArg _ ((CRadj) (ExtCY).seed_actual))
  obtain ⟨G, hG⟩ := opening_dual (cellFrame_unitary Y ((ExtCY).letter true)).2 (cellRead_cup Y) (cellRead_seed Y) ew
    eρ (cellRead_rightUnitor_inv_wire Y ((CLcoiso) true))
  exact ⟨G, ((CRcomp) (ExtCY).cup_actual hwr).trans ((congrArg (· * (CRY) (ExtCY).cup) ((CRcomp) hw hr)).trans hG)⟩

/-- **The state of a wire is actual and reads at the cell as an opening.** -/
theorem cellRead_wireState (b : Bool) : wireState (ExtCY) b ∈ (EActY).actual ∧
    ∃ G, (CRY) (wireState (ExtCY) b) = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ G := by
  cases b
  · exact ⟨(ExtCY).seed_actual, _, cellRead_seed Y⟩
  · exact cellRead_dualSeed Y

set_option maxHeartbeats 750000 in
/-- **The seed tensor of a word in the wire is actual and reads at the cell as an opening** (Section 15). -/
theorem cellRead_wordSeed (T : List Bool) : wordSeed (ExtCY) T ∈ (EActY).actual ∧
    ∃ G, (CRY) (wordSeed (ExtCY) T) = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ G := by
  refine wordSeed_induction (D := ExtCY) (Pr := fun T s => s ∈ (EActY).actual ∧
    ∃ G, (CRY) s = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ G) ⟨(EActY).id_mem _, ?_⟩ ?_ T
  · obtain ⟨G, hG⟩ := exists_one_eq_one_kron (X := TUPY) (A := WTY (𝟙_ (EWY)))
    exact ⟨G, ((CRid) (extCoiso_empty _)).trans hG⟩
  · intro b T s hs
    obtain ⟨hA, G, hG⟩ := hs
    obtain ⟨hB, H, hH⟩ := cellRead_wireState Y b
    have ht := actual_tensorHom_mem (EActY) hB hA
    have hl : (λ_ (𝟙_ (EWY))).inv ∈ (EActY).actual :=
      ChainData.leftUnitor_inv_actual (act := EActY) _
    refine ⟨(EActY).comp_mem hl ht, ?_⟩
    obtain ⟨G', hG'⟩ := opening_cons (cellFrame_unitary Y ((ExtCY).letter b)).2 ((CRtens) hB hA) hG hH
      ((CRluw) (extCoiso_empty _))
    exact ⟨G', ((CRcomp) hl ht).trans hG'⟩

/-- **A map whose realization is actual and reads at the cell as an opening transports to that opening.** -/
theorem cellTransport_of_read {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {φ : (ExtCY).wordObj ((AlphY).rword U) ⟶ (ExtCY).wordObj ((AlphY).rword W)} (hr : (AlphY).realize g.hom = φ)
    (hφ : φ ∈ (EActY).actual)
    {G : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (hG : (CRY) φ = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ G) :
    (CTY) g = (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ G := by
  subst hr
  have hφ' := ReadWords.extHom_actual (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) _ hφ
  obtain ⟨Mb, -, hpo, -, g', hb, hgM, e⟩ := Fine.pairReads_pairRead hφ'
  exact (cellTransport_of_openedTr Y (g := g) ⟨hb, e⟩).trans (hgM.trans (cmp_of_pairOpened hpo hG))

/-- **The seed tensor of a word in the wire** as a map of words over the alphabet of the cell: the product state of
the word. -/
def cellWireSeed (l : List Bool) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ wire (LObjY) l :=
  InducedCategory.homMk ((AlphY).rstate (wire (LObjY) l))

/-- **The realization of the seed tensor of a word in the wire is the seed tensor of its realization word.** -/
theorem realize_cellWireSeed (l : List Bool) :
    (AlphY).realize (cellWireSeed Y l).hom = wordSeed (ExtCY) ((AlphY).rword (wire (LObjY) l)) :=
  realize_rstate_wire _ _ _ _ _ l

end RNatCell

end SymPlGH.Evaluation.Odd.Record
