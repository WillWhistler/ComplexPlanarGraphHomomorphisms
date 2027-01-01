module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCell
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitRule
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection rule for the host of the cell from the rule for the two vacuum lifts (Lemma 15.16)

Lemma 15.16 (the projection rule for the passages of the vacua: the passage of `X^c` through
this object uses its passage through `A` and then through `T`), Lemmas 15.16 and 15.17 (the
passage of the host is the cable of the strands), Section 15 (the slot orbit).

The host of the cell at the bent datum with the wire (`cellWireCell`) has at every position of the slot orbit the slot
twists of the realized host of the code and of its passages at the base pair. For a class of maps closed under the
slot twists, the projection rule on the words of the wire follows from the rule for the record cables of the two
vacuum lifts through those words (`RNatCell.cellWireCell_projRule_of_lifts`): the rule at the positions is the rule at
the base (`WireCell.projRuleOn_of_twists`), every word of letters of the wire is the record word of a list of the
letters `W`, `Wᵛ` (`exists_eq_cellWord_wireListWord`), and the record cable of the host through it is natural as
soon as the record cables of the lifts are (`hostCable_natural_of_lifts`, `hostCable_rule_of_lifts`). The opened
composites, tensor products, identities and cables of the bent datum are those of the datum with the wire
(`ocomp_bendDatum_eq`, `otensor_bendDatum_eq`, `oid_bendDatum_eq`, `letterCable_bendDatum_eq`), which carries the rule
to the bent datum (`hostCable_rule_bend`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.StrandY_2

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.BraidedY

without_info_trees
open scoped Notation.cwe

without_info_trees
open scoped Notation.cwd

without_info_trees
open scoped Notation.rw

without_info_trees
open scoped Notation.RA

without_info_trees
open scoped Notation.Rb_3

without_info_trees
open scoped Notation.lawsb_3

without_info_trees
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



attribute [local irreducible] RecordDatum.bendDatum

/-- **A list of letters of one form is the image of a list.** -/
theorem _root_.List.exists_eq_map_of_forall {α β : Type*} (f : α → β) :
    ∀ w : List β, (∀ c ∈ w, ∃ b, c = f b) → ∃ l : List α, w = l.map f
  | [], _ => ⟨[], rfl⟩
  | c :: w, h => by
    obtain ⟨b, rfl⟩ := h c (by simp)
    obtain ⟨l, hl⟩ := List.exists_eq_map_of_forall f w fun d hd => h d (by simp [hd])
    exact ⟨b :: l, by rw [hl]; rfl⟩

/-- **Every word of letters of the wire is the record word of a list of the letters `W`, `Wᵛ`.** -/
theorem exists_eq_cellWord_wireListWord {Aw : Fin (Rn).letters → Prop} (hAw : ∀ c, Aw c → ∃ b, c = cw b)
    (w : List (Fin (Rn).letters)) (hw : ∀ c ∈ w, Aw c) : ∃ l : List Bool, w = cwd (wireListWord Y l) := by
  obtain ⟨l, rfl⟩ := List.exists_eq_map_of_forall (cw) w fun c hc => hAw c (hw c hc)
  exact ⟨l, congrArg (List.map (cw)) (rword_wireListWord Y l).symm⟩

section Rule

without_info_trees
variable {e : (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {mu : (BraidedY).hostDetector.obj ⊗ (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (BraidedY).hostDetector.obj}
  (K : CellWordCode Y (BraidedY).hostDetector.obj e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj ⟶
    Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj}
  (Pp : LetterPasses (AlphY) (BraidedY).hostDetector.obj e.hom Pi mu.hom u.hom)
  (hP : ∀ b, (Pp.pass b).map = ((BraidedY).hostDetector.pass (FreeMonoidalCategory.of (Sum.inl b))).hom)
  (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu) (hNu : CellNatural Y N R' X E u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (pass₀ : ∀ c : Fin (Rn).letters, (Rb).OMap (cellHostWord Y N R' X E (BraidedY).hostDetector.obj ++ [c])
    ([c] ++ cellHostWord Y N R' X E (BraidedY).hostDetector.obj))
  (hpass : ∀ b, pass₀ (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)
  (X₀ : (Rb).OMap (cellHostWord Y N R' X E (BraidedY).hostDetector.obj ++
      cellHostWord Y N R' X E (BraidedY).hostDetector.obj)
    (cellHostWord Y N R' X E (BraidedY).hostDetector.obj ++ cellHostWord Y N R' X E (BraidedY).hostDetector.obj))
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y N R' X E (BraidedY).hostDetector.obj)) (s₀ : ι → (Rb).Reg → X.L.K)
  (Inc : Type) (z : Inc → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K) (slotInc : (Rb).Perms → Inc → Inc)
  (slotGroup : Subgroup (Rb).Perms)
  (hp : ∀ c, (Rb).OBimod (lawsb) (pass₀ c)) (hX : (Rb).OBimod (lawsb) X₀)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
    (cellHostUnit Y N R' X E hK hO K) X₀ dB (c₀ i) (s₀ i))
  (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO K) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO K) (c₀ i))
  (z_central : ∀ d, (Rb).IsCentral (z d)) (z_star : ∀ d, (Rb).star (z d) = z d)
  (z_idem : ∀ d, (Rb).prod (z d) (z d) = z d)
  (z_letter : ∀ d c, RecordDatum.ocut (Rb) (z d) (RecordDatum.oid (lawsb) [c]) =
    RecordDatum.rcut (lawsb) (z d) (RecordDatum.oid (lawsb) [c]))
  (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X E hK hO K) =
    cellHostMul Y N R' X E hK hO K)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, (Rb).slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')

include hP hpass hNe in
/-- **The rule for the record cable of the host of the cell through the words of the letters of the wire**, from the
rule for the record cables of the two vacuum lifts (Lemmas 15.16 and 15.17). -/
theorem hostCable_rule_of_lifts {Aw : Fin (Rn).letters → Prop} (hAw : ∀ c, Aw c → ∃ b, c = cw b)
    {Act : ∀ {w : List (Fin (Rb).letters)}, (Rb).OMap w w → Prop}
    (hPA : (Rn).OLin (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _)))
    (hLA : ∀ l, (Rn).OLin (RLaws) (liftCable Y N R' X E hK hO true l))
    (hlift : ∀ (x : Bool) (l : List Bool) (J : (Rn).OMap (cwd (wireListWord Y l)) (cwd (wireListWord Y l))),
      Act J → (Rn).OBimod (RLaws) J → ∀ c : X.L.K, c ≠ 0 →
        RecordDatum.ocomp (RLaws) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
          RecordDatum.CableNat (RLaws) (liftCable Y N R' X E hK hO x l) J) :
    ∀ w : List (Fin (Rn).letters), (∀ c ∈ w, Aw c) → ∀ J : (Rn).OMap w w, Act J → (Rn).OBimod (RLaws) J →
      ∀ c : X.L.K, c ≠ 0 → RecordDatum.ocomp (RLaws) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
        RecordDatum.CableNat (RLaws) (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass₀ w) J := by
  intro w hw J hJ hb c hc idem
  have hex := exists_eq_cellWord_wireListWord Y N R' X E hAw w hw
  obtain ⟨l, rfl⟩ := hex
  exact hostCable_natural_of_lifts Y N R' X E hK hO K Pp hP pass₀ hpass hNe l hb hPA (hLA l)
    fun x => hlift x l J hJ hb c hc idem

/-- The composite of opened maps of the bent datum is that of the datum with the wire. -/
theorem ocomp_bendDatum_eq {u v w : List (Fin (Rb).letters)} (g : (Rb).OMap v w) (f : (Rb).OMap u v) :
    RecordDatum.ocomp (lawsb) g f = @RecordDatum.ocomp _ (Rn) (RLaws) u v w g f := rfl

/-- The tensor product of opened maps of the bent datum is that of the datum with the wire. -/
theorem otensor_bendDatum_eq {u v u' v' : List (Fin (Rb).letters)} (f : (Rb).OMap u v) (g : (Rb).OMap u' v') :
    RecordDatum.otensor (lawsb) f g = @RecordDatum.otensor _ (Rn) (RLaws) u v u' v' f g := rfl

/-- The identity of a word of the bent datum is that of the datum with the wire. -/
theorem oid_bendDatum_eq (u : List (Fin (Rb).letters)) :
    RecordDatum.oid (lawsb) u = @RecordDatum.oid _ (Rn) (RLaws) u := rfl

/-- **The cable of a projection and passages of the bent datum is that of the datum with the wire.** -/
theorem letterCable_bendDatum_eq {h : List (Fin (Rb).letters)} (e : (Rb).OMap h h)
    (pass : ∀ c, (Rb).OMap (h ++ [c]) ([c] ++ h)) (u : List (Fin (Rb).letters)) :
    RecordDatum.letterCable (lawsb) e pass u = @RecordDatum.letterCable _ (Rn) (RLaws) h e pass u := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [RecordDatum.letterCable, ih]
    rfl

include hP hpass hNe in
/-- **The rule for the cable of the host of the cell at the bent datum** through the words of the letters of the wire,
from the rule for the record cables of the two vacuum lifts (Section 15). -/
theorem hostCable_rule_bend {Aw : Fin (Rn).letters → Prop} (hAw : ∀ c, Aw c → ∃ b, c = cw b)
    {Act : ∀ {w : List (Fin (Rb).letters)}, (Rb).OMap w w → Prop}
    (hPA : (Rn).OLin (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _)))
    (hLA : ∀ l, (Rn).OLin (RLaws) (liftCable Y N R' X E hK hO true l))
    (hlift : ∀ (x : Bool) (l : List Bool) (J : (Rn).OMap (cwd (wireListWord Y l)) (cwd (wireListWord Y l))),
      Act J → (Rn).OBimod (RLaws) J → ∀ c : X.L.K, c ≠ 0 →
        RecordDatum.ocomp (RLaws) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
          RecordDatum.CableNat (RLaws) (liftCable Y N R' X E hK hO x l) J) :
    ∀ w : List (Fin (Rb).letters), (∀ c ∈ w, Aw c) → ∀ J : (Rb).OMap w w, Act J → (Rb).OBimod (lawsb) J →
      ∀ c : X.L.K, c ≠ 0 → RecordDatum.ocomp (lawsb) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
        RecordDatum.ocomp (lawsb) (RecordDatum.letterCable (lawsb) (cellHostE Y N R' X E hK hO K) pass₀ w)
            (RecordDatum.otensor (lawsb)
              (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E (BraidedY).hostDetector.obj)) J) =
          RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) J
            (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E (BraidedY).hostDetector.obj)))
            (RecordDatum.letterCable (lawsb) (cellHostE Y N R' X E hK hO K) pass₀ w) :=
  fun w hw J hJ hb c hc idem => by
    have h := hostCable_rule_of_lifts Y N R' X E hK hO K Pp hP hNe pass₀ hpass hAw hPA hLA hlift w hw J hJ hb c hc idem
    unfold RecordDatum.CableNat at h
    simp only [ocomp_bendDatum_eq, otensor_bendDatum_eq, oid_bendDatum_eq, letterCable_bendDatum_eq]
    exact h

include hP hpass hNe in
/-- **The projection rule for the host of the cell from the rule for the two vacuum lifts** (Lemma 15.16): for a class
of maps closed under the slot twists, the cables of the vacua of the host of the cell through the words of the letters
of the wire are natural for the bimodule maps of the class with an idempotent nonzero multiple, when the record cables
of the two vacuum lifts through those words are, for a projection natural for the passages of the extra words, the
realized identity of the strand word of the lift `true` and its record cables being right-linear. -/
theorem cellWireCell_projRule_of_lifts {Aw : Fin (Rn).letters → Prop} (hAw : ∀ c, Aw c → ∃ b, c = cw b)
    {Act : ∀ {w : List (Fin (Rb).letters)}, (Rb).OMap w w → Prop}
    (hAct : ∀ (g : (Rb).Perms) {w : List (Fin (Rb).letters)} (J : (Rb).OMap w w), Act J →
      Act (RecordDatum.otwist (lawsb) g J))
    (hPA : (Rn).OLin (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _)))
    (hLA : ∀ l, (Rn).OLin (RLaws) (liftCable Y N R' X E hK hO true l))
    (hlift : ∀ (x : Bool) (l : List Bool) (J : (Rn).OMap (cwd (wireListWord Y l)) (cwd (wireListWord Y l))),
      Act J → (Rn).OBimod (RLaws) J → ∀ c : X.L.K, c ≠ 0 →
        RecordDatum.ocomp (RLaws) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
          RecordDatum.CableNat (RLaws) (liftCable Y N R' X E hK hO x l) J) :
    (cellWireCell Y N R' X E hK hO K hNe hNm hNu O A pass₀ X₀ c₀ s₀ Inc z dB root slotInc slotGroup hp hX hcd hQs
      z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj).vacua.ProjRuleOn Aw Act := by
  refine RecordDatum.WireCell.projRuleOn_of_twists _
    (obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe)).1 pass₀ O.shift (fun _ => rfl)
    (fun _ _ => rfl) hAct ?_
  exact hostCable_rule_bend Y N R' X E hK hO K Pp hP hNe pass₀ hpass hAw hPA hLA hlift
end Rule

end RNatCell

end SymPlGH.Evaluation.Odd.Record
