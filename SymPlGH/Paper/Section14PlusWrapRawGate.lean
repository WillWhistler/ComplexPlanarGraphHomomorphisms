module

public import SymPlGH.Paper.Section14PlusWrapRawStages
public import SymPlGH.Paper.Section14PlusWrapBandRule2
public import SymPlGH.Paper.Section14PlusExpReaders
public import SymPlGH.Even.Direct.RouteStrip.RouteStripGateReads

/-!
# The labels of the gates of the letters of a band from the numbers of their right ends (Lemma 14.51, Lemma 14.36)

The gate of a letter `x` of a band has its readers at the coordinates `13` and `16` (`readSlots_plusGate`). Labels of
it with all lists `1` are determined by the values of these two readers (`plusGate_eq_of`); `plusGateOf x j` denotes
the labels with all lists `1` reading `j` at both. At the slots `PlusBandSlots` of a band whose cups and identities
have labels with all lists `1`, the labels of the gate of every letter are `plusGateOf x j`, `j` the number of the right
end of the letter (`plusBandSlots_gates`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐟𝐚" => plusLo X R ex
local notation "𝐟𝐛" => fun x => plusLo X R ex (dualLetter x)
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐑𝐂" => plusBandRC X R ex

/-! ## The gate of a letter -/

/-- **The readers of the gate of a letter** stand at the coordinates `13` and `16`. -/
theorem readSlots_plusGate (x : Letter) :
    SymPlGH.Evaluation.Odd.Record.readSlots (bandG ((𝐑𝐂) x)) = [13, 16] := by
  have h : SymPlGH.Evaluation.Odd.Record.readSlots ((𝐑𝐂) x) = [10, 13] := by
    exact (SymPlGH.Evaluation.Odd.Record.Expr.readSlots_mapSig _ _ _ (plusRC X R ex x)).trans
      ((readSlots_readCup_lc _ _ [x]).trans rfl)
  show (SymPlGH.Evaluation.Odd.Record.readSlots (Expr.tensor (Expr.id []) ((𝐑𝐂) x))).map (· + 1) ++
    (SymPlGH.Evaluation.Odd.Record.readSlots (Expr.tensor (Expr.id [𝐟𝐚 x]) (Expr.id [𝐟𝐛 x]))).map
      (· + (1 + Expr.arity (Expr.tensor (Expr.id []) ((𝐑𝐂) x)))) = _
  simp only [SymPlGH.Evaluation.Odd.Record.readSlots, h]
  rfl

/-- The labels of the gate of a letter without a prescription: the completion of no prescription. -/
def plusGate₀ (x : Letter) : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (bandG ((𝐑𝐂) x)) :=
  fillL (𝐓𝐋𝐔).σ (textLabelCode 𝐓𝐃) (plusRD_readerCount_pos X R ex) (plusAct X R ex) (fun _ => none) 1 _

/-- **The labels of the gate of a letter reading `j` at its two readers, with all lists `1`.** -/
def plusGateOf (x : Letter) (j : ℕ) : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (bandG ((𝐑𝐂) x)) :=
  if h : ∃ ℓ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (bandG ((𝐑𝐂) x)),
      LabOne _ ℓ ∧ valsAt _ ℓ 13 = j ∧ valsAt _ ℓ 16 = j then h.choose else plusGate₀ X R ex x

/-- **Labels of the gate of a letter with all lists `1` reading `j` at its two readers are `plusGateOf x j`.** -/
theorem plusGate_eq_of (x : Letter) {j : ℕ} {ℓ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (bandG ((𝐑𝐂) x))}
    (h1 : LabOne _ ℓ) (h13 : valsAt _ ℓ 13 = j) (h16 : valsAt _ ℓ 16 = j) : ℓ = plusGateOf X R ex x j := by
  have h : ∃ ℓ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (bandG ((𝐑𝐂) x)),
      LabOne _ ℓ ∧ valsAt _ ℓ 13 = j ∧ valsAt _ ℓ 16 = j := ⟨ℓ, h1, h13, h16⟩
  unfold plusGateOf
  rw [dif_pos h]
  obtain ⟨g1, g13, g16⟩ := h.choose_spec
  refine labOne_eq_of_readSlots _ _ _ h1 g1 fun i hi => ?_
  have hi' : i ∈ [13, 16] := (readSlots_plusGate X R ex x) ▸ hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
  rcases hi' with rfl | rfl
  · rw [h13, g13]
  · rw [h16, g16]

/-! ## The gates of the letters of a band -/

set_option maxHeartbeats 4000000 in
/-- **The labels of the gate of every letter of a band are `plusGateOf x j`**, `j` the number of the right end of the
letter, at the slots `PlusBandSlots` of the band, when the labels of its cups and identities have all lists `1`: the
letters of the discrete data are those of the band, and their gates are read off the numbers `fR` of the right ends. -/
theorem plusBandSlots_gates {w : List (Fin (plusRD X R ex).letters)} (Y : Expr (plusRD X R ex).withMirrors.signature [] w) :
    ∀ (Xs : List Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (fL fR : ℕ → ∀ a, Fin ((𝐫𝐝) a))
      (c : Fin (plusML X R ex).blocks) (μ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (bandX (fa := 𝐟𝐚) (fb := 𝐟𝐛) (𝐑𝐂) Xs Y)),
      PlusBandSlots X R ex Y Xs ρ fL fR c μ → BandStageOne (𝐑𝐂) Xs Y μ →
      List.Forall₂ (fun (p : Σ x : Letter, Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (bandG ((𝐑𝐂) x)) × (𝐓𝐃).Perms)
          (xt : Letter × (Σ a : Fin (plusRD X R ex).letters, Fin ((𝐫𝐝) a))) =>
          p = ⟨xt.1, plusGateOf X R ex xt.1 xt.2.2.val, p.2.2⟩)
        (bandStageData (fa := 𝐟𝐚) (fb := 𝐟𝐛) (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex) (𝐫𝐝)
          (𝐑𝐂) Y Xs ρ (frontOfNums (Xs.map 𝐟𝐛) fR) μ) (Xs.zip (frontOfNums (Xs.map 𝐟𝐛) fR))
  | [], _, _, _, _, _, _, _ => List.Forall₂.nil
  | [x], ρ, fL, fR, c, μ, hs, h1 => by
      obtain ⟨-, -, h13, h16⟩ := hs
      have hg := plusGate_eq_of X R ex x (labOne_compLab (plusAct_unit X R ex) ρ _ _ h1.1 h1.2) h13 h16
      exact List.Forall₂.cons (Sigma.ext rfl (heq_of_eq (Prod.ext hg rfl))) List.Forall₂.nil
  | x :: x' :: Xs, ρ, fL, fR, c, μ, hs, h1 => by
      obtain ⟨-, -, h13, h16, hrest⟩ := hs
      have hg := plusGate_eq_of X R ex x
        (labOne_compLab (plusAct_unit X R ex) ρ _ _ (labOne_tensorLab (plusAct_unit X R ex) ρ _ _ rfl h1.1.2.2.2.1)
          (labOne_tensorLab (plusAct_unit X R ex) ρ _ _ rfl rfl)) h13 h16
      exact List.Forall₂.cons (Sigma.ext rfl (heq_of_eq (Prod.ext hg rfl)))
        (plusBandSlots_gates Y (x' :: Xs) _ _ _ _ _ hrest
          (bandStageOne_next (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
            (𝐑𝐂) (plusAct_unit X R ex) ρ x x' Xs Y μ h1))

end SymPlGH.Paper.Section14Record
