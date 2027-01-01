module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotArm
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds
public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Paper.Section14CompositeRotationDiscSeam

/-!
# Output permutations at the child of a rotation wrap (Lemma 14.47)

The right identity on the dual word has inverse permutation. The two
identities of a wrap therefore conjugate the output of the child.
The local tensors of the seams and adjoints leave that output unchanged.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  (T : LiftedLetters RT P.R.letters H) (X : CompressedExpansion P.R.signature)
  {Cat : PlusCatalogue P} {ws : WordProgram}
  (hσ : ∀ a : Letter, T.σ (X.letterOf (dualLetter a)) = (T.σ (X.letterOf a))⁻¹)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐎" => outPC T X 𝐖
local notation "𝐏" => wordPerm T.σ
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐰" w:arg => wordPerm T.σ (List.map X.letterOf w)
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐃" δ:arg => outPC T X 𝐖 (𝐅 δ)

include hσ in
theorem rotOut_dual (w : Word) :
    𝐰 (WordNode.dualWord w) = (𝐰 w)⁻¹ := by
  have h := wordPerm_append_dualWord T.σ X.letterOf (fun a => hσ a) w
  rw [List.map_append, wordPerm_append] at h
  exact eq_inv_of_mul_eq_one_left h

theorem rotOut_id {w : Word} (hw : Cat.Listed w) :
    𝐎 (𝐈 w) = 𝐰 w := by
  rw [outPC, bandIds_out Cat ws X w hw]

include hσ in
/-- The output of the right identity of a wrap, as required by the arm move. -/
theorem rotOut_D {w : Word} (hw : Cat.Listed w) :
    𝐎 (𝐈 (dualStr 𝐊 w)) = (𝐰 w)⁻¹ := by
  rw [dualStr_eq, rotOut_id T X (PlusCatalogue.listed_dual.mpr hw), rotOut_dual T X hσ]

variable (Cat ws) (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P))

theorem rotOut_empty : 𝐎 (𝐈 []) = 1 := by
  rw [rotOut_id T X (w := []) (by intro a ha; cases ha)]
  rfl

/-- One local tensor in front of a singleton body contributes only the empty identity at its output. -/
theorem rotOut_local (p : Word) (e : Term Letter (Section14Composite.Piece P)) :
    𝐃 (.local p (some e) (.disc Δ .nil)) = 𝐃 Δ := by
  change 𝐎 (.comp (flatten Cat ws e) (.tensor (𝐅 Δ) (𝐈 []))) = _
  rw [outPC_comp, outPC_tensor, rotOut_empty T X Cat ws, one_mul]

theorem rotOut_adj :
    𝐃 (adjL Cat oR oL (adjR Cat oR oL Δ)) = 𝐃 Δ := by
  cases oR <;> cases oL <;> simp only [adjL, adjR, rotOut_local T X Cat ws]

theorem rotOut_seam (ss : Option (RotSide P) × Option (RotSide P)) :
    𝐃 (seamDisc Cat oR oL ss Δ) = 𝐃 Δ := by
  obtain ⟨sR,sL⟩ := ss
  cases sR <;> cases sL <;>
    simp only [seamDisc, adjL, inclL, seamAdjR, seamInclR, rotOut_local T X Cat ws]

variable {Cat ws}

include hσ in
/-- Conjugation at a single wrap, independent of the choice of its crossing. -/
theorem rotOut_wrap {w : Word} (hw : Cat.Listed w) (p : Word)
    (χ : Term Letter (Section14Composite.Piece P)) :
    𝐃 (.wrap p w χ Δ) = (𝐰 w)⁻¹ * 𝐃 Δ * 𝐰 w := by
  change 𝐎 (.tensor (𝐈 w) (.tensor (𝐅 Δ) (𝐈 (dualStr 𝐊 w)))) = _
  rw [outPC_tensor, outPC_tensor, rotOut_D T X hσ hw, rotOut_id T X hw]

include hσ in
theorem rotOut_rotWrap (hW : Cat.WordsListed ws) (q : ℕ × Bool) :
    𝐃 (rotWrap Cat ws oR oL q Δ) =
      (𝐰 (Cat.pws ws [q]))⁻¹ * 𝐃 Δ * 𝐰 (Cat.pws ws [q]) := by
  unfold rotWrap
  refine rotOut_wrap T X hσ Δ ?_ _ _
  simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, PlusCatalogue.Listed]
    using PlusCatalogue.portWordAt_listed hW q

include hσ in
/-- All the remaining ports conjugate in their written order, regardless of the seams. -/
theorem rotOut_wraps (hW : Cat.WordsListed ws)
    (ss : List (Option (RotSide P) × Option (RotSide P))) (qs : List (ℕ × Bool)) :
    𝐃 (rotWraps' Cat ws oR oL ss qs Δ) =
      (𝐰 (Cat.pws ws qs))⁻¹ * 𝐃 Δ * 𝐰 (Cat.pws ws qs) := by
  induction qs generalizing ss with
  | nil => simp [rotWraps', PlusCatalogue.pws]
  | cons q qs ih =>
    cases qs with
    | nil => rw [rotWraps', rotOut_rotWrap T X hσ _ _ _ hW]
    | cons r rs =>
      have he : Cat.pws ws (q :: r :: rs) = Cat.pws ws [q] ++ Cat.pws ws (r :: rs) := by
        simp [PlusCatalogue.pws]
      rw [rotWraps', rotOut_rotWrap T X hσ _ _ _ hW, rotOut_seam T X Cat ws,
        ih, he, List.map_append, wordPerm_append, mul_inv_rev]
      simp only [mul_assoc]

include hσ in
/-- Output at the adjoints and the ports interior to the current wrap. -/
theorem rotOut_B (hW : Cat.WordsListed ws) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (qs : List (ℕ × Bool)) {J : CExpr P.R.signature} (hJ : 𝐃 Δ = 𝐎 J) :
    𝐃 (rotWraps' Cat ws oR oL ss qs (adjL Cat oR oL (adjR Cat oR oL Δ))) =
      (𝐰 (Cat.pws ws qs))⁻¹ * 𝐎 J * 𝐰 (Cat.pws ws qs) := by
  rw [rotOut_wraps T X hσ _ _ _ hW, rotOut_adj T X Cat ws, hJ]

include hσ in
/-- The same input to the arm move where the next seam is present. -/
theorem rotOut_seamB (hW : Cat.WordsListed ws) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (qs : List (ℕ × Bool)) {J : CExpr P.R.signature} (hJ : 𝐃 Δ = 𝐎 J) :
    𝐃 (seamDisc Cat oR oL (ss.headD (none, none))
      (rotWraps' Cat ws oR oL ss.tail qs (adjL Cat oR oL (adjR Cat oR oL Δ)))) =
      (𝐰 (Cat.pws ws qs))⁻¹ * 𝐎 J * 𝐰 (Cat.pws ws qs) := by
  rw [rotOut_seam T X Cat ws, rotOut_B T X hσ _ _ _ hW _ _ hJ]


end SymPlGH.Paper.Section14Record
