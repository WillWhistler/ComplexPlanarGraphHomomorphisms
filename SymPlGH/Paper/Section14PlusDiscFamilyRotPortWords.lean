module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotArm
public import SymPlGH.Paper.Section14CompositeRotationDisc
public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Paper.Section14RecordPlusDatumPlus
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Even.EvenTableVariants

/-!
# The port words at the map of a rotated form (Lemma 14.47)

The two identity trees on either side of the original map carry dual words.
For a split before and after one wrap, the permutation on the right is the
inverse of the product of the suffix, the one wrap, and the prefix, in that order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

section
variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐈" => Cat.idPorts ws
local notation "𝐥" => P.X.letterOf
local notation "𝐏" => wordPerm T.σ
local notation "𝐩" => outPC T P.X (𝐖)

/-- Both boundary words of the identity tree, including its empty-port case. -/
theorem rot_idPorts_letters : ∀ ps : List (ℕ × Bool),
    inLettersC P.X (𝐖) (𝐈 ps) = (Cat.pws ws ps).map (𝐥) ∧
    outLettersC P.X (𝐖) (𝐈 ps) = (Cat.pws ws ps).map (𝐥)
  | [] => by
      simp only [PlusCatalogue.idPorts, PlusCatalogue.pws, List.flatMap_nil,
        inLettersC, outLettersC, word_emptyPort, and_self]
  | [p] => by
      simp only [PlusCatalogue.idPorts, PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, inLettersC, outLettersC, and_self]
  | p :: q :: qs => by
      obtain ⟨hi, ho⟩ := rot_idPorts_letters (q :: qs)
      simp only [PlusCatalogue.idPorts, inLettersC, outLettersC, hi, ho, pws_cons, List.map_append,
        and_self]

/-- If there are no ports, the extra wrap is by the empty word. -/
theorem rot_pws_rotPorts (c₁ : List Item) :
    Cat.pws ws (rotPorts Cat ws c₁) = Cat.pws ws (dualPorts (Cat.ports ws c₁)) := by
  unfold rotPorts
  cases dualPorts (Cat.ports ws c₁) with
  | nil => simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, word_emptyPort, List.append_nil]
  | cons => rfl

theorem rotArm_idPorts_eq (ps : List (ℕ × Bool)) :
    inPC T P.X (𝐖) (𝐈 ps) = 𝐩 (𝐈 ps) := by
  rw [inPC, outPC, (rot_idPorts_letters Cat ws ps).1, (rot_idPorts_letters Cat ws ps).2]

variable (hσ : ∀ a : Letter, T.σ (𝐥 (dualLetter a)) = (T.σ (𝐥 a))⁻¹)
include hσ

theorem rotArm_ports_inv (ps : List (ℕ × Bool)) :
    𝐩 (𝐈 ps) = (𝐏 (inLettersC P.X (𝐖) (𝐈 (dualPorts ps))))⁻¹ := by
  rw [outPC, (rot_idPorts_letters Cat ws ps).2, (rot_idPorts_letters Cat ws _).1,
    pws_dualPorts]
  apply eq_inv_of_mul_eq_one_right
  rw [← wordPerm_append, ← List.map_append]
  exact wordPerm_append_dualWord T.σ (𝐥) hσ (Cat.pws ws ps)

theorem rotArm_ports_out (ps : List (ℕ × Bool)) {u w v : List (Fin P.R.letters)}
    (hQ : inLettersC P.X (𝐖) (𝐈 (dualPorts ps)) = u ++ w ++ v) :
    𝐩 (𝐈 ps) = (𝐏 v * 𝐏 w * 𝐏 u)⁻¹ := by
  rw [rotArm_ports_inv Cat ws T hσ, hQ, wordPerm_append, wordPerm_append, mul_assoc]

/-- The two hypotheses on the outer identities of the rotation in rotArm_eq. -/
theorem rotArm_port_words (ps : List (ℕ × Bool)) {u w v : Word}
    (hs : Cat.pws ws (dualPorts ps) = u ++ w ++ v) :
    inLettersC P.X (𝐖) (𝐈 (dualPorts ps)) = u.map (𝐥) ++ w.map (𝐥) ++ v.map (𝐥) ∧
    𝐩 (𝐈 ps) = (𝐏 (v.map (𝐥)) * 𝐏 (w.map (𝐥)) * 𝐏 (u.map (𝐥)))⁻¹ := by
  have hQ : inLettersC P.X (𝐖) (𝐈 (dualPorts ps)) = u.map (𝐥) ++ w.map (𝐥) ++ v.map (𝐥) := by
    rw [(rot_idPorts_letters Cat ws _).1, hs, List.map_append, List.map_append]
  exact ⟨hQ, rotArm_ports_out Cat ws T hσ ps hQ⟩

/-- Specialization at one block of the actual list of wraps. -/
theorem rotArm_port_block (c₁ : List Item) {pre suf : List (ℕ × Bool)} {q : ℕ × Bool}
    (hs : rotPorts Cat ws c₁ = pre ++ q :: suf) :
    let ps := Cat.ports ws c₁
    let u := (Cat.pws ws pre).map (𝐥)
    let w := (Cat.pws ws [q]).map (𝐥)
    let v := (Cat.pws ws suf).map (𝐥)
    inLettersC P.X (𝐖) (𝐈 (dualPorts ps)) = u ++ w ++ v ∧
    𝐩 (𝐈 ps) = (𝐏 v * 𝐏 w * 𝐏 u)⁻¹ := by
  apply rotArm_port_words Cat ws T hσ
  rw [← rot_pws_rotPorts, hs]
  simp only [PlusCatalogue.pws, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

theorem rotArm_port_at (c₁ : List Item) {i : ℕ} {q : ℕ × Bool}
    (hq : (rotPorts Cat ws c₁)[i]? = some q) :
    let ps := Cat.ports ws c₁
    let u := (Cat.pws ws ((rotPorts Cat ws c₁).take i)).map (𝐥)
    let w := (Cat.pws ws [q]).map (𝐥)
    let v := (Cat.pws ws ((rotPorts Cat ws c₁).drop (i+1))).map (𝐥)
    inLettersC P.X (𝐖) (𝐈 (dualPorts ps)) = u ++ w ++ v ∧
    𝐩 (𝐈 ps) = (𝐏 v * 𝐏 w * 𝐏 u)⁻¹ := by
  apply rotArm_port_block Cat ws T hσ
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hq
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

end


section Route
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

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
local notation "𝐏" => wordPerm (𝐓𝐋𝐔).σ

/-- At the actual expansion the dual law follows from the permutation of the route. -/
theorem rotArm_port_plus (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)
    (c₁ : List Item) {pre suf : List (ℕ × Bool)} {a : ℕ × Bool}
    (hs : rotPorts Cat ws c₁ = pre ++ a :: suf) :
    let ps := Cat.ports ws c₁
    let u := (Cat.pws ws pre).map (plusLo X R ex)
    let w := (Cat.pws ws [a]).map (plusLo X R ex)
    let v := (Cat.pws ws suf).map (plusLo X R ex)
    inLettersC (plusX X R ex) (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts ps)) = u ++ w ++ v ∧
    outPC (𝐓𝐋𝐔) (plusX X R ex) (Cat.plusProgram ws) (Cat.idPorts ws ps) = (𝐏 v * 𝐏 w * 𝐏 u)⁻¹ :=
  rotArm_port_block Cat ws (𝐓𝐋𝐔)
    (routeLifted_σ_lo_dual (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite)) c₁ hs

end Route

end SymPlGH.Paper.Section14Record
