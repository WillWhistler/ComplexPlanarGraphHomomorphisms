module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotThird
public import SymPlGH.Paper.Section14PlusDiscFamilyRotHalvesS

/-!
# The reindexed target intervals through the last pairing of a rotation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {l : H} {o i vb : ℕ} {ps : List (ℕ × Bool)}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐰" => WireMove T code act inProgram outP X (𝐖) passes 1 cD yD
variable {J F dJ : CExpr P.R.signature} {oD oJ vbJ vbD : ℕ} {lJ lD : H}

local notation "𝐐" => Cat.idPorts ws (dualPorts ps)
local notation "𝐏" => Cat.idPorts ws ps
local notation "𝐋" => (CExpr.tensor 𝐐 (.tensor J 𝐏))
local notation "𝐧" => (portLens (𝐖) ps).sum
local notation "𝐦" => (runTgt (𝐖) J (o + leafCount 𝐐)).length

variable {qs rs ts : List (ℕ × Bool)} {vbT : ℕ} {lT : H}

local notation "𝐙" => CExpr.tensor (Cat.capPorts ws ps) (Cat.idPorts ws ts)
local notation "𝐃" => CExpr.comp F (.tensor (Cat.idPorts ws [])
    (.tensor (Cat.capPorts ws qs) (Cat.idPorts ws rs)))
local notation "𝐨" => oD + leafCount F + 1
local notation "𝐁" => WireBands T code act inProgram outP X (𝐖) passes 1 cD yD
local notation "𝐬" => srcMoves T code act inProgram outP X (𝐖)

variable {σ σJ : ℕ → ℕ}
local notation "𝐒" => tensorσ (2 * 𝐧) (2 * 𝐧) id σ

/-- The child uses its target simulation between the two lists of identities of the wraps. -/
theorem rotThird_inputS
    (hJ : NodeSimS T code act inProgram outP X (𝐖) passes lm U cT cD yT yD
      σJ J dJ (o + leafCount 𝐐) oJ vbJ vbD lJ lD)
    (key left : ℕ → ℕ × ℕ)
    (hQ : ∀ (x : ℕ × ℕ) (j : ℕ), o ≤ x.1 →
      identsLetter (portLens (𝐖) (dualPorts ps)) (x.1 - o) x.2 = some j → U x → lm x = left j)
    (hP : ∀ (x : ℕ × ℕ) (i : ℕ), o + leafCount (𝐐) + leafCount J ≤ x.1 →
      identsLetter (portLens (𝐖) ps) (x.1 - (o + leafCount (𝐐) + leafCount J)) x.2 = some i →
      U x → lm x = key (𝐧 - 1 - i))

    (hleft : ∀ j < 𝐧, ((runTgt (𝐖) F oD).map Prod.fst)[j]? = some (left j))
    (hmid : ∀ j < 𝐦, ∀ z, ((runTgt (𝐖) dJ oJ)[σJ j]?).map Prod.fst = some z →
      ((runTgt (𝐖) F oD).map Prod.fst)[𝐒 (𝐧 + j)]? = some z)
    (hright : ∀ j < 𝐧, ∃ z, ((runTgt (𝐖) F oD).map Prod.fst)[𝐒 (𝐧 + 𝐦 + j)]? = some z ∧
      𝐰 (key (𝐧 - 1 - j)) z 1)
    (k : ℕ) (a : ℕ × ℕ) (ha : ((runTgt (𝐖) 𝐋 o).map Prod.fst)[k]? = some a) (hu : U a) :
    ∃ z, ((runTgt (𝐖) F oD).map Prod.fst)[𝐒 k]? = some z ∧ 𝐰 (lm a) z 1 := by
  have hq : (runTgt (𝐖) 𝐐 o).length = 𝐧 := by
    rw [← runSrc_idPortsR, wireIdents_length, portLens_dualPorts, List.sum_reverse]
  have hp : (runTgt (𝐖) 𝐏 (o + leafCount 𝐐 + leafCount J)).length = 𝐧 := by
    rw [← runSrc_idPortsR, wireIdents_length]
  rw [List.getElem?_map] at ha
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [runTgt, runTgt] at hx
  by_cases h₁ : k < 𝐧
  · rw [List.getElem?_append_left (by omega)] at hx
    obtain ⟨ho, hi⟩ := identsLetter_tgt Cat ws _ _ _ _ hx
    exact ⟨_, by simpa only [tensorσ, show k < 2 * 𝐧 by omega, ite_true, id_eq] using hleft k h₁, WireMove.of_eq (hQ _ _ ho hi hu)⟩
  rw [List.getElem?_append_right (by omega), hq] at hx
  by_cases h₂ : k - 𝐧 < 𝐦
  · rw [List.getElem?_append_left h₂] at hx
    obtain ⟨z, hz, hw⟩ := hJ.tgt _ _ hx hu
    refine ⟨z, ?_, hw⟩
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h₁)] using hmid _ h₂ z hz
  rw [List.getElem?_append_right (Nat.le_of_not_gt h₂)] at hx
  obtain ⟨ho, hi⟩ := identsLetter_tgt Cat ws _ _ _ _ hx
  have hlt := (List.getElem?_eq_some_iff.mp hx).1
  rw [hp] at hlt
  obtain ⟨z, hz, hw⟩ := hright _ hlt
  rw [show 𝐧 + 𝐦 + (k - 𝐧 - 𝐦) = k by omega] at hz
  rw [hP _ _ ho hi hu]
  exact ⟨z, hz, hw⟩

theorem rotThird_outputS
    (hw : 𝐁 lD 𝐃 oD vbD) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ p ∈ qs, (portWordAt (𝐖) p).length = 1)
    (hr : ∀ r ∈ rs, (portWordAt (𝐖) r).length = 1)
    (hn : qs.length = 𝐧) (ht : ∀ j < (portLens (𝐖) ts).sum, σ j < rs.length)
    (hc : ∀ x j, capGroupIndex (portLens (𝐖) ps) o x = some j → U x →
      lm x = (𝐨 + capSlotBase Cat ws qs j, 0))
    (hid : ∀ (x : ℕ × ℕ) j, o + leafCount (Cat.capPorts ws ps) ≤ x.1 →
      identsLetter (portLens (𝐖) ts) (x.1 - (o + leafCount (Cat.capPorts ws ps))) x.2 = some j →
      U x → ((runTgt (𝐖) 𝐃 oD)[σ j]?).map Prod.fst = some (lm x))
    (k : ℕ) (a b : ℕ × ℕ) (ha : ((runTgt (𝐖) F oD).map Prod.fst)[𝐒 k]? = some a)
    (hb : ((runSrc (𝐖) 𝐙 o).map Prod.fst)[k]? = some b) (hu : U b) :
    𝐰 a (lm b) 1 := by
  rw [List.getElem?_map] at hb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [runSrc] at hx
  have hl := capGroup_src_length Cat ws ps o
  by_cases hk : k < 2 * 𝐧
  · rw [List.getElem?_append_left (by omega)] at hx
    obtain ⟨j, hj, he, hpos⟩ := capGroup_src Cat ws ps o k x hx
    simp only [tensorσ, hk, ite_true, id_eq] at ha
    rw [hc _ _ he hu]
    rw [← hn] at hj hpos
    rcases hpos with rfl | rfl
    · exact hw.rotPair_cap_left hact hp j hj ha
    · exact hw.rotPair_cap_right hact hp j hj ha
  rw [List.getElem?_append_right (by omega), hl] at hx
  obtain ⟨ho, he⟩ := identsLetter_src Cat ws _ _ _ _ hx
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  rw [wireIdents_length] at hj
  have hle := ht _ hj
  have heq := hid _ _ ho he hu
  simp only [tensorσ, hk, ite_false] at ha
  have ha' : ((runTgt (𝐖) F oD).map Prod.fst)[2 * qs.length + σ (k - 2 * 𝐧)]? = some a := by
    rwa [hn]
  obtain ⟨hw', hz⟩ := hw.rotPair_id hact hp hr _ hle ha'
  rw [List.getElem?_map, heq, Option.some.injEq] at hz
  rwa [hz]


/-- The target clause for the final right identities of a rotation. -/
theorem rotThird_tgtS
    (hid : ∀ (x : ℕ × ℕ) j, o + leafCount (Cat.capPorts ws ps) ≤ x.1 →
      identsLetter (portLens (𝐖) ts) (x.1 - (o + leafCount (Cat.capPorts ws ps))) x.2 = some j →
      U x → ((runTgt (𝐖) 𝐃 oD)[σ j]?).map Prod.fst = some (lm x))
    (j : ℕ) (x : (ℕ × ℕ) × Bool)
    (hx : (runTgt (𝐖) (Cat.idPorts ws ts) (o + leafCount (Cat.capPorts ws ps)))[j]? = some x)
    (hu : U x.1) :
    ∃ z, ((runTgt (𝐖) 𝐃 oD)[σ j]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1 := by
  obtain ⟨ho, he⟩ := identsLetter_tgt Cat ws _ _ _ _ hx
  exact ⟨_, hid _ _ ho he hu, WireMove.of_eq rfl⟩

/-- The last band of the rotation, supplied by the assembled incoming paths and the pairing. -/
theorem rotPorts_band3_groupedS
    (hw : 𝐁 lD 𝐃 oD vbD) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ p ∈ qs, (portWordAt (𝐖) p).length = 1)
    (hr : ∀ r ∈ rs, (portWordAt (𝐖) r).length = 1)
    (hn : qs.length = 𝐧) (ht : ∀ j < (portLens (𝐖) ts).sum, σ j < rs.length)
    (hc : ∀ x j, capGroupIndex (portLens (𝐖) ps) (o + leafCount 𝐋) x = some j → U x →
      lm x = (𝐨 + capSlotBase Cat ws qs j, 0))
    (hid : ∀ (x : ℕ × ℕ) j, (o + leafCount 𝐋) + leafCount (Cat.capPorts ws ps) ≤ x.1 →
      identsLetter (portLens (𝐖) ts) (x.1 - ((o + leafCount 𝐋) + leafCount (Cat.capPorts ws ps))) x.2 = some j →
      U x → ((runTgt (𝐖) 𝐃 oD)[σ j]?).map Prod.fst = some (lm x))
    (hin : ∀ (k : ℕ) a, ((runTgt (𝐖) 𝐋 o).map Prod.fst)[k]? = some a → U a →
      ∃ z, ((runTgt (𝐖) F oD).map Prod.fst)[𝐒 k]? = some z ∧ 𝐰 (lm a) z 1)
    (k : ℕ) (a b : ℕ × ℕ)
    (ha : ((runTgt (𝐖) 𝐋 o).map Prod.fst)[k]? = some a)
    (hb : ((runSrc (𝐖) 𝐙 (o + leafCount 𝐋)).map Prod.fst)[k]? = some b)
    (hua : U a) (hub : U b) :
    𝐰 (lm a) (lm b) (movesPerm (𝐬 lT 𝐙 (vbT + nVars 𝐋) yT k)) := by
  have hf : Occless 𝐙 := ⟨occless_capPorts Cat ws ps, occless_idPorts Cat ws ts⟩
  rw [movesPerm_srcMoves_of_labelsOne hact _ 𝐙 _ _ _ (labelsOne_of_occless code 𝐙 _ hf)]
  obtain ⟨z, hz, hz'⟩ := hin k a ha hua
  exact hz'.trans_one_left (rotThird_outputS hw hact hp hr hn ht hc hid k z b hz hb hub)

end SymPlGH.Paper.Section14Record
