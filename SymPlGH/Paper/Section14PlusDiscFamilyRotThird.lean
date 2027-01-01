module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotThirdIn
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPair

/-!
# The three target intervals through the last pairing of a rotation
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

theorem rotThird_output
    (hw : 𝐁 lD 𝐃 oD vbD) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ p ∈ qs, (portWordAt (𝐖) p).length = 1)
    (hr : ∀ r ∈ rs, (portWordAt (𝐖) r).length = 1)
    (hn : qs.length = 𝐧) (ht : rs.length = (portLens (𝐖) ts).sum)
    (hc : ∀ x j, capGroupIndex (portLens (𝐖) ps) o x = some j → U x →
      lm x = (𝐨 + capSlotBase Cat ws qs j, 0))
    (hid : ∀ (x : ℕ × ℕ) j, o + leafCount (Cat.capPorts ws ps) ≤ x.1 →
      identsLetter (portLens (𝐖) ts) (x.1 - (o + leafCount (Cat.capPorts ws ps))) x.2 = some j →
      U x → lm x = (𝐨 + leafCount (Cat.capPorts ws qs) + j, 0))
    (k : ℕ) (a b : ℕ × ℕ) (ha : ((runTgt (𝐖) F oD).map Prod.fst)[k]? = some a)
    (hb : ((runSrc (𝐖) 𝐙 o).map Prod.fst)[k]? = some b) (hu : U b) :
    𝐰 a (lm b) 1 := by
  rw [List.getElem?_map] at hb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [runSrc] at hx
  have hl := capGroup_src_length Cat ws ps o
  by_cases hk : k < 2 * 𝐧
  · rw [List.getElem?_append_left (by omega)] at hx
    obtain ⟨j, hj, he, hpos⟩ := capGroup_src Cat ws ps o k x hx
    rw [hc _ _ he hu]
    rw [← hn] at hj hpos
    rcases hpos with rfl | rfl
    · exact hw.rotPair_cap_left hact hp j hj ha
    · exact hw.rotPair_cap_right hact hp j hj ha
  rw [List.getElem?_append_right (by omega), hl] at hx
  obtain ⟨ho, he⟩ := identsLetter_src Cat ws _ _ _ _ hx
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  rw [wireIdents_length, ← ht] at hj
  rw [hid _ _ ho he hu]
  refine (hw.rotPair_id hact hp hr _ hj ?_).1
  rwa [hn, Nat.add_sub_of_le (Nat.le_of_not_gt hk)]


/-- The target clause for the final right identities of a rotation. -/
theorem rotThird_tgt
    (F : CExpr P.R.signature) (hr : ∀ r ∈ rs, (portWordAt (𝐖) r).length = 1)
    (ht : rs.length = (portLens (𝐖) ts).sum)
    (hid : ∀ (x : ℕ × ℕ) j, o + leafCount (Cat.capPorts ws ps) ≤ x.1 →
      identsLetter (portLens (𝐖) ts) (x.1 - (o + leafCount (Cat.capPorts ws ps))) x.2 = some j →
      U x → lm x = (𝐨 + leafCount (Cat.capPorts ws qs) + j, 0))
    (j : ℕ) (x : (ℕ × ℕ) × Bool)
    (hx : (runTgt (𝐖) (Cat.idPorts ws ts) (o + leafCount (Cat.capPorts ws ps)))[j]? = some x)
    (hu : U x.1) :
    ∃ z, ((runTgt (𝐖) 𝐃 oD)[j]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1 := by
  obtain ⟨ho, he⟩ := identsLetter_tgt Cat ws _ _ _ _ hx
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  rw [← runSrc_idPortsR, wireIdents_length, ← ht] at hj
  have ha := rotPair_tgt F oD qs hr j hj
  rw [List.getElem?_map] at ha
  exact ⟨_, ha, WireMove.of_eq (hid _ _ ho he hu)⟩

/-- The last band of the rotation, supplied by the assembled incoming paths and the pairing. -/
theorem rotPorts_band3_grouped
    (hw : 𝐁 lD 𝐃 oD vbD) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ p ∈ qs, (portWordAt (𝐖) p).length = 1)
    (hr : ∀ r ∈ rs, (portWordAt (𝐖) r).length = 1)
    (hn : qs.length = 𝐧) (ht : rs.length = (portLens (𝐖) ts).sum)
    (hc : ∀ x j, capGroupIndex (portLens (𝐖) ps) (o + leafCount 𝐋) x = some j → U x →
      lm x = (𝐨 + capSlotBase Cat ws qs j, 0))
    (hid : ∀ (x : ℕ × ℕ) j, (o + leafCount 𝐋) + leafCount (Cat.capPorts ws ps) ≤ x.1 →
      identsLetter (portLens (𝐖) ts) (x.1 - ((o + leafCount 𝐋) + leafCount (Cat.capPorts ws ps))) x.2 = some j →
      U x → lm x = (𝐨 + leafCount (Cat.capPorts ws qs) + j, 0))
    (hin : ∀ (k : ℕ) a, ((runTgt (𝐖) 𝐋 o).map Prod.fst)[k]? = some a → U a →
      ∃ z, ((runTgt (𝐖) F oD).map Prod.fst)[k]? = some z ∧ 𝐰 (lm a) z 1)
    (k : ℕ) (a b : ℕ × ℕ)
    (ha : ((runTgt (𝐖) 𝐋 o).map Prod.fst)[k]? = some a)
    (hb : ((runSrc (𝐖) 𝐙 (o + leafCount 𝐋)).map Prod.fst)[k]? = some b)
    (hua : U a) (hub : U b) :
    𝐰 (lm a) (lm b) (movesPerm (𝐬 lT 𝐙 (vbT + nVars 𝐋) yT k)) := by
  have hf : Occless 𝐙 := ⟨occless_capPorts Cat ws ps, occless_idPorts Cat ws ts⟩
  rw [movesPerm_srcMoves_of_labelsOne hact _ 𝐙 _ _ _ (labelsOne_of_occless code 𝐙 _ hf)]
  obtain ⟨z, hz, hz'⟩ := hin k a ha hua
  exact hz'.trans_one_left (rotThird_output hw hact hp hr hn ht hc hid k z b hz hb hub)

end SymPlGH.Paper.Section14Record
