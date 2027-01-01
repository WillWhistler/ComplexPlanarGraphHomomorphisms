module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotBand
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTgt
public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupSrc

/-!
# The first port band of the map of a rotated form

The first half of the nested cup enters the last source slots of the
sides. The reflected half enters the identities of the original ports.
Both readings use the index of the same cup in the disc.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {ps : List (ℕ × Bool)}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {S G Q J F Dd : CExpr P.R.signature} {o : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐂𝐪" => Cat.cupPorts ws (dualPorts ps)
local notation "𝐈" => Cat.idPorts ws ps
local notation "𝐨𝐁" => o + leafCount (CExpr.tensor S 𝐂𝐪)
local notation "𝐨𝐏" => 𝐨𝐁 + leafCount G
local notation "𝐬" => (runTgt (𝐖) S o).length
local notation "𝐧" => (portLens (𝐖) ps).sum
local notation "𝐁" => CExpr.comp (.tensor G 𝐈) (.comp (.tensor Q (.tensor J F)) Dd)

section Images

/-- The two boundary letters of each port slot have the same image. -/
theorem rotPorts_band1_images (key : ℕ → ℕ × ℕ)
    (hlen : (runSrc (𝐖) G 𝐨𝐁).length = 𝐬 + 𝐧)
    (hcup : ∀ x j, cupGroupIndex (cupGroupLens (𝐖) (dualPorts ps)) (o + leafCount S) x = some j →
      U x → lm x = key j)
    (hP : ∀ (x : ℕ × ℕ) i, 𝐨𝐏 ≤ x.1 → identsLetter (portLens (𝐖) ps) (x.1 - 𝐨𝐏) x.2 = some i →
      U x → lm x = key (𝐧 - 1 - i))
    (hG : ∀ j x, j < 𝐧 → ((runSrc (𝐖) G 𝐨𝐁).map Prod.fst)[𝐬 + j]? = some x → U x → lm x = key j)
    {k : ℕ} {a b : ℕ × ℕ} (hk : 𝐬 ≤ k)
    (ha : ((runTgt (𝐖) (.tensor S 𝐂𝐪) o).map Prod.fst)[k]? = some a)
    (hb : ((runSrc (𝐖) (.tensor G 𝐈) 𝐨𝐁).map Prod.fst)[k]? = some b)
    (hua : U a) (hub : U b) : lm a = lm b := by
  rw [runTgt, List.map_append, List.getElem?_append_right (by rwa [List.length_map]),
    List.length_map, List.getElem?_map] at ha
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨i, hi, hix, hki⟩ := cupGroup_tgt Cat ws (dualPorts ps) _ _ _ hx
  have hn : (cupGroupLens (𝐖) (dualPorts ps)).sum = 𝐧 := by
    change (portLens (𝐖) (dualPorts ps)).sum = _
    rw [portLens_dualPorts, List.sum_reverse]
  rw [hn] at hi hki
  rw [hcup _ _ hix hua]
  rw [runSrc, List.map_append] at hb
  rcases hki with hk₁ | hk₂
  · rw [List.getElem?_append_left (by rw [List.length_map, hlen]; omega)] at hb
    exact (hG i b hi (by rwa [show 𝐬 + i = k by omega]) hub).symm
  · rw [List.getElem?_append_right (by rw [List.length_map, hlen]; omega), List.length_map,
      hlen, List.getElem?_map] at hb
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨ho, hid⟩ := identsLetter_src Cat ws ps _ _ _ hz
    rw [hP _ _ ho hid hub, show 𝐧 - 1 - (k - (𝐬 + 𝐧)) = i by omega]

end Images

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {cD : CExpr P.R.signature}
  {yT yD : List (Fin d)} {l : H} {vb : ℕ}

local notation "𝐰" => WireMove T code act inProgram outP X (𝐖) passes 1 cD yD
local notation "𝐦" => srcMoves T code act inProgram outP X (𝐖)

/-- The first band clause of RotPortsHalf at the actual cup and identity trees. -/
theorem rotPorts_band1_grouped (hact : ∀ t, act t 1 = 1) (hocc : Occless G)
    (key : ℕ → ℕ × ℕ)
    (hlen : (runSrc (𝐖) G 𝐨𝐁).length = 𝐬 + 𝐧)
    (hcup : ∀ x j, cupGroupIndex (cupGroupLens (𝐖) (dualPorts ps)) (o + leafCount S) x = some j →
      U x → lm x = key j)
    (hP : ∀ (x : ℕ × ℕ) i, 𝐨𝐏 ≤ x.1 → identsLetter (portLens (𝐖) ps) (x.1 - 𝐨𝐏) x.2 = some i →
      U x → lm x = key (𝐧 - 1 - i))
    (hG : ∀ j x, j < 𝐧 → ((runSrc (𝐖) G 𝐨𝐁).map Prod.fst)[𝐬 + j]? = some x → U x → lm x = key j) :
    ∀ (k : ℕ) (a b : ℕ × ℕ), 𝐬 ≤ k →
      ((runTgt (𝐖) (.tensor S 𝐂𝐪) o).map Prod.fst)[k]? = some a →
      ((runSrc (𝐖) 𝐁 𝐨𝐁).map Prod.fst)[k]? = some b →
      U a → U b → 𝐰 (lm a) (lm b)
        (movesPerm (𝐦 l 𝐁 (vb + nVars (CExpr.tensor S 𝐂𝐪)) yT k)) := by
  intro k a b hk ha hb hua hub
  exact rotPorts_band1_occless (S := S) (Cq := 𝐂𝐪) hact (occless_idPorts Cat ws ps) hocc
    (rotPorts_band1_images key hlen hcup hP hG hk ha hb hua hub)


end SymPlGH.Paper.Section14Record
