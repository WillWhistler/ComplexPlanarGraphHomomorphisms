module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotBand
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIdent
public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupSrc

/-! # The second band of the ports at a map of a rotated form

The leading letters of the sides enter the dual identities through the
corresponding wrap. Beyond the source of the middle map the two copies of
the identities of the original ports have equal indices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (ps : List (ℕ × Bool))
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {S Cq G J Dd : CExpr P.R.signature} {o vb : ℕ} {l : H}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐏" => Cat.idPorts ws ps
local notation "𝐐" => Cat.idPorts ws (dualPorts ps)
local notation "𝐧" => (portLens (𝐖) ps).sum
local notation "𝐰" => WireMove T code act inProgram outP X (𝐖) passes 1 cD yD
local notation "𝐬" => srcMoves T code act inProgram outP X (𝐖)
local notation "𝐨𝐁" => o + leafCount (CExpr.tensor S Cq)
local notation "𝐨𝐂" => o + leafCount (CExpr.tensor S Cq) + leafCount (CExpr.tensor G (𝐏))
local notation "𝐯𝐂" => vb + nVars (CExpr.tensor S Cq) + nVars (CExpr.tensor G (𝐏))
local notation "𝐂" => CExpr.comp (.tensor (𝐐) (.tensor J (𝐏))) Dd

/-- The port part of the second band, with each wrap numbered from the dual side. -/
theorem rotPorts_band2 (key left : ℕ → ℕ × ℕ) (hact : ∀ t, act t 1 = 1)
    (hlen : (runTgt (𝐖) G 𝐨𝐁).length = 𝐧 + (runSrc (𝐖) J (𝐨𝐂 + leafCount (𝐐))).length)
    (hQ : ∀ (x : ℕ × ℕ) (j : ℕ), 𝐨𝐂 ≤ x.1 →
      identsLetter (portLens (𝐖) (dualPorts ps)) (x.1 - 𝐨𝐂) x.2 = some j → U x → lm x = left j)
    (hP₁ : ∀ (x : ℕ × ℕ) (i : ℕ), 𝐨𝐁 + leafCount G ≤ x.1 →
      identsLetter (portLens (𝐖) ps) (x.1 - (𝐨𝐁 + leafCount G)) x.2 = some i → U x → lm x = key (𝐧 - 1 - i))
    (hP : ∀ (x : ℕ × ℕ) (i : ℕ), 𝐨𝐂 + leafCount (𝐐) + leafCount J ≤ x.1 →
      identsLetter (portLens (𝐖) ps) (x.1 - (𝐨𝐂 + leafCount (𝐐) + leafCount J)) x.2 = some i →
      U x → lm x = key (𝐧 - 1 - i))
    (hG : ∀ j < 𝐧, ∀ x, ((runTgt (𝐖) G 𝐨𝐁).map Prod.fst)[j]? = some x → U x → lm x = key j)
    (hw : ∀ j < 𝐧, 𝐰 (key j) (left j) (armMove T code act inProgram outP X (𝐖) (𝐐) (.tensor J (𝐏)) l yT 𝐯𝐂 j)) :
    ∀ (k : ℕ) (a b : ℕ × ℕ),
      (k < (runSrc (𝐖) (𝐐) 𝐨𝐂).length ∨
        (runSrc (𝐖) (𝐐) 𝐨𝐂).length + (runSrc (𝐖) J (𝐨𝐂 + leafCount (𝐐))).length ≤ k) →
      ((runTgt (𝐖) (.tensor G (𝐏)) 𝐨𝐁).map Prod.fst)[k]? = some a →
      ((runSrc (𝐖) 𝐂 𝐨𝐂).map Prod.fst)[k]? = some b →
      U a → U b → 𝐰 (lm a) (lm b) (movesPerm (𝐬 l 𝐂 𝐯𝐂 yT k)) := by
  intro k a b hk ha hb hua hub
  have hq : (runSrc (𝐖) (𝐐) 𝐨𝐂).length = 𝐧 := by
    rw [wireIdents_length, portLens_dualPorts, List.sum_reverse]
  rw [runTgt, List.map_append] at ha
  rw [runSrc, runSrc, List.getElem?_map] at hb
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
  rcases hk with hk | hk
  · refine rotPorts_band2_Q hact (occless_idPorts Cat ws _) hk ?_
    have hkn : k < 𝐧 := by omega
    rw [List.getElem?_append_left (by rw [List.length_map]; omega)] at ha
    rw [List.getElem?_append_left hk] at hy
    obtain ⟨ho, hj⟩ := identsLetter_src Cat ws (dualPorts ps) _ k y hy
    rw [hG k hkn a ha hua, hQ y.1 k ho hj hub]
    exact hw k hkn
  · refine rotPorts_band2_P hact (occless_idPorts Cat ws _) hk ?_
    rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, List.getElem?_map] at ha
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [List.getElem?_append_right (by omega), runSrc, List.getElem?_append_right (by omega)] at hy
    obtain ⟨hox, hix⟩ := identsLetter_tgt Cat ws ps _ _ x hx
    obtain ⟨hoy, hiy⟩ := identsLetter_src Cat ws ps _ _ y hy
    rw [hP₁ x.1 _ hox hix hua, hP y.1 _ hoy hiy hub]
    congr 1
    omega


end SymPlGH.Paper.Section14Record
