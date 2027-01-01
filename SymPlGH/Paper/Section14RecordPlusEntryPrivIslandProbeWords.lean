module

public import SymPlGH.Paper.Section14RecordPlusEvalIsland
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval

/-!
# The outer words of the strips of an island core

An island core of the enlarged recursion of a tree is read by the probe evaluator at its outer words
(`ProbeWords`, `probeWords_islandCore`): its local maps are followed by the enlarged form, every strip reads at its
target the outer words around the leg (`islandStripWords`), and every enlarged leaf closes its leg beside the decoder
on one word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (I : IslandPorts S)

/-- **The outer words of the strips of the enlarged recursion of a tree**: at the strip at offset `k` the target word is
the word at `k`, the leg and the word at `k + 1`, the words at `k` and `k + 1` of one length. -/
def islandStripWords : GTree → ℕ → Prop
  | .unit, _ => True
  | .prod a b, k => islandStripWords a k ∧ islandStripWords b (k + a.islandWords)
  | .strip _ c, k => (portWordAt ws (I.wp (k + 2)) =
        portWordAt ws (I.wp k) ++ (portWordAt ws I.leg ++ portWordAt ws (I.wp (k + 1))) ∧
      (portWordAt ws (I.wp k)).length = (portWordAt ws (I.wp (k + 1))).length) ∧ islandStripWords c (k + 3)
  | .dec _ _, _ => True

variable (closeL localL stripL : ℕ → Bool)

variable {ws I} in
/-- **The enlarged recursion of a tree is read at its outer words** when its products are local maps, its strips are
strip coupons outside the local maps, and its strips have their outer words. -/
theorem probeWords_islandBody (hDp : (closeL I.labDp || localL I.labDp) = true)
    (hSl : ∀ Y, (closeL (I.labSl Y) || localL (I.labSl Y)) = false) (hSs : ∀ Y, stripL (I.labSl Y) = true) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandStripWords ws I g k → islandBody I g k = some e →
      ProbeWords ws (isLocalC closeL localL) (isStripC stripL) e
  | .unit, _, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, hs, h => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => simp only [ha, hb] at h; cases h
          | some eb =>
              simp only [ha, hb, Option.some.injEq] at h
              subst h
              exact probeWords_islandBody hDp hSl hSs b _ _ hs.2 hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              simp only [ha, hb, Option.some.injEq] at h
              subst h
              exact probeWords_islandBody hDp hSl hSs a _ _ hs.1 ha
          | some eb =>
              simp only [ha, hb, Option.some.injEq] at h
              subst h
              have h1 := probeWords_islandBody hDp hSl hSs a _ ea hs.1 ha
              have h2 := probeWords_islandBody hDp hSl hSs b _ eb hs.2 hb
              rw [ProbeWords.eq_def]
              simp only [isLocalC, hDp, ↓reduceIte]
              exact ⟨h1, h2⟩
  | .strip Y c, k, e, hs, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := probeWords_islandBody hDp hSl hSs c (k + 3) e' hs.2 he'
      simp only [ProbeWords, isLocalC, hSl, isStripC, hSs, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hs.1, ih⟩
  | .dec l Z, k, e, hs, h => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [ProbeWords, isLocalC, Bool.false_eq_true, ↓reduceIte, LeafTie]

variable {ws I} in
/-- **An island core is read at its outer words**: its closure and unit are local maps, and
its enlarged recursion is read at its outer words. -/
theorem probeWords_islandCore (hCl : closeL I.labCl = true) (hCu : localL I.labCu = true)
    (hDp : (closeL I.labDp || localL I.labDp) = true)
    (hSl : ∀ Y, (closeL (I.labSl Y) || localL (I.labSl Y)) = false) (hSs : ∀ Y, stripL (I.labSl Y) = true)
    {pN : ℕ × Bool} {g : GTree} {e : CExpr S} (hs : islandStripWords ws I g 0) (h : islandCore I pN g = some e) :
    ProbeWords ws (isLocalC closeL localL) (isStripC stripL) e := by
  unfold islandCore at h
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
  have ih := probeWords_islandBody closeL localL stripL hDp hSl hSs g 0 e' hs he'
  have h2 : ProbeWords ws (isLocalC closeL localL) (isStripC stripL) (.comp (.table I.labCu I.root I.leg) e') := by
    rw [ProbeWords.eq_def]
    simp only [isLocalC, hCu, Bool.or_true, ↓reduceIte]
    exact ih
  rw [ProbeWords.eq_def]
  simp only [isLocalC, hCl, Bool.true_or, ↓reduceIte]
  exact h2

end SymPlGH.Paper.Section14Record
