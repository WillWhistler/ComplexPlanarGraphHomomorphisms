module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafShapes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafExpansions
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegProgram

/-!
# The turn slots of the word nodes of an island core

Lemma 14.37. The leaves of the island cores are bounded (Lemma 14.37): the entries of the leaf
labels are finitely many and the
words of a leaf with an expansion are bounded, so the word nodes of every leaf have a bounded number of turn slots
(`exists_leafTurnBound`). The closure and local
coupons read finitely many entries (Lemma 14.37), so their turn slots are bounded too. The strip coupons are not
bounded: the entry of a strip on a word `Y` is the read gate of the letters of `Y`, with `2 |Y|` reader slots
(`length_readSlots_readFold`), and `Y` is an outer word of the strip. So the bound holds at every word node of an
island core but at the strip coupons (`CoordsLeOff` with the strip labels skipped, `coordsLeOff_islandCore`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram Word Letter portWordAt decoderExpr)
open EvenProg (SubAt)

/-! ## The bound off the skipped labels -/

section Off

variable {n : ℕ} {S : CouponSignature n} (wp : CExpr S → List ℕ) (KT : ℕ) (skip : ℕ → Bool)

/-- **The word nodes of an expression have at most `KT` turn slots, but at the tables of the skipped labels.** -/
def CoordsLeOff : CExpr S → Prop
  | .comp f g => CoordsLeOff f ∧ CoordsLeOff g
  | .tensor f g => CoordsLeOff f ∧ CoordsLeOff g
  | .table l s t => skip l = true ∨ (wp (.table l s t)).length ≤ KT
  | .identity q => (wp (.identity q)).length ≤ KT
  | .cup q => (wp (.cup q)).length ≤ KT
  | .cap q => (wp (.cap q)).length ≤ KT
  | _ => True

variable {wp KT skip}

/-- The bound at every word node gives the bound off the skipped labels. -/
theorem coordsLeOff_of_wordCoordsLe : ∀ {c : CExpr S}, WordCoordsLe wp KT c → CoordsLeOff wp KT skip c
  | .comp _ _, h => ⟨coordsLeOff_of_wordCoordsLe h.1, coordsLeOff_of_wordCoordsLe h.2⟩
  | .tensor _ _, h => ⟨coordsLeOff_of_wordCoordsLe h.1, coordsLeOff_of_wordCoordsLe h.2⟩
  | .table _ _ _, h => Or.inr h
  | .identity _, h => h
  | .cup _, h => h
  | .cap _, h => h
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial

/-- A table of a label not skipped has at most `KT` turn slots. -/
theorem CoordsLeOff.table {l : ℕ} {s t : ℕ × Bool} (h : CoordsLeOff wp KT skip (.table l s t))
    (hl : skip l = false) : (wp (.table l s t)).length ≤ KT := by
  rcases h with h | h
  · rw [hl] at h
    exact absurd h (by simp)
  · exact h

/-- The bound at every word node is monotone in the bound. -/
theorem WordCoordsLe.mono {K K' : ℕ} (hK : K ≤ K') : ∀ {c : CExpr S}, WordCoordsLe wp K c → WordCoordsLe wp K' c
  | .comp _ _, h => ⟨WordCoordsLe.mono hK h.1, WordCoordsLe.mono hK h.2⟩
  | .tensor _ _, h => ⟨WordCoordsLe.mono hK h.1, WordCoordsLe.mono hK h.2⟩
  | .table _ _ _, h => le_trans h hK
  | .identity _, h => le_trans h hK
  | .cup _, h => le_trans h hK
  | .cap _, h => le_trans h hK
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial

end Off

/-! ## The leaves -/

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (SymPlGH.Record.Direct.dualLetter a)])

end Leaves

/-! ## The island cores -/

section Cores

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (SymPlGH.Record.Direct.dualLetter a)])
  (ws : WordProgram) {closeL localL stripL leafL : ℕ → Bool} {KT : ℕ}

/-- A table of a label whose entries have at most `KT` reader slots has at most `KT` turn slots. -/
theorem turnCoords_table_le {P : ℕ → Bool} (hP : ∀ l u v (x : OExpr R.signature (u.map X.letterOf) (v.map X.letterOf)),
    P l = true → X.table l u v = some x → (readSlots x).length ≤ KT) {l : ℕ} (hl : P l = true) (s t : ℕ × Bool) :
    (turnCoords X letterCup ws (.table l s t)).length ≤ KT := by
  rw [turnCoords_table_eq]
  rcases h : X.table l (portWordAt ws s) (portWordAt ws t) with _ | x
  · simp
  · simpa using hP l _ _ x hl h

/-- **A property of the subterms of a composite holds at the subterms of its arms.** -/
theorem subAt_pred_comp {n : ℕ} {S : CouponSignature n} {P : CExpr S → Prop} {f g : CExpr S}
    (hP : ∀ s q v, SubAt (.comp f g) 0 0 s q v → P s) :
    (∀ s q v, SubAt f 0 0 s q v → P s) ∧ ∀ s q v, SubAt g 0 0 s q v → P s := by
  refine ⟨fun s q v h => hP s _ _ (subAt_trans (SubAt.compL SubAt.refl) h), fun s q v h => ?_⟩
  have h1 : SubAt (.comp f g) 0 0 g (0 + f.tokens.length) (0 + nVars f) := SubAt.compR SubAt.refl
  rw [Nat.zero_add, Nat.zero_add] at h1
  exact hP s _ _ (subAt_trans h1 (subAt_place _ _ h))

/-- **A property of the subterms of a tensor product holds at the subterms of its arms.** -/
theorem subAt_pred_tensor {n : ℕ} {S : CouponSignature n} {P : CExpr S → Prop} {f g : CExpr S}
    (hP : ∀ s q v, SubAt (.tensor f g) 0 0 s q v → P s) :
    (∀ s q v, SubAt f 0 0 s q v → P s) ∧ ∀ s q v, SubAt g 0 0 s q v → P s := by
  refine ⟨fun s q v h => hP s _ _ (subAt_trans (SubAt.tens_l SubAt.refl) h), fun s q v h => ?_⟩
  have h1 : SubAt (.tensor f g) 0 0 g (0 + f.tokens.length) (0 + nVars f) := SubAt.tens_r SubAt.refl
  rw [Nat.zero_add, Nat.zero_add] at h1
  exact hP s _ _ (subAt_trans h1 (subAt_place _ _ h))

variable {P : CExpr R.signature → Prop}
  (hloc : ∀ l u v (x : OExpr R.signature (u.map X.letterOf) (v.map X.letterOf)),
    (closeL l || localL l) = true → X.table l u v = some x → (readSlots x).length ≤ KT)
  (hleaf : ∀ (s : CExpr R.signature) (E : Σ u v, OExpr R.signature u v) (ps : List ℕ), P s →
    isLeafC leafL s = true → LeafTie ws s → CExpr.expandVars X ws s = some (E, ps) →
      WordCoordsLe (turnCoords X letterCup ws) KT s)
  (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)

include hloc hleaf hdisj in
/-- **The enlarged root of an island core has at most `KT` turn slots at every word node but at the strip coupons**
(Lemma 14.37): the local coupons by the bound of their entries, the identities with none, the leaves
with their tied leg words (`ProbeWords`) by the bound of the leaves, the nodes of a strip by induction; the bound of
the leaves is needed at the subterms of `U` only. -/
theorem coordsLeOff_enlarged {U : CExpr R.signature} (hU : EnlargedC localL stripL leafL U)
    (hpw : ProbeWords ws (isLocalC closeL localL) (isStripC stripL) U)
    {E : Σ u v, OExpr R.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws U = some (E, ps))
    (hP : ∀ s q v, SubAt U 0 0 s q v → P s) :
    CoordsLeOff (turnCoords X letterCup ws) KT stripL U := by
  revert hpw hP
  induction hU generalizing E ps with
  | @node l s t g hl _ ih =>
      intro hpw hP
      obtain ⟨-, -, Eg, pg, -, hg, -⟩ := expandVars_comp_size hE
      unfold ProbeWords at hpw
      simp only [isLocalC, hl, Bool.or_true, ↓reduceIte] at hpw
      exact ⟨Or.inr (turnCoords_table_le X letterCup ws hloc (by simp [hl]) s t), ih hg hpw (subAt_pred_comp hP).2⟩
  | tensor _ _ ihf ihg =>
      intro hpw hP
      obtain ⟨Ef, pf, Eg, pg, hf, hg, -⟩ := expandVars_tensor_size hE
      exact ⟨ihf hf hpw.1 (subAt_pred_tensor hP).1, ihg hg hpw.2 (subAt_pred_tensor hP).2⟩
  | @strip l s t w₁ w₂ C hl _ ih =>
      intro hpw hP
      obtain ⟨-, -, EB, pB, -, hB, -⟩ := expandVars_comp_size hE
      obtain ⟨-, -, ECW, pCW, -, hCW, -⟩ := expandVars_tensor_size hB
      obtain ⟨EC, pC, -, -, hC, -, -⟩ := expandVars_tensor_size hCW
      obtain ⟨h1, h2⟩ := hdisj _ hl
      unfold ProbeWords at hpw
      simp only [isLocalC, h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, isStripC, hl] at hpw
      exact ⟨Or.inl hl, Nat.zero_le _,
        ih hC hpw.2 (subAt_pred_tensor (subAt_pred_tensor (subAt_pred_comp hP).2).2).1, Nat.zero_le _⟩
  | @leaf l s t hl =>
      intro _ hP
      exact coordsLeOff_of_wordCoordsLe (hleaf _ E ps (hP _ 0 0 SubAt.refl) (by simp [isLeafC, hl]) trivial hE)
  | @decLeaf k r l w₀ w₁ ds ds' i e s t hl =>
      intro hpw hP
      unfold ProbeWords at hpw
      simp only [isLocalC, Bool.false_eq_true, ↓reduceIte] at hpw
      exact coordsLeOff_of_wordCoordsLe (hleaf _ E ps (hP _ 0 0 SubAt.refl) (by simp [isLeafC, decoderExpr, hl])
        hpw hE)

include hloc hleaf hdisj in
/-- **An island core has at most `KT` turn slots at every word node but at the strip coupons** (Lemma 14.37): the
closure coupon by the bound of its entries, the enlarged root by `coordsLeOff_enlarged`. -/
theorem coordsLeOff_islandCore {c : CExpr R.signature} (hc : IslandCoreC closeL localL stripL leafL c)
    (hpw : ProbeWords ws (isLocalC closeL localL) (isStripC stripL) c)
    {E : Σ u v, OExpr R.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (hP : ∀ s q v, SubAt c 0 0 s q v → P s) :
    CoordsLeOff (turnCoords X letterCup ws) KT stripL c := by
  match c, hc, hpw, hE, hP with
  | .comp (.table l s t) U, hc, hpw, hE, hP =>
      obtain ⟨-, -, EU, pU, -, hU, -⟩ := expandVars_comp_size hE
      unfold ProbeWords at hpw
      simp only [isLocalC, hc.1, Bool.true_or, ↓reduceIte] at hpw
      exact ⟨Or.inr (turnCoords_table_le X letterCup ws hloc (by simp [hc.1]) s t),
        coordsLeOff_enlarged X letterCup ws hloc hleaf hdisj hc.2 hpw hU (subAt_pred_comp hP).2⟩

end Cores

end SymPlGH.Evaluation.Odd.Record
