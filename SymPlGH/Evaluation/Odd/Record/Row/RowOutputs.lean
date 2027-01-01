module

public import SymPlGH.Evaluation.Odd.Record.Row.RowNodes
public import SymPlGH.Evaluation.Odd.Record.Row.RowReach
public import SymPlGH.Evaluation.Odd.Record.WordTables

/-!
# The output classes of the nodes

Lemmas 12.7 and 12.9, read in the labelled frame of Lemma 13.27.

The output of a node at a tuple is the selected word of the evaluator at the lifts on its input, at the label `1`
(`RowVisit.outSel`). The output class of a node at a reached column is the visible class of the left block of the
column under its selected output word, at the left lift of its output word (`RowVisit.outCls`):

* `RowVisit.outSel_comp`, `RowVisit.outCls_comp`: the output of a composite is that of its second arm;
* `RowVisit.outSel_tensor`, `RowVisit.outCls_tensor`: the output of a tensor product is that of its left arm followed by
  that of its right arm, and its output class is the union over the classes of the image of the column under the right
  arm of the class of the image of the representative under the left arm (`WordClasses.append_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The output selected words and classes of the nodes -/

section Outputs

variable {M : MoritaLines R laws} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n} {d : ℕ}
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} (AL : Z → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (VC : WordClasses T M) (D : Z → Prop)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **The selected output word of a node at a tuple**: the output of the evaluator at the lifts on its input moved
by the label `1`. -/
def outSel (z : Z) : TSel readers :=
  (AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) v.node (v.y z) v.off v.ρ
    ((AL z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z)))

/-- **The output class of a node at a reached column** (Section 12): on the domain, at a column reached at the
right lift of the node, the visible class of the left block of the column under the selected output word, at the left
lift of the output word. -/
def outCls (col : Fin M.blocks) (K : Fin VC.classes) (z : Z) : Prop :=
  D z ∧ T.Reached M v.ρ col ∧
    (M.leftOf (T.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
      (permLift (outP v.node) v.ρ)) col).bind (VC.classOf (permLift (outP v.node) v.ρ)) = some K

/-- **The re-lift at the second arm of a composite**: the output of the first arm on the moved input is kept by the
move by `1` at the left lift of the input of the second arm (`EvenProg.CompRelifts` at the node). -/
def CompRelift (f g : CExpr S) (z : Z) : Prop :=
  (AL z).move 1 (permLift (inProgram g) v.ρ) (outOL code act inProgram outP ws (AL z) (HoutL z) f ((v.y z).take (nVars f)) v.off
      v.ρ ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z))) =
    outOL code act inProgram outP ws (AL z) (HoutL z) f ((v.y z).take (nVars f)) v.off v.ρ
      ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z))

/-- **The moves at the arms of a tensor product**: the part of the moved input read by the left arm, moved by the top
label of the right arm, is the input of the left arm moved by `1`, and the rest of the moved input is the input of the
right arm moved by `1`. -/
def TensorMoves (f g : CExpr S) (z : Z) : Prop :=
  (AL z).move (topCL code act inProgram outP g ((v.y z).drop (nVars f)) v.ρ) (permLift (inProgram f) (permLift (outP g) v.ρ))
      ((AL z).take (inLen ws f) ((AL z).move 1 (permLift (inProgram (.tensor f g)) v.ρ) (v.σ z))) =
    (AL z).move 1 (permLift (inProgram f) (permLift (outP g) v.ρ))
      ((AL z).move (topCL code act inProgram outP g ((v.y z).drop (nVars f)) v.ρ * act (permTwist (inProgram g) (outP g) v.ρ) 1)
        (permLift (inProgram f) (permLift (outP g) v.ρ)) ((AL z).take (inLen ws f) (v.σ z))) ∧
  (AL z).drop (inLen ws f) ((AL z).move 1 (permLift (inProgram (.tensor f g)) v.ρ) (v.σ z)) =
    (AL z).move 1 (permLift (inProgram g) v.ρ) ((AL z).drop (inLen ws f) (v.σ z))

variable {code act inProgram outP ws AL HoutL}

/-- **The output of a composite is that of its second arm** on the output of the first, where the input permutation
of the composite is that of its first arm and the output of the first arm keeps the re-lift. -/
theorem outSel_comp {f g : CExpr S} (hv : v.node = .comp f g) (hinPc : inProgram (.comp f g) = inProgram f) (z : Z)
    (hcr : v.CompRelift readers code act inProgram outP ws AL HoutL f g z) :
    (v.compR code act inProgram outP ws AL HoutL f g).outSel readers code act inProgram outP ws AL HoutL z =
      v.outSel readers code act inProgram outP ws AL HoutL z := by
  unfold CompRelift at hcr
  simp only [outSel, RowVisit.compR, hv, outOL, hinPc]
  rw [hcr]

/-- **The output class of a composite is that of its second arm**, where the input permutation of the composite is
that of its first arm and, at every tuple of the domain, the output of the first arm keeps the re-lift. -/
theorem outCls_comp {f g : CExpr S} (hv : v.node = .comp f g) (houtP : outP (.comp f g) = outP g)
    (hinPc : inProgram (.comp f g) = inProgram f) (hcr : ∀ z, D z → v.CompRelift readers code act inProgram outP ws AL HoutL f g z)
    (col : Fin M.blocks) (K : Fin VC.classes) (z : Z) :
    v.outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K z ↔
      D z ∧ (v.compR code act inProgram outP ws AL HoutL f g).outCls T readers hreaders code act inProgram outP ws AL HoutL VC D
        col K z := by
  by_cases hD : D z
  · have e := v.outSel_comp readers (code := code) (act := act) (inProgram := inProgram) (outP := outP) (ws := ws)
      (HoutL := HoutL) hv hinPc z (hcr z hD)
    unfold outCls
    rw [e]
    have ho : outP v.node = outP (v.compR code act inProgram outP ws AL HoutL f g).node := by rw [hv, houtP]; rfl
    rw [ho]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  · exact ⟨fun h => absurd h.1 hD, fun h => absurd h.1 hD⟩

/-- **The output of a tensor product is that of its left arm followed by that of its right arm**, each on its part of
the input, where the moves at the arms are those of the inputs of the arms. -/
theorem outSel_tensor {f g : CExpr S} (hv : v.node = .tensor f g) (z : Z)
    (hm : v.TensorMoves readers code act inProgram outP ws AL f g z) :
    v.outSel readers code act inProgram outP ws AL HoutL z =
      (v.tensorL code act inProgram outP ws AL f g).outSel readers code act inProgram outP ws AL HoutL z ++
        (v.tensorR ws AL f g).outSel readers code act inProgram outP ws AL HoutL z := by
  obtain ⟨hL, hR⟩ := hm
  simp only [outSel, RowVisit.tensorL, RowVisit.tensorR, hv, outOL, (AL z).den_cat]
  rw [hL, hR]

/-- **The output class of a tensor product** (Lemma 14.36): the union over the classes `K'` of the image of the column
under the right arm of the class of the image of the representative of `K'` under the left arm, when the output
words are of line letters with the permutations of the arms, the reached blocks lie in classes and the representative
of the class of a reached block is reached, and the move by the unit is the identity. -/
theorem outCls_tensor {f g : CExpr S} (hv : v.node = .tensor f g) (houtP : outP (.tensor f g) = outP g * outP f)
    (hm : ∀ z, D z → v.TensorMoves readers code act inProgram outP ws AL f g z)
    (hletF : ∀ z, D z → wordPerm T.σ (TSel.letters
      ((v.tensorL code act inProgram outP ws AL f g).outSel readers code act inProgram outP ws AL HoutL z)) = outP f)
    (hletG : ∀ z, D z → wordPerm T.σ (TSel.letters
      ((v.tensorR ws AL f g).outSel readers code act inProgram outP ws AL HoutL z)) = outP g)
    (hline : ∀ z, D z → ∀ x ∈ T.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
      (permLift (outP v.node) v.ρ), M.isLine x.1)
    (hvis : ∀ l c, T.Reached M l c → (VC.classOf l c).isSome)
    (hrep : ∀ l c Kc, T.Reached M l c → VC.classOf l c = some Kc → T.Reached M (VC.rep Kc).1 (VC.rep Kc).2)
    (col : Fin M.blocks) (K : Fin VC.classes) (z : Z) :
    v.outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K z ↔
      D z ∧ ∃ K', (v.tensorR ws AL f g).outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K' z ∧
        (v.tensorL code act inProgram outP ws AL f g).outCls T readers hreaders code act inProgram outP ws AL HoutL VC D
          (VC.rep K').2 K z := by
  have hsplit : D z → _ := fun hD => v.outSel_tensor readers (code := code) (inProgram := inProgram) (outP := outP) (ws := ws)
    (HoutL := HoutL) hv z (hm z hD)
  set A := (v.tensorL code act inProgram outP ws AL f g).outSel readers code act inProgram outP ws AL HoutL z with hA
  set B := (v.tensorR ws AL f g).outSel readers code act inProgram outP ws AL HoutL z with hB
  have hlU : permLift (outP v.node) v.ρ = permLift (outP f) (permLift (outP g) v.ρ) := by
    rw [hv, houtP]
    simp only [permLift, mul_inv_rev, mul_assoc]
  -- the blocks of the right arm from a reached column are reached
  have hreachB : D z → T.Reached M v.ρ col → ∀ d,
      M.leftOf (T.selWord readers hreaders B (permLift (outP g) v.ρ)) col = some d →
        T.Reached M (permLift (outP g) v.ρ) d := by
    intro hD hR d hd
    have hG' : wordPerm T.σ (TSel.letters B) = outP g := hletG z hD
    have hF' : wordPerm T.σ (TSel.letters A) = outP f := hletF z hD
    have hlV : permLift (outP g) v.ρ = wordPerm T.σ (TSel.letters A) * permLift (outP v.node) v.ρ := by
      rw [hF', hlU]
      simp only [permLift, mul_inv_cancel_left]
    have hlines := hline z hD
    rw [hsplit hD, T.selWord_append readers hreaders A B (permLift (outP v.node) v.ρ) _ hlV] at hlines
    have hlift : leftLift T.σ (TSel.letters B) v.ρ = permLift (outP g) v.ρ := by
      simp only [leftLift, permLift, hG']
    obtain ⟨pos, hpos⟩ := exists_selectedAt (T.word (TSel.letters B) (leftLift T.σ (TSel.letters B) v.ρ))
      (T.selWord readers hreaders B (permLift (outP g) v.ρ))
      (by rw [hlift]; exact T.letters_selWord readers hreaders B _ rfl)
    have hW : ∀ x ∈ T.word (TSel.letters B) (leftLift T.σ (TSel.letters B) v.ρ), M.isLine x := by
      intro x hx
      rw [hlift, ← T.letters_selWord readers hreaders B _ rfl] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hlines y (List.mem_append_right _ hy)
    have hr := LiftedLetters.Reached.append hR (TSel.letters B) pos hW (by rw [hpos]; exact hd)
    rwa [hlift] at hr
  -- the output class at a tuple of the domain and a reached column, through the cut
  have key : D z → T.Reached M v.ρ col →
      ((M.leftOf (T.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
        (permLift (outP v.node) v.ρ)) col).bind (VC.classOf (permLift (outP v.node) v.ρ)) = some K ↔
      ∃ K', (M.leftOf (T.selWord readers hreaders B (permLift (outP g) v.ρ)) col).bind
          (VC.classOf (permLift (outP g) v.ρ)) = some K' ∧
        (M.leftOf (T.selWord readers hreaders A (permLift (outP f) (permLift (outP g) v.ρ))) (VC.rep K').2).bind
          (VC.classOf (permLift (outP f) (permLift (outP g) v.ρ))) = some K) := by
    intro hD hR
    have hF' : wordPerm T.σ (TSel.letters A) = outP f := hletF z hD
    have hG' : wordPerm T.σ (TSel.letters B) = outP g := hletG z hD
    have hlV : permLift (outP g) v.ρ = wordPerm T.σ (TSel.letters A) * permLift (outP v.node) v.ρ := by
      rw [hF', hlU]
      simp only [permLift, mul_inv_cancel_left]
    have hsw := T.selWord_append readers hreaders A B (permLift (outP v.node) v.ρ) _ hlV
    have hlines := hline z hD
    rw [hsplit hD, hsw] at hlines
    rw [hsplit hD, hsw, hlU]
    -- the word of the right arm from the column reaches blocks in classes
    have hclosed : ∀ d, M.leftOf (T.selWord readers hreaders B (permLift (outP g) v.ρ)) col = some d →
        (VC.classOf (permLift (outP g) v.ρ) d).isSome := fun d hd => hvis _ _ (hreachB hD hR d hd)
    -- the word of the left arm carries a class into one class
    have hcongr : ∀ c₁ c₂ : Fin M.blocks, VC.classOf (permLift (outP g) v.ρ) c₁ =
        VC.classOf (permLift (outP g) v.ρ) c₂ → (VC.classOf (permLift (outP g) v.ρ) c₁).isSome →
        (M.leftOf (T.selWord readers hreaders A (permLift (outP f) (permLift (outP g) v.ρ))) c₁).bind
            (VC.classOf (permLift (outP f) (permLift (outP g) v.ρ))) =
          (M.leftOf (T.selWord readers hreaders A (permLift (outP f) (permLift (outP g) v.ρ))) c₂).bind
            (VC.classOf (permLift (outP f) (permLift (outP g) v.ρ))) := by
      intro c₁ c₂ he hs
      obtain ⟨pos, hpos⟩ := exists_selectedAt (T.word (TSel.letters A) (permLift (outP f) (permLift (outP g) v.ρ)))
        (T.selWord readers hreaders A (permLift (outP f) (permLift (outP g) v.ρ)))
        (T.letters_selWord readers hreaders A _ rfl)
      have hW : ∀ x ∈ T.word (TSel.letters A) (permLift (outP f) (permLift (outP g) v.ρ)), M.isLine x := by
        intro x hx
        rw [← T.letters_selWord readers hreaders A _ rfl] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rw [← hlU] at hy
        exact hlines y (List.mem_append_left _ hy)
      have hm : wordPerm T.σ (TSel.letters A) * permLift (outP f) (permLift (outP g) v.ρ) =
          permLift (outP g) v.ρ := by rw [← hlU, ← hlV]
      rw [← hpos]
      exact VC.word_congr (TSel.letters A) _ pos hW c₁ c₂ (by rw [hm]; exact he) (by rw [hm]; exact hs)
    exact VC.append_iff _ _ _ _ col K hclosed hcongr
  unfold outCls
  have hρL : (v.tensorL code act inProgram outP ws AL f g).ρ = permLift (outP g) v.ρ := rfl
  have hρR : (v.tensorR ws AL f g).ρ = v.ρ := rfl
  have hnL : (v.tensorL code act inProgram outP ws AL f g).node = f := rfl
  have hnR : (v.tensorR ws AL f g).node = g := rfl
  rw [hρL, hρR, hnL, hnR, ← hA, ← hB]
  constructor
  · rintro ⟨hD, hR, hK⟩
    obtain ⟨K', h₁, h₂⟩ := (key hD hR).mp hK
    obtain ⟨d, hdc, hd⟩ : ∃ d, M.leftOf (T.selWord readers hreaders B (permLift (outP g) v.ρ)) col = some d ∧
        VC.classOf (permLift (outP g) v.ρ) d = some K' := by
      cases hdc : M.leftOf (T.selWord readers hreaders B (permLift (outP g) v.ρ)) col with
      | none => rw [hdc] at h₁; exact absurd h₁ (by simp)
      | some d => rw [hdc, Option.bind_some] at h₁; exact ⟨d, rfl, h₁⟩
    have hrl := VC.lift_eq _ d K' hd
    have hrr := hrep _ d K' (hreachB hD hR d hdc) hd
    exact ⟨hD, K', ⟨hD, hR, h₁⟩, hD, by rw [← hrl]; exact hrr, h₂⟩
  · rintro ⟨hD, K', ⟨-, hR, h₁⟩, -, -, h₂⟩
    exact ⟨hD, hR, (key hD hR).mpr ⟨K', h₁, h₂⟩⟩

end RowVisit

end Outputs

end SymPlGH.Evaluation.Odd.Record
