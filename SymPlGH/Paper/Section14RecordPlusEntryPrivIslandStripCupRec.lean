module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnCupSlices
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTurnsAgree

/-!
# The agreement of the second cups from the slots of the cups and strips (Section 14.10; proof of Lemma 14.23)

The cups of an expression with their turn offsets and the lengths of their words (`cupTurnsL`) and its strip tables
with their turn offsets (`stripTurnsL`) are listed in the order of the leaves; they are as many as the offsets of its
cups and strips (`length_cupTurnsL`, `length_stripTurnsL`) and shift with the first turn slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

section Lists

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The cups of an expression with their turn offsets and the lengths of their words**, in the order of the
leaves, its turn slots numbered from `tb`. -/
def cupTurnsL : CExpr R₀.signature → ℕ → List (ℕ × ℕ)
  | .comp f g, tb => cupTurnsL f tb ++ cupTurnsL g (tb + nTurns X ws letterCup f)
  | .tensor f g, tb => cupTurnsL f tb ++ cupTurnsL g (tb + nTurns X ws letterCup f)
  | .cup q, tb => [(tb, (portWordAt ws q).length)]
  | _, _ => []

/-- **The strip tables of an expression with their turn offsets and their numbers of turn slots**, in the order of the
leaves. -/
def stripTurnsL (stripL : ℕ → Bool) : CExpr R₀.signature → ℕ → List (ℕ × ℕ)
  | .comp f g, tb => stripTurnsL stripL f tb ++ stripTurnsL stripL g (tb + nTurns X ws letterCup f)
  | .tensor f g, tb => stripTurnsL stripL f tb ++ stripTurnsL stripL g (tb + nTurns X ws letterCup f)
  | .table l s t, tb => if stripL l then [(tb, nTurns X ws letterCup (.table l s t))] else []
  | _, _ => []

theorem cupTurnsL_shift : ∀ (c : CExpr R₀.signature) (tb a : ℕ),
    cupTurnsL X ws letterCup c (tb + a) = (cupTurnsL X ws letterCup c tb).map fun p => (p.1 + a, p.2)
  | .comp f g, tb, a => by
      simp only [cupTurnsL, List.map_append]
      rw [← cupTurnsL_shift f, ← cupTurnsL_shift g, show tb + a + nTurns X ws letterCup f =
        tb + nTurns X ws letterCup f + a by omega]
  | .tensor f g, tb, a => by
      simp only [cupTurnsL, List.map_append]
      rw [← cupTurnsL_shift f, ← cupTurnsL_shift g, show tb + a + nTurns X ws letterCup f =
        tb + nTurns X ws letterCup f + a by omega]
  | .cup _, _, _ => rfl
  | .occ _, _, _ | .read _, _, _ | .select _, _, _ | .identity _, _, _ | .cap _, _, _ | .table _ _ _, _, _ => rfl

theorem stripTurnsL_shift (stripL : ℕ → Bool) : ∀ (c : CExpr R₀.signature) (tb a : ℕ),
    stripTurnsL X ws letterCup stripL c (tb + a) =
      (stripTurnsL X ws letterCup stripL c tb).map fun p => (p.1 + a, p.2)
  | .comp f g, tb, a => by
      simp only [stripTurnsL, List.map_append]
      rw [← stripTurnsL_shift stripL f, ← stripTurnsL_shift stripL g, show tb + a + nTurns X ws letterCup f =
        tb + nTurns X ws letterCup f + a by omega]
  | .tensor f g, tb, a => by
      simp only [stripTurnsL, List.map_append]
      rw [← stripTurnsL_shift stripL f, ← stripTurnsL_shift stripL g, show tb + a + nTurns X ws letterCup f =
        tb + nTurns X ws letterCup f + a by omega]
  | .table l _ _, _, _ => by simp only [stripTurnsL]; split <;> rfl
  | .occ _, _, _ | .read _, _, _ | .select _, _, _ | .identity _, _, _ | .cap _, _, _ | .cup _, _, _ => rfl

theorem length_cupTurnsL : ∀ (c : CExpr R₀.signature) (tb : ℕ),
    (cupTurnsL X ws letterCup c tb).length = (cupOffs c 0).length
  | .comp f g, tb => by
      simp only [cupTurnsL, List.length_append, cupOffs_comp, length_cupTurnsL f, length_cupTurnsL g]
      conv_rhs => rw [cupOffs_shift g]
      simp
  | .tensor f g, tb => by
      simp only [cupTurnsL, List.length_append, cupOffs_tensor, length_cupTurnsL f, length_cupTurnsL g]
      conv_rhs => rw [cupOffs_shift g]
      simp
  | .cup _, _ => by simp [cupTurnsL, cupOffs, leavesFrom]
  | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cap _, _ | .table _ _ _, _ => by
      simp [cupTurnsL, cupOffs, leavesFrom]

theorem length_stripTurnsL (stripL : ℕ → Bool) : ∀ (c : CExpr R₀.signature) (tb : ℕ),
    (stripTurnsL X ws letterCup stripL c tb).length = (stripOffs stripL c 0).length
  | .comp f g, tb => by
      simp only [stripTurnsL, List.length_append, stripOffs_comp, length_stripTurnsL stripL f,
        length_stripTurnsL stripL g]
      conv_rhs => rw [stripOffs_shift stripL g]
      simp
  | .tensor f g, tb => by
      simp only [stripTurnsL, List.length_append, stripOffs_tensor, length_stripTurnsL stripL f,
        length_stripTurnsL stripL g]
      conv_rhs => rw [stripOffs_shift stripL g]
      simp
  | .table l _ _, _ => by simp only [stripTurnsL, stripOffs, leavesFrom]; split <;> simp_all
  | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cap _, _ | .cup _, _ => by
      simp [stripTurnsL, stripOffs, leavesFrom]

end Lists

section Rel

variable {Q : PlusData} (Cat : PlusCatalogue Q) (X X' : CompressedExpansion Q.R.signature) (wsC ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (stripL : ℕ → Bool) {d : ℕ} (tR tR' : List (Fin d))

/-- **The cups and the strips carry one value at their slots**: at the turn offsets `o`, `o'` of a tree and an
enlarged tree in the turn tuples, every slot of the cup `2n + 1` of the tree and the slot at its place of the strip
table `n` of the enlarged tree carry one value, the latter a slot of the enlarged tree. -/
def CodesOK (F e : CExpr Q.R.signature) (o o' : ℕ) : Prop :=
  ∀ (n x m y nt : ℕ), (cupTurnsL X ws letterCup F o)[2 * n + 1]? = some (x, m) →
    (stripTurnsL X' ws' letterCup' stripL e o')[n]? = some (y, nt) →
    ∀ k < 2 * m, TurnEq tR tR' (x + k) (y + k) ∧ k < nt

/-- **The relation of the agreement of the second cups**: twice as many cups as strips, and at every pair of turn
offsets at which the cups and the strips carry one value, the agreement on the slices of the tree and of the enlarged
tree. -/
def CupStripRel (F e : CExpr Q.R.signature) (TA : List (Fin d) → List (Fin d) → Prop) : Prop :=
  (cupOffs F 0).length = 2 * (stripOffs stripL e 0).length ∧
    ∀ o o', CodesOK X X' ws ws' letterCup letterCup' stripL tR tR' F e o o' →
      TA ((tR.drop o).take (nTurns X ws letterCup F)) ((tR'.drop o').take (nTurns X' ws' letterCup' e))

theorem getElem?_slice {α : Type} (l : List α) (o n i : ℕ) (hi : i < n) : ((l.drop o).take n)[i]? = l[o + i]? := by
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem slice_slice' {α : Type} (l : List α) (o a n m : ℕ) (h : a + m ≤ n) :
    (((l.drop o).take n).drop a).take m = (l.drop (o + a)).take m := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem cupTurnsL_crossNodeC (s : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) (o : ℕ) :
    cupTurnsL X ws letterCup (Cat.crossNodeC wsC s Y Yd cj) o =
      [(o, (portWordAt ws Y).length), (o + 2 * (portWordAt ws Y).length, (portWordAt ws Y).length)] ++
        cupTurnsL X ws letterCup cj (o + (nTurns X ws letterCup (.tensor (.identity (Cat.colourPort wsC s false)) (.cup Y)) +
          nTurns X ws letterCup (Cat.crossRight wsC s false [Y]))) := by
  simp only [cupTurnsL, PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1,
    PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, PlusCatalogue.idPorts, List.append_nil, List.nil_append,
    nTurns_identity_cup, SymPlGH.Evaluation.Odd.Record.nTurns_identity, Nat.add_zero, List.singleton_append,
    List.cons_append]
  simp only [SymPlGH.Evaluation.Odd.Record.nTurns_tensor, SymPlGH.Evaluation.Odd.Record.nTurns_identity,
    Nat.add_zero, Nat.add_assoc]

theorem stripTurnsL_stripNodeC (I : IslandPorts Q.R.signature) (Yw : Word) (kk : ℕ) (e : CExpr Q.R.signature)
    (hsl : stripL (I.labSl Yw) = true) (o' : ℕ) :
    stripTurnsL X' ws' letterCup' stripL (stripNodeC I Yw kk e) o' =
      (o', nTurns X' ws' letterCup' (.table (I.labSl Yw) I.leg (I.wp (kk + 2)))) :: stripTurnsL X' ws' letterCup' stripL e
        (o' + nTurns X' ws' letterCup' (.table (I.labSl Yw) I.leg (I.wp (kk + 2)))) := by
  simp [stripTurnsL, stripNodeC, hsl, SymPlGH.Evaluation.Odd.Record.nTurns_identity]

theorem nTurns_stripNodeC (I : IslandPorts Q.R.signature) (Yw : Word) (kk : ℕ) (e : CExpr Q.R.signature) :
    nTurns X' ws' letterCup' (stripNodeC I Yw kk e) =
      nTurns X' ws' letterCup' (.table (I.labSl Yw) I.leg (I.wp (kk + 2))) + nTurns X' ws' letterCup' e := by
  simp [stripNodeC, SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor,
    SymPlGH.Evaluation.Odd.Record.nTurns_identity]

theorem nTurns_crossNodeC_ge (s : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) :
    nTurns X ws letterCup (.tensor (.identity (Cat.colourPort wsC s false)) (.cup Y)) +
        nTurns X ws letterCup (Cat.crossRight wsC s false [Y]) + nTurns X ws letterCup cj =
      nTurns X ws letterCup (Cat.crossNodeC wsC s Y Yd cj) ∧
    2 * (portWordAt ws Y).length ≤ nTurns X ws letterCup (Cat.crossRight wsC s false [Y]) := by
  constructor
  · simp [PlusCatalogue.crossNodeC, SymPlGH.Evaluation.Odd.Record.nTurns_comp,
      SymPlGH.Evaluation.Odd.Record.nTurns_tensor, SymPlGH.Evaluation.Odd.Record.nTurns_identity]
    omega
  · have := nTurns_cup X ws letterCup Y
    simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
      SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor,
      SymPlGH.Evaluation.Odd.Record.nTurns_identity]
    omega

/-- **The relation of the agreement of the second cups passes through a crossing node and its strip.** -/
theorem cupRel_strip (s : Bool) (I : IslandPorts Q.R.signature) (word : ℕ → Word) (p : ℕ) (b : Bool) (kk : ℕ)
    (cj e : CExpr Q.R.signature) (TA : List (Fin d) → List (Fin d) → Prop)
    (hsl : stripL (I.labSl (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b))) = true)
    (h : CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR' cj e TA) :
    CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR'
      (Cat.crossNodeC wsC s (Cat.flatAddr wsC p, b) (Cat.flatAddr wsC p, !b) cj)
      (stripNodeC I (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b)) kk e)
      (islandCupStripTA Cat X X' wsC ws ws' letterCup letterCup' s I word p b kk cj e TA) := by
  refine ⟨?_, fun o o' hC => ⟨fun k hk => ?_, ?_⟩⟩
  · rw [cupOffs_crossNodeC Cat wsC s cj _ _, stripOffs_stripNodeC I stripL (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b)) kk e hsl]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, h.1]
    omega
  · have hc := cupTurnsL_crossNodeC Cat X wsC ws letterCup s (Cat.flatAddr wsC p, b) (Cat.flatAddr wsC p, !b) cj o
    have hs := stripTurnsL_stripNodeC X' ws' letterCup' stripL I (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b)) kk e hsl o'
    obtain ⟨⟨v, h1, h2⟩, -⟩ := hC 0 (o + 2 * (portWordAt ws (Cat.flatAddr wsC p, b)).length) (portWordAt ws (Cat.flatAddr wsC p, b)).length o' _
      (by rw [hc]; rfl) (by rw [hs]; rfl) k hk
    obtain ⟨hn, hge⟩ := nTurns_crossNodeC_ge Cat X wsC ws letterCup s (Cat.flatAddr wsC p, b) (Cat.flatAddr wsC p, !b) cj
    have hcu := nTurns_identity_cup (X := X) (ws := ws) (letterCup := letterCup) (Cat.colourPort wsC s false) (Cat.flatAddr wsC p, b)
    obtain ⟨-, hb⟩ := hC 0 (o + 2 * (portWordAt ws (Cat.flatAddr wsC p, b)).length) (portWordAt ws (Cat.flatAddr wsC p, b)).length o' _
      (by rw [hc]; rfl) (by rw [hs]; rfl) k hk
    have hnS := nTurns_stripNodeC X' ws' letterCup' I (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b)) kk e
    refine ⟨v, ?_, ?_⟩
    · rw [getElem?_slice _ _ _ _ (by omega), ← Nat.add_assoc]; exact h1
    · rw [getElem?_slice _ _ _ _ (by omega)]; exact h2
  · obtain ⟨hn, hge⟩ := nTurns_crossNodeC_ge Cat X wsC ws letterCup s (Cat.flatAddr wsC p, b) (Cat.flatAddr wsC p, !b) cj
    have hnS := nTurns_stripNodeC X' ws' letterCup' I (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b)) kk e
    rw [slice_slice' _ _ _ _ _ (by omega), slice_slice' _ _ _ _ _ (by omega)]
    refine h.2 _ _ fun n x m y nt hx hy k hk => ?_
    have hc := cupTurnsL_crossNodeC Cat X wsC ws letterCup s (Cat.flatAddr wsC p, b) (Cat.flatAddr wsC p, !b) cj o
    have hs := stripTurnsL_stripNodeC X' ws' letterCup' stripL I (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b)) kk e hsl o'
    exact hC (n + 1) x m y nt (by rw [hc, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega]; simpa using hx)
      (by rw [hs]; simpa using hy) k hk

theorem pairs_append {α β : Type} (A B : List α) (A' B' : List β) (hA : A.length = 2 * A'.length) (n : ℕ) :
    ((A ++ B)[2 * n + 1]? = A[2 * n + 1]? ∧ (A' ++ B')[n]? = A'[n]? ∧ n < A'.length) ∨
      (∃ n', n = A'.length + n' ∧ (A ++ B)[2 * n + 1]? = B[2 * n' + 1]? ∧ (A' ++ B')[n]? = B'[n']?) := by
  by_cases h : n < A'.length
  · exact Or.inl ⟨List.getElem?_append_left (by omega), List.getElem?_append_left h, h⟩
  · refine Or.inr ⟨n - A'.length, by omega, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega)]; congr 1; omega
    · rw [List.getElem?_append_right (by omega)]

/-- **The relation of the agreement of the second cups passes through a product** after an equality tensor without
cup and turn slot and a split without strip. -/
theorem cupRel_prod (dupC dp : CExpr Q.R.signature) (hDc : cupTurnsL X ws letterCup dupC 0 = [])
    (hDn : nTurns X ws letterCup dupC = 0) (hdp : ∀ o, stripTurnsL X' ws' letterCup' stripL dp o = [])
    {G F eg ef : CExpr Q.R.signature} {TAg TAf : List (Fin d) → List (Fin d) → Prop}
    (hg : CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR' G eg TAg)
    (hf : CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR' F ef TAf) :
    CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR' (.comp dupC (.tensor G F)) (.comp dp (.tensor eg ef))
      (prodTA (nTurns X ws letterCup (.identity (0, false))) (nTurns X' ws' letterCup' dp)
        (nTurns X ws letterCup G) (nTurns X' ws' letterCup' eg) (nTurns X ws letterCup F) (nTurns X' ws' letterCup' ef)
        TAg TAf) := by
  have hDc' : ∀ o, cupTurnsL X ws letterCup dupC o = [] := fun o => by
    rw [show o = 0 + o by omega, cupTurnsL_shift, hDc]; rfl
  have hc_l : ∀ o, cupTurnsL X ws letterCup (.comp dupC (.tensor G F)) o =
      cupTurnsL X ws letterCup G o ++ cupTurnsL X ws letterCup F (o + nTurns X ws letterCup G) := by
    intro o; simp [cupTurnsL, hDc', hDn]
  have hsL : ∀ o', stripTurnsL X' ws' letterCup' stripL (.comp dp (.tensor eg ef)) o' =
      stripTurnsL X' ws' letterCup' stripL eg (o' + nTurns X' ws' letterCup' dp) ++
        stripTurnsL X' ws' letterCup' stripL ef (o' + nTurns X' ws' letterCup' dp + nTurns X' ws' letterCup' eg) := by
    intro o'; simp [stripTurnsL, hdp]
  have hcnt : ∀ o o', (cupTurnsL X ws letterCup G o).length =
      2 * (stripTurnsL X' ws' letterCup' stripL eg o').length := by
    intro o o'; rw [length_cupTurnsL, length_stripTurnsL]; exact hg.1
  refine ⟨?_, fun o o' hC => ⟨?_, ?_⟩⟩
  · rw [← length_cupTurnsL X ws letterCup _ 0, ← length_stripTurnsL X' ws' letterCup' stripL _ 0, hc_l, hsL]
    have := hcnt 0 (0 + nTurns X' ws' letterCup' dp)
    have hF := hf.1
    rw [← length_cupTurnsL X ws letterCup _ (0 + nTurns X ws letterCup G),
      ← length_stripTurnsL X' ws' letterCup' stripL _ (0 + nTurns X' ws' letterCup' dp + nTurns X' ws' letterCup' eg)] at hF
    simp only [List.length_append]
    omega
  · simp only [SymPlGH.Evaluation.Odd.Record.nTurns_identity]
    rw [slice_slice' _ _ _ _ _ (by simp [SymPlGH.Evaluation.Odd.Record.nTurns_comp,
        SymPlGH.Evaluation.Odd.Record.nTurns_tensor, hDn]),
      slice_slice' _ _ _ _ _ (by simp [SymPlGH.Evaluation.Odd.Record.nTurns_comp,
        SymPlGH.Evaluation.Odd.Record.nTurns_tensor] <;> omega), Nat.add_zero]
    refine hg.2 _ _ fun n x m y nt hx hy k hk => ?_
    rcases pairs_append _ (cupTurnsL X ws letterCup F (o + nTurns X ws letterCup G)) _
      (stripTurnsL X' ws' letterCup' stripL ef (o' + nTurns X' ws' letterCup' dp + nTurns X' ws' letterCup' eg))
      (hcnt o _) n with ⟨h1, h2, -⟩ | ⟨n', hn', h1, h2⟩
    · exact hC n x m y nt (by rw [hc_l, h1]; exact hx) (by rw [hsL, h2]; exact hy) k hk
    · subst hn'
      have hl := (List.getElem?_eq_some_iff.mp hy).1
      omega
  · simp only [SymPlGH.Evaluation.Odd.Record.nTurns_identity, Nat.zero_add]
    rw [slice_slice' _ _ _ _ _ (by simp [SymPlGH.Evaluation.Odd.Record.nTurns_comp,
        SymPlGH.Evaluation.Odd.Record.nTurns_tensor, hDn]),
      slice_slice' _ _ _ _ _ (by simp [SymPlGH.Evaluation.Odd.Record.nTurns_comp,
        SymPlGH.Evaluation.Odd.Record.nTurns_tensor] <;> omega)]
    refine hf.2 _ _ fun n x m y nt hx hy k hk => ?_
    rcases pairs_append (cupTurnsL X ws letterCup G o) (cupTurnsL X ws letterCup F (o + nTurns X ws letterCup G))
      (stripTurnsL X' ws' letterCup' stripL eg (o' + nTurns X' ws' letterCup' dp))
      (stripTurnsL X' ws' letterCup' stripL ef (o' + nTurns X' ws' letterCup' dp + nTurns X' ws' letterCup' eg))
      (hcnt o _) ((stripTurnsL X' ws' letterCup' stripL eg (o' + nTurns X' ws' letterCup' dp)).length + n) with
      ⟨-, -, hlt⟩ | ⟨n', hn', h1, h2⟩
    · omega
    · have hn'' : n' = n := by omega
      subst hn''
      exact hC _ x m y nt (by rw [hc_l, h1]; exact hx) (by rw [hsL, h2, Nat.add_assoc]; exact hy) k hk

theorem cupRel_congrL {F F' e : CExpr Q.R.signature} {TA : List (Fin d) → List (Fin d) → Prop}
    (h : CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR' F e TA)
    (hc : ∀ o, cupTurnsL X ws letterCup F' o = cupTurnsL X ws letterCup F o)
    (hn : nTurns X ws letterCup F' = nTurns X ws letterCup F) :
    CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR' F' e TA := by
  refine ⟨?_, fun o o' hC => ?_⟩
  · rw [← length_cupTurnsL X ws letterCup _ 0, hc, length_cupTurnsL]; exact h.1
  · rw [hn]
    exact h.2 o o' fun n x m y nt hx hy => hC n x m y nt (by rw [hc]; exact hx) hy

theorem cupTurnsL_pubForest_acc (d₀ dupC : CExpr Q.R.signature) (h₀ : ∀ o, cupTurnsL X ws letterCup d₀ o = [])
    (hn₀ : nTurns X ws letterCup d₀ = 0) (hc : ∀ o, cupTurnsL X ws letterCup dupC o = [])
    (hn : nTurns X ws letterCup dupC = 0) (G F : CExpr Q.R.signature) :
    ∀ (rest : List (CExpr Q.R.signature)) (o : ℕ),
      cupTurnsL X ws letterCup (pubForest dupC (.comp d₀ (.tensor G F)) rest) o =
        cupTurnsL X ws letterCup (pubForest dupC F (G :: rest)) o ∧
      nTurns X ws letterCup (pubForest dupC (.comp d₀ (.tensor G F)) rest) =
        nTurns X ws letterCup (pubForest dupC F (G :: rest))
  | [], o => by
      simp [pubForest, cupTurnsL, h₀, hc, hn₀, hn, SymPlGH.Evaluation.Odd.Record.nTurns_comp,
        SymPlGH.Evaluation.Odd.Record.nTurns_tensor]
  | G' :: r, o => by
      simp only [pubForest, cupTurnsL, h₀, hc, hn₀, hn, SymPlGH.Evaluation.Odd.Record.nTurns_comp,
        SymPlGH.Evaluation.Odd.Record.nTurns_tensor, List.nil_append, Nat.add_zero, Nat.zero_add, List.append_assoc]
      constructor
      · rw [Nat.add_assoc]
      · omega

/-- **The relation of the agreement of the second cups passes through a forest**: an accumulated forest of related
trees, after equality tensors and splits without cup, turn slot or strip, is related under the accumulated agreement. -/
theorem cupRel_forest (dupC dp : CExpr Q.R.signature) (hc : ∀ o, cupTurnsL X ws letterCup dupC o = [])
    (hn : nTurns X ws letterCup dupC = 0) (hdp : ∀ o, stripTurnsL X' ws' letterCup' stripL dp o = []) :
    ∀ (L : List (CExpr Q.R.signature × CExpr Q.R.signature × (List (Fin d) → List (Fin d) → Prop)))
      (F e : CExpr Q.R.signature) (A : List (Fin d) → List (Fin d) → Prop),
      CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR' F e A →
      (∀ q ∈ L, CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR' q.1 q.2.1 q.2.2) →
      CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR' (pubForest dupC F (L.map Prod.fst))
        (privAcc dp e (L.map fun q => q.2.1)) (accTA X ws letterCup X' ws' letterCup' (.identity (0, false)) dp L F e A)
  | [], F, e, A, h, _ => by simpa [pubForest, privAcc, accTA] using h
  | p :: rest, F, e, A, h, hL => by
      have h0 : ∀ o, cupTurnsL X ws letterCup (CExpr.identity (S := Q.R.signature) (0, false)) o = [] :=
        fun _ => rfl
      have hP := cupRel_prod X X' ws ws' letterCup letterCup' stripL tR tR' (.identity (0, false)) dp (h0 0) rfl hdp
        (hL p (List.mem_cons_self ..)) h
      have ih := cupRel_forest dupC dp hc hn hdp rest _ _ _ hP (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      simp only [accTA, List.map_cons, privAcc]
      refine cupRel_congrL X X' ws ws' letterCup letterCup' stripL tR tR' ih (fun o => ?_) ?_
      · exact ((cupTurnsL_pubForest_acc X ws letterCup _ dupC h0 rfl hc hn p.1 F _ o).1).symm
      · exact ((cupTurnsL_pubForest_acc X ws letterCup _ dupC h0 rfl hc hn p.1 F _ 0).2).symm

end Rel

section Tree

variable {Q : PlusData} (Cat : PlusCatalogue Q) (X X' : CompressedExpansion Q.R.signature) (wsC ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (stripL : ℕ → Bool) {d : ℕ} (tR tR' : List (Fin d))
  (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature) (i : ℕ) (s : Bool) (I : IslandPorts Q.R.signature)
  (word : ℕ → Word) (lab : ℕ → ℕ) (Zw : ℕ → Word) (leafP : Letter → ℕ × Bool) (W : ℕ → Word)

/-- **The agreement of the second cups holds on the slices of a tree of a detached tree and of its enlarged tree**
(`islandCupTA`) at every pair of turn offsets at which the cups of the tree and the strips of the enlarged tree carry
one value, by the recursion on the tree: the equality tensor of three legs has no cup and no turn slot, the split
and the closing tables no strip, every enlarged strip a strip label, and every listed readout leaf and its enlarged leaf
twice as many cups as strips (none). -/
theorem islandCupTA_of_codes (hb : Backward wsC) (Lw : List (ℕ × Word × Word)) (dupC : CExpr Q.R.signature)
    (hdup : ∀ (j : ℕ) (c : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]) ∈ Lw →
      Cat.occAt wsC leg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some c → c = dupC)
    (hdupc : ∀ o, cupTurnsL X ws letterCup dupC o = []) (hdupn : nTurns X ws letterCup dupC = 0)
    (hDp : stripL I.labDp = false)
    (hSl : ∀ p b, stripL (I.labSl (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b))) = true)
    (hleaf : ∀ (k p j kk : ℕ) (F : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw →
      Cat.readoutMap wsC leg i s k 0 p j = some F → Cat.ReadoutCovered wsC s k 0 p →
      IslandPlaced I ws' W leafP (Cat.colourLetter s false) Zw kk (.dec k) →
      ∃ e, islandBody I (.dec (lab k) (Zw k)) kk = some e ∧ (cupOffs F 0).length = 2 * (stripOffs stripL e 0).length) :
    ∀ (t : RTree) (j kk : ℕ) (F : CExpr Q.R.signature) (j' : ℕ), Cat.treeMap wsC leg i s t j = some (F, j') →
      (RTree.localWords Cat s t j).1 ⊆ Lw → Cat.TreeCovered wsC s t →
      IslandPlaced I ws' W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedP wsC t) →
      ∃ e, islandBody I ((Cat.detachedP wsC t).toG word lab Zw) kk = some e ∧
        (cupOffs F 0).length = 2 * (stripOffs stripL e 0).length ∧
        ∀ o o', CodesOK X X' ws ws' letterCup letterCup' stripL tR tR' F e o o' →
          islandCupTA Cat X X' wsC ws ws' letterCup letterCup' s I word leg i lab Zw t j kk
            ((tR.drop o).take (nTurns X ws letterCup F)) ((tR'.drop o').take (nTurns X' ws' letterCup' e)) := by
  intro t j kk F j' htm hL hcov hpl
  have hdp : ∀ o, stripTurnsL X' ws' letterCup' stripL (.table I.labDp I.leg I.leg2) o = [] := fun o => by
    simp [stripTurnsL, hDp]
  obtain ⟨e, he, hR⟩ := rel_treeMapT Cat wsC leg i s I word lab Zw leafP W
    (islandCupStripTA Cat X X' wsC ws ws' letterCup letterCup' s I word)
    (fun F₁ e₁ TA₁ L => accTA X ws letterCup X' ws' letterCup' (.identity (0, false))
      (.table I.labDp I.leg I.leg2) L F₁ e₁ TA₁)
    (CupStripRel X X' ws ws' letterCup letterCup' stripL tR tR') hb Lw dupC hdup
    (fun F₁ e₁ TA₁ L h₁ hL' => cupRel_forest X X' ws ws' letterCup letterCup' stripL tR tR' dupC _ hdupc hdupn hdp
      L F₁ e₁ TA₁ h₁ hL')
    (fun p b c kk cj e TA _ _ hT => cupRel_strip Cat X X' wsC ws ws' letterCup letterCup' stripL tR tR' s I word p b kk
      cj e TA (hSl p b) hT)
    (fun k p j kk F hm hF hc hp => by
      obtain ⟨e, he, hcnt⟩ := hleaf k p j kk F hm hF hc hp
      exact ⟨e, he, hcnt, fun _ _ _ => trivial⟩)
    t j kk F j' htm hL hcov hpl
  exact ⟨e, he, hR.1, hR.2⟩

end Tree

end SymPlGH.Paper.Section14Record
