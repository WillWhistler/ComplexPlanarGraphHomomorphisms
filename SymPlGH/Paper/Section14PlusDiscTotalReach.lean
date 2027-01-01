module

public import SymPlGH.Paper.Section14PlusDiscNamesCorr

/-!
# Every letter off the colour wires of an occurrence is reached from the reader of a variable (Lemma 14.47)

At a closed record, when the names of `D⁺` at a text tuple `y` satisfy the conclusions of Lemma 14.47 (the facts of
Lemma 14.45, the names at every occurrence from the reference occurrence, the starts of the leaves and the names at the
slots), every letter of a node at a place off the colour wires at an occurrence on its path is joined in `D⁺` to the
reader of a variable by a chain with its pair (`reach_of_lemma_14_47`): at a leaf the chain from its start, at a
concatenation or a dual the chain of the letter of the child at its place, carried along the slot and then along the
part of the chain of the parent from its reference occurrence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The place of a letter off the colour wires of a concatenation or a dual is the place of a letter off the colour
wires of a child**, at a slot of the node. -/
theorem labD_slot {Y p : ℕ} (hY : Y < Cat.n0 r.program) (hp : p < ((Record.tws Cat K r).word Y).length)
    (hl : Record.labD Cat K r Y p) (hleaf : (Record.ribbonDiagram Cat K r).progNode Y ≠ .leaf) :
    ∃ c ch dd bb p', (Record.ribbonDiagram Cat K r).slotChild Y c = some ch ∧
      Record.slotOf Cat K r Y c = some (ch, dd, bb) ∧ ch < Y ∧ p' < ((Record.tws Cat K r).word ch).length ∧
      Record.labD Cat K r ch p' ∧ p = dd + (if bb then ((Record.tws Cat K r).word ch).length - 1 - p' else p') := by
  have hw := word_eq_readBefore (Record.tws Cat K r) Y
  cases hn : (Record.tws Cat K r).getD Y .empty with
  | empty =>
      rw [hn] at hw
      rw [hw] at hp
      simp [WordNode.read] at hp
  | letter c o =>
      exact absurd (by rw [progNode_rd hY, hn]; rfl) hleaf
  | cat a b =>
      have hc := cat_facts (ws := Record.tws Cat K r) hn
      by_cases hpa : p < (if a < Y then (Record.tws Cat K r).word a else []).length
      · have ha : a < Y := by
          by_contra ha
          simp [ha] at hpa
        simp only [ha, ↓reduceIte] at hpa
        refine ⟨0, a, 0, false, p, ?_, ?_, ha, hpa, ?_, by simp⟩
        · unfold RibbonDiagram.slotChild
          rw [progNode_rd hY, hn]
          simp [convNode, ha]
        · unfold Record.slotOf; rw [hn]; rfl
        · intro a' ha'
          apply hl a'
          rw [hc, List.getElem?_append_left (by simpa [ha] using hpa)]
          simpa [ha] using ha'
      · have hpb : p < (if a < Y then (Record.tws Cat K r).word a else []).length +
            (if b < Y then (Record.tws Cat K r).word b else []).length := by
          rw [hc, List.length_append] at hp; exact hp
        have hb : b < Y := by
          by_contra hb
          simp only [hb, ↓reduceIte, List.length_nil, Nat.add_zero] at hpb
          exact hpa hpb
        have hdd : (if a < Y then (Record.tws Cat K r).word a else []).length =
            (if a < Y then Record.flen Cat K r a else 0) := by split <;> simp
        refine ⟨1, b, if a < Y then Record.flen Cat K r a else 0, false,
          p - (if a < Y then Record.flen Cat K r a else 0), ?_, ?_, hb, ?_, ?_, ?_⟩
        · unfold RibbonDiagram.slotChild
          rw [progNode_rd hY, hn]
          simp [convNode, hb]
        · unfold Record.slotOf; rw [hn]; rfl
        · simp only [hb, ↓reduceIte] at hpb
          rw [hdd] at hpa hpb
          omega
        · intro a' ha'
          apply hl a'
          rw [hc, List.getElem?_append_right (by omega), hdd]
          simpa [hb] using ha'
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hdd] at hpa
          omega
  | dual a =>
      have hd := dual_facts (ws := Record.tws Cat K r) hn
      have ha : a < Y := by
        by_contra ha
        rw [hd] at hp
        simp [ha, WordNode.dualWord] at hp
      have hlen : ((Record.tws Cat K r).word Y).length = ((Record.tws Cat K r).word a).length := by
        rw [hd]; simp [ha, Record.Direct.length_dualWord]
      refine ⟨0, a, 0, true, ((Record.tws Cat K r).word a).length - 1 - p, ?_, ?_, ha, by omega, ?_, by
        simp only [↓reduceIte]; omega⟩
      · unfold RibbonDiagram.slotChild
        rw [progNode_rd hY, hn]
        simp [convNode, ha]
      · unfold Record.slotOf; rw [hn]; rfl
      · intro a' ha'
        have e : ((Record.tws Cat K r).word a).length - 1 - (((Record.tws Cat K r).word a).length - 1 - p) = p := by
          omega
        have hY' : ((Record.tws Cat K r).word Y)[p]? = some (a'.1, !a'.2) := by
          rw [hd]
          simp only [ha, ↓reduceIte, WordNode.dualWord, List.getElem?_map,
            List.getElem?_reverse (by omega : p < ((Record.tws Cat K r).word a).length)]
          have e' : ((Record.tws Cat K r).word a).length - 1 - p =
              ((Record.tws Cat K r).word a).length - 1 - p := rfl
          rw [show ((Record.tws Cat K r).word a).length - 1 - p = ((Record.tws Cat K r).word a).length - 1 - p from e']
          rw [ha']
          rfl
        rw [← isColour_fst (Cat := Cat) (a := (a'.1, !a'.2)) (b := a') rfl]
        exact hl _ hY'

variable {RT : RecordDatum P.L} {G : Type} [Group G] {TL : LiftedLetters RT P.R.letters G}
  {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist TL A act P.R.readerCount hreaders τ} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {y : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

/-- A chain with its pair along `D⁺` at the text tuple `y`. -/
local notation "𝐏𝐂" => PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r))
  P.X (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y

variable (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
  (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)

include hσ hdualL hds in
/-- **Every letter off the colour wires of an occurrence is reached in `D⁺` from the reader of a variable**, under the
conclusions of Lemma 14.47 at the text tuple `y`. -/
theorem reach_of_lemma_14_47 (hD : (Record.ribbonDiagram Cat K r).PathsWF)
    (hN : (Record.ribbonDiagram Cat K r).Names (Record.leafVals Cat K r TL hτ code y)
      (Record.namesJ Cat K r TL hτ code y) (Record.namesSt Cat K r TL hτ code y))
    (hA : ∀ Y x0, ((Record.ribbonDiagram Cat K r).path Y).head? = some x0 → ∀ x ∈ (Record.ribbonDiagram Cat K r).path Y,
      Record.namesJ Cat K r TL hτ code y Y x0 x
        ((Record.ribbonDiagram Cat K r).aOcc (Record.leafVals Cat K r TL hτ code y) Y x.1 x.2))
    (hS : ∀ Y, (Record.ribbonDiagram Cat K r).progNode Y = .leaf → ∀ x0,
      ((Record.ribbonDiagram Cat K r).path Y).head? = some x0 →
      Record.namesSt Cat K r TL hτ code y Y x0
        ((Record.ribbonDiagram Cat K r).wLeaf (Record.leafVals Cat K r TL hτ code y) Y))
    (hB : ∀ Y c ch, Y < Cat.n0 r.program → (Record.ribbonDiagram Cat K r).slotChild Y c = some ch →
      0 < Record.flen Cat K r ch → ∀ x0 xc, ((Record.ribbonDiagram Cat K r).path Y).head? = some x0 →
      ((Record.ribbonDiagram Cat K r).path ch).head? = some xc →
      Record.namesJ Cat K r TL hτ code y ch xc (partOcc Y c x0)
        ((Record.ribbonDiagram Cat K r).bSlot (Record.leafVals Cat K r TL hτ code y) Y c ch)) :
    ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length,
      Record.labD Cat K r Y p →
      ∃ x₀T vT Φ, (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        𝐏𝐂 x₀T (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p) Φ := by
  have hin : ∀ s, inPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (inLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  have hout : ∀ s, outPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (outLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro x hx p hp hl
  have hne : (Record.ribbonDiagram Cat K r).descOf Y ≠ [] := RibbonDiagram.descOf_ne_nil_of_mem hx
  obtain ⟨hY, -, -⟩ := descOf_rd_ne_nil hne
  obtain ⟨x0, hx0⟩ : ∃ x0, ((Record.ribbonDiagram Cat K r).path Y).head? = some x0 := by
    cases h : (Record.ribbonDiagram Cat K r).path Y with
    | nil => rw [h] at hx; cases hx
    | cons a l => exact ⟨a, rfl⟩
  have hx0m : x0 ∈ (Record.ribbonDiagram Cat K r).path Y := List.mem_of_mem_head? hx0
  have hJ := hA Y x0 hx0 x hx
  by_cases hleaf : (Record.ribbonDiagram Cat K r).progNode Y = .leaf
  · -- a leaf: the chain from its start
    rw [progNode_rd hY] at hleaf
    have hw := word_eq_readBefore (Record.tws Cat K r) Y
    cases hn : (Record.tws Cat K r).getD Y .empty with
    | letter c o =>
        rw [hn] at hw
        have hw' : (Record.tws Cat K r).word Y = [(c, o)] := hw
        have hp0 : p = 0 := by rw [hw'] at hp; simp at hp; exact hp
        subst hp0
        have hlab : Record.LabelLeaf (Cat := Cat) (K := K) (r := r) Y :=
          ⟨c, o, hn, hl (c, o) (by rw [hw']; rfl)⟩
        have hleaf' : (Record.ribbonDiagram Cat K r).progNode Y = .leaf := by rw [progNode_rd hY, hn]; rfl
        obtain ⟨x₀, hm, hpc⟩ := hS Y hleaf' x0 hx0 hp hlab
        exact ⟨x₀, _, _, hm, PairChainOK.trans code act _ hin hout hσ hdualL hds hpc (hJ 0 hp)⟩
    | empty => rw [hn] at hleaf; cases hleaf
    | cat a b => rw [hn] at hleaf; cases hleaf
    | dual a => rw [hn] at hleaf; cases hleaf
  · -- a concatenation or a dual: the chain of the child at its place
    obtain ⟨c, ch, dd, bb, p', hsl, hsO, hch, hp', hl', hpeq⟩ := labD_slot hY hp hl hleaf
    have hlen0 : 0 < ((Record.tws Cat K r).word ch).length := by omega
    obtain ⟨rv, hrv⟩ := hD.cover Y c ch (by rw [nNodes_rd]; exact hY) hne hsl
      (by rw [len_rd ch (by omega)]; exact hlen0)
    obtain ⟨k, hk, hks⟩ := List.getElem_of_mem hrv
    have hseg := RibbonDiagram.segPath_ne_nil hD hk
    obtain ⟨xc, hxc⟩ : ∃ xc, ((Record.ribbonDiagram Cat K r).path ch).head? = some xc := by
      obtain ⟨x', hx'⟩ := List.exists_mem_of_ne_nil _ hseg
      have hm : x' ∈ (Record.ribbonDiagram Cat K r).path ch := RibbonDiagram.mem_path.mpr ⟨k, hk, hx'⟩
      cases h : (Record.ribbonDiagram Cat K r).path ch with
      | nil => rw [h] at hm; cases hm
      | cons a l => exact ⟨a, rfl⟩
    obtain ⟨x₀, v, Φ, hm, hpc⟩ := ih ch hch xc (List.mem_of_mem_head? hxc) p' hp' hl'
    have hBc := hB Y c ch hY hsl hlen0 x0 xc hx0 hxc
    have hpart := hN.part Y c ch hsl x0 hx0m x hx _ hJ
    have h1 := PairChainOK.trans code act _ hin hout hσ hdualL hds hpc (hBc p' hp')
    have h2 := PairChainOK.trans code act _ hin hout hσ hdualL hds h1 (hpart p' hp')
    have hlen := (slotAt_len _ (slotAt_of_slotOf Cat K r hsO hch)).2
    have e : blockLetter (Record.tws Cat K r) ch (Record.occOf Cat K r (partOcc Y c x)) p' =
        blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p := by
      rw [occOf_partOcc hsO, hpeq]
      exact blockLetter_subBlockV (ws := Record.tws Cat K r) dd bb (Record.occOf Cat K r x) hp' hlen
    rw [e] at h2
    exact ⟨x₀, v, _, hm, h2⟩

end SymPlGH.Paper.Decorations
