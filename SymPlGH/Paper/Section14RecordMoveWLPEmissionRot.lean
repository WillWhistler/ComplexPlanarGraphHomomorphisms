module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionRight
public import SymPlGH.Paper.Section14RecordMoveWLPContentSteps

/-!
# The rotations of the emission with their forms (proof of Lemma 14.23, `Boxes`)

A rotation of a node with its form by the letters of a list of items (`wlpRotStep`) runs across a node of the
program written for the dual of their string (`wlpDualNode_word`). When the node and the map of a sound form read the
string of the items first, the rotated form is sound, its wires stay in their banks, its map stays generated, the
node is the rotation of the old one and the map reads the rest of the string, then the string of the items
(`wlpRotStep_sound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The string of the dual items is the dual string.** -/
theorem itemsString_dualPairs (ws : WordProgram) :
    ∀ l : List (ℕ × Bool), itemsString ws (wlpDualPairs l) = WordNode.dualWord (itemsString ws l)
  | [] => by simp [itemsString, wlpDualPairs, WordNode.dualWord]
  | x :: l => by
    have e : wlpDualPairs (x :: l) = wlpDualPairs l ++ [(x.1, !x.2)] := by simp [wlpDualPairs]
    rw [e]
    simp only [itemsString, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at *
    rw [show (wlpDualPairs l).flatMap (fun x => crossWord ws x.1 x.2) = itemsString ws (wlpDualPairs l) from rfl,
      itemsString_dualPairs ws l, crossWord_not', WordNode.dualWord_append]
    rfl

/-- **The node written for a rotation reads the dual of the string of the items.** -/
theorem wlpDualNode_word {ws : WordProgram} (hB : Backward ws) (l : List (ℕ × Bool)) (hne : l ≠ [])
    (hl : ∀ x ∈ l, x.1 < ws.length) :
    (wlpDualNode ws l).2.word (wlpDualNode ws l).1 = WordNode.dualWord (itemsString ws l) := by
  have hl' : ∀ x ∈ wlpDualPairs l, x.1 < ws.length := fun x hx => by
    simp only [wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hl y hy
  obtain ⟨-, -, -, hw, -⟩ := pushAll_spec hB (wlpDualPairs l) hl'
  obtain ⟨P, hP⟩ : ∃ P, (pushAll ws (wlpDualPairs l)).1 = some P := by
    have hne' : wlpDualPairs l ≠ [] := by simp [wlpDualPairs, hne]
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne'
    rw [hy]
    exact ⟨_, rfl⟩
  rw [hP] at hw
  simp only [wlpDualNode, hP, Option.getD_some]
  rw [← itemsString_dualPairs]
  exact hw

section Rot

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The rotation of a sound form by the letters of a list of items.** -/
theorem wlpRotStep_sound (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {s : Record} (hg : WlpGood s) {f : BVForm}
    (hf : s.FormSoundAt K Kt f) (hR : OptBank bank true f.right) (hL : OptBank bank false f.left)
    (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < s.program.length) {R : Word}
    (hv : (nodeValue K s f.node).tgt = itemsString s.program l ++ R)
    (hJ : (nodeValue K s f.map).tgt = itemsString s.program l ++ R)
    (hQ : MagicBlocks.OnWord letters (itemsString s.program l)) (hgen : Gen (nodeValue K s f.map)) :
    (wlpRotStep ops s f l).1.FormSoundAt K Kt (wlpRotStep ops s f l).2 ∧
      OptBank bank true (wlpRotStep ops s f l).2.right ∧ OptBank bank false (wlpRotStep ops s f l).2.left ∧
      Gen (nodeValue K (wlpRotStep ops s f l).1 (wlpRotStep ops s f l).2.map) ∧
      (nodeValue K (wlpRotStep ops s f l).1 (wlpRotStep ops s f l).2.node).Agree
        (NVal.rotateOut (itemsString s.program l).length (nodeValue K s f.node)) ∧
      (nodeValue K (wlpRotStep ops s f l).1 (wlpRotStep ops s f l).2.map).tgt = R ++ itemsString s.program l ∧
      (nodeValue K (wlpRotStep ops s f l).1 (wlpRotStep ops s f l).2.node).tgt = R ++ itemsString s.program l ∧
      WlpGood (wlpRotStep ops s f l).1 ∧ s.Extends (wlpRotStep ops s f l).1 ∧
      (∀ j < s.exprs.length, nodeValue K (wlpRotStep ops s f l).1 j = nodeValue K s j) := by
  obtain ⟨hG, -, hold, -, hAg⟩ := wlpRotStep_val ops hK hg f hf.1 l hl
  cases l with
  | nil =>
    have hr : wlpRotStep ops s f [] = (s, f) := rfl
    rw [hr] at hAg ⊢
    have e0 : itemsString s.program [] = [] := rfl
    rw [e0] at hv hJ hAg ⊢
    rw [List.nil_append] at hv hJ
    rw [List.append_nil]
    exact ⟨hf, hR, hL, hgen, hAg, hJ, hv, hg, ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩, fun _ _ => rfl⟩
  | cons y l =>
    obtain ⟨hB, ⟨mo, hmo⟩, hp⟩ := wlpDualNode_spec hg.1 (y :: l) (by simp) hl
    set ws := (wlpDualNode s.program (y :: l)).2 with hws
    set p := (wlpDualNode s.program (y :: l)).1 with hpdef
    set s₁ : Record := { s with program := ws } with hs₁
    set P := itemsString s.program (y :: l) with hPdef
    have hg₁ : WlpGood s₁ := wlpGood_progExt hg hB ⟨mo, hmo⟩
    have hv₁ : ∀ j, nodeValue K s₁ j = nodeValue K s j := fun j => by
      show nodeValue K { s with program := ws } j = _
      rw [show ws = s.program ++ mo from hmo]; exact nodeValue_progExt hK hg mo j
    have hx : wlpRotStep ops s f (y :: l) = (s₁.pushExprs (rotateNodes ops s₁ f p P.length), rotateForm ops s₁ f p) :=
      rfl
    have hwp : s₁.program.word p = WordNode.dualWord P := wlpDualNode_word hg.1 (y :: l) (by simp) hl
    have hf₁ : s₁.FormSoundAt K Kt f := by
      obtain ⟨a₁, a₂, a₃, a₄⟩ := hf
      exact ⟨a₁, a₂, by rw [hv₁]; exact a₃, by rw [hv₁, hv₁]; exact a₄⟩
    have hQ' : MagicBlocks.OnWord letters (s₁.program.word p) := by rw [hwp]; exact MapClosure.onWord_dual hQ
    obtain ⟨hS, hval, hgn⟩ := formSound_rotateNodes hdim PL ops MC hf₁ hR hL hwp hQ' (by rw [hv₁]; exact hv)
      (by rw [hv₁]; exact hJ)
    -- the string of the new map
    have hmapv : nodeValue K (s₁.pushExprs (rotateNodes ops s₁ f p P.length)) (s₁.exprs.length + 3) =
        NVal.smul (K.const (ops.rotConst f.right f.left (s₁.program.word p)))
          ((ENode.rotMap s₁.exprs.length (s₁.exprs.length + 1) f.map P.length).value K s₁.program
            (nodeValue K (s₁.pushExprs [rotSideNode ops true (s₁.program.word p) p f.right,
              rotSideNode ops false (s₁.program.word p) p f.left]))) := by
      have e := nodeValue_pushExprs_mid K s₁ [rotSideNode ops true (s₁.program.word p) p f.right,
        rotSideNode ops false (s₁.program.word p) p f.left,
        .rotMap s₁.exprs.length (s₁.exprs.length + 1) f.map P.length]
        (.scalar (ops.rotConst f.right f.left (s₁.program.word p)) (s₁.exprs.length + 2))
        [.rotate f.node P.length]
      rw [show rotateNodes ops s₁ f p P.length = [rotSideNode ops true (s₁.program.word p) p f.right,
        rotSideNode ops false (s₁.program.word p) p f.left,
        .rotMap s₁.exprs.length (s₁.exprs.length + 1) f.map P.length] ++
        (.scalar (ops.rotConst f.right f.left (s₁.program.word p)) (s₁.exprs.length + 2)) ::
        [.rotate f.node P.length] from rfl]
      refine (e.trans ?_)
      simp only [ENode.value]
      congr 1
      exact nodeValue_pushExprs_mid K s₁ [rotSideNode ops true (s₁.program.word p) p f.right,
        rotSideNode ops false (s₁.program.word p) p f.left]
        (.rotMap s₁.exprs.length (s₁.exprs.length + 1) f.map P.length) []
    have hTR : (nodeValue K (s₁.pushExprs [rotSideNode ops true (s₁.program.word p) p f.right,
        rotSideNode ops false (s₁.program.word p) p f.left]) s₁.exprs.length).tgt =
        s₁.program.word p ++ optWire K f.right := by
      have e := nodeValue_pushExprs_mid K s₁ [] (rotSideNode ops true (s₁.program.word p) p f.right)
        [rotSideNode ops false (s₁.program.word p) p f.left]
      simp only [List.nil_append, List.length_nil, Nat.add_zero] at e
      rw [e]
      exact (rotSide_spec ops MC true hQ' rfl _ hR).2.1
    have hJm : (nodeValue K (s₁.pushExprs [rotSideNode ops true (s₁.program.word p) p f.right,
        rotSideNode ops false (s₁.program.word p) p f.left]) f.map).tgt = P ++ R := by
      rw [nodeValue_pushExprs_lt K s₁ _ hf.2.1, hv₁]; exact hJ
    have hlen : (s₁.program.word p).length = P.length := by rw [hwp, length_dualWord']
    have hmt : (nodeValue K (s₁.pushExprs (rotateNodes ops s₁ f p P.length)) (s₁.exprs.length + 3)).tgt =
        R ++ P := by
      rw [hmapv]
      simp only [NVal.smul, ENode.value]
      rw [hTR, hJm, List.take_left' hlen, List.drop_left, hwp, vac_dualWord_dualWord]
    have hext : s.Extends (s₁.pushExprs (rotateNodes ops s₁ f p P.length)) :=
      ⟨⟨mo, by rw [Record.pushExprs_program]; exact hmo⟩, ⟨rotateNodes ops s₁ f p P.length, by
        rw [Record.pushExprs_exprs]⟩⟩
    rw [hx] at hG hAg hold ⊢
    have hnodeT : (nodeValue K (s₁.pushExprs (rotateNodes ops s₁ f p P.length)) (rotateForm ops s₁ f p).node).tgt =
        R ++ P := by
      show (nodeValue K _ (s₁.exprs.length + 4)).tgt = _
      rw [hval, hv₁]
      simp only [NVal.rotateOut, hv, List.drop_left, List.take_left]
    refine ⟨hS, optBank_rotWire ops hQ' hR, optBank_rotWire ops hQ' hL, hgn hbl (by rw [hv₁]; exact hgen), hAg, hmt, hnodeT, hG, hext,
      hold⟩

end Rot

end SymPlGH.Paper.Section14Record
