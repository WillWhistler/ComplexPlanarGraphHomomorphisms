module

public import SymPlGH.Paper.Section14RecordEntranceForms

/-!
# The base-vector forms of a content under closings (proof of Lemma 14.23, `Boxes`, closing)

A closing joins two neighbouring legs of a content, the string `Y Y^∨` of a node `p` of the program at the letter
`k`, by the pairing. The pairing commutes with the passages, so the map `J` of the stored form `J(β_{N'} ⊗ β_N)` is
followed by the same pairing and the base vectors stay (proof of Lemma 14.23, `Boxes`, closing): no operation of the
kit is used. On records:

* `closeStep k p` (written with the forms of the entrance) closes the map and then the node of the form, by the
  nodes `closeNodes`; the closed node has the form `closeForm`, with the closed map and the same wires
  (`closeStep_eq`, `formSound_closeStep`);
* `closeChain cs` performs the closings `cs` one after the other (the closings at the crossings that a move
  removes, the closing along the string of a detached tree); its form is sound when every closing fits the string
  of the content at its turn (`ClosesFit`, `formSound_closeChain`), and its node is the content closed by `cs`
  (`closeOutChain`);
* the same for placing a cup at a letter of a content (`cupAtStep`, `formSound_cupAtStep`);
* `formsSound_of_pushExprs`: a record extended by nodes, with forms that are sound there and cover its faces, has
  sound forms.

In every case the maps of the forms stay in each class of maps closed under the operations of the rules
(`MapClosure`).

Proof of Lemma 14.23, `Boxes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## One closing -/

/-- **The nodes of a closing** of the node of the form `f` at the letter `k` against the string of the node `p` of
the program: the map is closed first, then the node. -/
def closeNodes (f : BVForm) (k p : ℕ) : List ENode := [.close f.map k p, .close f.node k p]

/-- **The form of a closed node**, the closing being written after the nodes of `r`: the closed node, the same
wires, the closed map. -/
def closeForm (r : Record) (f : BVForm) : BVForm := ⟨r.exprs.length + 1, f.right, f.left, r.exprs.length⟩

/-- **A closing of a content with its form** (`closeStep`): the nodes of the closing, and the form of the closed
node. -/
theorem closeStep_eq (k p : ℕ) (rf : Record × BVForm) :
    closeStep k p rf = (rf.1.pushExprs (closeNodes rf.2 k p), closeForm rf.1 rf.2) := rfl

theorem closeOut_tgt (dim : ℕ → ℕ) (i l : ℕ) (A : NVal) :
    (NVal.closeOut dim i l A).tgt = A.tgt.take i ++ A.tgt.drop (i + 2 * l) := rfl

theorem closeOut_src (dim : ℕ → ℕ) (i l : ℕ) (A : NVal) : (NVal.closeOut dim i l A).src = A.src := rfl

theorem closeOut_tgt_split (dim : ℕ → ℕ) {A : NVal} {Y₁ Y Y₂ : Word}
    (h : A.tgt = Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) :
    (NVal.closeOut dim Y₁.length Y.length A).tgt = Y₁ ++ Y₂ := by
  rw [closeOut_tgt, h, List.take_left]
  congr 1
  rw [show Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂) = (Y₁ ++ (Y ++ WordNode.dualWord Y)) ++ Y₂ by simp,
    List.drop_left' (by simp [length_dualWord']; omega)]

/-- **The closing of a content with a sound form** (proof of Lemma 14.23, `Boxes`, closing): for a sound form `f`
whose node and map have the string `Y₁ Y Y^∨ Y₂`, `|Y₁| = k` and `Y` the string of the node `p` of the program on
listed letters, the closing gives a record extending `r` by two nodes, in which the closed node has the sound form
`closeForm r f`; its node is the node of `f` closed, its map has the string of its node, and the map is in every
class of maps closed under the operations of the rules that contains the map of `f`. -/
theorem formSound_closeStep {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) {r : Record} {f : BVForm} (hf : r.FormSoundAt K Kt f) {k p : ℕ} {Y₁ Y₂ : Word}
    (hk : Y₁.length = k) (hY : MagicBlocks.OnWord letters (r.program.word p))
    (hv : (nodeValue K r f.node).tgt = Y₁ ++ ((r.program.word p ++ WordNode.dualWord (r.program.word p)) ++ Y₂))
    (hJ : (nodeValue K r f.map).tgt = (nodeValue K r f.node).tgt) :
    (closeStep k p (r, f)).1 = r.pushExprs (closeNodes f k p) ∧
      (closeStep k p (r, f)).1.FormSoundAt K Kt (closeStep k p (r, f)).2 ∧
      nodeValue K (closeStep k p (r, f)).1 (closeStep k p (r, f)).2.node =
        NVal.closeOut K.A.dim k (r.program.word p).length (nodeValue K r f.node) ∧
      nodeValue K (closeStep k p (r, f)).1 (closeStep k p (r, f)).2.map =
        NVal.closeOut K.A.dim k (r.program.word p).length (nodeValue K r f.map) ∧
      (nodeValue K (closeStep k p (r, f)).1 (closeStep k p (r, f)).2.node).tgt = Y₁ ++ Y₂ ∧
      (nodeValue K (closeStep k p (r, f)).1 (closeStep k p (r, f)).2.map).tgt =
        (nodeValue K (closeStep k p (r, f)).1 (closeStep k p (r, f)).2.node).tgt ∧
      (∀ {Gen : NVal → Prop}, MapClosure K.A.dim letters Gen → Gen (nodeValue K r f.map) →
        Gen (nodeValue K (closeStep k p (r, f)).1 (closeStep k p (r, f)).2.map)) := by
  subst hk
  have hn := hf.1
  set r₁ := r.pushExpr (.close f.map Y₁.length p)
  have hr : (closeStep Y₁.length p (r, f)).1 = r₁.pushExpr (.close f.node Y₁.length p) := rfl
  have e₁ : nodeValue K (r₁.pushExpr (.close f.node Y₁.length p)) r.exprs.length =
      NVal.closeOut K.A.dim Y₁.length (r.program.word p).length (nodeValue K r f.map) := by
    rw [nodeValue_pushExpr_lt K r₁ _ (by simp [r₁]), nodeValue_pushExpr_last]
    rfl
  have e₂ : nodeValue K (r₁.pushExpr (.close f.node Y₁.length p)) (r.exprs.length + 1) =
      NVal.closeOut K.A.dim Y₁.length (r.program.word p).length (nodeValue K r f.node) := by
    have l : r.exprs.length + 1 = r₁.exprs.length := by simp [r₁]
    rw [l, nodeValue_pushExpr_last]
    show NVal.closeOut K.A.dim Y₁.length (r.program.word p).length (nodeValue K r₁ f.node) = _
    rw [nodeValue_pushExpr_lt K r _ hn]
  have hm2 : (closeStep Y₁.length p (r, f)).2.map = r.exprs.length := rfl
  have hn2 : (closeStep Y₁.length p (r, f)).2.node = r.exprs.length + 1 := rfl
  have tn := closeOut_tgt_split K.A.dim (A := nodeValue K r f.node) hv
  have tm := closeOut_tgt_split K.A.dim (A := nodeValue K r f.map) (hJ.trans hv)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact formSound_close hdim PL hf p hY hv hJ
  · rw [hr, hn2, e₂]
  · rw [hr, hm2, e₁]
  · rw [hr, hn2, e₂, tn]
  · rw [hr, hn2, hm2, e₁, e₂, tn, tm]
  · intro Gen M g
    rw [hr, hm2, e₁]
    exact M.close hY (hJ.trans hv) g

/-! ## Several closings -/

/-- **Closings of a content with its form**, one after the other: each pair is the letter of the closing and the
node of the program whose string is closed. -/
def closeChain : List (ℕ × ℕ) → Record × BVForm → Record × BVForm
  | [], rf => rf
  | c :: cs, rf => closeChain cs (closeStep c.1 c.2 rf)

/-- **A vector closed by a list of closings**, with the strings of the program `ws`. -/
def closeOutChain (dim : ℕ → ℕ) (ws : WordProgram) : List (ℕ × ℕ) → NVal → NVal
  | [], v => v
  | c :: cs, v => closeOutChain dim ws cs (NVal.closeOut dim c.1 (ws.word c.2).length v)

/-- **The closings fit a string**: at its turn each closing finds, at its letter, the string of its node of the
program (on listed letters) followed by its dual; the string loses the two. -/
def ClosesFit (letters : List ℕ) (ws : WordProgram) : List (ℕ × ℕ) → Word → Prop
  | [], _ => True
  | c :: cs, W => MagicBlocks.OnWord letters (ws.word c.2) ∧
      ∃ Y₁ Y₂ : Word, Y₁.length = c.1 ∧ W = Y₁ ++ ((ws.word c.2 ++ WordNode.dualWord (ws.word c.2)) ++ Y₂) ∧
        ClosesFit letters ws cs (Y₁ ++ Y₂)

/-- **The string left by fitting closings.** -/
def closeWordChain (ws : WordProgram) : List (ℕ × ℕ) → Word → Word
  | [], W => W
  | c :: cs, W => closeWordChain ws cs (W.take c.1 ++ W.drop (c.1 + 2 * (ws.word c.2).length))

theorem closeOutChain_tgt (dim : ℕ → ℕ) (ws : WordProgram) :
    ∀ (cs : List (ℕ × ℕ)) (v : NVal), (closeOutChain dim ws cs v).tgt = closeWordChain ws cs v.tgt
  | [], _ => rfl
  | _ :: cs, _ => closeOutChain_tgt dim ws cs _

theorem closeOutChain_src (dim : ℕ → ℕ) (ws : WordProgram) :
    ∀ (cs : List (ℕ × ℕ)) (v : NVal), (closeOutChain dim ws cs v).src = v.src
  | [], _ => rfl
  | _ :: cs, _ => closeOutChain_src dim ws cs _

/-- **The closings of a content with a sound form** (proof of Lemma 14.23, `Boxes`, closing): when the closings
`cs` fit the string of the node of a sound form `f` whose map has the string of its node, the closings extend `r`
by `2 |cs|` nodes; the final node has a sound form with the wires of `f`, it is the node of `f` closed by `cs`, its
map is the map of `f` closed by `cs` (with the string of the node), and the map is in every class of maps closed
under the operations of the rules that contains the map of `f`. -/
theorem formSound_closeChain {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) : ∀ (cs : List (ℕ × ℕ)) {r : Record} {f : BVForm}, r.FormSoundAt K Kt f →
    (nodeValue K r f.map).tgt = (nodeValue K r f.node).tgt →
    ClosesFit letters r.program cs (nodeValue K r f.node).tgt →
    (∃ es : List ENode, es.length = 2 * cs.length ∧ (closeChain cs (r, f)).1 = r.pushExprs es) ∧
      (closeChain cs (r, f)).1.FormSoundAt K Kt (closeChain cs (r, f)).2 ∧
      (closeChain cs (r, f)).2.right = f.right ∧ (closeChain cs (r, f)).2.left = f.left ∧
      nodeValue K (closeChain cs (r, f)).1 (closeChain cs (r, f)).2.node =
        closeOutChain K.A.dim r.program cs (nodeValue K r f.node) ∧
      nodeValue K (closeChain cs (r, f)).1 (closeChain cs (r, f)).2.map =
        closeOutChain K.A.dim r.program cs (nodeValue K r f.map) ∧
      (nodeValue K (closeChain cs (r, f)).1 (closeChain cs (r, f)).2.map).tgt =
        (nodeValue K (closeChain cs (r, f)).1 (closeChain cs (r, f)).2.node).tgt ∧
      (∀ {Gen : NVal → Prop}, MapClosure K.A.dim letters Gen → Gen (nodeValue K r f.map) →
        Gen (nodeValue K (closeChain cs (r, f)).1 (closeChain cs (r, f)).2.map))
  | [], r, f, hf, hJ, _ => ⟨⟨[], rfl, rfl⟩, hf, rfl, rfl, rfl, rfl, hJ, fun _ g => g⟩
  | c :: cs, r, f, hf, hJ, hfit => by
    obtain ⟨hY, Y₁, Y₂, hk, hv, hrest⟩ := hfit
    obtain ⟨hr, hs, hnode, hmap, htn, htm, hgen⟩ := formSound_closeStep hdim PL hf hk hY hv hJ
    set rf := closeStep c.1 c.2 (r, f) with hrf
    have hprog : rf.1.program = r.program := by rw [hr, Record.pushExprs_program]
    have hfit' : ClosesFit letters rf.1.program cs (nodeValue K rf.1 rf.2.node).tgt := by
      rw [hprog, htn]; exact hrest
    obtain ⟨⟨es, hl, he⟩, hs', hR, hL, hn', hm', ht', hg'⟩ :=
      formSound_closeChain hdim PL cs (r := rf.1) (f := rf.2) hs htm hfit'
    have hc : closeChain (c :: cs) (r, f) = closeChain cs (rf.1, rf.2) := rfl
    rw [hc]
    refine ⟨⟨closeNodes f c.1 c.2 ++ es, by simp [closeNodes, hl]; ring, by
        rw [he, hr, Record.pushExprs_append]⟩, hs', hR, hL, ?_, ?_, ht', fun M g => hg' M (hgen M g)⟩
    · rw [hn', hnode, hprog]; rfl
    · rw [hm', hmap, hprog]; rfl

/-! ## Placing a cup -/

/-- **The nodes of placing a cup** of the string of the node `p` of the program at the letter `k` of the node of the
form `f`: on the map first, then on the node. -/
def cupNodes (f : BVForm) (k p : ℕ) : List ENode := [.placeCup p f.map k, .placeCup p f.node k]

/-- **Placing a cup in a content with its form**: the nodes, and the form of the new node (the same wires, the new
map). -/
def cupAtStep (k p : ℕ) (rf : Record × BVForm) : Record × BVForm :=
  (rf.1.pushExprs (cupNodes rf.2 k p), closeForm rf.1 rf.2)

/-- **Placing a cup in a content with a sound form** (proof of Lemma 14.23, `Boxes`): for a sound form `f` whose
node and map have the string `Y₁ Y₂`, `|Y₁| = k`, and the string `Y` of the node `p` of the program on listed letters,
the new node has a sound form with the wires of `f`, its string is `Y₁ Y Y^∨ Y₂`, the string of its map, and its
map is in every class of maps closed under the operations of the rules that contains the map of `f`. -/
theorem formSound_cupAtStep {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) {r : Record} {f : BVForm} (hf : r.FormSoundAt K Kt f) {k p : ℕ} {Y₁ Y₂ : Word}
    (hk : Y₁.length = k) (hY : MagicBlocks.OnWord letters (r.program.word p))
    (hv : (nodeValue K r f.node).tgt = Y₁ ++ Y₂) (hJ : (nodeValue K r f.map).tgt = (nodeValue K r f.node).tgt) :
    (cupAtStep k p (r, f)).1 = r.pushExprs (cupNodes f k p) ∧
      (cupAtStep k p (r, f)).1.FormSoundAt K Kt (cupAtStep k p (r, f)).2 ∧
      nodeValue K (cupAtStep k p (r, f)).1 (cupAtStep k p (r, f)).2.node =
        NVal.insertOut k (NVal.cupOf (r.program.word p)) (nodeValue K r f.node) ∧
      nodeValue K (cupAtStep k p (r, f)).1 (cupAtStep k p (r, f)).2.map =
        NVal.insertOut k (NVal.cupOf (r.program.word p)) (nodeValue K r f.map) ∧
      (nodeValue K (cupAtStep k p (r, f)).1 (cupAtStep k p (r, f)).2.node).tgt =
        Y₁ ++ ((r.program.word p ++ WordNode.dualWord (r.program.word p)) ++ Y₂) ∧
      (nodeValue K (cupAtStep k p (r, f)).1 (cupAtStep k p (r, f)).2.map).tgt =
        (nodeValue K (cupAtStep k p (r, f)).1 (cupAtStep k p (r, f)).2.node).tgt ∧
      (∀ {Gen : NVal → Prop}, MapClosure K.A.dim letters Gen → Gen (nodeValue K r f.map) →
        Gen (nodeValue K (cupAtStep k p (r, f)).1 (cupAtStep k p (r, f)).2.map)) := by
  subst hk
  have hn := hf.1
  set r₁ := r.pushExpr (.placeCup p f.map Y₁.length)
  have hr : (cupAtStep Y₁.length p (r, f)).1 = r₁.pushExpr (.placeCup p f.node Y₁.length) := rfl
  have e₁ : nodeValue K (r₁.pushExpr (.placeCup p f.node Y₁.length)) r.exprs.length =
      NVal.insertOut Y₁.length (NVal.cupOf (r.program.word p)) (nodeValue K r f.map) := by
    rw [nodeValue_pushExpr_lt K r₁ _ (by simp [r₁]), nodeValue_pushExpr_last]
    rfl
  have e₂ : nodeValue K (r₁.pushExpr (.placeCup p f.node Y₁.length)) (r.exprs.length + 1) =
      NVal.insertOut Y₁.length (NVal.cupOf (r.program.word p)) (nodeValue K r f.node) := by
    have l : r.exprs.length + 1 = r₁.exprs.length := by simp [r₁]
    rw [l, nodeValue_pushExpr_last]
    show NVal.insertOut Y₁.length (NVal.cupOf (r.program.word p)) (nodeValue K r₁ f.node) = _
    rw [nodeValue_pushExpr_lt K r _ hn]
  have hm2 : (cupAtStep Y₁.length p (r, f)).2.map = r.exprs.length := rfl
  have hn2 : (cupAtStep Y₁.length p (r, f)).2.node = r.exprs.length + 1 := rfl
  have tv : ∀ x : NVal, x.tgt = Y₁ ++ Y₂ → (NVal.insertOut Y₁.length (NVal.cupOf (r.program.word p)) x).tgt =
      Y₁ ++ ((r.program.word p ++ WordNode.dualWord (r.program.word p)) ++ Y₂) := by
    intro x hx
    show x.tgt.take Y₁.length ++ (NVal.cupOf (r.program.word p)).tgt ++ x.tgt.drop Y₁.length = _
    rw [hx, List.take_left, List.drop_left, List.append_assoc]
    rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact formSound_placeCup hdim PL hf p hY hv hJ
  · rw [hr, hn2, e₂]
  · rw [hr, hm2, e₁]
  · rw [hr, hn2, e₂, tv _ hv]
  · rw [hr, hn2, hm2, e₁, e₂, tv _ hv, tv _ (hJ.trans hv)]
  · intro Gen M g
    rw [hr, hm2, e₁]
    exact M.cup hY (hJ.trans hv) g

/-! ## The forms of an extended record -/

/-- **Sound forms of an extended record** (proof of Lemma 14.23, `Boxes`): the record `r` extended by nodes `es`,
with faces `fs` and forms `F`, has sound forms when every form of `F` is a form of `r` that is sound there, or is
sound in the extended record, and the content of every face of `fs` has a form in `F`. -/
theorem formsSound_of_pushExprs {K : RecordKit} {Kt : OpenKit} {r : Record} (es : List ENode)
    (fs : List (List ℕ × List (List RItem) × ℕ)) (F : List BVForm)
    (hF : ∀ g ∈ F, r.FormSoundAt K Kt g ∨ (r.pushExprs es).FormSoundAt K Kt g)
    (hfs : ∀ face ∈ fs, ∃ g ∈ F, g.node = face.2.2) :
    ({ r.pushExprs es with faces := fs, forms := F } : Record).FormsSound K Kt := by
  rw [formsSound_iff]
  refine ⟨fun g hg => ?_, hfs⟩
  rcases hF g hg with h | h
  · exact h.pushExprs es
  · exact h

end SymPlGH.Paper.Section14Record
