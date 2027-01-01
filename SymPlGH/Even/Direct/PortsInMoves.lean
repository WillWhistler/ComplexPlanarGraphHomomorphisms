module

public import SymPlGH.Even.Direct.RecipePortsIn
public import SymPlGH.Even.Direct.RecipeCoreEnds
public import SymPlGH.Even.Direct.Compile.CompileShapes
public import SymPlGH.Even.Direct.Compile.CompileWordCaps
public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Even.Direct.StemBundle
public import SymPlGH.Even.Direct.CompletedRecipe
public import SymPlGH.Even.Direct.Table.TableIsland

/-!
# The ports of the owners read old letters: the recipes of the moves

Lemmas 14.20 and 14.23 (an owner is read as a state of the words at
its ports; every owner is an old-only disk), Lemma 14.20, Lemma 14.22 and
Lemma 14.37 (an island is treated as one node, read on the input lines of its closure).

The clauses of `Expr.PortsIn` and `Expr.CoreEnds` unfold by definition (`Expr.portsIn_coupon`, …,
`Expr.coreEnds_comp_of_false`, `Expr.coreEnds_comp_of_true`); both are kept when words are appended to the program
(`Expr.PortsIn.append`, `Expr.CoreEnds.append`), and the dual of a word of letters closed under duals is such a word
(`goodWord_dualWord`).

A recipe has its ports and the ends of its island cores in good letters as a typed state (`Expr.PortsInTyped`) when,
typed with the empty source and a target of good letters, it reads good letters at its ports outside its island cores
and at the ends of those cores; appending words keeps it (`Expr.PortsInTyped.append`). The recipes the moves of the
route write have it:

* a grouping junction (`Expr.portsInTyped_junction`): typed with the empty source, its two identities read the empty
  word, and its cup reads the first half of its target; it has no island core;
* a completed owner of the entrance whose coupons have targets of good letters (`Expr.portsInTyped_completedOwner`):
  the identity of the vacuum word reads the targets of the two vacua, the open word is its target, and its cap closes
  letters of its middle word; it has no island core;
* the owner of a retired island whose vacuum has a target of good letters (`Expr.portsInTyped_island`): its identity
  and the source of its vacuum read the empty word, and its enlarged recipe is an island core, whose source is the
  target of the vacuum and whose target is the target of the owner;
* an owner with a factor unglued through a current cup (`Expr.portsInTyped_unglueLast`,
  `Expr.portsInTyped_unglueFirst`): typed with the empty source, the current cup on the empty word, the unglued owner is
  typed again with the old factor, so it reads good letters with the ends of its cores, and the new cup, the leg and the
  cap read the word of the factor, its dual and their concatenation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {good : Letter → Prop}

/-- The empty word reads only good letters. -/
theorem goodWord_of_eq_nil {W : Word} (h : W = []) : ∀ a ∈ W, good a := by
  subst h
  intro a ha
  exact absurd ha List.not_mem_nil

/-- **The dual of a word of good letters is a word of good letters** when the dual of a good letter is good. -/
theorem goodWord_dualWord (hdual : ∀ a, good a → good (dualLetter a)) {W : Word} (h : ∀ a ∈ W, good a) :
    ∀ a ∈ WordNode.dualWord W, good a := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact hdual b (h b hb)

namespace Expr

variable {core : ℕ → Bool} {ws : WordProgram}

/-! ## The clauses -/

/-- A composite reads good letters at its ports outside the cores when both arms do. -/
theorem PortsIn.comp {f g : SymPlGH.Record.Direct.Expr} (hf : f.PortsIn core ws good)
    (hg : g.PortsIn core ws good) : (Expr.comp f g).PortsIn core ws good :=
  Or.inr ⟨hf, hg⟩

/-- The arms of a composite whose first arm is a juxtaposition read good letters when the composite does. -/
theorem PortsIn.of_comp_tensor {f₁ f₂ g : SymPlGH.Record.Direct.Expr}
    (h : (Expr.comp (.tensor f₁ f₂) g).PortsIn core ws good) :
    f₁.PortsIn core ws good ∧ f₂.PortsIn core ws good ∧ g.PortsIn core ws good := by
  rcases h with h | ⟨⟨h₁, h₂⟩, hg⟩
  · exact absurd h (by rw [coreHead_tensor]; exact Bool.false_ne_true)
  · exact ⟨h₁, h₂, hg⟩

/-- **Weaker letters**: the ports read letters with `good'` when they read letters with `good` and `good` implies
`good'`. -/
theorem PortsIn.mono {good' : Letter → Prop} (hg : ∀ a, good a → good' a) :
    ∀ {r : SymPlGH.Record.Direct.Expr}, r.PortsIn core ws good → r.PortsIn core ws good'
  | .coupon _ _ _, h => ⟨fun a ha => hg a (h.1 a ha), fun a ha => hg a (h.2 a ha)⟩
  | .identity _, h => fun a ha => hg a (h a ha)
  | .cup _, h => fun a ha => hg a (h a ha)
  | .cap _, h => fun a ha => hg a (h a ha)
  | .comp _ _, h => h.imp id fun h => ⟨PortsIn.mono hg h.1, PortsIn.mono hg h.2⟩
  | .tensor _ _, h => ⟨PortsIn.mono hg h.1, PortsIn.mono hg h.2⟩

/-- **Appending words to the program keeps the ports of a recipe read inside it.** -/
theorem PortsIn.append :
    ∀ {r : SymPlGH.Record.Direct.Expr}, r.PortsIn core ws good → r.Within ws.length → ∀ more : WordProgram,
      r.PortsIn core (ws ++ more) good
  | .coupon _ _ _, h, hin, more =>
      ⟨by rw [WordProgram.word_append ws more hin.1]; exact h.1, by rw [WordProgram.word_append ws more hin.2]; exact h.2⟩
  | .identity _, h, hin, more => by
      show ∀ a ∈ (ws ++ more).word _, good a
      rw [WordProgram.word_append ws more hin]
      exact h
  | .cup _, h, hin, more => by
      show ∀ a ∈ (ws ++ more).word _, good a
      rw [WordProgram.word_append ws more hin]
      exact h
  | .cap _, h, hin, more => by
      show ∀ a ∈ (ws ++ more).word _, good a
      rw [WordProgram.word_append ws more hin]
      exact h
  | .comp _ _, h, hin, more => h.imp id fun h => ⟨PortsIn.append h.1 hin.1 more, PortsIn.append h.2 hin.2 more⟩
  | .tensor _ _, h, hin, more => ⟨PortsIn.append h.1 hin.1 more, PortsIn.append h.2 hin.2 more⟩

/-- Every recipe reads letters with `True` at its ports. -/
theorem portsIn_true : ∀ r : SymPlGH.Record.Direct.Expr, r.PortsIn core ws (fun _ => True)
  | .coupon _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | .identity _ => fun _ _ => trivial
  | .cup _ => fun _ _ => trivial
  | .cap _ => fun _ _ => trivial
  | .comp f g => Or.inr ⟨portsIn_true f, portsIn_true g⟩
  | .tensor f g => ⟨portsIn_true f, portsIn_true g⟩

/-! ## The ends of the island cores -/

/-- A composite whose first arm is no closure coupon has the ends of its cores in `good` when both arms do. -/
theorem coreEnds_comp_of_false {f g : SymPlGH.Record.Direct.Expr} (h : f.coreHead core = false) :
    (Expr.comp f g).CoreEnds core ws good ↔ f.CoreEnds core ws good ∧ g.CoreEnds core ws good := by
  simp only [CoreEnds, h, Bool.false_eq_true, ↓reduceIte]

/-- **The ends of an island core**: the source of its closure coupon and its target. -/
theorem coreEnds_comp_of_true {f g : SymPlGH.Record.Direct.Expr} (h : f.coreHead core = true) :
    (Expr.comp f g).CoreEnds core ws good ↔ (∀ a ∈ f.src ws, good a) ∧ ∀ a ∈ g.tgt ws, good a := by
  simp only [CoreEnds, h, ↓reduceIte]

/-- A composite whose first arm is a juxtaposition has the ends of its cores in `good` when both arms do. -/
theorem CoreEnds.comp_tensor {f₁ f₂ g : SymPlGH.Record.Direct.Expr} (hf : (Expr.tensor f₁ f₂).CoreEnds core ws good)
    (hg : g.CoreEnds core ws good) : (Expr.comp (.tensor f₁ f₂) g).CoreEnds core ws good :=
  (coreEnds_comp_of_false (coreHead_tensor _ _)).mpr ⟨hf, hg⟩

/-- The core ends of a composite of a tensor hold for its three parts. -/
theorem CoreEnds.of_comp_tensor {f₁ f₂ g : SymPlGH.Record.Direct.Expr}
    (h : (Expr.comp (.tensor f₁ f₂) g).CoreEnds core ws good) :
    f₁.CoreEnds core ws good ∧ f₂.CoreEnds core ws good ∧ g.CoreEnds core ws good := by
  obtain ⟨⟨h₁, h₂⟩, hg⟩ := (coreEnds_comp_of_false (coreHead_tensor _ _)).mp h
  exact ⟨h₁, h₂, hg⟩

/-- **Appending words to the program keeps the ends of the cores of a recipe read inside it.** -/
theorem CoreEnds.append :
    ∀ {r : SymPlGH.Record.Direct.Expr}, r.CoreEnds core ws good → r.Within ws.length → ∀ more : WordProgram,
      r.CoreEnds core (ws ++ more) good
  | .coupon _ _ _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .comp f g, h, hin, more => by
      cases hc : f.coreHead core
      · obtain ⟨hf, hg⟩ := (coreEnds_comp_of_false hc).mp h
        exact (coreEnds_comp_of_false hc).mpr ⟨CoreEnds.append hf hin.1 more, CoreEnds.append hg hin.2 more⟩
      · obtain ⟨hf, hg⟩ := (coreEnds_comp_of_true hc).mp h
        refine (coreEnds_comp_of_true hc).mpr ⟨?_, ?_⟩
        · rw [(Expr.words_append ws more f hin.1).1]
          exact hf
        · rw [(Expr.words_append ws more g hin.2).2]
          exact hg
  | .tensor _ _, h, hin, more => ⟨CoreEnds.append h.1 hin.1 more, CoreEnds.append h.2 hin.2 more⟩

/-- Every recipe has the ends of its cores in letters with `True`. -/
theorem coreEnds_true : ∀ r : SymPlGH.Record.Direct.Expr, r.CoreEnds core ws (fun _ => True)
  | .coupon _ _ _ => trivial
  | .identity _ => trivial
  | .cup _ => trivial
  | .cap _ => trivial
  | .comp f g => by
      cases hc : f.coreHead core
      · exact (coreEnds_comp_of_false hc).mpr ⟨coreEnds_true f, coreEnds_true g⟩
      · exact (coreEnds_comp_of_true hc).mpr ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | .tensor f g => ⟨coreEnds_true f, coreEnds_true g⟩

/-! ## Typed states -/

/-- **A typed state of good letters reads good letters at its ports outside its island cores and at the ends of the
cores** (Lemmas 14.20 and 14.23: an owner is read as a state of the words at its ports; Lemma 14.23: every owner is an
old-only disk; Lemma 14.37: an island is read as one node on the input lines of its closure): when the recipe is typed,
its source is empty and its target is a word of good letters, the ports of the recipe outside its island cores and the
ends of those cores read good letters. -/
def PortsInTyped (core : ℕ → Bool) (ws : WordProgram) (good : Letter → Prop) (r : SymPlGH.Record.Direct.Expr) :
    Prop :=
  r.Typed ws → r.src ws = [] → (∀ a ∈ r.tgt ws, good a) → r.PortsIn core ws good ∧ r.CoreEnds core ws good

/-- A recipe reading good letters at its ports outside its cores and at the ends of its cores has them as a typed
state. -/
theorem PortsInTyped.of_ports {r : SymPlGH.Record.Direct.Expr} (h : r.PortsIn core ws good)
    (hc : r.CoreEnds core ws good) : r.PortsInTyped core ws good :=
  fun _ _ _ => ⟨h, hc⟩

/-- **A recipe of the program typed over the extended program is typed over the program.** -/
theorem typed_of_append_words (more : WordProgram) :
    ∀ e : SymPlGH.Record.Direct.Expr, e.Within ws.length → e.Typed (ws ++ more) → e.Typed ws
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .comp f g, within, ⟨tf, tg, same⟩ =>
    ⟨typed_of_append_words more f within.1 tf, typed_of_append_words more g within.2 tg, by
      rw [← (Expr.words_append ws more f within.1).2, ← (Expr.words_append ws more g within.2).1]
      exact same⟩
  | .tensor f g, within, ⟨tf, tg⟩ => ⟨typed_of_append_words more f within.1 tf, typed_of_append_words more g within.2 tg⟩

/-- **Appending words to the program keeps the ports of a typed state read inside it.** -/
theorem PortsInTyped.append {r : SymPlGH.Record.Direct.Expr} (h : r.PortsInTyped core ws good)
    (hin : r.Within ws.length) (more : WordProgram) : r.PortsInTyped core (ws ++ more) good := by
  intro hT hs ht
  have e := Expr.words_append ws more r hin
  have h' := h (typed_of_append_words more r hin hT) (by rw [← e.1]; exact hs) (by rw [← e.2]; exact ht)
  exact ⟨h'.1.append hin more, h'.2.append hin more⟩

/-! ## The owners of the moves -/

/-- **A grouping junction read as a typed state of good letters reads good letters** (Lemma 14.23): typed with the empty
source, its two identities read the empty word, and its cup reads the first half of its target; it has no island
core. -/
theorem portsInTyped_junction (e₀ w : ℕ) : (junctionRecipe e₀ w).PortsInTyped core ws good := by
  intro _ hs ht
  have hs' : ws.word e₀ ++ ws.word e₀ = [] := hs
  have he : ws.word e₀ = [] := (List.append_eq_nil_iff.mp hs').1
  have hw : ∀ a ∈ ws.word w, good a := fun a ha => ht a (List.mem_append_left _ ha)
  exact ⟨Or.inr ⟨⟨goodWord_of_eq_nil he, goodWord_of_eq_nil he⟩, hw⟩, CoreEnds.comp_tensor ⟨trivial, trivial⟩ trivial⟩

/-- **A completed owner of the entrance read as a typed state of good letters reads good letters** (Section 14)
when the targets of its three coupons are words of good letters: typed with the empty source, its coupons read the
empty word, the identity of the vacuum word reads the targets of the two vacua, the open word is its target, and its cap
closes letters of the word in the middle, the target of the completed coupon followed by the vacuum word; it has no
island core. -/
theorem portsInTyped_completedOwner {lb la lc e₀ xB xA xc xIn xV w : ℕ} (hxB : ∀ a ∈ ws.word xB, good a)
    (hxA : ∀ a ∈ ws.word xA, good a) (hxc : ∀ a ∈ ws.word xc, good a) :
    (completedOwner lb la lc e₀ xB xA xc xIn xV w).PortsInTyped core ws good := by
  intro hT hs ht
  obtain ⟨-, ⟨-, -, hmid⟩, hout⟩ := hT
  have hmid' : ws.word xc ++ ws.word xIn = ws.word xV ++ (WordNode.dualWord (ws.word w) ++ ws.word w) := hmid
  have hout' : ws.word xB ++ ws.word xA = ws.word e₀ ++ ws.word xIn := hout
  have hs' : ws.word e₀ ++ ws.word e₀ = [] := hs
  have he : ws.word e₀ = [] := (List.append_eq_nil_iff.mp hs').1
  rw [he, List.nil_append] at hout'
  have hIn : ∀ a ∈ ws.word xIn, good a := by
    rw [← hout']
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hxB a ha
    · exact hxA a ha
  have hV : ∀ a ∈ ws.word xV, good a := fun a ha => ht a (List.mem_append_left _ ha)
  have hw : ∀ a ∈ ws.word w, good a := by
    intro a ha
    have hm : a ∈ ws.word xc ++ ws.word xIn := by
      rw [hmid']
      exact List.mem_append_right _ (List.mem_append_right _ ha)
    rcases List.mem_append.mp hm with hm | hm
    · exact hxc a hm
    · exact hIn a hm
  refine ⟨Or.inr ⟨⟨⟨goodWord_of_eq_nil he, hxB⟩, ⟨goodWord_of_eq_nil he, hxA⟩⟩,
    Or.inr ⟨⟨⟨goodWord_of_eq_nil he, hxc⟩, hIn⟩, ⟨hV, hw⟩⟩⟩, ?_⟩
  exact CoreEnds.comp_tensor ⟨trivial, trivial⟩ (CoreEnds.comp_tensor ⟨trivial, trivial⟩ ⟨trivial, trivial⟩)

/-- **The owner of a retired island read as a typed state reads good letters** (Lemmas 14.22 and 14.37) when the
target of its vacuum is a word of good letters: typed with the empty source, the identity beside the vacuum and the
source of the vacuum read the empty word, and its enlarged recipe, the closure coupon followed by the enlarged tree, is
an island core when the closure label passes the closure test; the source of the core is the target of the vacuum, by
the typing, and its target is the target of the owner. -/
theorem portsInTyped_island (s : Bool) {e ω src tgt : ℕ} {ta : TreeAddrs} {ea : EnlargedAddrs} {ws' : WordProgram}
    {lab : IslandShape → ℕ} {A : ℕ} {ad : IslandAddrs} {N chartL : ℕ} {gs : List GraftedDecoder}
    (hcore : core (lab (.cl A N chartL)) = true) (htgt : ∀ a ∈ ws.word tgt, good a) :
    (Expr.comp (islandVacua s e (.coupon ω src tgt)) (islandJE ta ea ws' lab A ad N chartL gs)).PortsInTyped core ws
      good := by
  intro hT hs ht
  have hJ : (islandJE ta ea ws' lab A ad N chartL gs).PortsIn core ws good := Or.inl hcore
  have hcore' : (Expr.coupon (lab (.cl A N chartL)) ad.input ea.root).coreHead core = true := hcore
  have hin : ws.word ad.input = (islandVacua s e (.coupon ω src tgt)).tgt ws := hT.2.2.symm
  have hvac : (islandVacua s e (.coupon ω src tgt)).CoreEnds core ws good := by
    cases s <;> exact ⟨trivial, trivial⟩
  have hhead : (islandVacua s e (.coupon ω src tgt)).coreHead core = false := by
    cases s <;> rfl
  have hends : (∀ a ∈ ws.word ad.input, good a) →
      (Expr.comp (islandVacua s e (.coupon ω src tgt)) (islandJE ta ea ws' lab A ad N chartL gs)).CoreEnds core ws
        good :=
    fun hsrcG => (coreEnds_comp_of_false hhead).mpr ⟨hvac, (coreEnds_comp_of_true hcore').mpr ⟨hsrcG, ht⟩⟩
  cases s
  · have hs' : ws.word e ++ ws.word src = [] := hs
    obtain ⟨he, hsrc⟩ := List.append_eq_nil_iff.mp hs'
    have hin' : ws.word ad.input = ws.word e ++ ws.word tgt := hin
    rw [he, List.nil_append] at hin'
    exact ⟨Or.inr ⟨⟨goodWord_of_eq_nil he, goodWord_of_eq_nil hsrc, htgt⟩, hJ⟩, hends (by rw [hin']; exact htgt)⟩
  · have hs' : ws.word src ++ ws.word e = [] := hs
    obtain ⟨hsrc, he⟩ := List.append_eq_nil_iff.mp hs'
    have hin' : ws.word ad.input = ws.word tgt ++ ws.word e := hin
    rw [he, List.append_nil] at hin'
    exact ⟨Or.inr ⟨⟨⟨goodWord_of_eq_nil hsrc, htgt⟩, goodWord_of_eq_nil he⟩, hJ⟩, hends (by rw [hin']; exact htgt)⟩

/-- The leg through the current cup reads good letters when its leg does and the current cup is typed: the cup writes
the leg followed by its dual. -/
theorem portsIn_cupSnake (hdual : ∀ a, good a → good (dualLetter a)) {κ e₀ w z : ℕ} (he₀ : ws.word e₀ = [])
    (hz : ∀ a ∈ ws.word z, good a) (ht : (cupSnake κ e₀ w z).Typed ws) :
    (cupSnake κ e₀ w z).PortsIn core ws good := by
  obtain ⟨-, -, same⟩ := ht
  have same' : ws.word w ++ ws.word z = (ws.word z ++ WordNode.dualWord (ws.word z)) ++ ws.word z := by
    rw [List.append_assoc]
    exact same
  have hw : ws.word w = ws.word z ++ WordNode.dualWord (ws.word z) := (List.append_inj' same' rfl).1
  have hwG : ∀ a ∈ ws.word w, good a := by
    rw [hw]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hz a ha
    · exact goodWord_dualWord hdual hz a ha
  exact Or.inr ⟨⟨⟨goodWord_of_eq_nil he₀, hwG⟩, hz⟩, ⟨hz, hz⟩⟩

/-- The leg through the current cup has no island core. -/
theorem coreEnds_cupSnake (κ e₀ w z : ℕ) : (cupSnake κ e₀ w z).CoreEnds core ws good :=
  CoreEnds.comp_tensor ⟨trivial, trivial⟩ ⟨trivial, trivial⟩

/-- **An owner with its last factor unglued through a current cup, read as a typed state of good letters, reads good
letters** (Section 14) when the owner it unglues does: typed with the empty source and the current cup on the
empty word, the composition of the old factor's place with the map joins the target of the old factor (the leg of the
cup has the length of its word), so the old owner is typed with the empty source and a target of good letters; the new
cup reads the word of the factor and the leg reads its dual, and the cores are those of the old owner. -/
theorem portsInTyped_unglueLast (hdual : ∀ a, good a → good (dualLetter a)) {κ e₀ w l x y z : ℕ}
    {vb J : SymPlGH.Record.Direct.Expr} (hold : (Expr.comp (.tensor vb (.coupon l x y)) J).PortsInTyped core ws good)
    (hx : ws.word x = []) (he₀ : ws.word e₀ = []) (hzy : (ws.word z).length = (ws.word y).length) :
    (unglueLast κ e₀ w vb J y z).PortsInTyped core ws good := by
  intro hT hs ht
  obtain ⟨⟨tvb, -⟩, ⟨tJ, tsnake⟩, same⟩ := hT
  have same' : vb.tgt ws ++ (ws.word y ++ WordNode.dualWord (ws.word y)) = J.src ws ++ (ws.word e₀ ++ ws.word z) :=
    same
  rw [he₀, List.nil_append, ← List.append_assoc] at same'
  obtain ⟨hJsrc, hzd⟩ := List.append_inj' same' (by rw [length_dualWord, hzy])
  have hs' : vb.src ws ++ [] = [] := hs
  have hvb : vb.src ws = [] := by rw [List.append_nil] at hs'; exact hs'
  have htJ : ∀ a ∈ J.tgt ws, good a := fun a ha => ht a (List.mem_append_left _ ha)
  obtain ⟨hP, hC⟩ := hold ⟨⟨tvb, trivial⟩, tJ, hJsrc⟩ (by show vb.src ws ++ ws.word x = []; rw [hvb, hx]; rfl) htJ
  obtain ⟨pvb, ⟨-, py⟩, pJ⟩ := PortsIn.of_comp_tensor hP
  obtain ⟨cvb, -, cJ⟩ := CoreEnds.of_comp_tensor hC
  have hz : ∀ a ∈ ws.word z, good a := by
    rw [← hzd]
    exact goodWord_dualWord hdual py
  exact ⟨Or.inr ⟨⟨pvb, py⟩, ⟨pJ, portsIn_cupSnake hdual he₀ hz tsnake⟩⟩,
    CoreEnds.comp_tensor ⟨cvb, trivial⟩ ⟨cJ, coreEnds_cupSnake κ e₀ w z⟩⟩

/-- **An owner with its first factor unglued through a current cup, read as a typed state of good letters, reads good
letters** (Section 14) when the owner it unglues does: typed with the empty source and the current cup on the
empty word, the dual of the leg joins the target of the old factor to the map, so the old owner is typed with the empty
source and a target of good letters; the new cup reads the dual of the word of the factor, and the cores are those of
the old owner. -/
theorem portsInTyped_unglueFirst (hdual : ∀ a, good a → good (dualLetter a)) {κ e₀ w l x y z : ℕ}
    {va J : SymPlGH.Record.Direct.Expr} (hold : (Expr.comp (.tensor (.coupon l x y) va) J).PortsInTyped core ws good)
    (hx : ws.word x = []) (he₀ : ws.word e₀ = []) (hzy : ws.word z = WordNode.dualWord (ws.word y)) :
    (unglueFirst κ e₀ w va J z).PortsInTyped core ws good := by
  intro hT hs ht
  obtain ⟨⟨-, tva⟩, ⟨tsnake, tJ⟩, same⟩ := hT
  have same' : (ws.word z ++ WordNode.dualWord (ws.word z)) ++ va.tgt ws = (ws.word e₀ ++ ws.word z) ++ J.src ws :=
    same
  rw [he₀, List.nil_append, List.append_assoc] at same'
  have hJsrc : WordNode.dualWord (ws.word z) ++ va.tgt ws = J.src ws := List.append_cancel_left same'
  rw [hzy, dualWord_dualWord] at hJsrc
  have hs' : [] ++ va.src ws = [] := hs
  have hva : va.src ws = [] := by rw [List.nil_append] at hs'; exact hs'
  have htJ : ∀ a ∈ J.tgt ws, good a := fun a ha => ht a (List.mem_append_right _ ha)
  obtain ⟨hP, hC⟩ := hold ⟨⟨trivial, tva⟩, tJ, hJsrc⟩ (by show ws.word x ++ va.src ws = []; rw [hx, hva]; rfl) htJ
  obtain ⟨⟨-, py⟩, pva, pJ⟩ := PortsIn.of_comp_tensor hP
  obtain ⟨-, cva, cJ⟩ := CoreEnds.of_comp_tensor hC
  have hz : ∀ a ∈ ws.word z, good a := by
    rw [hzy]
    exact goodWord_dualWord hdual py
  exact ⟨Or.inr ⟨⟨hz, pva⟩, ⟨portsIn_cupSnake hdual he₀ hz tsnake, pJ⟩⟩,
    CoreEnds.comp_tensor ⟨trivial, cva⟩ ⟨coreEnds_cupSnake κ e₀ w z, cJ⟩⟩

end Expr

end SymPlGH.Record.Direct
