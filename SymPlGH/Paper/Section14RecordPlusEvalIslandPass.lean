module

public import SymPlGH.Paper.Section14RecordPlusEntryTokenUnitsProg
public import SymPlGH.Paper.Section14RecordPlusDecoProgramFold

/-!
# A pass of token pieces over a stack (Section 14.10)

The tokens of an enlarged recursion are computed by one pass over the pieces of the nodes of its tree, read
backwards: a stack of the optional tokens of the finished subtrees (`islStep`). A piece of tag `1` joins the two latest
subtrees with fixed tokens around them, the empty ones erased (`combOpt`); a piece of tag `2` puts fixed tokens around
the latest subtree; a piece of tag `3` pushes the tokens of a leaf, and any other piece pushes an empty subtree. Each
step grows the stack by at most a fixed multiple of the size of its piece (`islStep_size`), so the pass is a program
(`islPassP`, `islPassP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run)

/-! ## The pass -/

/-- A piece of the tokens of a node: its tag, the tokens before and after its children, and the tokens of a leaf. -/
abbrev IPiece := ℕ × List CToken × List CToken × Option (List CToken)

/-- Two optional factors of a product, the empty ones erased. -/
def combOpt (pre post : List CToken) : Option (List CToken) → Option (List CToken) → Option (List CToken)
  | some a, some b => some (pre ++ a ++ b ++ post)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

/-- **One step of the pass**: the optional tokens of the finished subtrees, the latest first. -/
def islStep (st : List (Option (List CToken))) (p : IPiece) : List (Option (List CToken)) :=
  if p.1 = 1 then combOpt p.2.1 p.2.2.1 (st.getD 0 none) (st.getD 1 none) :: st.drop 2
  else if p.1 = 2 then (st.getD 0 none).map (fun e => p.2.1 ++ e ++ p.2.2.1) :: st.drop 1
  else if p.1 = 3 then p.2.2.2 :: st
  else none :: st

/-! ## Sizes -/

/-- The encoding of a piece. -/
abbrev ipieceBits : BitEncoding IPiece := prodBitEncoding NB (prodBitEncoding TB (prodBitEncoding TB OTB))

/-- The encoding of the stack. -/
abbrev IStB : BitEncoding (List (Option (List CToken))) := listBitEncoding OTB

theorem otb_size_some (t : List CToken) : OTB.size (some t) = TB.size t + 1 := by
  simp [optionBitEncoding_size_some]

theorem otb_size_none : OTB.size (none : Option (List CToken)) = 1 := by
  simp [optionBitEncoding_size_none]

theorem tb_size_append (l m : List CToken) : TB.size (l ++ m) ≤ TB.size l + TB.size m :=
  lsize_append_le ctokenBits l m

theorem combOpt_size (pre post : List CToken) (x y : Option (List CToken)) :
    OTB.size (combOpt pre post x y) ≤ OTB.size x + OTB.size y + TB.size pre + TB.size post := by
  cases x <;> cases y <;> simp only [combOpt, otb_size_some, otb_size_none]
  · omega
  · omega
  · omega
  · rename_i a b
    have h1 := tb_size_append (pre ++ a ++ b) post
    have h2 := tb_size_append (pre ++ a) b
    have h3 := tb_size_append pre a
    omega

theorem islStep_size (st : List (Option (List CToken))) (p : IPiece) :
    IStB.size (islStep st p) ≤ IStB.size st + 4 * ipieceBits.size p + 8 := by
  obtain ⟨tg, pre, post, lf⟩ := p
  have hsz : ipieceBits.size (tg, pre, post, lf) =
      2 * NB.size tg + 1 + (2 * TB.size pre + 1 + (2 * TB.size post + 1 + OTB.size lf)) := by
    simp only [prodBitEncoding_size]
  rw [hsz]
  have hcons : ∀ (x : Option (List CToken)) (l : List (Option (List CToken))),
      IStB.size (x :: l) = IStB.size l + 2 * (OTB.size x + 1) := fun x l => listBitEncoding_size_cons' OTB x l
  have h2 : IStB.size (st.drop 2) + 2 * (OTB.size (st.getD 0 none) + 1) + 2 * (OTB.size (st.getD 1 none) + 1) ≤
      IStB.size st + 4 * (OTB.size none + 1) := lsize_drop_two OTB none st
  have h1 : IStB.size (st.drop 1) + 2 * (OTB.size (st.getD 0 none) + 1) ≤ IStB.size st + 2 * (OTB.size none + 1) :=
    lsize_drop_one OTB none st
  have hn := otb_size_none
  unfold islStep
  simp only
  split_ifs with ht1 ht2 ht3
  · rw [hcons]
    have := combOpt_size pre post (st.getD 0 none) (st.getD 1 none)
    omega
  · rw [hcons]
    cases hx : st.getD 0 none with
    | none => rw [hx] at h1; simp only [Option.map_none]; omega
    | some e =>
        rw [hx] at h1
        simp only [Option.map_some, otb_size_some] at h1 ⊢
        have ha := tb_size_append (pre ++ e) post
        have hb := tb_size_append pre e
        omega
  · rw [hcons]
    omega
  · rw [hcons]
    omega

/-! ## The program -/

section Prog

/-- The input of a step: the stack and the piece. -/
abbrev IStepIn := List (Option (List CToken)) × IPiece

abbrev isSt : Program IStepIn (List (Option (List CToken))) (prodBitEncoding IStB ipieceBits) IStB :=
  projectFirst IStB ipieceBits
abbrev isP : Program IStepIn IPiece (prodBitEncoding IStB ipieceBits) ipieceBits := projectSecond IStB ipieceBits
abbrev isTag : Program IStepIn ℕ (prodBitEncoding IStB ipieceBits) NB := (projectFirst NB _).comp isP
abbrev isPre : Program IStepIn (List CToken) (prodBitEncoding IStB ipieceBits) TB :=
  (projectFirst TB _).comp ((projectSecond NB _).comp isP)
abbrev isPost : Program IStepIn (List CToken) (prodBitEncoding IStB ipieceBits) TB :=
  (projectFirst TB OTB).comp ((projectSecond TB _).comp ((projectSecond NB _).comp isP))
abbrev isLeaf : Program IStepIn (Option (List CToken)) (prodBitEncoding IStB ipieceBits) OTB :=
  (projectSecond TB OTB).comp ((projectSecond TB _).comp ((projectSecond NB _).comp isP))

/-- The tokens around one subtree, as a program. -/
def wrapOptP {Y : Type} {eY : BitEncoding Y} (x : Program Y (Option (List CToken)) eY OTB)
    (pre post : Program Y (List CToken) eY TB) : Program Y (Option (List CToken)) eY OTB :=
  optCase x [] ((optionSome TB).comp (appP (appP (inProgram pre) (entProgram TB)) (inProgram post))) (constant eY OTB none)

@[simp] theorem wrapOptP_run {Y : Type} {eY : BitEncoding Y} (x : Program Y (Option (List CToken)) eY OTB)
    (pre post : Program Y (List CToken) eY TB) (y : Y) :
    (wrapOptP x pre post).run y = (x.run y).map fun e => pre.run y ++ e ++ post.run y := by
  rw [wrapOptP, optCase_run]
  cases x.run y <;> simp [constant_run, appP_run, inProgram_run, entProgram_run]

/-- The two optional factors of a product, as a program. -/
def combOptP {Y : Type} {eY : BitEncoding Y} (x z : Program Y (Option (List CToken)) eY OTB)
    (pre post : Program Y (List CToken) eY TB) : Program Y (Option (List CToken)) eY OTB :=
  optCase x []
    (optCase (inProgram z) [] ((optionSome TB).comp (appP (appP (appP (inProgram (inProgram pre)) (inProgram (entProgram TB))) (entProgram TB))
      (inProgram (inProgram post)))) ((optionSome TB).comp (entProgram TB)))
    z

@[simp] theorem combOptP_run {Y : Type} {eY : BitEncoding Y} (x z : Program Y (Option (List CToken)) eY OTB)
    (pre post : Program Y (List CToken) eY TB) (y : Y) :
    (combOptP x z pre post).run y = combOpt (pre.run y) (post.run y) (x.run y) (z.run y) := by
  rw [combOptP, optCase_run]
  cases x.run y <;> cases hz : z.run y <;>
    simp [optCase_run, hz, combOpt, appP_run, inProgram_run, entProgram_run, List.append_assoc]

/-- **One step of the pass**, as a program. -/
def islStepP : Program IStepIn (List (Option (List CToken))) (prodBitEncoding IStB ipieceBits) IStB :=
  ifProgram (isNatProgram isTag 1)
    (consP (combOptP (getDP (natProgram 0) isSt none) (getDP (natProgram 1) isSt none) isPre isPost) (dropP (natProgram 2) isSt)) <|
  ifProgram (isNatProgram isTag 2) (consP (wrapOptP (getDP (natProgram 0) isSt none) isPre isPost) (dropP (natProgram 1) isSt)) <|
  ifProgram (isNatProgram isTag 3) (consP isLeaf isSt) (consP (constant _ OTB none) isSt)

@[simp] theorem islStepP_run (st : List (Option (List CToken))) (p : IPiece) :
    islStepP.run (st, p) = islStep st p := by
  obtain ⟨tg, pre, post, lf⟩ := p
  simp only [islStepP, islStep, ifProgram_run, isNatProgram_run, consP_run, combOptP_run, wrapOptP_run, getDP_run, natProgram_run,
    dropP_run, Program.comp_run, projectFirst_run, projectSecond_run, constant_run]
  by_cases h1 : tg = 1
  · simp [h1]
  · by_cases h2 : tg = 2
    · simp [h2]
    · by_cases h3 : tg = 3 <;> simp [h1, h2, h3]

/-- **The pass over the pieces**, as a program. -/
def islPassP : Program (List (Option (List CToken)) × List IPiece) (List (Option (List CToken)))
    (prodBitEncoding IStB (listBitEncoding ipieceBits)) IStB :=
  linFold IStB ipieceBits islStepP 4 8 (fun s x => by rw [islStepP_run]; exact islStep_size s x)

@[simp] theorem islPassP_run (st : List (Option (List CToken))) (ps : List IPiece) :
    islPassP.run (st, ps) = ps.foldl islStep st := by
  simp [islPassP]

end Prog

end SymPlGH.Paper.Section14Record
