module

public import SymPlGH.Paper.Section14PlusDiscFamilyScanRules
public import SymPlGH.Paper.Section14PlusDiscFamilyBodyCode
public import SymPlGH.Paper.Section14PlusDiscFamilyAssembled
public import SymPlGH.Paper.Section14PlusDiscFamilyFold

/-! Programs for juxtaposition and tensor product of symbolic parts (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (takeP takeP_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run subP subP_run addP addP_run
  appP appP_run singleProgram singleProgram_run andBP andBP_run)
open CupBodyCode

variable {P : PlusData} {I : Type} {eI : BitEncoding I} (Cat : PlusCatalogue P) (ws : WordProgram)

namespace JuxtCode

/-- The last token of the first body is exactly its outer terminator. -/
theorem append_tokens (v : SBody P) : ∀ u : SBody P,
    ∃ l : List (DTok P), Body.stoks Cat ws u = l ++ [cupBlank] ∧
      Body.stoks Cat ws (u.append v) = l ++ Body.stoks Cat ws v
  | .nil => ⟨[], rfl, rfl⟩
  | .disc d r => by
    obtain ⟨l, h₁, h₂⟩ := append_tokens v r
    refine ⟨(7, [], none, [], 0) :: (Disc.stoks Cat ws d ++ l), ?_, ?_⟩ <;>
      simp only [Body.append, Body.stoks, h₁, h₂, List.cons_append, List.append_assoc]
  | .leg w r => by
    obtain ⟨l, h₁, h₂⟩ := append_tokens v r
    refine ⟨(8, [w], none, [], 0) :: l, ?_, ?_⟩ <;>
      simp only [Body.append, Body.stoks, h₁, h₂, List.cons_append]

variable (a b : Program I (List (DTok P)) eI (dtoksBits P))

def bodyP : Program I (List (DTok P)) eI (dtoksBits P) :=
  appP (takeP (subP (lengthProgram a) (constant eI NB 1)) a) b

theorem bodyP_run (x : I) (u v : SBody P) (ha : a.run x = Body.stoks Cat ws u)
    (hb : b.run x = Body.stoks Cat ws v) :
    (bodyP a b).run x = Body.stoks Cat ws (u.append v) := by
  obtain ⟨l, hl, hv⟩ := append_tokens Cat ws v u
  simp only [bodyP, appP_run, takeP_run, subP_run, lengthProgram_run, constant_run, ha, hb, hl, hv]
  simp

/-- Read just the first token of each disc for its port and front length. -/
def discP : Program I (List (DTok P)) eI (dtoksBits P) :=
  let t := getDP (constant eI NB 0) a cupBlank
  let u := getDP (constant eI NB 0) b cupBlank
  let p := appP (firstWord t) (firstWord u)
  let h := sdtokP (P := P) (constant eI NB 0) (singleProgram p)
    (constant eI _ none) (constant eI _ []) (addP (frontLen t) (frontLen u))
  consP h (consP (tagTokP 7) (appP a (bodyOneP b)))

theorem discP_run (x : I) (u v : SDisc P) (ha : a.run x = Disc.stoks Cat ws u)
    (hb : b.run x = Disc.stoks Cat ws v) :
    (discP a b).run x = Disc.stoks Cat ws
      (.local (u.port ++ (v.port ++ [])) none (.disc u (.disc v .nil))) := by
  obtain ⟨t, l, hu, _, hpu, hfu⟩ := disc_prefix_data Cat ws u
  obtain ⟨t', l', hv, _, hpv, hfv⟩ := disc_prefix_data Cat ws v
  simp only [discP, consP_run, tagTokP_run, appP_run, sdtokP_run, singleProgram_run,
    bodyOneP, tokBodyDisc, tokBodyNil, addP_run, firstWord_run, frontLen_run, getDP_run,
    constant_run, ha, hb, Disc.stoks, Body.stoks, sBodyFrontLen, Nat.add_zero, List.append_nil,
    hu, hv, List.getD_cons_zero, hpu, hpv, hfu, hfv]

abbrev Join (P : PlusData) :=
  Program (List (DTok P) × List (DTok P)) (List (DTok P))
    (prodBitEncoding (dtoksBits P) (dtoksBits P)) (dtoksBits P)

variable (join : Join P) (l r : Program I (Option (List (DTok P))) eI (optionBitEncoding (dtoksBits P)))

/-- A part survives exactly when it is present in both inputs. -/
def bothP : Program I (Option (List (DTok P))) eI (optionBitEncoding (dtoksBits P)) :=
  let x := (optionGetD (dtoksBits P) []).comp l
  let y := (optionGetD (dtoksBits P) []).comp r
  ifProgram (andBP ((optionIsSome _).comp l) ((optionIsSome _).comp r))
    ((optionSome _).comp (join.comp (x.fanout y))) (constant eI _ none)

theorem bothP_run (x : I) {A : Type} (enc : A → List (DTok P)) (g : A → A → A)
    (u v : Option A) (hl : l.run x = u.map enc) (hr : r.run x = v.map enc)
    (hj : ∀ a b, join.run (enc a, enc b) = enc (g a b)) :
    (bothP join l r).run x = (u.bind fun a => v.map (g a)).map enc := by
  cases u <;> cases v <;>
    simp [bothP, ifProgram_run, andBP_run, Program.comp_run, optionIsSome_run, hl, hr,
      optionSome_run, Program.fanout_run, optionGetD_run, constant_run, hj]

variable (tensor : Bool) (s t : Program I (TokParts P) eI (tokPartsBits P))

/-- Juxtaposition and tensor product have the same disc and body. Only tensor
product also constructs a local term. -/
def partsP : Program I (TokParts P) eI (tokPartsBits P) :=
  let d : Join P := discP (projectFirst _ _) (projectSecond _ _)
  let b : Join P := bodyP (projectFirst _ _) (projectSecond _ _)
  let p : Join P := tensToksP (projectFirst _ _) (projectSecond _ _)
  let s' := (projectSecond _ _).comp s
  let t' := (projectSecond _ _).comp t
  let ds := bothP d ((projectFirst _ _).comp s) ((projectFirst _ _).comp t)
  let bs := bothP b ((projectFirst _ _).comp s') ((projectFirst _ _).comp t')
  let ps := bothP p ((projectSecond _ _).comp s') ((projectSecond _ _).comp t')
  ds.fanout (bs.fanout (if tensor then ps else constant eI _ none))

theorem partsP_run (x : I) (env : ℕ → SNodeParts P) (i j : ℕ)
    (hs : s.run x = (env i).toks Cat ws) (ht : t.run x = (env j).toks Cat ws) :
    (partsP tensor s t).run x =
      (if tensor then sTensorParts env i j else sJuxtParts env i j).toks Cat ws := by
  unfold partsP
  dsimp only [Program.fanout_run]
  have hd := bothP_run (P := P) (eI := eI) (discP (projectFirst _ _) (projectSecond _ _))
    ((projectFirst _ _).comp s) ((projectFirst _ _).comp t) x (Disc.stoks Cat ws)
    (fun u v => .local (u.port ++ (v.port ++ [])) none (.disc u (.disc v .nil)))
    (env i).disc (env j).disc
    (by simp only [Program.comp_run, projectFirst_run, hs, SNodeParts.toks])
    (by simp only [Program.comp_run, projectFirst_run, ht, SNodeParts.toks])
    (fun u v => discP_run Cat ws _ _ _ u v (projectFirst_run _ _ _) (projectSecond_run _ _ _))
  have hb := bothP_run (P := P) (eI := eI) (bodyP (projectFirst _ _) (projectSecond _ _))
    ((projectFirst _ _).comp ((projectSecond _ _).comp s))
    ((projectFirst _ _).comp ((projectSecond _ _).comp t)) x (Body.stoks Cat ws)
    Body.append (env i).body (env j).body
    (by simp only [Program.comp_run, projectFirst_run, projectSecond_run, hs, SNodeParts.toks])
    (by simp only [Program.comp_run, projectFirst_run, projectSecond_run, ht, SNodeParts.toks])
    (fun u v => bodyP_run Cat ws _ _ _ u v (projectFirst_run _ _ _) (projectSecond_run _ _ _))
  have hp := bothP_run (P := P) (eI := eI) (tensToksP (projectFirst _ _) (projectSecond _ _))
    ((projectSecond _ _).comp ((projectSecond _ _).comp s))
    ((projectSecond _ _).comp ((projectSecond _ _).comp t)) x (Term.stoks (P := P))
    Term.tensor (env i).port (env j).port
    (by simp only [Program.comp_run, projectSecond_run, hs, SNodeParts.toks])
    (by simp only [Program.comp_run, projectSecond_run, ht, SNodeParts.toks])
    (by intro u v; simp only [tensToksP_run, projectFirst_run, projectSecond_run, stoks_tensor])
  rw [hd, hb]
  cases tensor
  · rfl
  · rw [ite_eq_left rfl, hp]
    rfl

def stepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  let f : Program (SIn P) ((ℕ × ENode) × List (TokParts P)) (sinBits P)
      (prodBitEncoding (prodBitEncoding NB enodeBits) (LTB P)) := projectFirst _ _
  let e := (projectSecond NB enodeBits).comp ((projectFirst _ _).comp f)
  let acc := (projectSecond _ (LTB P)).comp f
  partsP tensor (getDP (numP e 0) acc tokNone) (getDP (numP e 1) acc tokNone)

theorem stepP_spec (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (a b : ℕ) :
    StepProgSpec Cat legOf (sNodeParts Cat K) (stepP tensor)
      (if tensor then .mtensor a b else .juxt a b) := by
  intro c sl i _
  have hget (j : ℕ) : (sl.map (SNodeParts.toks Cat c.1.program)).getD j tokNone =
      (sl.getD j sNone).toks Cat c.1.program :=
    List.getD_map sl sNone (SNodeParts.toks Cat c.1.program)
  unfold stepP
  dsimp only
  rw [partsP_run Cat c.1.program tensor _ _ _ (fun j => sl.getD j sNone) a b]
  · cases tensor <;> rfl
  · simp only [getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, numP_run]
    cases tensor <;> exact hget a
  · simp only [getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, numP_run]
    cases tensor <;> exact hget b

end JuxtCode

def sJuxtStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  JuxtCode.stepP false

theorem sJuxtStepP_spec (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (a b : ℕ) :
    StepProgSpec Cat legOf (sNodeParts Cat K) sJuxtStepP (.juxt a b) :=
  JuxtCode.stepP_spec Cat false K legOf a b

def sMTensorStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  JuxtCode.stepP true

theorem sMTensorStepP_spec (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (a b : ℕ) :
    StepProgSpec Cat legOf (sNodeParts Cat K) sMTensorStepP (.mtensor a b) :=
  JuxtCode.stepP_spec Cat true K legOf a b


end SymPlGH.Paper.Section14Record
