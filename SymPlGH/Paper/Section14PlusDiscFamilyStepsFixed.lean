module

public import SymPlGH.Paper.Section14PlusDiscFamilyStepsA
public import SymPlGH.Paper.Section14PlusDiscFamilyOcc
public import SymPlGH.Paper.Section14PlusDiscFamilyOwn
public import SymPlGH.Paper.Section14RecordPlusDecoProgramNodes

/-!
# The program of the node of a fixed tensor or map of the kit (Lemma 14.36)

The node of a fixed tensor or map of the kit is a local tensor with its legs in the front (`sLocalParts`), its
expression selected by the catalogue at the words of its source and target. The program reads these words from the
windows of the program of the record, each cut after `b` letters; so it prints the tokens of the symbolic parts of the
node where its words have at most `b` letters (`goodFixed`, `fixedStepP_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB WInfo wIsB windowsOf windowsProgram windowsProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run natProgram natProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run singleProgram singleProgram_run appP
  appP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs)

/-- **A node of a fixed tensor or map is good** when the words of its source and target have at most `b` letters. -/
def goodFixed (b : ℕ) (c : SDiscCtx) (_i : ℕ) : ENode → Prop
  | .fixed _ s g => (legWord c.1.program s).length ≤ b ∧ (legWord c.1.program g).length ≤ b
  | .fixedMap _ s g => (legWord c.1.program s).length ≤ b ∧ (legWord c.1.program g).length ≤ b
  | _ => True

/-! ## The tokens of a local tensor with its legs -/

section Local

variable {X : Type} {eX : BitEncoding X}

/-- **The symbolic parts of a local tensor with its legs, as tokens.** -/
def localPartsTP (lensP : Program X (List ℕ) eX LNB) (xP : Program X (CExpr P.R.signature) eX compressBits)
    (U V : Program X (List SItem) eX swBits) : Program X (TokParts P) eX (tokPartsBits P) :=
  let a : Program X (SPiece P) eX (spieceBits P) := spieceP .local ((optionSome _).comp xP) U V
  let disc : Program X (List (DTok P)) eX (dtoksBits P) :=
    Evaluation.Odd.Record.EvenProg.consP
      (sdtokP (constant _ NB 1) (singleProgram U) (constant _ _ none) (singleProgram xP) (sWLenP lensP V))
      (appP (atomToksP a) (Evaluation.Odd.Record.EvenProg.consP
        (sdtokP (constant _ NB 8) (singleProgram V) (constant _ _ none) (constant _ _ []) (constant _ NB 0))
        (singleProgram (constant _ (dtokBits P) tokBodyNil))))
  ((optionSome _).comp disc).fanout (((optionSome _).comp (bodyOneP disc)).fanout ((optionSome _).comp (atomToksP a)))

theorem localPartsTP_run (ws : WordProgram) (lensP : Program X (List ℕ) eX LNB)
    (xP : Program X (CExpr P.R.signature) eX compressBits) (U V : Program X (List SItem) eX swBits) (x : X)
    (hl : lensP.run x = wordLens (Cat.plusProgram ws)) :
    (localPartsTP lensP xP U V).run x = (sLocalParts (xP.run x) (U.run x) (V.run x)).toks Cat ws := by
  have hd : (Evaluation.Odd.Record.EvenProg.consP
      (sdtokP (constant _ NB 1) (singleProgram U) (constant _ _ none) (singleProgram xP) (sWLenP lensP V))
      (appP (atomToksP (spieceP .local ((optionSome _).comp xP) U V)) (Evaluation.Odd.Record.EvenProg.consP
        (sdtokP (constant _ NB 8) (singleProgram V) (constant _ _ none) (constant _ _ []) (constant _ NB 0))
        (singleProgram (constant _ (dtokBits P) tokBodyNil))))).run x =
      Disc.stoks Cat ws (.local (U.run x) (some (.atom ⟨.local, some (xP.run x), U.run x, V.run x⟩))
        (.leg (V.run x) .nil)) := by
    simp only [Evaluation.Odd.Record.EvenProg.consP_run, sdtokP_run, constant_run, singleProgram_run, appP_run,
      atomToksP_run, spieceP_run, Program.comp_run, optionSome_run, sWLenP_run ws lensP V x hl]
    simp [Disc.stoks, Body.stoks, sBodyFrontLen, sTermLocals, tokBodyNil]
  simp only [localPartsTP, Program.fanout_run, Program.comp_run, optionSome_run, sLocalParts, SNodeParts.toks,
    Option.map_some]
  rw [bodyOneP_run ws _ _ _ hd, hd, atomToksP_run, spieceP_run]
  rfl

end Local

/-! ## The program of the node -/

section Fixed

variable (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a) (b : ℕ)

/-- The windows of the program of the record of the input. -/
def siWins : Program (SIn P) (List WInfo) (sinBits P) wIsB := (windowsProgram b).comp (programP siRec)

/-- The sources and the targets of the node of the input. -/
def siSrc : Program (SIn P) (List ℕ) (sinBits P) LNB :=
  (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (enodeFieldsP siNode)))
def siTgt : Program (SIn P) (List ℕ) (sinBits P) LNB :=
  (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond NB _).comp (enodeFieldsP siNode))))

/-- The kit words of the source and the target, cut after `b` letters. -/
def siKitW (s : Program (SIn P) (List ℕ) (sinBits P) LNB) : Program (SIn P) Word (sinBits P) WB :=
  legWordWP b (siWins b) s

/-- The coupon of the node, as a function of the input. -/
def siFixedK (x : SIn P) : Option (Fin P.R.signature.coupons) :=
  Cat.fixed ((numP siNode 0).run x) ((siKitW b siSrc).run x) ((siKitW b siTgt).run x)

/-- The coupon of the node, as a program. -/
def siFixedKP : Program (SIn P) (Option ℕ) (sinBits P) (optionBitEncoding NB) :=
  CP.fixed.comp ((numP siNode 0).fanout ((siKitW b siSrc).fanout (siKitW b siTgt)))

theorem siFixedKP_run (x : SIn P) : (siFixedKP CP b).run x = (siFixedK (Cat := Cat) b x).map Fin.val := by
  simp only [siFixedKP, siFixedK, Program.comp_run, Program.fanout_run, CP.fixed_run]

/-- The datum word of a kit word, as a program. -/
def siFlatW (w : Program (SIn P) Word (sinBits P) WB) : Program (SIn P) Word (sinBits P) WB :=
  flatMapWithProgram w (CP.wl.comp (entProgram _))

/-- **The program of the node of a fixed tensor or map of the kit.** -/
def fixedStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  let U := mapWithProgram siSrc (sNodePortP CP (inProgram (programP siRec)) (entProgram NB) (constant _ BB false))
  let V := mapWithProgram siTgt (sNodePortP CP (inProgram (programP siRec)) (entProgram NB) (constant _ BB false))
  let xP := occSelAtP CP legP legOf hleg (programP siRec) siRec ((projectFirst NB _).comp ((projectFirst _ _).comp
    (projectFirst _ _))) (natProgram 0) (siFixedKP CP b) (siFixedK b) (siFixedKP_run CP b)
    (siFlatW CP (siKitW b siSrc)) (siFlatW CP (siKitW b siTgt))
  optCase xP (CExpr.identity (0, false)) (localPartsTP (inProgram siLens) (entProgram _) (inProgram U) (inProgram V))
    tokNoneP

theorem sLegW_eq (ws : WordProgram) (s : List ℕ) : sLegW Cat ws s = s.map fun q => sNodePort Cat ws q false := rfl

theorem fixed_words (c : SDiscCtx) (sl : List (TokParts P)) (i : ℕ) (e : ENode) (s : List ℕ)
    (hs : (legWord c.1.program s).length ≤ b) (hsrc : (enodeFieldsP siNode).run (((i, e), sl), c) = ENode.fields e)
    (h : (ENode.fields e).2.2.1 = s) :
    (siKitW b siSrc).run (((i, e), sl), c) = legWord c.1.program s := by
  simp only [siKitW]
  rw [legWordWP_run b (siWins b) (fun x => x.2.1.program) siSrc _ (by simp [siWins, windowsProgram_run])]
  simp only [siSrc, Program.comp_run, projectFirst_run, projectSecond_run, hsrc, h]
  exact legWordW_eq b _ s hs

theorem siFlatW_run (w : Program (SIn P) Word (sinBits P) WB) (x : SIn P) :
    (siFlatW CP w).run x = Cat.flatW (w.run x) := by
  simp [siFlatW, flatMapWithProgram_run, CP.wl_run, PlusCatalogue.flatW]

theorem siLegW_run (s : Program (SIn P) (List ℕ) (sinBits P) LNB) (x : SIn P) :
    (mapWithProgram s (sNodePortP CP (inProgram (programP siRec)) (entProgram NB) (constant _ BB false))).run x =
      sLegW Cat x.2.1.program (s.run x) := by
  simp only [mapWithProgram_run, sLegW]
  apply List.map_congr_left
  intro q _
  rw [sNodePortP_run]
  rfl

/-- **The program prints the tokens of the symbolic parts of the node of a fixed tensor** where its words have at most
`b` letters. -/
theorem fixedStepP_spec_gen (K : RecordKit) (e : ENode) (k0 t : ℕ) (s g : List ℕ)
    (hf : ENode.fields e = (k0, [t], s, g, none))
    (hnp : ∀ (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) legs G senv i,
      sNodeParts Cat K ws leg legs G senv i e = sFixedParts Cat ws leg i t s g)
    (hgd : ∀ c i, goodFixed b c i e → (legWord c.1.program s).length ≤ b ∧ (legWord c.1.program g).length ≤ b) :
    StepProgSpecOn Cat legOf (sNodeParts Cat K) (goodFixed b) (fixedStepP CP legP legOf hleg b) e := by
  intro c sl i hc hgood
  obtain ⟨hs, hg⟩ := hgd c i hgood
  have hfe : (enodeFieldsP (siNode (P := P))).run (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      ENode.fields e := by simp
  have hu := fixed_words b c (sl.map (SNodeParts.toks Cat c.1.program)) i e s hs hfe (by rw [hf])
  have hv : (siKitW b siTgt).run (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      legWord c.1.program g := by
    simp only [siKitW]
    rw [legWordWP_run b (siWins b) (fun x => x.2.1.program) siTgt _ (by simp [siWins, windowsProgram_run])]
    simp only [siTgt, Program.comp_run, projectFirst_run, projectSecond_run, hfe, hf]
    exact legWordW_eq b _ g hg
  have ht : (numP (siNode (P := P)) 0).run (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) = t := by
    simp [hf]
  have hk : siFixedK (Cat := Cat) b (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      Cat.fixed t (legWord c.1.program s) (legWord c.1.program g) := by
    simp only [siFixedK, ht, hu, hv]
  have hocc : (occSelAtP CP legP legOf hleg (programP siRec) siRec ((projectFirst NB _).comp ((projectFirst _ _).comp
      (projectFirst _ _))) (natProgram 0) (siFixedKP CP b) (siFixedK b) (siFixedKP_run CP b)
      (siFlatW CP (siKitW b siSrc)) (siFlatW CP (siKitW b siTgt))).run
        (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      Cat.occSelAt c.1.program (legOf c.1) i 0 (Cat.fixed t (legWord c.1.program s) (legWord c.1.program g))
        (Cat.flatW (legWord c.1.program s)) (Cat.flatW (legWord c.1.program g)) := by
    rw [occSelAtP_run, hk, siFlatW_run, siFlatW_run, hu, hv]
    rfl
  have hU : (siSrc (P := P)).run (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) = s := by
    simp only [siSrc, Program.comp_run, projectFirst_run, projectSecond_run, hfe, hf]
  have hV : (siTgt (P := P)).run (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) = g := by
    simp only [siTgt, Program.comp_run, projectFirst_run, projectSecond_run, hfe, hf]
  rw [hnp]
  unfold fixedStepP sFixedParts
  simp only [optCase_run]
  rw [hocc]
  rcases Cat.occSelAt c.1.program (legOf c.1) i 0 (Cat.fixed t (legWord c.1.program s) (legWord c.1.program g))
    (Cat.flatW (legWord c.1.program s)) (Cat.flatW (legWord c.1.program g)) with _ | xe
  · rfl
  · dsimp only
    rw [localPartsTP_run (Cat := Cat) c.1.program (inProgram siLens) _ _ _ (xe, (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c)) hc]
    simp only [entProgram_run, inProgram_run, siLegW_run, hU, hV]

theorem fixedStepP_spec (K : RecordKit) (t : ℕ) (s g : List ℕ) :
    StepProgSpecOn Cat legOf (sNodeParts Cat K) (goodFixed b) (fixedStepP CP legP legOf hleg b) (.fixed t s g) :=
  fixedStepP_spec_gen CP legP legOf hleg b K _ 0 t s g rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ h => h)

theorem fixedMapStepP_spec (K : RecordKit) (t : ℕ) (s g : List ℕ) :
    StepProgSpecOn Cat legOf (sNodeParts Cat K) (goodFixed b) (fixedStepP CP legP legOf hleg b) (.fixedMap t s g) :=
  fixedStepP_spec_gen CP legP legOf hleg b K _ 8 t s g rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ h => h)

end Fixed

end SymPlGH.Paper.Section14Record
