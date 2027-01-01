module

public import SymPlGH.Paper.Section14PlusDiscKeyLitProg
public import SymPlGH.Paper.Section14PlusDiscKeyTemplates
public import SymPlGH.Paper.Section14PlusDiscFamilyDetStep

/-!
# The fixed tokens of the keys of a node, as programs (Lemma 14.36)

At a node of the program of a node (`SIn`), with a test of the legs of at most one variable:

* `fixedLitP`: the tokens of the keys of a fixed tensor or map with its legs;
* `treeEvTokP`, `treeAsmP`, `detLitP`: the tokens of the events of a detached tree, assembled on a stack of segments,
  and the tokens of the keys of the disc of a detached node (`detLitP_run`);
* `rotLitP`, `rokP`: the fixed tokens of the keys of the map of a rotated form in the disc with the seams, and the
  presence of its data (`rotLitP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  natProgram natProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run
  isNatProgram isNatProgram_run getDP getDP_run ltP ltP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg renaming consP → econsP, consP_run → econsP_run

/-! ## Pure forms -/

theorem flatMap_mapIdx_shift : ∀ (rest : List CToken) (f : ℕ → ℕ), (∀ k, f k ≠ 0) →
    (rest.mapIdx fun k y => (f k, y)).flatMap (fun p => if p.1 = 0 then [p.2] else [p.2, joinTok]) =
      rest.flatMap fun y => [y, joinTok]
  | [], _, _ => rfl
  | y :: rest, f, hf => by
      rw [List.mapIdx_cons, List.flatMap_cons, List.flatMap_cons, if_neg (hf 0)]
      congr 1
      exact flatMap_mapIdx_shift rest (fun k => f (k + 1)) (fun k => hf (k + 1))

theorem joinToks_eq (l : List CToken) :
    joinToks l = if l.length = 0 then [emptyTok] else
      (l.mapIdx fun k x => (k, x)).flatMap fun p => if p.1 = 0 then [p.2] else [p.2, joinTok] := by
  cases l with
  | nil => rfl
  | cons x rest =>
      simp only [joinToks, List.length_cons, Nat.add_one_ne_zero, ite_false, List.mapIdx_cons, List.flatMap_cons,
        ite_true, List.singleton_append]
      congr 1
      exact (flatMap_mapIdx_shift rest (fun k => k + 1) (fun k => Nat.add_one_ne_zero k)).symm

theorem lowToks_eq (l : List CToken) : lowToks l = l.flatMap fun x => if x.1 < 5 then [x] else [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [List.flatMap_cons, ← ih]
      by_cases h : x.1 < 5 <;> simp [lowToks, h]

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The tokens of the keys of the disc of a detached node** on the wire `m`, from the tokens and the counter `tk` of
its tree. -/
def detLitToks (has : ℕ → ℕ → ℕ → Letter → Bool) (i : ℕ) (m : Letter) (tk : List CToken × ℕ) : List CToken :=
  occKeyToks has i 0 (Cat.wl m) [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] ++
    occKeyToks has i 1 [] [Cat.colourLetter (Cat.side m) false] ++
    occKeyToks has i tk.2 [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] ++ tk.1

/-! ## The programs -/

section Prog

variable {Cat} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (hasR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) Bool LegCtxB BB)

/-- The test of the legs in the context of a node. -/
abbrev hasS : Program ((ℕ × (ℕ × (ℕ × Letter))) × SIn P) Bool (prodBitEncoding LegQB (sinBits P)) BB :=
  hasR.comp ((projectFirst LegQB (sinBits P)).fanout (sxR.comp (projectSecond LegQB (sinBits P))))

/-- The windows of `b` letters of the words of the program. -/
abbrev sxWinsB (b : ℕ) : Program (SIn P) (List SymPlGH.Record.Direct.CompileProg.WInfo) (sinBits P)
    SymPlGH.Record.Direct.CompileProg.wIsB :=
  (windowsProgram b).comp sxWs

/-- **The tokens of the keys of a fixed tensor or map with its legs**, its words cut after `b` letters. -/
def fixedLitP (b : ℕ) : Program (SIn P) (List CToken) (sinBits P) TB :=
  occKeyToksP (hasS hasR) sxI (constant _ NB 0) (flatWP CP (legWordWP b (sxWinsB b) (srcNodesP sxE)))
    (flatWP CP (legWordWP b (sxWinsB b) (tgtNodesP sxE)))

theorem fixedLitP_run (b : ℕ) (hasOf : Record → ℕ → ℕ → ℕ → Letter → Bool)
    (hh : ∀ r i j o a, hasR.run ((i, (j, (o, a))), r) = hasOf r i j o a) (x : SIn P) :
    (fixedLitP CP hasR b).run x = occKeyToks (hasOf x.2.1) x.1.1.1 0
      (Cat.flatW (legWordW b x.2.1.program ((x.1.1.2.fields).2.2.1)))
      (Cat.flatW (legWordW b x.2.1.program ((x.1.1.2.fields).2.2.2.1))) := by
  unfold fixedLitP
  rw [occKeyToksP_run (hasS hasR) sxI (constant _ NB 0) (fun z => hasOf z.2.1) (fun i j o a z => by simp [hh])]
  simp only [flatWP_run, constant_run]
  rw [legWordWP_run b (sxWinsB b) (fun z => z.2.1.program) _ x (by simp [windowsProgram_run]),
    legWordWP_run b (sxWinsB b) (fun z => z.2.1.program) _ x (by simp [windowsProgram_run])]
  simp [srcNodesP, tgtNodesP, sxE, sxI]

/-! ### The detached trees -/

/-- The side of a detached node. -/
abbrev sxDetSide : Program (SIn P) Bool (sinBits P) BB := CP.side.comp (sxDetWire KP)

/-- The tokens of one segment, as a program. -/
def joinToksP {Z : Type} {eZ : BitEncoding Z} (l : Program Z (List CToken) eZ TB) : Program Z (List CToken) eZ TB :=
  ifProgram (isNatProgram (lengthProgram l) 0) (constant _ TB [emptyTok])
    (flatMapWithProgram (enumProgram l)
      (ifProgram (isNatProgram ((projectFirst NB ctokenBits).comp (entProgram (eI := eZ) _)) 0)
        (singleProgram ((projectSecond NB ctokenBits).comp (entProgram _)))
        (econsP ((projectSecond NB ctokenBits).comp (entProgram _)) (singleProgram (constant _ ctokenBits joinTok)))))

@[simp] theorem joinToksP_run {Z : Type} {eZ : BitEncoding Z} (l : Program Z (List CToken) eZ TB) (z : Z) :
    (joinToksP l).run z = joinToks (l.run z) := by
  rw [joinToks_eq]
  by_cases h : (l.run z).length = 0 <;>
    simp [joinToksP, ifProgram_run, isNatProgram_run, lengthProgram_run, h, constant_run] <;>
    (apply List.flatMap_congr; intro a _; by_cases ha : a.1 = 0 <;> simp [ha])

/-- The tokens with a first entry below `5`, as a program. -/
def lowToksP {Z : Type} {eZ : BitEncoding Z} (l : Program Z (List CToken) eZ TB) : Program Z (List CToken) eZ TB :=
  flatMapWithProgram l (ifProgram (ltP ((projectFirst NB _).comp (entProgram (eI := eZ) ctokenBits)) (natProgram 5))
    (singleProgram (entProgram _)) (constant _ TB []))

@[simp] theorem lowToksP_run {Z : Type} {eZ : BitEncoding Z} (l : Program Z (List CToken) eZ TB) (z : Z) :
    (lowToksP l).run z = lowToks (l.run z) := by
  rw [lowToks_eq]
  simp [lowToksP, ifProgram_run, constant_run]

/-- The test of the legs in the context of an event. -/
abbrev hasE : Program ((ℕ × (ℕ × (ℕ × Letter))) × EvZ (SIn P)) Bool
    (prodBitEncoding LegQB (prodBitEncoding (prodBitEncoding NB evBits) (sinBits P))) BB :=
  hasR.comp ((projectFirst LegQB _).fanout (sxR.comp (evLift.comp (projectSecond LegQB _))))

/-- **The tokens of an event of a detached tree**, at its counter. -/
def treeEvTokP : Program (EvZ (SIn P)) (Option (List CToken)) (prodBitEncoding (prodBitEncoding NB evBits) (sinBits P))
    OTB :=
  let tag := (projectFirst NB _).comp (evFld (eY := sinBits P))
  let sE := (sxDetSide CP KP).comp evLift
  let iE := sxI.comp evLift
  let cs (c : Bool) := colourLetterP Cat sE c
  let some' (t : Program (EvZ (SIn P)) (List CToken) (prodBitEncoding (prodBitEncoding NB evBits) (sinBits P)) TB) :=
    (optionSome TB).comp t
  ifProgram (isNatProgram tag 1)
    (some' (joinToksP (occKeyToksP (hasE hasR) iE evCnt (singleProgram (cs false))
      (econsP (cs false) (singleProgram (cs false)))))) <|
  ifProgram (isNatProgram tag 2)
    (some' (joinToksP (occKeyToksP (hasE hasR) iE evCnt (singleProgram (cs false))
      (CP.wl.comp (CP.readoutWire.comp (sE.fanout evN1)))))) <|
  ifProgram (isNatProgram tag 5) (constant _ OTB (some [emptyTok])) <|
  ifProgram (isNatProgram tag 6) (constant _ OTB (some [emptyTok])) <|
  ifProgram (isNatProgram tag 7) (constant _ OTB (some [joinTok, joinTok])) (constant _ OTB (some []))

theorem treeEvTokP_run (hasOf : Record → ℕ → ℕ → ℕ → Letter → Bool)
    (hh : ∀ r i j o a, hasR.run ((i, (j, (o, a))), r) = hasOf r i j o a) (c : ℕ) (e : Ev) (x : SIn P) :
    (treeEvTokP CP KP hasR).run ((c, e), x) =
      some (treeEvToks Cat (hasOf x.2.1) x.1.1.1 ((sxDetSide CP KP).run x) c e) := by
  have hE : ∀ i j o a (z : EvZ (SIn P)), (hasE hasR).run ((i, (j, (o, a))), z) = hasOf z.2.2.1 i j o a := by
    intro i j o a z; simp [hh]
  cases e <;>
    simp [treeEvTokP, ifProgram_run, Ev.fields, treeEvToks, constant_run,
      occKeyToksP_run (hasE hasR) _ _ (fun z => hasOf z.2.2.1) hE, CP.wl_run, CP.readoutWire_run, sxI]

/-- **The tokens of the events of the tree of a detached node**, assembled on a stack of segments, from the counter
`2`, with the counter they leave. -/
def treeAsmP : Program (SIn P) (Option (List CToken × ℕ)) (sinBits P) (optionBitEncoding (prodBitEncoding TB NB)) :=
  asmEvsP (treeEvsP sxDetTree) (constant _ NB 2) (treeEvTokP CP KP hasR)

/-- **The tokens of the keys of the disc of a detached node**, as a program. -/
def detLitP : Program (SIn P) (List CToken) (sinBits P) TB :=
  let m := sxDetWire KP
  let s := sxDetSide CP KP
  let cs (c : Bool) := colourLetterP Cat s c
  let tk := (optionGetD (prodBitEncoding TB NB) ([], 0)).comp (treeAsmP CP KP hasR)
  ifProgram (isNatProgram (lengthProgram (sxDetSrc KP)) 1)
    (appP (appP (appP (occKeyToksP (hasS hasR) sxI (constant _ NB 0) (CP.wl.comp m)
          (econsP (cs true) (singleProgram (cs false))))
        (occKeyToksP (hasS hasR) sxI (constant _ NB 1) (constant _ WB []) (singleProgram (cs false))))
        (occKeyToksP (hasS hasR) sxI ((projectSecond TB NB).comp tk) (econsP (cs true) (singleProgram (cs false)))
          (constant _ WB [])))
      (lowToksP ((projectFirst TB NB).comp tk)))
    (constant _ TB [])

/-- **The program prints the tokens of the keys of the disc of a detached node**, where the pieces on the legs have at
most one variable, present at the test. -/
theorem detLitP_run (hasOf : Record → ℕ → ℕ → ℕ → Letter → Bool)
    (hh : ∀ r i j o a, hasR.run ((i, (j, (o, a))), r) = hasOf r i j o a)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hv : ∀ r, VarLegs (legOf r) (hasOf r))
    (legs : ℕ → Option (List Item × List Item)) (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (penv : ℕ → NodeParts P) (env : ℕ → KeyParts) (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts P)) (c : SDiscCtx) :
    (detLitP CP KP hasR).run (((i, .detached t w), ts), c) =
      (nodeDiscKeys Cat c.1.program (legOf c.1) K legs rotD penv env i (.detached t w)).disc.map keyTok := by
  set x : SIn P := (((i, .detached t w), ts), c) with hx
  have hsrc : (sxDetSrc KP).run x = (K.detached t c.1.program w).src := by
    simp [sxDetSrc, sxDetTree, sxE, hx, ENode.fields, KP.detSrc_run, programP_run]
  have hS : ∀ i j o a (z : SIn P), (hasS hasR).run ((i, (j, (o, a))), z) = hasOf z.2.1 i j o a := by
    intro i j o a z; simp [hh]
  unfold detLitP
  simp only [ifProgram_run, isNatProgram_run, lengthProgram_run, hsrc]
  rcases hsm : (K.detached t c.1.program w).src with _ | ⟨m, _ | ⟨m2, rest⟩⟩
  · simp [nodeDiscKeys, hsm, constant_run]
  · have hw : (sxDetWire KP).run x = m := by
      simp only [sxDetWire, getDP_run, natProgram_run]; rw [hsrc, hsm]; rfl
    have hs : (sxDetSide CP KP).run x = Cat.side m := by rw [sxDetSide, Program.comp_run, hw, CP.side_run]
    obtain ⟨seg, h1, h2⟩ := asmEvsG_treeKeys (Cat := Cat) (has := hasOf c.1) (leg := legOf c.1) (hv c.1) i (Cat.side m)
      t 2 []
    have htree : (treeAsmP CP KP hasR).run x = some (seg, (treeKeys Cat (legOf c.1) i (Cat.side m) t 2).2) := by
      unfold treeAsmP
      rw [asmEvsP_run _ _ _ (fun c' e => some (treeEvToks Cat (hasOf c.1) i (Cat.side m) c' e)) x
        (fun c' e => by rw [treeEvTokP_run CP KP hasR hasOf hh, hs])]
      have hev : (treeEvsP (sxDetTree (P := P))).run x = treeEvs t := by
        simp [treeEvsP_run, sxDetTree, sxE, hx, ENode.fields]
      rw [hev, constant_run, h1]
      simp
    simp only [nodeDiscKeys, hsm, List.length_singleton, decide_true, ite_true, appP_run, Program.comp_run,
      optionGetD_run, htree, Option.getD_some, lowToksP_run, projectFirst_run, projectSecond_run,
      occKeyToksP_run (hasS hasR) sxI _ (fun z => hasOf z.2.1) hS, constant_run, econsP_run, singleProgram_run,
      colourLetterP_run, hs, CP.wl_run, hw, h2, KeyParts.ofDisc, List.map_append]
    simp [detTopKeys, occKeys_toks (hv c.1), hx, List.append_assoc, CP.side_run]
  · simp [nodeDiscKeys, hsm, constant_run]

end Prog

end SymPlGH.Paper.Section14Record
