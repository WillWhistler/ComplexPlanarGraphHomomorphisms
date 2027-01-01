module

public import SymPlGH.Paper.Section14PlusDiscFamilyBend

/-!
# The program of a rotation (Lemma 14.36)

The parts of a rotation `.rotate a k` (`sRotateParts`): the wraps by the duals of the first items of the target of the
node `a`, from the innermost outwards (`sWrapItems`), then the pairing of their dual with them. The tokens of the wraps
are printed item by item, the length of the front at the wrap by an item being that of the disc inside and twice the
lengths of the items up to it (`stoks_wrapItems`); the pairing carries the port of the disc inside where there are no
first items, and no port otherwise (`port_wrapItems`). The program (`rotateStepP`) meets the specification of the program
of a node (`rotateStepP_spec`), and the measures of the parts are at most an own part and those of the disc inside
(`rotate_countSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length wordLensProgram wordLensProgram_run natProgram natProgram_run
  lengthProgram lengthProgram_run inProgram inProgram_run entProgram entProgram_run mapWithProgram mapWithProgram_run
  revProgram revProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run singleProgram singleProgram_run appP appP_run
  isNatProgram isNatProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## The tokens of the wraps by the items -/

variable (Cat) in
/-- The string of the wrap by an item: the dual of its ports. -/
abbrev itemX (ws : WordProgram) (it : Item) : List SItem := sDualW (Cat.ports ws [it])

variable (Cat) in
/-- **The tokens of the wraps by a list of items**, the outermost first, the length of the front at the wrap by an item
being that of the disc inside and twice the lengths of the items up to it. -/
def wrapItemsToks (ws : WordProgram) (items : List Item) (f0 : ℕ) : List (DTok P) :=
  ((items.mapIdx fun n it => (n, it)).reverse).flatMap fun mi =>
    [(2, [[], itemX Cat ws mi.2], none, [], f0 + 2 * sWLen Cat ws (Cat.ports ws (items.take (mi.1 + 1)))),
      (10, [itemX Cat ws mi.2], none, [], 0)]

theorem sWLen_sDualW (ws : WordProgram) (w : List SItem) : sWLen Cat ws (sDualW w) = sWLen Cat ws w := by
  simp only [sWLen, spellW_dualW, WordNode.dualWord, List.length_map, List.length_reverse]

theorem sWLen_append' (ws : WordProgram) (u v : List SItem) : sWLen Cat ws (u ++ v) = sWLen Cat ws u + sWLen Cat ws v := by
  simp [sWLen, spellW_append]

theorem ports_cons (ws : WordProgram) (it : Item) (l : List Item) : Cat.ports ws (it :: l) = Cat.ports ws [it] ++ Cat.ports ws l := by
  simp [PlusCatalogue.ports]

theorem wrapItemsToks_cons (ws : WordProgram) (it : Item) (rest : List Item) (f : ℕ) :
    wrapItemsToks Cat ws (it :: rest) f =
      wrapItemsToks Cat ws rest (f + 2 * sWLen Cat ws (itemX Cat ws it)) ++
        [(2, [[], itemX Cat ws it], none, [], f + 2 * sWLen Cat ws (itemX Cat ws it)), (10, [itemX Cat ws it], none, [], 0)] := by
  have hX : sWLen Cat ws (itemX Cat ws it) = sWLen Cat ws (Cat.ports ws [it]) := sWLen_sDualW ws _
  unfold wrapItemsToks
  rw [sMapIdx_pair_cons, List.reverse_cons, ← List.map_reverse, List.flatMap_append, List.flatMap_map]
  congr 1
  · apply List.flatMap_congr
    intro mi _
    rw [List.take_succ_cons, ports_cons ws it, sWLen_append', ← hX]
    congr 3
    ring
  · simp [hX]

/-- **The tokens of the wraps by a list of items.** -/
theorem stoks_wrapItems (ws : WordProgram) : ∀ (items : List Item) (Δ : SDisc P),
    Disc.stoks Cat ws (sWrapItems Cat ws Δ items) = wrapItemsToks Cat ws items (sFrontLen Cat ws Δ) ++ Disc.stoks Cat ws Δ ∧
      sFrontLen Cat ws (sWrapItems Cat ws Δ items) = sFrontLen Cat ws Δ + 2 * sWLen Cat ws (Cat.ports ws items)
  | [], Δ => by simp [sWrapItems, wrapItemsToks, sWLen, spellW, PlusCatalogue.ports]
  | it :: rest, Δ => by
      have ih := stoks_wrapItems ws rest (.wrap [] (itemX Cat ws it) (.ident (itemX Cat ws it)) Δ)
      have e : sWrapItems Cat ws Δ (it :: rest) =
          sWrapItems Cat ws (.wrap [] (itemX Cat ws it) (.ident (itemX Cat ws it)) Δ) rest := rfl
      have hX : sWLen Cat ws (itemX Cat ws it) = sWLen Cat ws (Cat.ports ws [it]) := sWLen_sDualW ws _
      have hf : sFrontLen Cat ws (.wrap [] (itemX Cat ws it) (.ident (itemX Cat ws it)) Δ) =
          sFrontLen Cat ws Δ + 2 * sWLen Cat ws (itemX Cat ws it) := by simp only [sFrontLen]; ring
      rw [e, ih.1, ih.2, wrapItemsToks_cons, hf]
      constructor
      · simp [Disc.stoks, Term.stoks, hf]
      · rw [ports_cons ws it, sWLen_append', hX]; ring

theorem port_wrapItems (ws : WordProgram) : ∀ (items : List Item) (Δ : SDisc P),
    (sWrapItems Cat ws Δ items).port = if items = [] then Δ.port else []
  | [], Δ => by simp [sWrapItems]
  | it :: rest, Δ => by
      have e : sWrapItems Cat ws Δ (it :: rest) =
          sWrapItems Cat ws (.wrap [] (itemX Cat ws it) (.ident (itemX Cat ws it)) Δ) rest := rfl
      rw [e, port_wrapItems ws rest]
      by_cases h : rest = [] <;> simp [h, Disc.port]

theorem sRotateParts_eq (ws : WordProgram) (legs : ℕ → Option (List Item × List Item)) (senv : ℕ → SNodeParts P)
    (a k : ℕ) :
    sRotateParts Cat ws legs senv a k =
      match (senv a).disc, (legs a).bind fun la => splitItems ws k la.2 with
      | some da, some c => sDiscParts (.pairing (sWrapItems Cat ws da c.1) [] (sDualW (Cat.ports ws c.1))
          (Cat.ports ws c.2 ++ Cat.ports ws c.1) (sRotPiece Cat ws c.1))
      | _, _ => sNone := rfl

/-! ## The program -/

section Prog

variable (CP : Cat.Programs)

/-- The cut of the target items of the node `a` after `k` letters. -/
def rotateCutP : Program (SIn P) (Option (List Item × List Item)) (sinBits P) OLegsB :=
  splitP sxLens (numP sxE 1) (sndIt (legsOrP sxLegs (numP sxE 0)))

/-- The encoding of an item with its number. -/
abbrev NIB : BitEncoding (ℕ × Item) := prodBitEncoding NB itemBits

/-- The tokens of the wrap by one item with its number. -/
def wrapItemOneP : Program ((ℕ × Item) × SIn P) (List (DTok P)) (prodBitEncoding NIB (sinBits P)) (dtoksBits P) :=
  let it := (projectSecond NB itemBits).comp (entProgram (eI := sinBits P) NIB)
  let m := (projectFirst NB itemBits).comp (entProgram (eI := sinBits P) NIB)
  let items := inProgram (eA := NIB) (fstIt (orNo (rotateCutP (P := P))))
  let X := dualPortsP ((itemPortsP CP sxWs).comp (it.fanout (projectSecond NIB (sinBits P))))
  let rest := sWLenP (inProgram sxPLens) (portsP CP (inProgram sxWs) (takeP (addP m (natProgram 1)) items))
  consP (sdtokP (constant _ NB 2) (consP (constant _ swBits []) (singleProgram X)) (constant _ _ none) (constant _ _ [])
      (addP (inProgram (frontOfToksP (discToksOr (P := P) 0))) (addP rest rest)))
    (singleProgram (sdtokP (constant _ NB 10) (singleProgram X) (constant _ _ none) (constant _ _ []) (constant _ NB 0)))

/-- The tokens of a rotation round the disc of the node `a`. -/
def rotateToksP : Program (SIn P) (List (DTok P)) (sinBits P) (dtoksBits P) :=
  let c := orNo (rotateCutP (P := P))
  let items := fstIt c
  let t := discToksOr (P := P) 0
  let Y := dualPortsP (portsP CP sxWs items)
  let R := appP (portsP CP sxWs (sndIt c)) (portsP CP sxWs items)
  let dp := ifProgram (isNatProgram (lengthProgram items) 0) (portOfToksP t) (constant _ swBits [])
  consP (sdtokP (constant _ NB 4) (consP dp (consP (constant _ swBits []) (consP Y (singleProgram R))))
      ((optionSome _).comp (spieceP .pairing (constant _ _ none) (appP Y (portsP CP sxWs items)) (constant _ swBits [])))
      (constant _ _ []) (addP (sWLenP sxPLens (constant _ swBits [])) (sWLenP sxPLens R)))
    (appP (flatMapWithProgram (revProgram (enumProgram items)) (wrapItemOneP CP)) t)

/-- **The program of a rotation.** -/
def rotateStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  ifProgram (andP ((optionIsSome _).comp (discToksAtP (P := P) 0)) (andP ((optionIsSome _).comp (legsAtP sxLegs (numP sxE 0)))
      ((optionIsSome _).comp (rotateCutP (P := P)))))
    (((optionSome _).comp (rotateToksP CP)).fanout (((optionSome _).comp (bodyOneP (rotateToksP CP))).fanout
      (constant _ _ none)))
    (constant _ (tokPartsBits P) (none, none, none))

theorem ports_single (ws : WordProgram) (it : Item) : Cat.ports ws [it] = Cat.itemPorts ws it := by
  simp [PlusCatalogue.ports]

theorem stoks_rotate (ws : WordProgram) (c : List Item × List Item) (Δ : SDisc P) :
    Disc.stoks Cat ws (.pairing (sWrapItems Cat ws Δ c.1) [] (sDualW (Cat.ports ws c.1)) (Cat.ports ws c.2 ++ Cat.ports ws c.1)
        (sRotPiece Cat ws c.1)) =
      (4, [if c.1 = [] then Δ.port else [], [], sDualW (Cat.ports ws c.1), Cat.ports ws c.2 ++ Cat.ports ws c.1],
        some (sRotPiece Cat ws c.1), [], sWLen Cat ws [] + sWLen Cat ws (Cat.ports ws c.2 ++ Cat.ports ws c.1)) ::
        (wrapItemsToks Cat ws c.1 (sFrontLen Cat ws Δ) ++ Disc.stoks Cat ws Δ) := by
  rw [Disc.stoks, port_wrapItems, (stoks_wrapItems ws c.1 Δ).1]

/-- **The program of a rotation meets the specification of the program of a node.** -/
theorem rotateStepP_spec (c : SDiscCtx) (sl : List (SNodeParts P)) (i a k : ℕ) (hc : c.Sound Cat) :
    (rotateStepP CP).run (((i, .rotate a k), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      (sRotateParts Cat c.1.program c.legs (fun j => sl.getD j sNone) a k).toks Cat c.1.program := by
  set x : SIn P := (((i, .rotate a k), sl.map (SNodeParts.toks Cat c.1.program)), c) with hx
  have hws : sxWs.run x = c.1.program := rfl
  have hpl : sxPLens.run x = wordLens (Cat.plusProgram (sxWs.run x)) := hc
  have hlens : sxLens.run x = wordLens c.1.program := by simp [hx, wordLensProgram_run]
  have hdJ : (discToksAtP 0).run x = ((sl.getD a sNone).disc).map (Disc.stoks Cat c.1.program) := by
    simp only [discToksAtP, Program.comp_run, getDP_run, numP_run, hx, ENode.fields, List.getD_cons_zero,
      projectFirst_run, projectSecond_run]
    rw [getD_map_toks]; rfl
  have hla : (legsAtP sxLegs (numP sxE 0)).run x = c.legs a := by
    simp [legsAtP, hx, ENode.fields, SDiscCtx.legs]
  have hLo : (legsOrP sxLegs (numP sxE 0)).run x = (c.legs a).getD noLegs := by simp [legsOrP, hla]
  have hcut : (rotateCutP (P := P)).run x = splitItems c.1.program k ((c.legs a).getD noLegs).2 := by
    simp only [rotateCutP, splitP_run, hlens, ← splitItems_eq, Program.comp_run, projectSecond_run, hLo]
    simp [hx, ENode.fields]
  have hsw : ∀ w : Program (SIn P) (List SItem) (sinBits P) swBits,
      (sWLenP sxPLens w).run x = sWLen Cat c.1.program (w.run x) := fun w => sWLenP_run c.1.program sxPLens w x hpl
  rw [sRotateParts_eq]
  rcases hd : (sl.getD a sNone).disc with _ | Δ
  · have hn : (discToksAtP 0).run x = none := by rw [hdJ, hd]; rfl
    simp [rotateStepP, ifProgram_run, hn, constant_run, SNodeParts.toks, sNone]
  have hs : (discToksAtP 0).run x = some (Disc.stoks Cat c.1.program Δ) := by rw [hdJ, hd]; rfl
  rcases hL : c.legs a with _ | la
  · simp [rotateStepP, ifProgram_run, hla, hL, constant_run, SNodeParts.toks, sNone]
  rcases hC : splitItems c.1.program k la.2 with _ | cc
  · simp [rotateStepP, ifProgram_run, hla, hL, hcut, hC, constant_run, SNodeParts.toks, sNone]
  have hfront : (frontOfToksP (discToksOr (P := P) 0)).run x = sFrontLen Cat c.1.program Δ := by
    rw [frontOfToksP_run, Program.comp_run, hs, optionGetD_run, Option.getD_some, stoks_front]
  have hcutv : (orNo (rotateCutP (P := P))).run x = cc := by simp [hcut, hL, hC]
  have hwraps : (flatMapWithProgram (revProgram (enumProgram (fstIt (orNo (rotateCutP (P := P)))))) (wrapItemOneP CP)).run x =
      wrapItemsToks Cat c.1.program cc.1 (sFrontLen Cat c.1.program Δ) := by
    simp only [flatMapWithProgram_run, revProgram_run, enumProgram_run, Program.comp_run, projectFirst_run,
      optionGetD_run, hcut, hL, hC, Option.getD_some, wrapItemsToks]
    apply List.flatMap_congr
    intro mi _
    have hsw' : ∀ w : Program ((ℕ × Item) × SIn P) (List SItem) (prodBitEncoding NIB (sinBits P)) swBits,
        (sWLenP (inProgram sxPLens) w).run (mi, x) = sWLen Cat c.1.program (w.run (mi, x)) :=
      fun w => sWLenP_run c.1.program (inProgram sxPLens) w (mi, x) hpl
    simp only [wrapItemOneP, consP_run, sdtokP_run, singleProgram_run, constant_run, addP_run, hsw', Program.comp_run,
      Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, dualPortsP_run,
      itemPortsP_run, portsProgram_run, takeP_run, natProgram_run, hfront, optionGetD_run, hcut, hL, hC,
      Option.getD_some, hws, itemX, sDualW_eq, ports_single]
    congr 3
    ring
  have htok : (rotateToksP CP).run x = Disc.stoks Cat c.1.program (.pairing (sWrapItems Cat c.1.program Δ cc.1) []
      (sDualW (Cat.ports c.1.program cc.1)) (Cat.ports c.1.program cc.2 ++ Cat.ports c.1.program cc.1)
      (sRotPiece Cat c.1.program cc.1)) := by
    rw [stoks_rotate]
    simp only [rotateToksP, consP_run, sdtokP_run, singleProgram_run, constant_run, appP_run, addP_run, hsw,
      Program.comp_run, optionSome_run, spieceP_run, dualPortsP_run, hws, portOfToksP_run, optionGetD_run, hs,
      Option.getD_some, portsProgram_run, projectFirst_run, projectSecond_run, hcut, hL, hC, hwraps, ifProgram_run,
      isNatProgram_run, lengthProgram_run, sRotPiece, sDualW_eq, stoks_port]
    by_cases h0 : cc.1 = []
    · simp [h0]
    · have : ¬ cc.1.length = 0 := by simpa using h0
      simp [h0, this]
  simp only [rotateStepP, ifProgram_run, andP_run, Program.comp_run, optionIsSome_run, hs, hla, hL, hcut, hC,
    Option.getD_some, Option.isSome_some, Bool.and_self, ite_true, Program.fanout_run, optionSome_run, constant_run,
    htok, SNodeParts.toks, sDiscParts, Option.map_some, Option.map_none, Option.bind_some]
  rw [bodyOneP_run c.1.program (rotateToksP CP) x _ htok]

end Prog

/-! ## The measures of the parts -/

section Spec

theorem payMax_append (a b : List (DTok P)) : payMax (some (a ++ b)) = max (payMax (some a)) (payMax (some b)) := by
  simp only [payMax, Option.getD_some, List.map_append, foldr_max_append]

theorem wrapItemsToks_zero (ws : WordProgram) (items : List Item) (f f' : ℕ) :
    payMax (some (wrapItemsToks Cat ws items f)) = payMax (some (wrapItemsToks Cat ws items f')) := by
  simp only [payMax, Option.getD_some, wrapItemsToks, List.map_flatMap]
  congr 2

theorem length_wrapItemsToks (ws : WordProgram) (items : List Item) (f f' : ℕ) :
    (wrapItemsToks Cat ws items f).length = (wrapItemsToks (P := P) Cat ws items f').length := by
  simp [wrapItemsToks, List.length_flatMap]

variable (Cat)

/-- The pairing of a rotation round the wraps of a disc. -/
abbrev rotateDisc (ws : WordProgram) (c : List Item × List Item) (Δ : SDisc P) : SDisc P :=
  .pairing (sWrapItems Cat ws Δ c.1) [] (sDualW (Cat.ports ws c.1)) (Cat.ports ws c.2 ++ Cat.ports ws c.1) (sRotPiece Cat ws c.1)

theorem rotate_count (ws : WordProgram) (c : List Item × List Item) (Δ : SDisc P) :
    partsCount Cat ws (sDiscParts (rotateDisc Cat ws c Δ)) ≤
      partsCount Cat ws (sDiscParts (rotateDisc Cat ws c dummyDisc)) + tokCount (some (Disc.stoks Cat ws Δ)) := by
  have hl := length_wrapItemsToks (P := P) (Cat := Cat) ws c.1 (sFrontLen Cat ws Δ) (sFrontLen Cat ws (dummyDisc (P := P)))
  simp only [partsCount, sDiscParts, Option.map_some, Option.map_none, tokCount, Option.getD_some, Option.getD_none,
    rotateDisc, stoks_rotate, Body.stoks, List.length_cons, List.length_append, List.length_nil]
  simp only [max_def]
  split_ifs <;> omega

theorem rotate_pay (ws : WordProgram) (c : List Item × List Item) (Δ : SDisc P) :
    partsPay Cat ws (sDiscParts (rotateDisc Cat ws c Δ)) ≤
      partsPay Cat ws (sDiscParts (rotateDisc Cat ws c dummyDisc)) + payMax (some (Disc.stoks Cat ws Δ)) := by
  set R := Cat.ports ws c.2 ++ Cat.ports ws c.1
  set Yw := sDualW (Cat.ports ws c.1)
  set pc := sRotPiece Cat ws c.1
  set f := sWLen Cat ws [] + sWLen Cat ws R
  set m := payMax (some (Disc.stoks Cat ws Δ))
  set dp := if c.1 = [] then Δ.port else []
  have hdum : (if c.1 = [] then (dummyDisc (P := P)).port else []) = [] := by split_ifs <;> rfl
  have hT := pairTok_size dp [] Yw R pc f
  have hT0 := pairTok_size ([] : List SItem) [] Yw R pc f
  have hdp : 4 * swBits.size dp ≤ m + 4 * swBits.size ([] : List SItem) := by
    by_cases h : c.1 = []
    · have hp := port_size_le ((Disc.stoks Cat ws Δ).getD 0 dfltTok)
      have hh := head_le_payMax (Disc.stoks Cat ws Δ) (stoks_ne_nil ws Δ)
      rw [stoks_port] at hp
      simp only [dp, h, ite_true]; omega
    · simp only [dp, h, ite_false]; omega
  have ha : (dtokBits P).size (zeroLen (pairTok dp [] Yw R pc f)) ≤ (dtokBits P).size (zeroLen (pairTok [] [] Yw R pc f)) + m := by
    omega
  have hw := wrapItemsToks_zero (Cat := Cat) (P := P) ws c.1 (sFrontLen Cat ws Δ) (sFrontLen Cat ws (dummyDisc (P := P)))
  have e1 : Disc.stoks Cat ws (rotateDisc Cat ws c Δ) = pairTok dp [] Yw R pc f ::
      (wrapItemsToks Cat ws c.1 (sFrontLen Cat ws Δ) ++ Disc.stoks Cat ws Δ) := by
    rw [rotateDisc, stoks_rotate]; rfl
  have e2 : Disc.stoks Cat ws (rotateDisc Cat ws c dummyDisc) = pairTok [] [] Yw R pc f ::
      (wrapItemsToks Cat ws c.1 (sFrontLen Cat ws (dummyDisc (P := P))) ++ Disc.stoks Cat ws dummyDisc) := by
    rw [rotateDisc, stoks_rotate, hdum]; rfl
  simp only [partsPay, sDiscParts, Option.map_some, Option.map_none, Body.stoks, e1, e2]
  have hn : payMax (none : Option (List (DTok P))) = 0 := rfl
  rw [hn]
  simp only [payMax_cons, List.cons_append, payMax_append, hw]
  generalize (dtokBits P).size (zeroLen (pairTok [] [] Yw R pc f)) = aD at ha ⊢
  generalize (dtokBits P).size (zeroLen (pairTok dp [] Yw R pc f)) = a0 at ha ⊢
  generalize payMax (some (wrapItemsToks Cat ws c.1 (sFrontLen Cat ws (dummyDisc (P := P))))) = w
  generalize payMax (some (Disc.stoks Cat ws (dummyDisc (P := P)))) = md
  generalize (dtokBits P).size (zeroLen (tokBodyDisc (P := P))) = b7
  generalize (dtokBits P).size (zeroLen (tokBodyNil (P := P))) = b6
  omega

theorem rotate_parts_off (c : SDiscCtx) (senv : ℕ → SNodeParts P) (a k : ℕ) (ha : c.2.1.length ≤ a) :
    sRotateParts Cat c.1.program c.legs senv a k = sNone := by
  have hl : c.legs a = none := by simp only [SDiscCtx.legs]; rw [List.getD_eq_default _ _ ha]
  rw [sRotateParts_eq, hl]
  cases (senv a).disc <;> rfl

/-- **The size specification of a rotation.** -/
theorem rotate_countSpec (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)
    (hstep : ∀ ws leg legs G senv i a k, sstep ws leg legs G senv i (.rotate a k) = sRotateParts Cat ws legs senv a k)
    (a k : ℕ) : StepCountSpec Cat legOf sstep (ownD Cat legOf sstep) (.rotate a k) := by
  intro c senv i _
  have hr : (ENode.rotate a k).refs = [a] := rfl
  simp only [ownD, hr, hstep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases ha : a < c.2.1.length
  · have hL : senvL c a = (dummyParts (P := P)) := by simp [senvL, ha]
    rw [sRotateParts_eq, sRotateParts_eq, hL]
    simp only [dummyParts]
    rcases hcd : (c.legs a).bind fun la => splitItems c.1.program k la.2 with _ | cc
    · rcases (senv a).disc <;> simp [partsCount, partsPort, partsPay, sNone, tokCount, payMax, paySum]
    rcases hd : (senv a).disc with _ | Δ
    · simp [partsCount, partsPort, partsPay, sNone, tokCount, payMax, paySum]
    have hc := rotate_count Cat c.1.program cc Δ
    have hp := rotate_pay Cat c.1.program cc Δ
    have h1 : tokCount (some (Disc.stoks Cat c.1.program Δ)) ≤ partsCount Cat c.1.program (senv a) := by
      simp [partsCount, hd]
    have h2 : payMax (some (Disc.stoks Cat c.1.program Δ)) ≤ partsPay Cat c.1.program (senv a) := by
      simp [partsPay, hd]
    have hport : ∀ D : SDisc P, partsPort (sDiscParts D) = 0 := fun _ => rfl
    simp only [hport, rotateDisc] at hc hp ⊢
    refine ⟨?_, ?_, ?_⟩
    · have := le_max_left (partsCount Cat c.1.program (sDiscParts (rotateDisc Cat c.1.program cc dummyDisc)))
        (max 0 (partsPay Cat c.1.program (sDiscParts (rotateDisc Cat c.1.program cc dummyDisc))))
      simp only [rotateDisc] at this; omega
    · omega
    · have := le_trans (le_max_right 0 (partsPay Cat c.1.program (sDiscParts (rotateDisc Cat c.1.program cc dummyDisc))))
        (le_max_right (partsCount Cat c.1.program (sDiscParts (rotateDisc Cat c.1.program cc dummyDisc))) _)
      simp only [rotateDisc] at this; omega
  · rw [rotate_parts_off Cat c senv a k (by omega)]
    simp [partsCount, partsPort, partsPay, sNone, tokCount, payMax, paySum]

end Spec

end SymPlGH.Paper.Section14Record
