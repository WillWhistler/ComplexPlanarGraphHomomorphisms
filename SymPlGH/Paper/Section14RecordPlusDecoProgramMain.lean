module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramNodes
public import SymPlGH.Paper.Section14RecordPlusDecoProgramValid
public import SymPlGH.Paper.Section14RecordPlusDecoProgramBound
public import SymPlGH.Paper.Section14RecordPlusDecoProgramBelow
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The expansion `D⁺` of a record as a program (Section 14.10)

On the encoding `recordData` of a record, the program reads the lengths and the short windows of the words of its
program, the items of the nodes of its expressions (`legsFoldP`), the template of every node (`templateP`), and the
tokens of all nodes by the templates (`assembleFoldP`); the tokens at the node of the content of the plane are those
of the expansion (`tokens_plusWithG`), read back as an expression (`exprOfTokensProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC andP andP_run
  WInfo winfo WIB wIsB windowsOf windowsOf_getD windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run revProgram revProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run takeP takeP_run
  wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run isNatProgram isNatProgram_run notP notP_run leP leP_run)

/-! ## The context of a node -/

/-- The context of the templates: the record, the items of its nodes, the lengths and the windows of its words. -/
abbrev TCtx := Record × (List (Option (List Item × List Item)) × (List ℕ × List WInfo))

/-- The encoding of the context. -/
abbrev TCtxB : BitEncoding TCtx := prodBitEncoding recordData (prodBitEncoding LAccB (prodBitEncoding LNB wIsB))

/-- A node with its address in the context. -/
abbrev TX := (ℕ × ENode) × TCtx

/-- The encoding of a node in the context. -/
abbrev TXB : BitEncoding TX := prodBitEncoding (prodBitEncoding NB enodeBits) TCtxB

/-- The record, the program, the items, the lengths, the windows, the address and the node. -/
abbrev xR : Program TX Record TXB recordData := (projectFirst recordData _).comp (projectSecond _ TCtxB)
abbrev xWs : Program TX WordProgram TXB programBits := programP xR
abbrev xLegs : Program TX (List (Option (List Item × List Item))) TXB LAccB :=
  (projectFirst LAccB _).comp ((projectSecond recordData _).comp (projectSecond _ TCtxB))
abbrev xLens : Program TX (List ℕ) TXB LNB :=
  (projectFirst LNB wIsB).comp ((projectSecond LAccB _).comp ((projectSecond recordData _).comp (projectSecond _ TCtxB)))
abbrev xWins : Program TX (List WInfo) TXB wIsB :=
  (projectSecond LNB wIsB).comp ((projectSecond LAccB _).comp ((projectSecond recordData _).comp
    (projectSecond _ TCtxB)))
abbrev xI : Program TX ℕ TXB NB := (projectFirst NB enodeBits).comp (projectFirst _ TCtxB)
abbrev xE : Program TX ENode TXB enodeBits := (projectSecond NB enodeBits).comp (projectFirst _ TCtxB)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB)

/-- The pieces at the legs, in the context of a node. -/
abbrev xLeg : Program ((ℕ × (ℕ × (ℕ × Letter))) × TX) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) TXB) TB :=
  legR.comp ((projectFirst _ TXB).fanout (xR.comp (projectSecond _ TXB)))

/-- The tree of a node. -/
abbrev xTree : Program TX RTree TXB rtreeBits :=
  (optionGetD rtreeBits (.corner 0)).comp ((projectSecond _ _).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond NB _).comp (enodeFieldsP xE)))))

/-- **The template of a map `φ_ψ` of a detached tree.** -/
def detachedTP (b : ℕ) : Program TX (Option (List Seg)) TXB TmB :=
  let src := KP.detSrc.comp (xTree.fanout (xWs.fanout (numP xE 0)))
  let m := getDP (natProgram 0) src (0, false)
  let body (s : Bool) := obindProgram (detBodyP CP (Program.identity TXB) xWs xI (xLeg legR) xTree m s) [] (litTP (entProgram TB))
  ifProgram (isNatProgram (lengthProgram src) 1) (ifProgram (CP.side.comp m) (body true) (body false)) (constant _ TmB none)

/-- **The template of a node that reads no earlier node.** -/
def locTP (b : ℕ) : Program TX (Option (List Seg)) TXB TmB :=
  ifProgram (isNatProgram (enodeTagP xE) 0) (fixedTP CP xWs b xWins xI xE (xLeg legR)) <|
  ifProgram (isNatProgram (enodeTagP xE) 8) (fixedTP CP xWs b xWins xI xE (xLeg legR)) <|
  ifProgram (isNatProgram (enodeTagP xE) 1) (cupTP CP xWs xE) <|
  ifProgram (isNatProgram (enodeTagP xE) 14) (identTP CP xWs xE) <|
  ifProgram (isNatProgram (enodeTagP xE) 9) (transportTP CP KP xWs xE) <|
  ifProgram (isNatProgram (enodeTagP xE) 10) (detachedTP CP KP legR b) (constant _ TmB none)

/-- **The template of a node.** -/
def templateP (b : ℕ) : Program TX (Option (List Seg)) TXB TmB :=
  dynTemplateP CP xWs xLens xLegs xE (locTP CP KP legR b)

/-! ## The template of every node -/

variable (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem xLeg_run (x : TX)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), xR.run x) = (leg (xR.run x) i j o a).tokens)
    (i j o : ℕ) (a : Letter) :
    (xLeg legR).run ((i, (j, (o, a))), x) = (leg (xR.run x) i j o a).tokens := by
  simpa [xLeg] using hleg i j o a

/-- The context of the node `i` of a record. -/
def txOf (b : ℕ) (r : Record) (legsL : List (Option (List Item × List Item))) (i : ℕ) (e : ENode) : TX :=
  ((i, e), (r, (legsL, (wordLens r.program, windowsOf b r.program))))

theorem detachedTP_run (b : ℕ) (r : Record) (legsL : List (Option (List Item × List Item))) (i : ℕ) (t : RTree)
    (w : ℕ) (hb : Backward r.program) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature))
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens) :
    (detachedTP CP KP legR b).run (txOf b r legsL i (.detached t w)) =
      (Cat.nodePlus r.program (leg r) K legs env i (.detached t w)).map fun x => [Sum.inl x.tokens] := by
  have htree : (xTree).run (txOf b r legsL i (.detached t w)) = t := by
    simp [xTree, txOf, ENode.fields]
  have hsrc := KP.detSrc_run t r.program w
  simp only [PlusCatalogue.nodePlus]
  rcases hs : (K.detached t r.program w).src with _ | ⟨m, _ | ⟨m', rest⟩⟩
  · simp [detachedTP, ifProgram_run, txOf, numP_run, ENode.fields, hsrc, hs, htree, constant_run]
  · have hbody : ∀ sb : Bool, Cat.side m = sb →
        (detachedTP CP KP legR b).run (txOf b r legsL i (.detached t w)) =
          ((detBodyP CP (Program.identity TXB) xWs xI (xLeg legR) xTree
            (getDP (natProgram 0) (KP.detSrc.comp (xTree.fanout (xWs.fanout (numP xE 0)))) (0, false)) sb).run
              (txOf b r legsL i (.detached t w))).map fun x => [Sum.inl x] := by
      intro sb hsb
      simp only [detachedTP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, Program.fanout_run, getDP_run,
        natProgram_run, CP.side_run]
      simp only [xTree, txOf, numP_run, ENode.fields, KP.detSrc_run] at *
      simp [htree, hs, hsb, obindProgram_run, ENode.fields, programP_run, xWs, xR, txOf]
      cases sb <;> simp [obindProgram_run]
      all_goals (cases (detBodyP _ _ _ _ _ _ _ _).run _ <;> rfl)
    rw [hbody (Cat.side m) rfl, detBodyP_run CP (Program.identity TXB) xWs xI (xLeg legR) xTree _
      (fun x => leg (xR.run x)) (Cat.side m) _
      (fun i j o a => xLeg_run legR leg _ (by simpa [xR, txOf] using hleg) i j o a)
      (by simpa [txOf, xWs, xR] using hb)]
    simp only [Option.map_map, Function.comp_def]
    simp [hs, htree, txOf, xWs, xR, xI, getDP_run, KP.detSrc_run, numP_run, ENode.fields, natProgram_run]
  · simp [detachedTP, ifProgram_run, txOf, numP_run, ENode.fields, hsrc, hs, htree, constant_run]

/-- The template of a node from a template of its nodes that read no earlier node. -/
theorem dynTemplate_loc (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (ws : WordProgram) (legsL : List (Option (List Item × List Item))) (i : ℕ) (e : ENode) (loc : Option (List Seg))
    (hloc : (∀ a b, e ≠ .juxt a b) → (∀ a b, e ≠ .mtensor a b) → (∀ p a n, e ≠ .placeCup p a n) →
      (∀ a n, e ≠ .rotate a n) → (∀ a n p, e ≠ .close a n p) → (∀ m a, e ≠ .apply m a) → (∀ a b, e ≠ .mcomp a b) →
      (∀ c a, e ≠ .scalar c a) → (∀ a n, e ≠ .bend a n) → (∀ tR tL j k, e ≠ .rotMap tR tL j k) →
      loc = Cat.nodeTemplate ws leg K (fun j => legsL.getD j none) i e) :
    dynTemplate Cat ws (wordLens ws) legsL e loc = Cat.nodeTemplate ws leg K (fun j => legsL.getD j none) i e := by
  rw [← dynTemplate_eq Cat leg K ws legsL i e]
  cases e <;> first
    | rfl
    | (simp only [dynTemplate]; exact hloc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp))

/-- The words of a fixed tensor or map fit the windows. -/
def FixedFits (ws : WordProgram) (b : ℕ) : ENode → Prop
  | .fixed _ s g => (legWord ws s).length + (legWord ws g).length ≤ b
  | .fixedMap _ s g => (legWord ws s).length + (legWord ws g).length ≤ b
  | _ => True

/-- **The template of every node** of a record, from its context. -/
theorem templateP_run (b : ℕ) (hb1 : 1 ≤ b) (r : Record) (legsL : List (Option (List Item × List Item))) (i : ℕ)
    (e : ENode) (hback : Backward r.program) (hfix : FixedFits r.program b e)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens) :
    (templateP CP KP legR b).run (txOf b r legsL i e) =
      Cat.nodeTemplate r.program (leg r) K (fun j => legsL.getD j none) i e := by
  have hws : xWs.run (txOf b r legsL i e) = r.program := by simp [xWs, xR, txOf]
  have hlens : xLens.run (txOf b r legsL i e) = wordLens r.program := by simp [xLens, txOf]
  have hlegs : xLegs.run (txOf b r legsL i e) = legsL := by simp [xLegs, txOf]
  have hE : xE.run (txOf b r legsL i e) = e := by simp [xE, txOf]
  unfold templateP
  rw [dynTemplateP_run, hws, hlens, hlegs, hE]
  apply dynTemplate_loc
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hl : ∀ i' j' o' a', (xLeg legR).run ((i', (j', (o', a'))), txOf b r legsL i e) =
      (leg (xR.run (txOf b r legsL i e)) i' j' o' a').tokens :=
    fun i' j' o' a' => xLeg_run legR leg _ (by simpa [xR, txOf] using hleg) i' j' o' a'
  have hw : xWins.run (txOf b r legsL i e) = windowsOf b (xWs.run (txOf b r legsL i e)) := by
    rw [hws]; simp [xWins, txOf]
  have hR : xR.run (txOf b r legsL i e) = r := by simp [xR, txOf]
  have hI : xI.run (txOf b r legsL i e) = i := by simp [xI, txOf]
  have hL : xLens.run (txOf b r legsL i e) = wordLens (xWs.run (txOf b r legsL i e)) := by rw [hws, hlens]
  cases e with
  | juxt a b' => exact absurd rfl (h1 a b')
  | mtensor a b' => exact absurd rfl (h2 a b')
  | placeCup p a n => exact absurd rfl (h3 p a n)
  | rotate a n => exact absurd rfl (h4 a n)
  | close a n p => exact absurd rfl (h5 a n p)
  | apply m a => exact absurd rfl (h6 m a)
  | mcomp a b' => exact absurd rfl (h7 a b')
  | scalar c a => exact absurd rfl (h8 c a)
  | bend a n => exact absurd rfl (h9 a n)
  | rotMap tR tL j k => exact absurd rfl (h10 tR tL j k)
  | fixed t sl gl =>
      have hb := fixedTP_run CP xWs b xWins xI xE (xLeg legR) (fun x => leg (xR.run x)) K
        (fun j => legsL.getD j none) (fun _ => none) (txOf b r legsL i (.fixed t sl gl)) hl hw t sl gl (Or.inl hE)
        (by rw [hws]; simp only [FixedFits] at hfix; omega) (by rw [hws]; simp only [FixedFits] at hfix; omega)
      simp only [locTP, enodeTagP, ifProgram_run, isNatProgram_run, Program.comp_run, enodeFieldsP_run, hE, ENode.fields,
        projectFirst_run, decide_true, ↓reduceIte]
      rw [hb, hws, hR, hI, hE]
      rfl
  | fixedMap t sl gl =>
      have hb := fixedTP_run CP xWs b xWins xI xE (xLeg legR) (fun x => leg (xR.run x)) K
        (fun j => legsL.getD j none) (fun _ => none) (txOf b r legsL i (.fixedMap t sl gl)) hl hw t sl gl (Or.inr hE)
        (by rw [hws]; simp only [FixedFits] at hfix; omega) (by rw [hws]; simp only [FixedFits] at hfix; omega)
      simp only [locTP, enodeTagP, ifProgram_run, isNatProgram_run, Program.comp_run, enodeFieldsP_run, hE, ENode.fields,
        projectFirst_run, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
      rw [hb, hws, hR, hI, hE]
      rfl
  | cup p =>
      have hb := cupTP_run CP xWs xI xE (fun x => leg (xR.run x)) K
        (fun j => legsL.getD j none) (fun _ => none) (txOf b r legsL i (.cup p)) p hE
      simp only [locTP, enodeTagP, ifProgram_run, isNatProgram_run, Program.comp_run, enodeFieldsP_run, hE, ENode.fields,
        projectFirst_run, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
      rw [hb, hws, hR, hI, hE]
      rfl
  | ident p =>
      have hb := identTP_run CP xWs xI xE (fun x => leg (xR.run x)) K
        (fun j => legsL.getD j none) (fun _ => none) (txOf b r legsL i (.ident p)) p hE
      simp only [locTP, enodeTagP, ifProgram_run, isNatProgram_run, Program.comp_run, enodeFieldsP_run, hE, ENode.fields,
        projectFirst_run, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
      rw [hb, hws, hR, hI, hE]
      rfl
  | transport p w inv =>
      have hb := transportTP_run CP KP xWs xE (leg (xR.run (txOf b r legsL i (.transport p w inv))))
        (xI.run (txOf b r legsL i (.transport p w inv))) (fun j => legsL.getD j none) (fun _ => none)
        (txOf b r legsL i (.transport p w inv)) p w inv hE
      simp only [locTP, enodeTagP, ifProgram_run, isNatProgram_run, Program.comp_run, enodeFieldsP_run, hE, ENode.fields,
        projectFirst_run, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
      rw [hb, hws, hR, hI, hE]
      rfl
  | detached t w =>
      have hb := detachedTP_run CP KP legR leg b r legsL i t w hback (fun j => legsL.getD j none)
        (fun _ => none) hleg
      simp only [locTP, enodeTagP, ifProgram_run, isNatProgram_run, Program.comp_run, enodeFieldsP_run, hE, ENode.fields,
        projectFirst_run, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
      rw [hb]
      rfl

/-! ## The items of the nodes that read no earlier node -/

section LocLegs

variable {Y : Type} {eY : BitEncoding Y} (wsY : Program Y WordProgram eY programBits) (eY' : Program Y ENode eY enodeBits)
  (treeY : Program Y RTree eY rtreeBits)

/-- The item of a single letter. -/
def wireItemP {W : Type} {eW : BitEncoding W} (a : Program W Letter eW PB) : Program W Item eW itemBits :=
  castP itemBits ((constant eW BB true).fanout a) (fun x => Item.wire (a.run x)) (fun _ => rfl)

@[simp] theorem wireItemP_run {W : Type} {eW : BitEncoding W} (a : Program W Letter eW PB) (x : W) :
    (wireItemP a).run x = Item.wire (a.run x) := rfl

/-- **The items of a node that reads no earlier node.** -/
def locLegsP : Program Y (Option (List Item × List Item)) eY OLegsB :=
  let nodes (l : Program Y (List ℕ) eY LNB) : Program Y (List Item) eY ItemsB :=
    mapWithProgram l (nodeItemP (entProgram NB) false)
  let fixedL := legsPairP (nodes (srcNodesP eY')) (nodes (tgtNodesP eY'))
  ifProgram (isNatProgram (enodeTagP eY') 0) fixedL <| ifProgram (isNatProgram (enodeTagP eY') 8) fixedL <|
  ifProgram (isNatProgram (enodeTagP eY') 1) (legsPairP (constant _ ItemsB [])
      (consP (nodeItemP (numP eY' 0) false) (singleProgram (nodeItemP (numP eY' 0) true)))) <|
  ifProgram (isNatProgram (enodeTagP eY') 14) (legsPairP (singleProgram (nodeItemP (numP eY' 0) false))
      (singleProgram (nodeItemP (numP eY' 0) false))) <|
  ifProgram (isNatProgram (enodeTagP eY') 9) ((optionSome LegsB).comp (KP.trItems.comp (wsY.fanout ((numP eY' 0).fanout
      ((numP eY' 1).fanout (isNatProgram (numP eY' 2) 1)))))) <|
  ifProgram (isNatProgram (enodeTagP eY') 10) (obindProgram (itemsOfEvsP (treeEvsP treeY)) []
      (legsPairP (mapWithProgram (inProgram (KP.detSrc.comp (treeY.fanout (wsY.fanout (numP eY' 0))))) (wireItemP (entProgram PB)))
        ((mapFramedList itemDualP).comp ((reverseFramedList itemBits).comp (entProgram ItemsB))))) <|
  constant _ OLegsB none

theorem locLegsP_run (y : Y) (htree : ∀ t w, eY'.run y = .detached t w → treeY.run y = t) :
    (locLegsP KP wsY eY' treeY).run y = (eY'.run y).legs K (wsY.run y) (fun _ => none) := by
  have key : ∀ en, eY'.run y = en → (locLegsP KP wsY eY' treeY).run y = en.legs K (wsY.run y) (fun _ => none) := by
    intro en h
    cases en with
    | transport p w inv =>
        cases inv <;> simp [locLegsP, enodeTagP, ifProgram_run, h, ENode.fields, ENode.legs, KP.trItems_run]
    | detached t w =>
        have ht := htree t w h
        have hd : itemDualP.run = Item.dual := funext itemDualP_run
        simp [locLegsP, enodeTagP, ifProgram_run, h, ENode.fields, ENode.legs, KP.detSrc_run, ht, ← items_eq_evs,
          constant_run, hd, dualItems]
        cases t.items <;> simp [dualItems]
    | _ => simp [locLegsP, enodeTagP, ifProgram_run, h, ENode.fields, ENode.legs, constant_run]
  exact key _ rfl

end LocLegs

/-! ## The references of the templates -/

/-- The earlier nodes a template reads. -/
def segRefs : Option (List Seg) → List ℕ
  | none => []
  | some segs => segs.filterMap fun g => match g with
    | .inr a => some a
    | .inl _ => none

theorem segRefs_map_lit {α : Type} (o : Option α) (f : α → List CToken) :
    segRefs (o.map fun x => [Sum.inl (f x)]) = [] := by
  cases o <;> rfl

theorem segRefs_bind_le {α : Type} (o : Option α) (f : α → Option (List Seg)) (R : List ℕ)
    (h : ∀ x, (segRefs (f x)).Subperm R) : (segRefs (o.bind f)).Subperm R := by
  cases o
  · exact List.nil_subperm
  · exact h _

theorem segRefs_map_le {α : Type} (o : Option α) (f : α → List Seg) (R : List ℕ)
    (h : ∀ x, (segRefs (some (f x))).Subperm R) : (segRefs (o.map f)).Subperm R := by
  cases o
  · exact List.nil_subperm
  · exact h _

/-- The segment of a side of a rotation reads the node of the given expression or no node. -/
theorem sideSeg_inr_or (Cat : PlusCatalogue P) (ws : WordProgram) (D : List (ℕ × Bool)) (ok : Bool)
    (wires tgtWires : List Item) (t : ℕ) :
    Cat.sideSeg ws D ok wires tgtWires t = .inr t ∨ ∃ tk, Cat.sideSeg ws D ok wires tgtWires t = .inl tk := by
  rcases sideSeg_cases Cat ws D ok wires tgtWires t (.identity (0, false)) with h | ⟨h, -⟩
  · exact Or.inr ⟨_, h⟩
  · exact Or.inl h

/-- The template of a rotation of a map reads at most its two sides and its map. -/
theorem segRefs_rotMap_le (A B C E : List CToken) (s1 s2 : Seg) (tR tL j : ℕ)
    (h1 : s1 = .inr tL ∨ ∃ tk, s1 = .inl tk) (h2 : s2 = .inr tR ∨ ∃ tk, s2 = .inl tk) :
    (segRefs (some [.inl A, s1, .inl B, s2, .inl C, .inr j, .inl E])).Subperm [tR, tL, j] := by
  rcases h1 with rfl | ⟨t1, rfl⟩ <;> rcases h2 with rfl | ⟨t2, rfl⟩ <;> simp [segRefs]
  all_goals first
    | exact (List.Perm.swap _ _ _).subperm
    | exact (List.Sublist.cons tR (List.Sublist.refl [tL, j])).subperm
    | exact (List.Sublist.cons₂ tR (List.Sublist.cons tL (List.Sublist.refl [j]))).subperm
    | exact (List.Sublist.cons tR (List.Sublist.cons tL (List.Sublist.refl [j]))).subperm

/-- **A template reads at most the nodes its node refers to.** -/
theorem segRefs_nodeTemplate (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (i : ℕ) (e : ENode) :
    (segRefs (Cat.nodeTemplate ws leg K legs i e)).Subperm e.refs := by
  cases e
  all_goals simp only [PlusCatalogue.nodeTemplate, ENode.refs]
  all_goals first
    | (rw [segRefs_map_lit]; exact List.nil_subperm)
    | skip
  all_goals repeat (first
    | (apply segRefs_bind_le; intro _)
    | (apply segRefs_map_le; intro _))
  all_goals first
    | (apply segRefs_rotMap_le <;> exact sideSeg_inr_or _ _ _ _ _ _ _)
    | skip
  all_goals simp [segRefs]
  all_goals first
    | exact List.Subperm.refl _
    | exact (List.Perm.swap _ _ _).subperm
    | skip

/-! ## The size of a template's tokens -/

theorem lsize_flatten_le {α : Type} (e : BitEncoding α) : ∀ ls : List (List α),
    (listBitEncoding e).size ls.flatten ≤ (ls.map (listBitEncoding e).size).sum + 2
  | [] => by rw [List.flatten_nil, lsize_nil]; simp
  | l :: ls => by
      rw [List.flatten_cons, List.map_cons, List.sum_cons]
      have := lsize_append_le e l ls.flatten
      have := lsize_flatten_le e ls
      omega

theorem otb_getD_le (o : Option (List CToken)) : TB.size (o.getD []) ≤ OTB.size o + 1 := by
  cases o with
  | none => simp only [Option.getD_none, lsize_nil, optionBitEncoding_size_none]; omega
  | some t => simp only [Option.getD_some, optionBitEncoding_size_some]; omega

theorem seg_inl_size (t : List CToken) : TB.size t ≤ segBits.size (Sum.inl t) := by
  show TB.size t ≤ segFieldsBits.size (false, t, 0)
  simp only [segFieldsBits, prodBitEncoding_size]
  omega

/-- The size of the tokens of a template, from its size and the sizes of the nodes it reads. -/
theorem resolve_sum_le (acc : List (Option (List CToken))) : ∀ segs : List Seg,
    ((segs.map (resolveSeg acc)).map (fun o => TB.size (o.getD []))).sum ≤
      (listBitEncoding segBits).size segs + ((segRefs (some segs)).map fun a => OTB.size (acc.getD a none)).sum
  | [] => by simp [segRefs]
  | g :: segs => by
      have ih := resolve_sum_le acc segs
      rw [listBitEncoding_size_cons']
      cases g with
      | inl t =>
          have := seg_inl_size t
          simp only [List.map_cons, List.sum_cons, resolveSeg, Option.getD_some, segRefs, List.filterMap_cons] at ih ⊢
          omega
      | inr a =>
          have := otb_getD_le (acc.getD a none)
          simp only [List.map_cons, List.sum_cons, resolveSeg, segRefs, List.filterMap_cons] at ih ⊢
          omega

theorem assemble_size (tm : Option (List Seg)) (acc : List (Option (List CToken))) :
    OTB.size (assemble tm (fun j => acc.getD j none)) ≤
      TmB.size tm + ((segRefs tm).map fun a => OTB.size (acc.getD a none)).sum + 3 := by
  rw [assemble_eq]
  cases tm with
  | none => simp
  | some segs =>
      simp only [Option.bind_some]
      split_ifs
      · have h1 := lsize_flatten_le ctokenBits ((segs.map (resolveSeg acc)).map fun o => o.getD [])
        have h2 := resolve_sum_le acc segs
        simp only [List.map_map, Function.comp_def] at h1 h2
        simp only [optionBitEncoding_size_some, List.flatMap_def] at *
        simp only [List.map_map, Function.comp_def] at *
        have hTB : ∀ l : List CToken, TB.size l = (listBitEncoding ctokenBits).size l := fun _ => rfl
        simp only [hTB] at *
        omega
      · simp

/-! ## The fold of the templates stays polynomial -/

theorem sum_range_getD {α : Type} (f : α → ℕ) (d : α) : ∀ l : List α,
    ∑ i ∈ Finset.range l.length, f (l.getD i d) = (l.map f).sum
  | [] => by simp
  | x :: l => by
      rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← sum_range_getD f d l]
      simp [Nat.add_comm]

/-- The tokens of the first `k` templates. -/
def accAt (tms : List (Option (List Seg))) (k : ℕ) : List (Option (List CToken)) := (tms.take k).foldl assembleStep []

theorem length_foldl_assembleStep : ∀ (tms : List (Option (List Seg))) (acc : List (Option (List CToken))),
    (tms.foldl assembleStep acc).length = acc.length + tms.length
  | [], acc => by simp
  | tm :: tms, acc => by
      rw [List.foldl_cons, length_foldl_assembleStep tms]; simp [assembleStep]; omega

theorem length_accAt (tms : List (Option (List Seg))) (k : ℕ) (hk : k ≤ tms.length) : (accAt tms k).length = k := by
  rw [accAt, length_foldl_assembleStep]; simp; omega

theorem accAt_succ (tms : List (Option (List Seg))) (k : ℕ) (hk : k < tms.length) :
    accAt tms (k + 1) = accAt tms k ++ [assemble (tms.getD k none) (fun j => (accAt tms k).getD j none)] := by
  unfold accAt
  rw [List.take_add_one, List.foldl_append]
  have : tms[k]? = some (tms.getD k none) := by simp [List.getD_eq_getElem?_getD, hk]
  rw [this]
  rfl

theorem accAt_getD (tms : List (Option (List Seg))) : ∀ (m k j : ℕ), k ≤ m → m ≤ tms.length → j < k →
    (accAt tms m).getD j none = (accAt tms k).getD j none
  | m, k, j, hkm, hm, hj => by
      induction m with
      | zero => omega
      | succ m ih =>
          by_cases hk : k = m + 1
          · subst hk; rfl
          · rw [accAt_succ tms m (by omega), List.getD_append _ _ _ _ (by rw [length_accAt tms m (by omega)]; omega)]
            exact ih (by omega) (by omega)

/-- The size of the encoding of a list of optional tokens. -/
theorem accB_size (acc : List (Option (List CToken))) :
    AccB.size acc = 2 * ((acc.map fun o => OTB.size o + 1).sum + 1) := by
  induction acc with
  | nil => rw [lsize_nil]; simp
  | cons o acc ih => rw [listBitEncoding_size_cons', ih]; simp; ring

theorem tmb_list_size (tms : List (Option (List Seg))) :
    (listBitEncoding TmB).size tms = 2 * ((tms.map fun o => TmB.size o + 1).sum + 1) := by
  induction tms with
  | nil => rw [lsize_nil]; simp
  | cons o tms ih => rw [listBitEncoding_size_cons', ih]; simp; ring

/-- **The fold of the templates stays polynomial** when every node is read at most once, and only by later
nodes. -/
theorem assembleFold_bound (tms : List (Option (List Seg)))
    (hlin : ∀ j, ((List.range tms.length).flatMap fun k => segRefs (tms.getD k none)).count j ≤ 1)
    (hback : ∀ k < tms.length, ∀ a ∈ segRefs (tms.getD k none), a < k) :
    ∀ consumed remaining, tms = consumed ++ remaining →
      AccB.size (consumed.foldl assembleStep []) ≤
        8 * ((prodBitEncoding AccB (listBitEncoding TmB)).size ([], tms) + 1) ^ 2 := by
  intro consumed remaining hsplit
  have hm : consumed.length ≤ tms.length := by rw [hsplit]; simp
  have hc : consumed = tms.take consumed.length := by rw [hsplit]; simp
  set n := tms.length
  have hF : consumed.foldl assembleStep [] = accAt tms consumed.length := by rw [accAt, ← hc]
  rw [hF]
  set μ : ℕ → ℕ := fun j => OTB.size ((accAt tms n).getD j none)
  set L : ℕ → ℕ := fun k => TmB.size (tms.getD k none) + 3
  have hstep : ∀ k < n, μ k ≤ L k + ((segRefs (tms.getD k none)).map μ).sum := by
    intro k hk
    have he : (accAt tms n).getD k none = assemble (tms.getD k none) (fun j => (accAt tms k).getD j none) := by
      rw [accAt_getD tms n (k + 1) k (by omega) le_rfl (by omega), accAt_succ tms k hk,
        List.getD_append_right _ _ _ _ (by rw [length_accAt tms k (by omega)])]
      simp [length_accAt tms k (by omega)]
    have := assemble_size (tms.getD k none) (accAt tms k)
    simp only [μ, L, he]
    have hsum : ((segRefs (tms.getD k none)).map fun a => OTB.size ((accAt tms k).getD a none)).sum =
        ((segRefs (tms.getD k none)).map fun a => OTB.size ((accAt tms n).getD a none)).sum := by
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [accAt_getD tms n k a (by omega) le_rfl (hback k hk a ha)]
    omega
  have hB := linear_size_le μ (fun k => segRefs (tms.getD k none)) L n hstep (by simpa [readBy] using hlin) hback
  obtain ⟨-, hμ⟩ := hB n le_rfl
  have hL : ∑ i ∈ Finset.range n, L i ≤ 2 * (listBitEncoding TmB).size tms := by
    rw [tmb_list_size]
    have : ∑ i ∈ Finset.range n, L i = (tms.map fun o => TmB.size o + 3).sum :=
      sum_range_getD (fun o => TmB.size o + 3) none tms
    rw [this]
    have h3 : (tms.map fun o => TmB.size o + 3).sum ≤ 3 * (tms.map fun o => TmB.size o + 1).sum := by
      rw [← List.sum_map_mul_left]
      apply List.sum_le_sum
      intro o _
      omega
    omega
  have hlen : n ≤ (listBitEncoding TmB).size tms := by
    rw [tmb_list_size]
    have : n ≤ (tms.map fun o => TmB.size o + 1).sum := by
      have := List.length_le_sum_of_one_le (tms.map fun o => TmB.size o + 1) (by simp)
      simpa [n] using this
    omega
  have hel : ∀ x ∈ (accAt tms consumed.length).map (fun o => OTB.size o + 1),
      x ≤ 2 * (listBitEncoding TmB).size tms + 1 := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
    rw [length_accAt tms _ hm] at hj
    have hg : (accAt tms consumed.length)[j] = (accAt tms n).getD j none := by
      rw [accAt_getD tms n consumed.length j hm le_rfl hj,
        List.getD_eq_getElem _ _ (by rw [length_accAt tms _ hm]; exact hj)]
    rw [hg]
    have := hμ j (by omega)
    simp only [μ] at this
    omega
  have hsum := List.sum_le_length_nsmul _ _ hel
  rw [List.length_map, length_accAt tms _ hm, smul_eq_mul] at hsum
  have hmT := le_trans hm hlen
  rw [accB_size, prodBitEncoding_size]
  have hin : (listBitEncoding TmB).size tms ≤ 2 * AccB.size [] + 1 + (listBitEncoding TmB).size tms + 1 := by omega
  generalize (listBitEncoding TmB).size tms = T at *
  generalize ((accAt tms consumed.length).map fun o => OTB.size o + 1).sum = Sm at hsum ⊢
  generalize consumed.length = mm at hsum hmT
  have h1 : Sm ≤ T * (2 * T + 1) := le_trans hsum (Nat.mul_le_mul_right _ hmT)
  have h2 : 2 * (Sm + 1) ≤ 8 * (2 * AccB.size [] + 1 + T + 1) ^ 2 := by nlinarith
  exact h2

/-! ## The fold of the items stays polynomial -/

theorem items_take_drop (l : List Item) (k : ℕ) :
    ItemsB.size (l.take k) + ItemsB.size (l.drop k) = ItemsB.size l + 2 := by
  have := listBitEncoding_size_append itemBits (l.take k) (l.drop k)
  rw [List.take_append_drop] at this
  change (listBitEncoding itemBits).size _ + (listBitEncoding itemBits).size _ = (listBitEncoding itemBits).size l + 2
  omega

theorem splitItemsC_size {lens : List ℕ} {n : ℕ} {l : List Item} {c : List Item × List Item}
    (h : splitItemsC lens n l = some c) : ItemsB.size c.1 + ItemsB.size c.2 = ItemsB.size l + 2 := by
  unfold splitItemsC at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  exact items_take_drop l _

theorem item_dual_size (it : Item) : itemBits.size it.dual = itemBits.size it := by
  simp only [itemBits, injBits_size]
  cases it with
  | node i b => cases b <;> simp [Item.dual, Item.toFields, prodBitEncoding_size, bool_size]
  | wire a => obtain ⟨a, b⟩ := a; cases b <;> simp [Item.dual, Item.toFields, prodBitEncoding_size, bool_size]

theorem dualItems_size (l : List Item) : ItemsB.size (dualItems l) = ItemsB.size l := by
  unfold dualItems
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, lsize_snoc, listBitEncoding_size_cons', ih,
        item_dual_size]

theorem nodeItem_size (p : ℕ) (b : Bool) : itemBits.size (Item.node p b) ≤ 2 * NB.size p + 5 := by
  show itemFieldsBits.size (false, p, b) ≤ _
  simp only [itemFieldsBits, prodBitEncoding_size, bool_size]
  omega

theorem lent_size (e : ENode) (loc : Option (List Item × List Item)) :
    LEntB.size (e, loc) = 2 * enodeFieldsBits.size e.fields + 1 + OLegsB.size loc := by
  rw [prodBitEncoding_size]
  simp [enodeBits, injBits_size]

theorem numField_size (e : ENode) (k : ℕ) (loc : Option (List Item × List Item)) :
    NB.size (e.fields.2.1.getD k 0) ≤ LEntB.size (e, loc) := by
  have h1 : NB.size (e.fields.2.1.getD k 0) ≤ LNB.size e.fields.2.1 := lsize_getD_le _ _
  have h2 : LNB.size e.fields.2.1 ≤ enodeFieldsBits.size e.fields := by
    show LNB.size _ ≤ (prodBitEncoding NB (prodBitEncoding LNB _)).size e.fields
    rw [prodBitEncoding_size, prodBitEncoding_size]; omega
  rw [lent_size]
  omega

/-- **The size of the items of one node**, from its own size and the sizes of the nodes it reads. -/
theorem legsDyn_size (lens : List ℕ) (acc : List (Option (List Item × List Item))) (e : ENode)
    (loc : Option (List Item × List Item)) :
    OLegsB.size (legsDyn lens acc e loc) ≤
      10 * LEntB.size (e, loc) + (e.refs.map fun a => OLegsB.size (acc.getD a none)).sum + 30 := by
  have hloc : OLegsB.size loc ≤ LEntB.size (e, loc) := by
    rw [lent_size]; omega
  have hpair : ∀ u v : List Item, OLegsB.size (some (u, v)) = 2 * ItemsB.size u + ItemsB.size v + 2 := by
    intro u v; simp [prodBitEncoding_size]; omega
  have happ : ∀ l m : List Item, ItemsB.size (l ++ m) ≤ ItemsB.size l + ItemsB.size m := lsize_append_le itemBits
  have hnone : OLegsB.size none = 1 := rfl
  have h0 := numField_size e 0 loc
  have hn0 := nodeItem_size (e.fields.2.1.getD 0 0) false
  have hn1 := nodeItem_size (e.fields.2.1.getD 0 0) true
  have hpos : ∀ o : Option (List Item × List Item), 1 ≤ OLegsB.size o := by
    intro o; cases o <;> simp
  cases e with
  | juxt a b | mtensor a b | apply b a | mcomp a b =>
      simp only [legsDyn, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rcases hx : acc.getD a none with _ | ⟨x1, x2⟩ <;> rcases hy : acc.getD b none with _ | ⟨y1, y2⟩ <;>
        simp only [Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, hnone, hpair] <;>
        (try have := happ x1 y1) <;> (try have := happ x2 y2) <;> (try have := hpos (acc.getD a none)) <;>
        (try have := hpos (acc.getD b none)) <;> omega
  | scalar c a =>
      simp only [legsDyn, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  | placeCup p a n =>
      simp only [legsDyn, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rcases hx : acc.getD a none with _ | ⟨x1, x2⟩
      · simp [hnone]
      · simp only [Option.bind_some, hpair]
        cases hc : splitItemsC lens n x2 with
        | none => simp [hnone]
        | some c =>
            have hs := splitItemsC_size hc
            have e1 := happ (c.1 ++ [Item.node p false, Item.node p true]) c.2
            have e2 := happ c.1 [Item.node p false, Item.node p true]
            have e3 : ItemsB.size [Item.node p false, Item.node p true] =
                2 * itemBits.size (Item.node p false) + 2 * itemBits.size (Item.node p true) + 6 := by
              rw [listBitEncoding_size_cons', listBitEncoding_size_cons', lsize_nil]; ring
            simp only [ENode.fields, List.getD_cons_zero] at h0 hn0 hn1
            simp only [Option.map_some, hpair]
            omega
  | rotate a n =>
      simp only [legsDyn, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rcases hx : acc.getD a none with _ | ⟨x1, x2⟩
      · simp [hnone]
      · simp only [Option.bind_some, hpair]
        cases hc : splitItemsC lens n x2 with
        | none => simp [hnone]
        | some c =>
            have hs := splitItemsC_size hc
            have e1 := happ c.2 c.1
            simp only [Option.map_some, hpair]
            omega
  | close a n p =>
      simp only [legsDyn, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rcases hx : acc.getD a none with _ | ⟨x1, x2⟩
      · simp [hnone]
      · simp only [Option.bind_some, hpair]
        cases hc : splitItemsC lens n x2 with
        | none => simp [hnone]
        | some c =>
            simp only [Option.bind_some]
            cases hd : splitItemsC lens (2 * lens.getD p 0) c.2 with
            | none => simp [hnone]
            | some d =>
                have hs := splitItemsC_size hc
                have hs' := splitItemsC_size hd
                have e1 := happ c.1 d.2
                simp only [Option.map_some, hpair]
                omega
  | bend a n =>
      simp only [legsDyn, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rcases hx : acc.getD a none with _ | ⟨x1, x2⟩
      · simp [hnone]
      · simp only [Option.bind_some, hpair]
        cases hc : splitItemsC lens n x1 with
        | none => simp [hnone]
        | some c =>
            have hs := splitItemsC_size hc
            have e1 := happ (dualItems c.1) x2
            have e2 := dualItems_size c.1
            simp only [Option.map_some, hpair]
            omega
  | rotMap tR tL j k =>
      simp only [legsDyn, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rcases hx : acc.getD tR none with _ | ⟨x1, x2⟩
      · simp [hnone]
      rcases hy : acc.getD tL none with _ | ⟨y1, y2⟩
      · simp [hnone]
      rcases hz : acc.getD j none with _ | ⟨z1, z2⟩
      · simp [hnone]
      simp only [Option.bind_some, hpair]
      cases hc1 : splitItemsC lens k z2 with
      | none => simp [hnone]
      | some cJ =>
        simp only [Option.bind_some]
        cases hc2 : splitItemsC lens ((x1.map (itemLen lens)).sum - k) x1 with
        | none => simp [hnone]
        | some cR =>
          simp only [Option.bind_some]
          cases hc3 : splitItemsC lens ((y1.map (itemLen lens)).sum - k) y1 with
          | none => simp [hnone]
          | some cL =>
            simp only [Option.bind_some]
            cases hc4 : splitItemsC lens k y2 with
            | none => simp [hnone]
            | some cLt =>
              simp only [Option.bind_some]
              cases hc5 : splitItemsC lens k x2 with
              | none => simp [hnone]
              | some cRt =>
                have s1 := splitItemsC_size hc1
                have s2 := splitItemsC_size hc2
                have s3 := splitItemsC_size hc3
                have e1 := happ cR.1 cL.1
                have e2 := happ cJ.2 cJ.1
                simp only [Option.map_some, hpair]
                omega
  | _ => simp only [legsDyn]; omega

theorem flatMap_range_getD {α β : Type} (f : α → List β) (d : α) : ∀ l : List α,
    (List.range l.length).flatMap (fun k => f (l.getD k d)) = l.flatMap f
  | [] => rfl
  | x :: l => by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [flatMap_range_getD f d l]

/-- The items of the first `k` nodes. -/
def legsAt (lens : List ℕ) (ens : List (ENode × Option (List Item × List Item))) (k : ℕ) :
    List (Option (List Item × List Item)) := ((ens.take k).foldl legsStep (lens, [])).2

theorem foldl_legsStep_fst (lens : List ℕ) : ∀ (ens : List (ENode × Option (List Item × List Item)))
    (acc : List (Option (List Item × List Item))), (ens.foldl legsStep (lens, acc)).1 = lens
  | [], _ => rfl
  | en :: ens, acc => by rw [List.foldl_cons]; exact foldl_legsStep_fst lens ens _

theorem length_foldl_legsStep (lens : List ℕ) : ∀ (ens : List (ENode × Option (List Item × List Item)))
    (acc : List (Option (List Item × List Item))), (ens.foldl legsStep (lens, acc)).2.length = acc.length + ens.length
  | [], acc => by simp
  | en :: ens, acc => by
      rw [List.foldl_cons]
      show ((ens.foldl legsStep (lens, acc ++ [_])).2).length = _
      rw [length_foldl_legsStep lens ens]; simp; omega

theorem length_legsAt (lens : List ℕ) (ens : List (ENode × Option (List Item × List Item))) (k : ℕ)
    (hk : k ≤ ens.length) : (legsAt lens ens k).length = k := by
  rw [legsAt, length_foldl_legsStep]; simp; omega

theorem legsAt_succ (lens : List ℕ) (ens : List (ENode × Option (List Item × List Item))) (k : ℕ)
    (hk : k < ens.length) :
    legsAt lens ens (k + 1) = legsAt lens ens k ++ [legsDyn lens (legsAt lens ens k) ens[k].1 ens[k].2] := by
  unfold legsAt
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
  have h := foldl_legsStep_fst lens (ens.take k) []
  rw [legsStep]
  congr 2
  rw [h]

theorem legsAt_getD (lens : List ℕ) (ens : List (ENode × Option (List Item × List Item))) :
    ∀ (m k j : ℕ), k ≤ m → m ≤ ens.length → j < k →
      (legsAt lens ens m).getD j none = (legsAt lens ens k).getD j none
  | m, k, j, hkm, hm, hj => by
      induction m with
      | zero => omega
      | succ m ih =>
          by_cases hk : k = m + 1
          · subst hk; rfl
          · rw [legsAt_succ lens ens m (by omega),
              List.getD_append _ _ _ _ (by rw [length_legsAt lens ens m (by omega)]; omega)]
            exact ih (by omega) (by omega)

theorem lacc_size (acc : List (Option (List Item × List Item))) :
    LAccB.size acc = 2 * ((acc.map fun o => OLegsB.size o + 1).sum + 1) := by
  induction acc with
  | nil => rw [lsize_nil]; simp
  | cons o acc ih => rw [listBitEncoding_size_cons', ih]; simp; ring

theorem lent_list_size (ens : List (ENode × Option (List Item × List Item))) :
    (listBitEncoding LEntB).size ens = 2 * ((ens.map fun o => LEntB.size o + 1).sum + 1) := by
  induction ens with
  | nil => rw [lsize_nil]; simp
  | cons o ens ih => rw [listBitEncoding_size_cons', ih]; simp; ring

/-- **The fold of the items stays polynomial** when every node is read at most once, and only by later nodes. -/
theorem legsFold_bound (lens : List ℕ) (ens : List (ENode × Option (List Item × List Item)))
    (hlin : ∀ j, ((ens.map Prod.fst).flatMap ENode.refs).count j ≤ 1)
    (hback : ∀ k (h : k < ens.length), ∀ a ∈ (ens[k]).1.refs, a < k) :
    ∀ consumed remaining, ens = consumed ++ remaining →
      LStB.size (consumed.foldl legsStep (lens, [])) ≤
        40 * ((prodBitEncoding LStB (listBitEncoding LEntB)).size ((lens, []), ens) + 1) ^ 2 := by
  intro consumed remaining hsplit
  have hm : consumed.length ≤ ens.length := by rw [hsplit]; simp
  have hc : consumed = ens.take consumed.length := by rw [hsplit]; simp
  set n := ens.length
  have hF : (consumed.foldl legsStep (lens, [])) = (lens, legsAt lens ens consumed.length) := by
    have h1 := foldl_legsStep_fst lens consumed []
    rw [legsAt, ← hc]
    exact Prod.ext h1 rfl
  rw [hF]
  set μ : ℕ → ℕ := fun j => OLegsB.size ((legsAt lens ens n).getD j none)
  set L : ℕ → ℕ := fun k => 10 * LEntB.size (ens.getD k (.cup 0, none)) + 30
  set refs : ℕ → List ℕ := fun k => (ens.getD k (.cup 0, none)).1.refs
  have hgetD : ∀ k (hk : k < ens.length), ens.getD k (.cup 0, none) = ens[k] := by
    intro k hk; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hstep : ∀ k < n, μ k ≤ L k + ((refs k).map μ).sum := by
    intro k hk
    have he : (legsAt lens ens n).getD k none = legsDyn lens (legsAt lens ens k) ens[k].1 ens[k].2 := by
      rw [legsAt_getD lens ens n (k + 1) k (by omega) le_rfl (by omega), legsAt_succ lens ens k hk,
        List.getD_append_right _ _ _ _ (by rw [length_legsAt lens ens k (by omega)])]
      simp [length_legsAt lens ens k (by omega)]
    have := legsDyn_size lens (legsAt lens ens k) ens[k].1 ens[k].2
    simp only [Prod.mk.eta] at this
    simp only [μ, L, refs, he, hgetD k hk]
    have hsum : (ens[k].1.refs.map fun a => OLegsB.size ((legsAt lens ens k).getD a none)).sum =
        (ens[k].1.refs.map fun a => OLegsB.size ((legsAt lens ens n).getD a none)).sum := by
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [legsAt_getD lens ens n k a (by omega) le_rfl (hback k hk a ha)]
    omega
  have hlin' : ∀ j, (readBy refs n).count j ≤ 1 := by
    intro j
    have : readBy refs n = (ens.map Prod.fst).flatMap ENode.refs := by
      unfold readBy
      rw [List.flatMap_map]
      exact flatMap_range_getD (fun en => en.1.refs) (.cup 0, none) ens
    rw [this]; exact hlin j
  have hback' : ∀ k < n, ∀ a ∈ refs k, a < k := by
    intro k hk a ha
    simp only [refs, hgetD k hk] at ha
    exact hback k hk a ha
  have hB := linear_size_le μ refs L n hstep hlin' hback'
  obtain ⟨-, hμ⟩ := hB n le_rfl
  set T := (listBitEncoding LEntB).size ens
  have hL : ∑ i ∈ Finset.range n, L i ≤ 15 * T := by
    have : ∑ i ∈ Finset.range n, L i = (ens.map fun o => 10 * LEntB.size o + 30).sum :=
      sum_range_getD (fun o => 10 * LEntB.size o + 30) (.cup 0, none) ens
    rw [this, show T = _ from lent_list_size ens]
    have h3 : (ens.map fun o => 10 * LEntB.size o + 30).sum ≤ 30 * (ens.map fun o => LEntB.size o + 1).sum := by
      rw [← List.sum_map_mul_left]
      apply List.sum_le_sum
      intro o _
      omega
    omega
  have hlen : n ≤ T := by
    rw [show T = _ from lent_list_size ens]
    have := List.length_le_sum_of_one_le (ens.map fun o => LEntB.size o + 1)
      (by intro x hx; obtain ⟨o, -, rfl⟩ := List.mem_map.mp hx; omega)
    simp only [List.length_map] at this
    omega
  have hel : ∀ x ∈ (legsAt lens ens consumed.length).map (fun o => OLegsB.size o + 1), x ≤ 15 * T + 1 := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
    rw [length_legsAt lens ens _ hm] at hj
    have hg : (legsAt lens ens consumed.length)[j] = (legsAt lens ens n).getD j none := by
      rw [legsAt_getD lens ens n consumed.length j hm le_rfl hj,
        List.getD_eq_getElem _ _ (by rw [length_legsAt lens ens _ hm]; exact hj)]
    rw [hg]
    have := hμ j (by omega)
    simp only [μ] at this
    omega
  have hsum := List.sum_le_length_nsmul _ _ hel
  rw [List.length_map, length_legsAt lens ens _ hm, smul_eq_mul] at hsum
  have hmT := le_trans hm hlen
  rw [prodBitEncoding_size, lacc_size, prodBitEncoding_size, prodBitEncoding_size]
  dsimp only
  rw [show (listBitEncoding LEntB).size ens = T from rfl]
  generalize ((legsAt lens ens consumed.length).map fun o => OLegsB.size o + 1).sum = Sm at hsum ⊢
  generalize consumed.length = mm at hsum hmT
  have h1 : Sm ≤ T * (15 * T + 1) := le_trans hsum (Nat.mul_le_mul_right _ hmT)
  generalize LNB.size lens = A
  generalize LAccB.size [] = B
  have hTX : T ≤ 2 * (2 * A + 1 + B) + 1 + T + 1 := by omega
  have hAX : A ≤ 2 * (2 * A + 1 + B) + 1 + T + 1 := by omega
  have hX2 : 2 ≤ 2 * (2 * A + 1 + B) + 1 + T + 1 := by omega
  have hTT : T * (15 * T + 1) ≤ (2 * (2 * A + 1 + B) + 1 + T + 1) * (15 * (2 * (2 * A + 1 + B) + 1 + T + 1) + 1) :=
    Nat.mul_le_mul hTX (by omega)
  generalize 2 * (2 * A + 1 + B) + 1 + T + 1 = X at hTX hTT hAX hX2 ⊢
  have hXX : 2 * X ≤ X * X := Nat.mul_le_mul_right X hX2
  rw [sq]
  nlinarith

/-! ## The program of the expansion -/

/-- The program of a record. -/
abbrev rWs : Program Record WordProgram recordData programBits := programP (Program.identity recordData)

/-- The lengths of the words of the program of a record. -/
abbrev rLens : Program Record (List ℕ) recordData LNB := wordLensProgram.comp rWs

/-- The windows of the words of the program of a record. -/
abbrev rWins (b : ℕ) : Program Record (List WInfo) recordData wIsB := (windowsProgram b).comp rWs

/-- The tree of the fields of a node read with the record. -/
abbrev nTree : Program (ENode × Record) RTree (prodBitEncoding enodeBits recordData) rtreeBits :=
  (optionGetD rtreeBits (.corner 0)).comp ((projectSecond _ _).comp ((projectSecond LNB _).comp
    ((projectSecond LNB _).comp ((projectSecond NB _).comp (enodeFieldsP (entProgram enodeBits))))))

/-- The node of an entry of the enumerated nodes. -/
abbrev mNode : Program ((ℕ × ENode) × Record) ENode (prodBitEncoding (prodBitEncoding NB enodeBits) recordData)
    enodeBits := (projectSecond NB enodeBits).comp (entProgram _)

/-- The address of an entry of the enumerated nodes. -/
abbrev mAddr : Program ((ℕ × ENode) × Record) ℕ (prodBitEncoding (prodBitEncoding NB enodeBits) recordData) NB :=
  (projectFirst NB enodeBits).comp (entProgram _)

/-- The tree of the node of an entry, read with the record. -/
abbrev mTree : Program ((ℕ × ENode) × Record) RTree (prodBitEncoding (prodBitEncoding NB enodeBits) recordData)
    rtreeBits := nTree.comp (mNode.fanout (projectSecond _ recordData))

/-- The node of the content of the plane of a record. -/
def rRoot : Program Record ℕ recordData NB :=
  (projectSecond _ NB).comp ((projectSecond _ _).comp (getDP (natProgram 0) (facesP (Program.identity recordData))
    ([], [], 0)))

theorem rRoot_run (r : Record) : rRoot.run r = r.rootNode := by
  simp only [rRoot, Record.rootNode]
  simp
  cases r.faces <;> rfl

/-- **The nodes below the content of the plane of a record**, marked by one pass from the last node. -/
def rMarks : Program Record (List ℕ) recordData LNB :=
  markFoldP.comp ((singleProgram rRoot).fanout (revProgram (mapWithProgram (enumProgram (exprsP (Program.identity recordData)))
    (mAddr.fanout (refsOfP mNode)))))

theorem mapIdx_refs (l : List ENode) : (l.mapIdx fun k a => (k, a)).map (fun p => (p.1, p.2.refs)) =
    (List.range l.length).map fun k => (k, (l.getD k (.cup 0)).refs) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem rMarks_run (r : Record) : rMarks.run r = marks r.nodeRefs r.exprs.length r.rootNode := by
  simp only [rMarks, Program.comp_run, Program.fanout_run, singleProgram_run, revProgram_run, mapWithProgram_run,
    enumProgram_run, exprsP_run, Program.identity_run, markFoldP_run, entProgram_run, projectFirst_run, refsOfP_run,
    projectSecond_run]
  rw [mapIdx_refs, rRoot_run, ← List.map_reverse, foldl_markStepE]
  rfl

/-- **The items of the nodes below the content of the plane**, by the capped fold; none at the other nodes. -/
def rLegs : Program Record (List (Option (List Item × List Item))) recordData LAccB :=
  (legsFoldP 40 2).comp (rLens.fanout (mapWithProgram (enumProgram (exprsP (Program.identity recordData)))
    (ifProgram (memP mAddr (inProgram rMarks)) (mNode.fanout (locLegsP KP (inProgram rWs) mNode mTree))
      (constant _ LEntB (.cup 0, none)))))

/-- **The templates of the nodes below the content of the plane**; none at the other nodes. -/
def rTemplates (b : ℕ) : Program Record (List (Option (List Seg))) recordData (listBitEncoding TmB) :=
  mapWithProgram (enumProgram (exprsP (Program.identity recordData)))
    (ifProgram (memP mAddr (inProgram rMarks))
      (templateP CP KP legR b |>.comp ((entProgram (prodBitEncoding NB enodeBits)).fanout
        ((inProgram (Program.identity recordData)).fanout ((inProgram (rLegs KP)).fanout ((inProgram rLens).fanout (inProgram (rWins b)))))))
      (constant _ TmB none))

/-- **The tokens of the expansion of a record.** -/
def rTokens (b : ℕ) : Program Record (List CToken) recordData TB :=
  (optionGetD TB []).comp (getDP rRoot ((assembleFoldP 8 2).comp (rTemplates CP KP legR b)) none) |> fun t =>
    ifProgram ((optionIsSome TB).comp (getDP rRoot ((assembleFoldP 8 2).comp (rTemplates CP KP legR b)) none)) t
      (singleProgram (tokOn 3 (portP (emptyAddrP CP rWs) false)))

/-- **The expansion `D⁺` of a record**, as a program on its encoding. -/
def plusP (b : ℕ) : Program Record (CExpr P.R.signature) recordData compressBits :=
  exprOfTokensProgram P.R.signature (rTokens CP KP legR b)

/-! ## The expansion of a record of the run -/

theorem flatMap_count_le {α β : Type} [BEq β] (f g : α → List β) (a : β) : ∀ l : List α,
    (∀ x ∈ l, (f x).count a ≤ (g x).count a) → (l.flatMap f).count a ≤ (l.flatMap g).count a
  | [], _ => le_rfl
  | x :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append]
      have := h x (by simp)
      have := flatMap_count_le f g a l fun y hy => h y (by simp [hy])
      omega

theorem flatMap_ite_filter (p : ℕ → Prop) [DecidablePred p] (f : ℕ → List ℕ) : ∀ l : List ℕ,
    (l.flatMap fun k => if p k then f k else []) = (l.filter fun k => decide (p k)).flatMap f
  | [] => rfl
  | k :: l => by
      rw [List.flatMap_cons, List.filter_cons, flatMap_ite_filter p f l]
      by_cases h : p k <;> simp [h]

theorem foldl_legsStep_snoc (lens : List ℕ) : ∀ (l : List (ENode × Option (List Item × List Item)))
    (acc : List (Option (List Item × List Item))),
    (l.foldl legsStep (lens, acc)).2 = snocFold (fun a en => legsDyn lens a en.1 en.2) acc l
  | [], _ => rfl
  | en :: l, acc => by rw [List.foldl_cons, snocFold_cons]; exact foldl_legsStep_snoc lens l _

theorem foldl_assembleStep_snoc : ∀ (l : List (Option (List Seg))) (acc : List (Option (List CToken))),
    l.foldl assembleStep acc = snocFold (fun a tm => assemble tm (fun j => a.getD j none)) acc l
  | [], _ => rfl
  | tm :: l, acc => by rw [List.foldl_cons, snocFold_cons]; exact foldl_assembleStep_snoc l _

theorem mem_segRefs {tm : Option (List Seg)} {g : Seg} {a : ℕ} (hg : g ∈ tm.getD []) (ha : g = Sum.inr a) :
    a ∈ segRefs tm := by
  cases tm with
  | none => simp at hg
  | some segs =>
      simp only [segRefs]
      exact List.mem_filterMap.mpr ⟨g, hg, by subst ha; rfl⟩

/-- **The program prints the expansion `D⁺` of every record of the run** whose nodes below the content of its plane
are distinct, when `legR` prints its pieces at the legs. -/
theorem plusP_run (r : Record) (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hs : ((Cat.plusFrom r.program (leg r) K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens) :
    (plusP CP KP legR (K.arity + 1)).run r = (Record.plusWithG Cat (leg r) K r).2 := by
  apply exprOfTokensProgram_run
  rw [tokens_plusWithG Cat (leg r) K r hs]
  set b := K.arity + 1
  set n := r.exprs.length with hn
  set mk := marks r.nodeRefs n r.rootNode with hmk
  have hws : rWs.run r = r.program := by simp [rWs]
  have hrefs : ∀ k (hk : k < n), r.nodeRefs k = r.exprs[k].refs := fun k hk => by
    simp only [Record.nodeRefs]; rw [List.getD_eq_getElem _ _ hk]
  have hb : ∀ k, ∀ a ∈ r.nodeRefs k, a < k := by
    intro k a ha
    by_cases hk : k < n
    · rw [hrefs k hk] at ha; exact hinv.exprBackward k hk a ha
    · simp only [Record.nodeRefs] at ha
      rw [List.getD_eq_default _ _ (by omega)] at ha
      simp [ENode.refs] at ha
  have hmarks : rMarks.run r = mk := rMarks_run r
  have hclosed : ∀ k < n, k ∈ mk → ∀ a ∈ r.nodeRefs k, a ∈ mk := fun k hk hm a ha =>
    marks_closed r.nodeRefs hb n [r.rootNode] k hk hm ha
  have hcount := count_marked_refs_le r hb r.rootNode hbelow
  set M : ℕ → Prop := fun k => k < n ∧ k ∈ mk with hM
  have hD : ∀ k, M k → ∀ j ∈ r.nodeRefs k, j < k ∧ M j := fun k hk j hj =>
    ⟨hb k j hj, by have := hb k j hj; omega, hclosed k hk.1 hk.2 j hj⟩
  have hlinM : ∀ j, ((List.range n).flatMap fun k => if k ∈ mk then r.nodeRefs k else []).count j ≤ 1 := by
    intro j; rw [flatMap_ite_filter]; exact hcount j
  -- the items of the marked nodes
  set ens := legsEntries K r.program r.exprs
  set ens' : List (ENode × Option (List Item × List Item)) :=
    r.exprs.mapIdx fun k e => if k ∈ mk then (e, e.legs K r.program fun _ => none) else (.cup 0, none) with hens'
  have hent' : ((r.exprs.mapIdx fun k a => (k, a)).map fun x =>
      (ifProgram (memP mAddr (inProgram rMarks)) (mNode.fanout (locLegsP KP (inProgram rWs) mNode mTree))
        (constant _ LEntB (.cup 0, none))).run (x, r)) = ens' := by
    apply List.ext_getElem
    · simp [ens']
    · intro i h1 h2
      have hi : i < n := by simpa [ens', ← hn] using h2
      simp only [List.getElem_map, List.getElem_mapIdx, ens', ifProgram_run, memP_run, inProgram_run, hmarks, Program.comp_run,
        entProgram_run, projectFirst_run, decide_eq_true_eq]
      split_ifs with hm
      · simp only [Program.fanout_run]
        rw [locLegsP_run KP (inProgram rWs) mNode mTree _]
        · simp [rWs]
        · intro t w he; simp at he; simp [mTree, nTree, he, ENode.fields]
      · simp [hm, constant_run]
  set legs' := (ens'.foldl legsStep (wordLens r.program, [])).2 with hlegs'def
  have hlegs' : (rLegs KP).run r = legs' := by
    unfold rLegs
    simp only [Program.comp_run, Program.fanout_run, mapWithProgram_run, enumProgram_run, exprsP_run, Program.identity_run]
    rw [hent', hws, wordLensProgram_run, legsFoldP_run]
    apply legsFold_bound
    · intro j
      have hmap : (ens'.map Prod.fst).flatMap ENode.refs =
          (List.range n).flatMap fun k => if k ∈ mk then r.nodeRefs k else [] := by
        have : ens'.map Prod.fst = (List.range n).map fun k => if k ∈ mk then r.exprs.getD k (.cup 0) else .cup 0 := by
          apply List.ext_getElem
          · simp [ens', ← hn]
          · intro i h1 h2
            have hi : i < r.exprs.length := by simpa using h2
            simp only [List.getElem_map, List.getElem_mapIdx, ens', List.getElem_range]
            split_ifs <;> simp [List.getElem?_eq_getElem hi]
        rw [this, List.flatMap_map]
        apply List.flatMap_congr
        intro k _
        split_ifs <;> simp [Record.nodeRefs, ENode.refs]
      rw [hmap]; exact hlinM j
    · intro k hk a ha
      have hk' : k < n := by simpa [ens', ← hn] using hk
      simp only [ens', List.getElem_mapIdx] at ha
      split_ifs at ha
      · exact hinv.exprBackward k hk' a ha
      · simp [ENode.refs] at ha
  have hfull : legsFrom K r.program [] r.exprs = (ens.foldl legsStep (wordLens r.program, [])).2 := by
    rw [legsFrom_eq_foldl]
    intro j _ hj
    obtain ⟨src, tgt, h, -⟩ := hinv.typed j (by simpa using hj)
    unfold Record.exprLegs at h
    rw [h]; rfl
  have hagL : ∀ j, M j → legs'.getD j none = r.exprLegs K j := by
    intro j hj
    show _ = (legsFrom K r.program [] r.exprs).getD j none
    rw [hfull, hlegs'def, foldl_legsStep_snoc, foldl_legsStep_snoc]
    apply snocFold_agree _ _ M r.nodeRefs none hD ens' ens [] [] (by simp [ens', ens, legsEntries]) rfl
      (by simp)
    · intro k hk hk' hmk a a' _ _ hag
      simp only [List.length_nil, Nat.zero_add] at hmk hag
      have he : ens'[k] = ens[k] := by simp [ens', ens, legsEntries, hmk.2]
      rw [he]
      apply legsDyn_congr
      intro i hi
      apply hag
      have hk'' : k < n := by simpa [ens, legsEntries] using hk'
      rw [hrefs k hk'']
      simpa [ens, legsEntries] using hi
    · simp only [List.length_nil, Nat.zero_add, ens', List.length_mapIdx]; exact hj.1
    · exact hj
  -- the templates of the marked nodes
  set tmOf := Cat.nodeTemplate r.program (leg r) K (r.exprLegs K)
  set tms' : List (Option (List Seg)) := r.exprs.mapIdx fun k e => if k ∈ mk then tmOf k e else none with htms'def
  have htms' : (rTemplates CP KP legR b).run r = tms' := by
    unfold rTemplates
    simp only [mapWithProgram_run, enumProgram_run, exprsP_run, Program.identity_run]
    apply List.ext_getElem
    · simp [tms']
    · intro i h1 h2
      have hi : i < n := by simpa [tms', ← hn] using h2
      simp only [List.getElem_map, List.getElem_mapIdx, tms', ifProgram_run, memP_run, inProgram_run, hmarks, entProgram_run,
        Program.comp_run, projectFirst_run, decide_eq_true_eq]
      split_ifs with hm
      · simp only [Program.comp_run, Program.fanout_run, entProgram_run, inProgram_run, Program.identity_run, hlegs', hws,
          wordLensProgram_run, windowsProgram_run]
        have hmem : r.exprs[i] ∈ r.exprs := List.getElem_mem _
        have hfix : FixedFits r.program b r.exprs[i] := by
          have := hinv.fixedArity _ hmem
          show FixedFits r.program (K.arity + 1) _
          generalize r.exprs[i] = e at this ⊢
          cases e <;> simp only [FixedFits] at this ⊢ <;> first | trivial | omega
        have := templateP_run CP KP legR leg b (by omega) r legs' i r.exprs[i] hinv.backward hfix hleg
        unfold txOf at this
        rw [this]
        apply nodeTemplate_congr
        intro j hj
        rw [← hrefs i hi] at hj
        exact hagL j (hD i ⟨hi, hm⟩ j hj).2
      · simp [hm, constant_run]
  have hlen' : tms'.length = n := by simp [tms', ← hn]
  have hget' : ∀ k (hk : k < n), tms'.getD k none = if k ∈ mk then tmOf k r.exprs[k] else none := by
    intro k hk
    have hk' : k < r.exprs.length := hk
    simp [tms', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  have hacc' : (assembleFoldP 8 2).run tms' = tms'.foldl assembleStep [] := by
    apply assembleFoldP_run
    apply assembleFold_bound
    · intro j
      refine le_trans ?_ (hlinM j)
      rw [hlen']
      apply flatMap_count_le
      intro k hk
      rw [List.mem_range] at hk
      rw [hget' k hk]
      split_ifs with hm
      · rw [hrefs k hk]
        exact (segRefs_nodeTemplate Cat r.program (leg r) K (r.exprLegs K) k r.exprs[k]).count_le j
      · simp [segRefs]
    · intro k hk a ha
      rw [hlen'] at hk
      rw [hget' k hk] at ha
      split_ifs at ha
      · exact hinv.exprBackward k hk a
          ((segRefs_nodeTemplate Cat r.program (leg r) K (r.exprLegs K) k r.exprs[k]).subset ha)
      · simp [segRefs] at ha
  -- the tokens of the marked nodes
  have hagA : ∀ j, M j → (tms'.foldl assembleStep []).getD j none =
      ((templatesFrom tmOf 0 r.exprs).foldl assembleStep []).getD j none := by
    intro j hj
    rw [foldl_assembleStep_snoc, foldl_assembleStep_snoc]
    apply snocFold_agree _ _ M r.nodeRefs none hD tms' (templatesFrom tmOf 0 r.exprs) [] []
      (by simp [tms', templatesFrom]) rfl (by simp)
    · intro k hk hk' hmk a a' _ _ hag
      simp only [List.length_nil, Nat.zero_add] at hmk hag
      have hkn : k < n := hmk.1
      have e1 : tms'[k] = tmOf k r.exprs[k] := by simp [tms', hmk.2]
      have e2 : (templatesFrom tmOf 0 r.exprs)[k] = tmOf k r.exprs[k] := by simp [templatesFrom]
      rw [e1, e2]
      apply segRefs_subset_assemble
      intro g hg a0 hga
      apply hag
      rw [hrefs k hkn]
      exact (segRefs_nodeTemplate Cat r.program (leg r) K (r.exprLegs K) k r.exprs[k]).subset (mem_segRefs hg hga)
    · simp only [List.length_nil, Nat.zero_add, hlen']; exact hj.1
    · exact hj
  have hR : (tms'.foldl assembleStep []).getD r.rootNode none =
      ((templatesFrom tmOf 0 r.exprs).foldl assembleStep []).getD r.rootNode none := by
    by_cases hr : r.rootNode < n
    · exact hagA _ ⟨hr, root_mem_marks _ _ _⟩
    · rw [List.getD_eq_default _ _ (by rw [length_foldl_assembleStep]; simp [hlen']; omega),
        List.getD_eq_default _ _ (by rw [length_foldl_assembleStep]; simp [templatesFrom]; omega)]
  rw [plusFromT_eq_foldl, ← hR, ← hacc', ← htms']
  unfold rTokens
  simp only [ifProgram_run, Program.comp_run, optionIsSome_run, getDP_run, optionGetD_run]
  simp [rRoot, Record.rootNode, emptyAddrP_run, hws]
  rw [List.head?_eq_getElem?]
  cases ((assembleFoldP 8 2).run ((rTemplates CP KP legR b).run r))[(r.faces[0]?.getD ([], [], 0)).2.2]?.getD none <;>
    simp [idTok]

/-- **The nodes below the content of the plane are distinct** where the record has a face. -/
theorem below_rootNode_nodup (r : Record) (hinv : RunInv K r) (hf : r.faces ≠ []) :
    (r.below (r.exprs.length + 1) r.rootNode).Nodup := by
  have h := hinv.belowSep.1
  obtain ⟨f, fs, hfs⟩ : ∃ f fs, r.faces = f :: fs := by
    cases hc : r.faces with
    | nil => exact absurd hc hf
    | cons f fs => exact ⟨f, fs, rfl⟩
  rw [hfs, List.map_cons, List.flatMap_cons] at h
  simp only [Record.rootNode, hfs, List.headD_cons]
  exact (List.nodup_append.mp h).1

/-- **The program prints the expansion `D⁺` of every record of the run with a face**, when `legR` prints its pieces
at the legs. -/
theorem plusP_run_of_faces (r : Record) (hinv : RunInv K r) (hf : r.faces ≠ [])
    (hs : ((Cat.plusFrom r.program (leg r) K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens) :
    (plusP CP KP legR (K.arity + 1)).run r = (Record.plusWithG Cat (leg r) K r).2 :=
  plusP_run CP KP legR leg r hinv (below_rootNode_nodup r hinv hf) hs hleg

end SymPlGH.Paper.Section14Record
