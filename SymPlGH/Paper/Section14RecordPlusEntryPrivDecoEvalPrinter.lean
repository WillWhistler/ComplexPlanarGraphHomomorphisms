module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoEvalTemplates
public import SymPlGH.Paper.Section14RecordPlusEntrySiteRecord
public import SymPlGH.Paper.Section14RecordPlusEvalIslandPrinter
public import SymPlGH.Paper.Section14RecordPlusDecoRunLegsD

/-!
# The evaluation expression of a record as a program (Section 14.10; Lemma 14.37)

The template of a node of the evaluation expression (`evalTemplate`) is computed by a program from the context of the
node (`evalTemplateP`): the tokens of the island core at a detached tree (`islandTP`), the tokens of a fixed tensor
read at its outputs at a fixed tensor (`evalFixedTP`, its legs, its coupon and the selection of its target letters),
and the template of `D⁺` at every other node (`templateP`). The templates of the nodes below the content of the plane
assemble to the tokens of the evaluation expression (`rEvalToks_run`), read back as the expression (`evalP`,
`evalP_run`).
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
open SymPlGH.Evaluation.Odd.Record (CouponSignature)
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC
  WInfo winfo WIB wIsB windowsOf windowsOf_getD windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run
  enumProgram enumProgram_run lengthProgram lengthProgram_run wordLens wordLensProgram wordLensProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  isNatProgram isNatProgram_run)

/-! ## The tokens of a fixed tensor read at its outputs -/

section Fixed

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The tokens of a fixed tensor read at its outputs**: the pieces at the legs of its source, its coupon, the
selection of the letters of its target, and the two composites. -/
def evalFixedT (lt : ℕ → Letter → List CToken) (e0 k : ℕ) (u : Word) (zs : List ℕ) : List CToken :=
  readsAtT lt e0 0 u ++ (0, k, (0, false), (0, false)) ::
    ((6, 0, (0, false), (0, false)) :: zs.map (fun z => (7, z, (0, false), (0, false))) ++ [compTok, compTok])

theorem tokens_evalFixed (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (ws : WordProgram) (i t : ℕ)
    (s g : List ℕ) :
    (evalFixed Cat leg ws i t s g).map CExpr.tokens =
      (Cat.fixed t (legWord ws s) (legWord ws g)).map fun k =>
        evalFixedT (fun o a => (leg i 0 o a).tokens) (Cat.emptyAddr ws) k.val (Cat.flatW (legWord ws s))
          ((Cat.flatW (legWord ws g)).map fun a => (P.X.letterOf a).val) := by
  unfold evalFixed
  cases Cat.fixed t (legWord ws s) (legWord ws g) with
  | none => rfl
  | some k =>
      simp only [Option.map_some, Option.some.injEq]
      simp [CExpr.tokens, tokens_readsAt, evalFixedT, List.map_map, Function.comp_def]

variable {Cat} (CP : Cat.Programs) {Y : Type} {eY : BitEncoding Y}
  (ws : Program Y WordProgram eY programBits) (b : ℕ) (wins : Program Y (List WInfo) eY wIsB)
  (iP : Program Y ℕ eY NB) (e : Program Y ENode eY enodeBits)
  (legT : Program ((ℕ × (ℕ × (ℕ × Letter))) × Y) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) eY) TB)

/-- The token of a selected letter. -/
def letterTokP {Z : Type} {eZ : BitEncoding Z} : Program (Letter × Z) CToken (prodBitEncoding PB eZ) ctokenBits :=
  (constant _ NB 7).fanout ((CP.letterOf.comp (projectFirst PB eZ)).fanout (constant _ _ ((0, false), (0, false))))

@[simp] theorem letterTokP_run {Z : Type} {eZ : BitEncoding Z} (a : Letter) (z : Z) :
    (letterTokP (Cat := Cat) CP (eZ := eZ)).run (a, z) = (7, (P.X.letterOf a).val, (0, false), (0, false)) := by
  simp [letterTokP, constant_run, CP.letterOf_run]

/-- **The tokens of a fixed tensor read at its outputs**, as a program on its coupon and its context. -/
def evalFixedToksP (u v : Program Y Word eY WB) : Program (ℕ × Y) (List CToken) (prodBitEncoding NB eY) TB :=
  appP (readsAtTP CP (inProgram ws) ((legAtP iP legT (Program.identity eY) (natProgram 0)).comp
      ((projectFirst (prodBitEncoding NB PB) _).fanout ((projectSecond NB eY).comp
        (projectSecond (prodBitEncoding NB PB) _)))) (natProgram 0) (inProgram u))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP ((constant _ NB 0).fanout ((entProgram NB).fanout (constant _ _ ((0, false), (0, false)))))
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (constant _ ctokenBits (6, 0, (0, false), (0, false)))
        (appP (mapWithProgram (inProgram v) (letterTokP CP)) (constant _ TB [compTok, compTok]))))

@[simp] theorem evalFixedToksP_run (u v : Program Y Word eY WB) (k : ℕ) (y : Y) :
    (evalFixedToksP CP ws iP legT u v).run (k, y) =
      evalFixedT (fun o a => legT.run ((iP.run y, (0, (o, a))), y)) (Cat.emptyAddr (ws.run y)) k (u.run y)
        ((v.run y).map fun a => (P.X.letterOf a).val) := by
  simp [evalFixedToksP, evalFixedT, constant_run, natProgram_run, List.map_map, Function.comp_def]

/-- **The template of a fixed tensor read at its outputs**, its words cut after `b` letters. -/
def evalFixedTP : Program Y (Option (List Seg)) eY TmB :=
  obindProgram (CP.fixed.comp ((numP e 0).fanout ((legWordWP b wins (srcNodesP e)).fanout (legWordWP b wins (tgtNodesP e)))))
    0 (litTP (evalFixedToksP CP ws iP legT (flatWP CP (legWordWP b wins (srcNodesP e)))
      (flatWP CP (legWordWP b wins (tgtNodesP e)))))

variable (legOf : Y → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem evalFixedTP_run (y : Y) (hleg : ∀ i j o a, legT.run ((i, (j, (o, a))), y) = (legOf y i j o a).tokens)
    (hw : wins.run y = windowsOf b (ws.run y)) (t : ℕ) (sl gl : List ℕ)
    (he : e.run y = .fixed t sl gl ∨ e.run y = .fixedMap t sl gl)
    (hs : (legWord (ws.run y) sl).length ≤ b) (hg : (legWord (ws.run y) gl).length ≤ b) :
    (evalFixedTP CP ws b wins iP e legT).run y =
      (evalFixed Cat (legOf y) (ws.run y) (iP.run y) t sl gl).map fun x => [Sum.inl x.tokens] := by
  have hwU := legWordWP_run b wins (fun z => ws.run z) (srcNodesP e) y hw
  have hwV := legWordWP_run b wins (fun z => ws.run z) (tgtNodesP e) y hw
  have hfs : (e.run y).fields.2.2.1 = sl ∧ (e.run y).fields.2.2.2.1 = gl ∧ (e.run y).fields.2.1.getD 0 0 = t := by
    rcases he with he | he <;> simp [he, ENode.fields]
  have h2 : (evalFixed Cat (legOf y) (ws.run y) (iP.run y) t sl gl).map (fun x => ([Sum.inl x.tokens] : List Seg)) =
      ((evalFixed Cat (legOf y) (ws.run y) (iP.run y) t sl gl).map CExpr.tokens).map
        (fun tk => ([Sum.inl tk] : List Seg)) := by
    rw [Option.map_map]; rfl
  have hU : (legWordWP b wins (srcNodesP e)).run y = legWord (ws.run y) sl := by
    rw [hwU]
    simp only [srcNodesP, Program.comp_run, enodeFieldsP_run, projectFirst_run, projectSecond_run]
    rw [hfs.1]
    exact legWordW_eq b _ _ hs
  have hV : (legWordWP b wins (tgtNodesP e)).run y = legWord (ws.run y) gl := by
    rw [hwV]
    simp only [tgtNodesP, Program.comp_run, enodeFieldsP_run, projectFirst_run, projectSecond_run]
    rw [hfs.2.1]
    exact legWordW_eq b _ _ hg
  have hnum : (numP e 0).run y = t := by rw [numP_run]; exact hfs.2.2
  rw [h2, tokens_evalFixed]
  simp only [evalFixedTP, obindProgram_run, Program.comp_run, Program.fanout_run, CP.fixed_run, hnum, hU, hV]
  cases Cat.fixed t (legWord (ws.run y) sl) (legWord (ws.run y) gl) with
  | none => rfl
  | some k =>
      simp only [Option.map_some, Option.bind_some, litTP, someSegsP, singleProgram_run, segInlP_run, Program.comp_run,
        optionSome_run, evalFixedToksP_run, flatWP_run, hU, hV, legAtP_run, hleg, Program.identity_run, natProgram_run]

end Fixed

/-! ## The template of a node -/

section Node

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)}
  (EP : Ev.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB) (dLP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (clP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB) (b : ℕ)

/-- **The template of a node of the evaluation expression**, as a program (`evalTemplate`): the tokens of the island
core at a detached tree, of a fixed tensor read at its outputs at a fixed tensor, the template of `D⁺` elsewhere. -/
def evalTemplateP : Program TX (Option (List Seg)) TXB TmB :=
  ifProgram (isNatProgram (enodeTagP xE) 10) (obindProgram (islandTP CP EP KP dZP dLP clP legR) [] (litTP (entProgram TB))) <|
  ifProgram (isNatProgram (enodeTagP xE) 0) (evalFixedTP CP xWs b xWins xI xE (xLeg legR)) <|
  ifProgram (isNatProgram (enodeTagP xE) 8) (evalFixedTP CP xWs b xWins xI xE (xLeg legR)) (templateP CP KP legR b)

variable (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The program of the template of a node of the evaluation expression computes the template**, when the pieces at
the legs are printed, the words of the fixed tensors fit the windows, and the closure labels and the listed readouts
of the island cores are read. -/
theorem evalTemplateP_run (hb1 : 1 ≤ b) (r : Record) (legsL : List (Option (List Item × List Item))) (i : ℕ)
    (e : ENode) (hback : Backward r.program) (hfix : FixedFits r.program b e)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r)
    (hR : ∀ t w, e = .detached t w → IslandReads (Cat := Cat) (Ev := Ev) (K := K) dZP dLP clP r.program t w) :
    (evalTemplateP CP EP KP dZP dLP clP legR b).run (txOf b r legsL i e) =
      evalTemplate Cat Ev K (leg r) r (fun j => legsL.getD j none) i e := by
  have hE : xE.run (txOf b r legsL i e) = e := by simp [xE, txOf]
  have hws : xWs.run (txOf b r legsL i e) = r.program := by simp [xWs, xR, txOf]
  have hR' : xR.run (txOf b r legsL i e) = r := by simp [xR, txOf]
  have hI : xI.run (txOf b r legsL i e) = i := by simp [xI, txOf]
  have hl : ∀ i' j' o' a', (xLeg legR).run ((i', (j', (o', a'))), txOf b r legsL i e) =
      (leg (xR.run (txOf b r legsL i e)) i' j' o' a').tokens :=
    fun i' j' o' a' => xLeg_run legR leg _ (by simpa [xR, txOf] using hleg) i' j' o' a'
  have hw : xWins.run (txOf b r legsL i e) = windowsOf b (xWs.run (txOf b r legsL i e)) := by
    rw [hws]; simp [xWins, txOf]
  have htmp := templateP_run CP KP legR leg b hb1 r legsL i e hback hfix hleg
  have htag : ∀ k : ℕ, (isNatProgram (enodeTagP xE) k).run (txOf b r legsL i e) = decide (e.fields.1 = k) := by
    intro k
    simp [isNatProgram_run, enodeTagP, Program.comp_run, enodeFieldsP_run, hE, projectFirst_run, txOf] <;> congr
  rw [evalTemplateP, ifProgram_run, ifProgram_run, ifProgram_run, htag, htag, htag]
  cases e
  case detached t w =>
    have hisl := islandTP_run CP EP KP dZP dLP clP legR b leg r legsL i t w hleg hZ (hR t w rfl)
    simp only [ENode.fields, decide_true, ↓reduceIte, obindProgram_run, hisl, evalTemplate]
    cases evalIsland Cat Ev K (leg r) r i t w <;> simp [litTP, someSegsP, singleProgram_run, segInlP_run,
      Program.comp_run, optionSome_run, entProgram_run]
  case fixed t sl gl =>
    have hb := evalFixedTP_run CP xWs b xWins xI xE (xLeg legR) (fun x => leg (xR.run x))
      (txOf b r legsL i (.fixed t sl gl)) hl hw t sl gl (Or.inl hE)
      (by rw [hws]; simp only [FixedFits] at hfix; omega) (by rw [hws]; simp only [FixedFits] at hfix; omega)
    simp only [ENode.fields, evalTemplate, hb, hws, hR', hI]
    simp
  case fixedMap t sl gl =>
    have hb := evalFixedTP_run CP xWs b xWins xI xE (xLeg legR) (fun x => leg (xR.run x))
      (txOf b r legsL i (.fixedMap t sl gl)) hl hw t sl gl (Or.inr hE)
      (by rw [hws]; simp only [FixedFits] at hfix; omega) (by rw [hws]; simp only [FixedFits] at hfix; omega)
    simp only [ENode.fields, evalTemplate, hb, hws, hR', hI]
    simp
  all_goals
    simp only [ENode.fields, evalTemplate]
    simpa using htmp

end Node

/-! ## The evaluation expression of a record -/

section Record

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)}
  (EP : Ev.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB) (dLP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (clP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB) (b : ℕ)

/-- **The templates of the evaluations of the nodes below the content of the plane**; none at the other nodes. -/
def rEvalTemplates : Program Record (List (Option (List Seg))) recordData (listBitEncoding TmB) :=
  mapWithProgram (enumProgram (exprsP (Program.identity recordData)))
    (ifProgram (memP mAddr (inProgram rMarks)) ((evalTemplateP CP EP KP dZP dLP clP legR b).comp (siteCtxP b KP))
      (constant _ TmB none))

/-- **The tokens of the evaluation expression of a record**: those at the node of the content of the plane, the
identity of the empty word where it has none. -/
def rEvalToks : Program Record (List CToken) recordData TB :=
  (optionGetD TB []).comp (getDP rRoot ((assembleFoldP 8 2).comp (rEvalTemplates CP EP KP dZP dLP clP legR b)) none)
    |> fun t => ifProgram ((optionIsSome TB).comp (getDP rRoot ((assembleFoldP 8 2).comp
      (rEvalTemplates CP EP KP dZP dLP clP legR b)) none)) t (singleProgram (tokOn 3 (portP (emptyAddrP CP rWs) false)))

/-- **The evaluation expression of a record**, as a program on its encoding. -/
def evalP : Program Record (CExpr P.R.signature) recordData compressBits :=
  exprOfTokensProgram P.R.signature (rEvalToks CP EP KP dZP dLP clP legR b)

variable (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The program reads the tokens of the templates at the root** of every record of the run whose nodes below the
content of its plane are distinct, when `legR` prints its pieces at the legs and the closure labels and the listed
readouts of the island cores are read. -/
theorem rEvalToks_run (r : Record) (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r)
    (hR : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w →
      IslandReads (Cat := Cat) (Ev := Ev) (K := K) dZP dLP clP r.program t w) :
    (getDP rRoot ((assembleFoldP 8 2).comp (rEvalTemplates CP EP KP dZP dLP clP legR (K.arity + 1))) none).run r =
      (plusFromT (evalTemplate Cat Ev K (leg r) r (r.exprLegs K)) 0 [] r.exprs).getD r.rootNode none := by
  set b := K.arity + 1
  set n := r.exprs.length with hn
  set mk := marks r.nodeRefs n r.rootNode with hmk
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
  have hws : rWs.run r = r.program := by simp [rWs]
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
  set tmOf := evalTemplate Cat Ev K (leg r) r (r.exprLegs K)
  set tms' : List (Option (List Seg)) := r.exprs.mapIdx fun k e => if k ∈ mk then tmOf k e else none with htms'def
  have htms' : (rEvalTemplates CP EP KP dZP dLP clP legR b).run r = tms' := by
    unfold rEvalTemplates
    simp only [mapWithProgram_run, enumProgram_run, exprsP_run, Program.identity_run]
    apply List.ext_getElem
    · simp [tms']
    · intro i h1 h2
      have hi : i < n := by simpa [tms', ← hn] using h2
      simp only [List.getElem_map, List.getElem_mapIdx, tms', ifProgram_run, memP_run, inProgram_run, hmarks, entProgram_run,
        Program.comp_run, projectFirst_run, decide_eq_true_eq]
      split_ifs with hm
      · rw [siteCtxP_run, hlegs']
        have hmem : r.exprs[i] ∈ r.exprs := List.getElem_mem _
        have hfix : FixedFits r.program b r.exprs[i] := by
          have := hinv.fixedArity _ hmem
          show FixedFits r.program (K.arity + 1) _
          generalize r.exprs[i] = e at this ⊢
          cases e <;> simp only [FixedFits] at this ⊢ <;> first | trivial | omega
        rw [evalTemplateP_run CP EP KP dZP dLP clP legR b leg (by omega) r legs' i r.exprs[i] hinv.backward hfix hleg
          hZ (fun t w he => hR i t w (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact he))]
        apply evalTemplate_congr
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
        exact (segRefs_evalTemplate Cat Ev K (leg r) r (r.exprLegs K) k r.exprs[k]).count_le j
      · simp [segRefs]
    · intro k hk a ha
      rw [hlen'] at hk
      rw [hget' k hk] at ha
      split_ifs at ha
      · exact hinv.exprBackward k hk a
          ((segRefs_evalTemplate Cat Ev K (leg r) r (r.exprLegs K) k r.exprs[k]).subset ha)
      · simp [segRefs] at ha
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
      exact (segRefs_evalTemplate Cat Ev K (leg r) r (r.exprLegs K) k r.exprs[k]).subset (mem_segRefs hg hga)
    · simp only [List.length_nil, Nat.zero_add, hlen']; exact hj.1
    · exact hj
  have hR : (tms'.foldl assembleStep []).getD r.rootNode none =
      ((templatesFrom tmOf 0 r.exprs).foldl assembleStep []).getD r.rootNode none := by
    by_cases hr : r.rootNode < n
    · exact hagA _ ⟨hr, root_mem_marks _ _ _⟩
    · rw [List.getD_eq_default _ _ (by rw [length_foldl_assembleStep]; simp [hlen']; omega),
        List.getD_eq_default _ _ (by rw [length_foldl_assembleStep]; simp [templatesFrom]; omega)]
  rw [plusFromT_eq_foldl, ← hR, ← hacc', ← htms']
  simp only [getDP_run, Program.comp_run, rRoot_run]


/-- **The program prints the evaluation expression of every record of the run** whose nodes below the content of its
plane are distinct and whose content of the plane has an evaluation, when `legR` prints its pieces at the legs and
the closure labels and the listed readouts of the island cores are read. -/
theorem evalP_run (r : Record) (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hs : ((evalFrom Cat Ev K (leg r) r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r)
    (hR : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w →
      IslandReads (Cat := Cat) (Ev := Ev) (K := K) dZP dLP clP r.program t w) :
    (evalP CP EP KP dZP dLP clP legR (K.arity + 1)).run r = (Record.evalWithG Cat Ev K (leg r) r).2 := by
  apply exprOfTokensProgram_run
  rw [tokens_evalWithG Cat Ev K (leg r) r hs]
  have h := rEvalToks_run CP EP KP dZP dLP clP legR leg r hinv hbelow hleg hZ hR
  unfold rEvalToks
  simp only [ifProgram_run, Program.comp_run, optionIsSome_run, optionGetD_run, h]
  cases (plusFromT (evalTemplate Cat Ev K (leg r) r (r.exprLegs K)) 0 [] r.exprs).getD r.rootNode none <;>
    simp [singleProgram_run, tokOn_run, emptyAddrP_run, rWs, idTok]

end Record

/-! ## With readers at the starts of the runs -/

section Runs

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)}
  (EP : Ev.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB) (dLP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (clP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) (lofP : Program Letter ℕ PB NB)

/-- **The evaluation expression with readers at the starts of the runs**, as a program. -/
def evalRunsP : Program Record (CExpr P.R.signature) recordData compressBits :=
  evalP CP EP KP dZP dLP clP (legDP Cat K CP KP lofP K.arity) (K.arity + 1)

/-- **The program prints the evaluation expression with readers at the starts of the runs** (`Record.evalWith` at
`Record.runStarts`) at every record of the run with a face whose content of the plane has an evaluation, when the
closure labels and the listed readouts of the island cores are read. -/
theorem evalRunsP_run (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) (r : Record) (hinv : RunInv K r)
    (hf : r.faces ≠ [])
    (hs : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r)
    (hR : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w →
      IslandReads (Cat := Cat) (Ev := Ev) (K := K) dZP dLP clP r.program t w) :
    (evalRunsP CP EP KP dZP dLP clP lofP).run r = (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2 :=
  evalP_run CP EP KP dZP dLP clP (legDP Cat K CP KP lofP K.arity)
    (fun r => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r hinv
    (below_rootNode_nodup r hinv hf) hs
    (fun i j o a => legDP_run Cat K CP KP lofP K.arity hlof r i j o a hinv.fixedArity) hZ hR

end Runs

end SymPlGH.Paper.Section14Record
