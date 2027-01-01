module

public import SymPlGH.Paper.Section14RecordPlusEvalIslandWordsP

/-!
# The tokens of the island core of a detached node as a program (Section 14.10)

At a detached node of a record the program `islandTP` prints the tokens of its evaluation (`evalIsland`): the identity
of the empty word beside the readers of the bank wire composed with the island core, whose tokens are the closure and
the unit around the pass over the pieces of the nodes of its tree (`islandBody_tokens`). The ports of the island core
are its addresses after the evaluation program before the node (`dBaseP`), at the port lists of its tree
(`dListsP`). The labels of the closures are read at the bank wires and the labels and strings of the listed readouts
at the listed readouts (`IslandReads`); then `islandTP_run`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record (CouponSignature)
open SymPlGH.Record.Direct.CompileProg (TB RB PB tableB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run takeP takeP_run
  lengthProgram lengthProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run revProgram revProgram_run crossSeqAddrProgram crossSeqAddrProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  isNatProgram isNatProgram_run optMapProgram optMapProgram_run)

/-! ## The congruences -/

theorem toG_congr (word : ℕ → Word) {lab lab' : ℕ → ℕ} {Zw Zw' : ℕ → Word} :
    ∀ g : GPTree, (∀ k ∈ g.decs, lab k = lab' k ∧ Zw k = Zw' k) → g.toG word lab Zw = g.toG word lab' Zw'
  | .unit, _ => rfl
  | .prod a b, h => by
      simp only [GPTree.toG]
      rw [toG_congr word a fun k hk => h k (by simp [GPTree.decs, hk]),
        toG_congr word b fun k hk => h k (by simp [GPTree.decs, hk])]
  | .strip y c, h => by
      simp only [GPTree.toG]
      rw [toG_congr word c fun k hk => h k (by simpa [GPTree.decs] using hk)]
  | .dec k, h => by
      obtain ⟨h1, h2⟩ := h k (by simp [GPTree.decs])
      simp only [GPTree.toG, h1, h2]

/-! ## The tokens of a listed readout -/

section Leaf

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S)

/-- The tokens of the leaf of a listed readout from the tokens `D` of its decoder. -/
def decLeafT (D : List CToken) (aV : ℕ × Bool) (a : ℕ) (wpk wpk1 empty : ℕ × Bool) (labDl : ℕ) : List CToken :=
  [idTok aV] ++ (((D ++ [idTok aV] ++ [tensTok]) ++ ([idTok wpk] ++ ([capTok aV] ++ [idTok empty] ++ [tensTok]) ++
    [tensTok]) ++ [compTok]) ++ [idTok (a, false)] ++ [tensTok]) ++ [tensTok] ++ [(2, labDl, wpk1, wpk)] ++ [compTok]

theorem tokens_decLeaf (d : Fin S.coupons) (Z : Word) (k : ℕ) :
    (decLeaf I d Z k).tokens = decLeafT (decoderExpr d I.a).tokens I.aV I.a (I.wp k) (I.wp (k + 1)) I.empty
      (I.labDl Z) := by
  simp [decLeaf, decLeafT, CExpr.tokens]

/-- The tokens of the decoder of a coupon, around the identity of the port `a`: the selection of its inputs, then its
occurrence and the selection of its outputs but the last. -/
def decoderT (selIn mid : List CToken) (a : ℕ) : List CToken :=
  selIn ++ (mid ++ [idTok (a, false), tensTok, compTok]) ++ [compTok]

theorem tokens_decoderExpr (d : Fin S.coupons) (a : ℕ) :
    (decoderExpr d a).tokens = decoderT (CExpr.select (S := S) (S.input d)).tokens
      ((CExpr.occ (S := S) d).tokens ++ (CExpr.select (S := S) (S.output d).dropLast).tokens) a := by
  simp [decoderExpr, decoderT, CExpr.tokens]

/-- **The table of the decoders of a signature**: the number of every coupon with the tokens of the selection of its
inputs, and of its occurrence and the selection of its outputs but the last. -/
def decoderTable (S : CouponSignature n) : List (ℕ × (List CToken × List CToken)) :=
  (List.finRange S.coupons).map fun d => (d.val, ((CExpr.select (S := S) (S.input d)).tokens,
    (CExpr.occ (S := S) d).tokens ++ (CExpr.select (S := S) (S.output d).dropLast).tokens))

theorem decoderTable_lookup (d : Fin S.coupons) :
    ((decoderTable S).flatMap fun p => if p.1 = d.val then [p.2] else []).getD 0 ([], []) =
      ((CExpr.select (S := S) (S.input d)).tokens,
        (CExpr.occ (S := S) d).tokens ++ (CExpr.select (S := S) (S.output d).dropLast).tokens) := by
  unfold decoderTable
  rw [List.flatMap_map]
  have : ((List.finRange S.coupons).flatMap fun e : Fin S.coupons =>
      if e.val = d.val then [((CExpr.select (S := S) (S.input e)).tokens,
        (CExpr.occ (S := S) e).tokens ++ (CExpr.select (S := S) (S.output e).dropLast).tokens)] else []) =
      [((CExpr.select (S := S) (S.input d)).tokens,
        (CExpr.occ (S := S) d).tokens ++ (CExpr.select (S := S) (S.output d).dropLast).tokens)] := by
    rw [List.flatMap_eq_foldl]
    have hf : ∀ (l : List (Fin S.coupons)) (acc : List (List CToken × List CToken)), l.Nodup →
        l.foldl (fun acc e => acc ++ if e.val = d.val then [((CExpr.select (S := S) (S.input e)).tokens,
          (CExpr.occ (S := S) e).tokens ++ (CExpr.select (S := S) (S.output e).dropLast).tokens)] else []) acc =
        acc ++ if d ∈ l then [((CExpr.select (S := S) (S.input d)).tokens,
          (CExpr.occ (S := S) d).tokens ++ (CExpr.select (S := S) (S.output d).dropLast).tokens)] else [] := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons e l ih =>
          intro acc hnd
          rw [List.foldl_cons, ih _ (List.nodup_cons.mp hnd).2]
          by_cases he : e = d
          · subst he
            have hn : e ∉ l := (List.nodup_cons.mp hnd).1
            simp [hn]
          · have hv : e.val ≠ d.val := fun h => he (Fin.ext h)
            simp [hv, Ne.symm he]
    rw [hf _ [] (List.nodup_finRange _)]
    simp
  rw [this]
  rfl

theorem decoderTable_lookupP {Z : Type} {eZ : BitEncoding Z} (key : Program Z ℕ eZ NB) (z : Z) (d : Fin S.coupons)
    (h : key.run z = d.val) :
    (tableLookupP (eB := prodBitEncoding TB TB) (decoderTable S) ([], []) key).run z =
      ((CExpr.select (S := S) (S.input d)).tokens,
        (CExpr.occ (S := S) d).tokens ++ (CExpr.select (S := S) (S.output d).dropLast).tokens) := by
  rw [tableLookupP_run, h]
  exact decoderTable_lookup d

end Leaf

/-! ## Lists of tokens -/

section Small

variable {Z : Type} {eZ : BitEncoding Z}

/-- A token with the tag `2` of a table. -/
def tableTokP (l : Program Z ℕ eZ NB) (a b : Program Z (ℕ × Bool) eZ PB) : Program Z CToken eZ ctokenBits :=
  (constant eZ NB 2).fanout (l.fanout (a.fanout b))

@[simp] theorem tableTokP_run (l : Program Z ℕ eZ NB) (a b : Program Z (ℕ × Bool) eZ PB) (z : Z) :
    (tableTokP l a b).run z = (2, l.run z, a.run z, b.run z) := by
  simp [tableTokP, constant_run]

/-- A list of tokens from programs of its tokens. -/
def tokListProgram : List (Program Z CToken eZ ctokenBits) → Program Z (List CToken) eZ TB
  | [] => constant eZ TB []
  | t :: ts => consP t (tokListProgram ts)

@[simp] theorem tokListProgram_run : ∀ (ts : List (Program Z CToken eZ ctokenBits)) (z : Z),
    (tokListProgram ts).run z = ts.map fun t => t.run z
  | [], _ => by simp [tokListProgram, constant_run]
  | t :: ts, z => by simp [tokListProgram, tokListProgram_run ts z]

/-- A fixed token. -/
abbrev fixTokP (t : CToken) : Program Z CToken eZ ctokenBits := constant eZ ctokenBits t

end Small

/-! ## The tokens of a listed readout as a program -/

section LeafProg

/-- The data of the tokens of a listed readout: the tokens of the selection of the inputs of its decoder and of its
occurrence with the selection of its outputs, the ports of the dual strand and of the strand, its two written words
and the empty word, and the label of the leaf. -/
abbrev DLIn := List CToken × List CToken × (ℕ × Bool) × ℕ × (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) × ℕ
abbrev DLInB : BitEncoding DLIn :=
  prodBitEncoding TB (prodBitEncoding TB (prodBitEncoding PB (prodBitEncoding NB (prodBitEncoding PB
    (prodBitEncoding PB (prodBitEncoding PB NB))))))

/-- **The tokens of a listed readout** from its data, as a program. -/
def decLeafProg : Program DLIn (List CToken) DLInB TB :=
  let sel : Program DLIn (List CToken) DLInB TB := projectFirst TB _
  let mid : Program DLIn (List CToken) DLInB TB := (projectFirst TB _).comp (projectSecond TB _)
  let r2 := (projectSecond TB _).comp (projectSecond TB _)
  let aV : Program DLIn (ℕ × Bool) DLInB PB := (projectFirst PB _).comp r2
  let r3 := (projectSecond PB _).comp r2
  let a : Program DLIn ℕ DLInB NB := (projectFirst NB _).comp r3
  let r4 := (projectSecond NB _).comp r3
  let wpk : Program DLIn (ℕ × Bool) DLInB PB := (projectFirst PB _).comp r4
  let r5 := (projectSecond PB _).comp r4
  let wpk1 : Program DLIn (ℕ × Bool) DLInB PB := (projectFirst PB _).comp r5
  let r6 := (projectSecond PB _).comp r5
  let em : Program DLIn (ℕ × Bool) DLInB PB := (projectFirst PB NB).comp r6
  let lab : Program DLIn ℕ DLInB NB := (projectSecond PB NB).comp r6
  let aF : Program DLIn (ℕ × Bool) DLInB PB := portP a false
  let D := appP (appP sel mid) (tokListProgram [tokOn 3 aF, fixTokP tensTok, fixTokP compTok, fixTokP compTok])
  appP (tokListProgram [tokOn 3 aV]) (appP D (tokListProgram [tokOn 3 aV, fixTokP tensTok, tokOn 3 wpk, tokOn 5 aV, tokOn 3 em,
    fixTokP tensTok, fixTokP tensTok, fixTokP compTok, tokOn 3 aF, fixTokP tensTok, fixTokP tensTok,
    tableTokP lab wpk1 wpk, fixTokP compTok]))

theorem decLeafProg_run (selIn mid : List CToken) (aV : ℕ × Bool) (a : ℕ) (wpk wpk1 em : ℕ × Bool) (lab : ℕ) :
    decLeafProg.run (selIn, mid, aV, a, wpk, wpk1, em, lab) =
      decLeafT (decoderT selIn mid a) aV a wpk wpk1 em lab := by
  simp [decLeafProg, decLeafT, decoderT, appP_run, constant_run, tokOn_run]

end LeafProg

/-! ## The island core as a program -/

theorem islandPortsAt_congr {n : ℕ} {S : CouponSignature n} (leafP : Letter → ℕ × Bool) (A : Letter)
    {Zw Zw' : ℕ → Word} (m : ℕ) (g : GPTree) (h : ∀ k ∈ g.decs, Zw k = Zw' k) (empty : ℕ × Bool)
    (labCl labCu labDp labSl labDl : ℕ) (dec : ℕ → Option (Fin S.coupons)) :
    islandPortsAt leafP A Zw m g empty labCl labCu labDp labSl labDl dec =
      islandPortsAt leafP A Zw' m g empty labCl labCu labDp labSl labDl dec := by
  unfold islandPortsAt islandAddr
  rw [islandPortLists_congr leafP A Zw g h]

section Prog

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)}
  (EP : Ev.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB) (dLP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (clP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)

/-- The address of the word `k` of the island core of a detached node. -/
def dAddrP {Z : Type} {eZ : BitEncoding Z} (x : Program Z TX eZ TXB) (k : Program Z ℕ eZ NB) : Program Z ℕ eZ NB :=
  crossSeqAddrProgram.comp (k.fanout ((((dBaseP CP EP KP dZP).comp x).fanout ((dListsP CP EP KP dZP).comp x)).fanout
    (constant eZ tableB [])))

theorem dAddrP_run {Z : Type} {eZ : BitEncoding Z} (x : Program Z TX eZ TXB) (k : Program Z ℕ eZ NB) (z : Z) :
    (dAddrP CP EP KP dZP x k).run z =
      crossSeqAddress id ((dBaseP CP EP KP dZP).run (x.run z)) ((dListsP CP EP KP dZP).run (x.run z)) (k.run z) := by
  simp only [dAddrP, Program.comp_run, Program.fanout_run, constant_run, crossSeqAddrProgram_run]
  exact crossSeqAddress_addr _ _ _ _ _

/-- **The ports of the island core of a detached node** read off the programs at the node. -/
def dPorts (x : TX) : IslandPorts P.R.signature :=
  islandPortsAt (Ev.leafP (xWs.run x)) (Cat.colourLetter ((dSideP CP KP).run x) false)
    (fun k => dZP.run ((dSideP CP KP).run x, k)) ((dBaseP CP EP KP dZP).run x) ((dTreeP CP EP KP).run x)
    (Cat.emptyAddr (xWs.run x), false) (clP.run ((dSideP CP KP).run x, ((dMP KP).run x).1))
    (Ev.labCu ((dSideP CP KP).run x)) (Ev.labDp ((dSideP CP KP).run x)) (Ev.labSl ((dSideP CP KP).run x))
    (Ev.labDl ((dSideP CP KP).run x)) (Ev.decs ((dSideP CP KP).run x))

/-- The input of the program of a piece: the node and the index of its first written word, at the node of the
record. -/
abbrev PIn := ((ℕ × (ℕ × Bool)) × ℕ) × TX
abbrev pInB : BitEncoding PIn := prodBitEncoding (prodBitEncoding (prodBitEncoding NB PB) NB) TXB

/-- **The piece of a node of the tree of a detached node**, as a program (`islandPiece`). -/
def islPieceP : Program PIn IPiece pInB ipieceBits :=
  let x : Program PIn TX pInB TXB := projectSecond _ TXB
  let it : Program PIn (ℕ × (ℕ × Bool)) pInB (prodBitEncoding NB PB) :=
    (projectFirst (prodBitEncoding NB PB) NB).comp (projectFirst _ TXB)
  let k : Program PIn ℕ pInB NB := (projectSecond (prodBitEncoding NB PB) NB).comp (projectFirst _ TXB)
  let tg : Program PIn ℕ pInB NB := (projectFirst NB PB).comp it
  let yv : Program PIn (ℕ × Bool) pInB PB := (projectSecond NB PB).comp it
  let sd : Program PIn Bool pInB BB := (dSideP CP KP).comp x
  let port (j : Program PIn ℕ pInB NB) : Program PIn (ℕ × Bool) pInB PB := portP (dAddrP CP EP KP dZP x j) false
  let x' : Program (ℕ × PIn) TX (prodBitEncoding NB pInB) TXB := x.comp (projectSecond NB pInB)
  let k' : Program (ℕ × PIn) ℕ (prodBitEncoding NB pInB) NB := k.comp (projectSecond NB pInB)
  let tbl : Program (ℕ × PIn) (List CToken × List CToken) (prodBitEncoding NB pInB) (prodBitEncoding TB TB) :=
    tableLookupP (decoderTable P.R.signature) ([], []) (projectFirst NB pInB)
  let A' : Program (ℕ × PIn) Letter (prodBitEncoding NB pInB) PB := (dColP CP KP).comp x'
  let ws' : Program (ℕ × PIn) WordProgram (prodBitEncoding NB pInB) programBits := xWs.comp x'
  let wp' (j : Program (ℕ × PIn) ℕ (prodBitEncoding NB pInB) NB) : Program (ℕ × PIn) (ℕ × Bool) _ PB :=
    portP (dAddrP CP EP KP dZP x' (addP (natProgram 3) j)) false
  let tup : Program (ℕ × PIn) DLIn (prodBitEncoding NB pInB) DLInB :=
    ((projectFirst TB TB).comp tbl).fanout (((projectSecond TB TB).comp tbl).fanout
      ((leafOfP EP ws' (islDualLetterP A')).fanout (((projectFirst NB BB).comp (leafOfP EP ws' A')).fanout
        ((wp' k').fanout ((wp' (addP k' (natProgram 1))).fanout ((portP (emptyAddrP CP ws') false).fanout
          (EP.labDl.comp (sd.comp (projectSecond NB pInB)))))))))
  let leaf : Program PIn (Option (List CToken)) pInB OTB :=
    obindProgram (EP.decs.comp (sd.fanout (dLP.comp (sd.fanout ((projectFirst NB BB).comp yv))))) 0
      ((optionSome TB).comp (decLeafProg.comp tup))
  let mk (t : ℕ) (pre post : Program PIn (List CToken) pInB TB) (lf : Program PIn (Option (List CToken)) pInB OTB) :
      Program PIn IPiece pInB ipieceBits := (constant pInB NB t).fanout (pre.fanout (post.fanout lf))
  ifProgram (isNatProgram tg 1) (mk 1 (tokListProgram [tableTokP (EP.labDp.comp sd) (port (natProgram 1)) (port (natProgram 2))])
    (tokListProgram [fixTokP tensTok, fixTokP compTok]) (constant pInB OTB none)) <|
  ifProgram (isNatProgram tg 2) (mk 2 (tokListProgram [tableTokP (EP.labSl.comp sd) (port (natProgram 1)) (port (addP (natProgram 3) (addP k (natProgram 2)))),
      tokOn 3 (port (addP (natProgram 3) k))])
    (tokListProgram [tokOn 3 (port (addP (natProgram 3) (addP k (natProgram 1)))), fixTokP tensTok, fixTokP tensTok, fixTokP compTok])
    (constant pInB OTB none)) <|
  ifProgram (isNatProgram tg 3) (mk 3 (tokListProgram []) (tokListProgram []) leaf) (constant pInB ipieceBits (0, [], [], none))

theorem islPieceP_run (it : ℕ × (ℕ × Bool)) (k : ℕ) (x : TX) :
    (islPieceP CP EP KP dZP dLP).run ((it, k), x) =
      islandPiece (dPorts CP EP KP dZP clP x) (fun l => dLP.run ((dSideP CP KP).run x, l))
        (fun l => dZP.run ((dSideP CP KP).run x, l)) it k := by
  obtain ⟨tg, y⟩ := it
  unfold islPieceP islandPiece
  by_cases h1 : tg = 1
  · subst h1
    simp [ifProgram_run, isNatProgram_run, tokListProgram_run, dAddrP_run, dPorts, islandPortsAt, islandAddr, dListsP_run, EP.labDp_run,
      constant_run]
  · by_cases h2 : tg = 2
    · subst h2
      simp [ifProgram_run, isNatProgram_run, tokListProgram_run, dAddrP_run, dPorts, islandPortsAt, islandAddr, dListsP_run,
        EP.labSl_run, constant_run, Nat.add_assoc]
    · by_cases h3 : tg = 3
      · subst h3
        simp only [ifProgram_run, isNatProgram_run, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, decide_false,
          decide_true, Bool.false_eq_true, ↓reduceIte, Program.fanout_run, constant_run, tokListProgram_run,
          List.map_nil, obindProgram_run, Program.comp_run, EP.decs_run, projectFirst_run, projectSecond_run]
        simp only [Prod.mk.injEq, true_and]
        cases hd : Ev.decs ((dSideP CP KP).run x) (dLP.run ((dSideP CP KP).run x, y.1)) with
        | none => simp [dPorts, islandPortsAt, hd]
        | some d =>
            rw [Option.map_some, Option.bind_some]
            simp only [Program.comp_run, optionSome_run, Program.fanout_run,
              decoderTable_lookupP (projectFirst NB pInB) (d.val, ((3, y), k), x) d rfl, entProgram_run, projectFirst_run, projectSecond_run, leafOfP_run,
              islDualLetterP_run, portP_run, dAddrP_run, addP_run, natProgram_run, emptyAddrP_run, EP.labDl_run,
              decLeafProg_run, colourP_run]
            simp only [dPorts, islandPortsAt, hd, Option.map_some, islandAddr, dListsP_run, tokens_decLeaf,
              tokens_decoderExpr]
            simp
      · simp [ifProgram_run, isNatProgram_run, h1, h2, h3, constant_run]

/-- The number of written words of a node, as a program. -/
def gpWcP : Program (ℕ × (ℕ × Bool)) ℕ (prodBitEncoding NB PB) NB :=
  ifProgram (isNatProgram (projectFirst NB PB) 2) (natProgram 3) (ifProgram (isNatProgram (projectFirst NB PB) 3) (natProgram 2) (natProgram 0))

@[simp] theorem gpWcP_run (it : ℕ × (ℕ × Bool)) : gpWcP.run it = gpWc it := by
  unfold gpWcP gpWc
  by_cases h2 : it.1 = 2
  · simp [ifProgram_run, isNatProgram_run, h2, natProgram_run]
  · by_cases h3 : it.1 = 3 <;> simp [ifProgram_run, isNatProgram_run, h2, h3, natProgram_run]

/-- The nodes of the tree of a detached node in preorder. -/
def dItemsP : Program TX (List (ℕ × (ℕ × Bool))) TXB (listBitEncoding (prodBitEncoding NB PB)) :=
  (injOutP (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB))) GPTree.items GPTree.items_injective).comp
    (dTreeP CP EP KP)

theorem dItemsP_run (x : TX) : (dItemsP CP EP KP).run x = ((dTreeP CP EP KP).run x).items := rfl

/-- **The nodes of the tree of a detached node with the indices of their first written words**, as a program
(`annotOf`). -/
def dAnnotP : Program TX (List ((ℕ × (ℕ × Bool)) × ℕ)) TXB (listBitEncoding (prodBitEncoding (prodBitEncoding NB PB) NB)) :=
  mapWithProgram (enumProgram (dItemsP CP EP KP))
    (((projectSecond NB (prodBitEncoding NB PB)).comp (entProgram _)).fanout
      (naturalListSum.comp (mapWithProgram (takeP ((projectFirst NB (prodBitEncoding NB PB)).comp (entProgram _))
        (inProgram (dItemsP CP EP KP))) (gpWcP.comp (entProgram _)))))

theorem dAnnotP_run (x : TX) : (dAnnotP CP EP KP).run x = annotOf 0 ((dTreeP CP EP KP).run x).items := by
  rw [annotOf_eq_mapIdx]
  simp only [dAnnotP, mapWithProgram_run, enumProgram_run, Program.fanout_run, Program.comp_run, projectSecond_run, entProgram_run,
    naturalListSum_run, takeP_run, projectFirst_run, inProgram_run, gpWcP_run, dItemsP_run, Nat.zero_add]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp

/-- **The pieces of the nodes of the tree of a detached node, read backwards**, as a program. -/
def dPiecesP : Program TX (List IPiece) TXB (listBitEncoding ipieceBits) :=
  mapWithProgram (revProgram (dAnnotP CP EP KP)) (islPieceP CP EP KP dZP dLP)

/-- **The tokens of the enlarged recursion of a detached node**, as a program. -/
def dBodyP : Program TX (Option (List CToken)) TXB OTB :=
  getDP (natProgram 0) (islPassP.comp ((constant TXB IStB []).fanout (dPiecesP CP EP KP dZP dLP))) none

theorem dBodyP_run (x : TX) :
    (dBodyP CP EP KP dZP dLP).run x =
      (islandBody (dPorts CP EP KP dZP clP x)
        (((dTreeP CP EP KP).run x).toG (Cat.plusProgram (xWs.run x)).word (fun l => dLP.run ((dSideP CP KP).run x, l))
          (fun l => dZP.run ((dSideP CP KP).run x, l))) 0).map CExpr.tokens := by
  rw [islandBody_tokens (dPorts CP EP KP dZP clP x) _ _ _ (fun _ => rfl)]
  simp only [dBodyP, getDP_run, natProgram_run, Program.comp_run, Program.fanout_run, constant_run, islPassP_run,
    dPiecesP, mapWithProgram_run, revProgram_run, dAnnotP_run]
  congr 2
  apply List.map_congr_left
  intro p _
  exact islPieceP_run CP EP KP dZP dLP clP p.1 p.2 x

/-- The port of the word `j` of the island core at a detached node. -/
abbrev dPortP (j : ℕ) : Program TX (ℕ × Bool) TXB PB := portP (dAddrP CP EP KP dZP (Program.identity TXB) (natProgram j)) false

/-- **The tokens of the island core of a detached node**, as a program (`islandCore`). -/
def dCoreP : Program TX (Option (List CToken)) TXB OTB :=
  wrapOptP (dBodyP CP EP KP dZP dLP)
    (tokListProgram [tableTokP (clP.comp ((dSideP CP KP).fanout ((projectFirst NB BB).comp (dMP KP))))
        (EP.bankP.comp (xWs.fanout ((projectFirst NB BB).comp (dMP KP)))) (dPortP CP EP KP dZP 0),
      tableTokP (EP.labCu.comp (dSideP CP KP)) (dPortP CP EP KP dZP 0) (dPortP CP EP KP dZP 1)])
    (tokListProgram [fixTokP compTok, fixTokP compTok])

variable (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB)

/-- **The tokens of the evaluation of a detached node**, as a program (`evalIsland`): the identity of the empty word
beside the readers of the bank wire composed with the island core. -/
def islandTP : Program TX (Option (List CToken)) TXB OTB :=
  ifProgram (isNatProgram (lengthProgram (dSrcP KP)) 1)
    (wrapOptP (dCoreP CP EP KP dZP dLP clP)
      (consP (tokOn 3 (portP (emptyAddrP CP xWs) false))
        (readsAtTP CP xWs (legAtP xI (xLeg legR) (Program.identity TXB) (natProgram 0)) (natProgram 0) (CP.wl.comp (dMP KP))))
      (tokListProgram [fixTokP compTok, fixTokP tensTok]))
    (constant TXB OTB none)

/-- **The reads of the island core of a detached node**: the label of the closure at its bank wire, and the labels and
the strings of its listed readouts. -/
def IslandReads (ws : WordProgram) (t : RTree) (w : ℕ) : Prop :=
  ∀ m, (K.detached t ws w).src = [m] → clP.run (Cat.side m, m.1) = Ev.labCl (Cat.side m) m.1 ∧
    ∀ k ∈ (Ev.gt (Cat.side m) t ws).decs,
      dLP.run (Cat.side m, k) = Ev.decL (Cat.side m) k ∧ dZP.run (Cat.side m, k) = Ev.decZ (Cat.side m) k

/-- **The program prints the evaluation of every detached node** of a record, when `legR` prints the pieces at the
legs and the closure labels, the labels and the strings of the listed readouts are read. -/
theorem islandTP_run (b : ℕ) (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record)
    (legsL : List (Option (List Item × List Item))) (i : ℕ) (t : RTree) (w : ℕ)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r)
    (hR : IslandReads (Cat := Cat) (Ev := Ev) (K := K) dZP dLP clP r.program t w) :
    (islandTP CP EP KP dZP dLP clP legR).run (txOf b r legsL i (.detached t w)) =
      (evalIsland Cat Ev K (leg r) r i t w).map CExpr.tokens := by
  set x := txOf b r legsL i (.detached t w) with hx
  have hT : xTree.run x = t := by simp [x, xTree, txOf, ENode.fields]
  have hW : xWs.run x = r.program := by simp [x, xWs, xR, txOf]
  have hw : (numP xE 0).run x = w := by simp [x, numP_run, xE, txOf, ENode.fields]
  have hS : (dSrcP KP).run x = (K.detached t r.program w).src := by
    show KP.detSrc.run (xTree.run _, (xWs.run _, (numP xE 0).run _)) = _
    rw [hT, hW, hw, KP.detSrc_run]
  unfold islandTP evalIsland evalDetached evalBankWord
  rw [ifProgram_run, isNatProgram_run, lengthProgram_run, hS]
  rcases hm : (K.detached t r.program w).src with _ | ⟨m, _ | ⟨m', rest⟩⟩
  · simp only [hm]; simp [constant_run]
  · simp only [hm, List.length_singleton, decide_true, ↓reduceIte, Option.bind_some]
    obtain ⟨hcl, hdz⟩ := hR m hm
    have hM : (dMP KP).run x = m := by rw [dMP, getDP_run, hS, hm]; rfl
    have hSd : (dSideP CP KP).run x = Cat.side m := by rw [dSideP, Program.comp_run, hM, CP.side_run]
    have hTr : (dTreeP CP EP KP).run x = Ev.gt (Cat.side m) t r.program := by
      show EP.gt.run ((dSideP CP KP).run _, (xTree.run _, xWs.run _)) = _
      rw [hSd, hT, hW, EP.gt_run]
    have hI : dPorts CP EP KP dZP clP x =
        islandPortsAt (Ev.leafP r.program) (Cat.colourLetter (Cat.side m) false) (Ev.decZ (Cat.side m))
          (evalBase Cat Ev K r i) (Ev.gt (Cat.side m) t r.program) (Cat.emptyAddr r.program, false)
          (Ev.labCl (Cat.side m) m.1) (Ev.labCu (Cat.side m)) (Ev.labDp (Cat.side m)) (Ev.labSl (Cat.side m))
          (Ev.labDl (Cat.side m)) (Ev.decs (Cat.side m)) := by
      unfold dPorts
      rw [hSd, hTr, hW, hM, hcl, dBaseP_run CP EP KP dZP b r legsL i _ hZ]
      exact islandPortsAt_congr _ _ _ _ (fun k hk => (hdz k hk).2) _ _ _ _ _ _ _
    have hG : (Ev.gt (Cat.side m) t r.program).toG (Cat.plusProgram r.program).word
        (fun l => dLP.run (Cat.side m, l)) (fun l => dZP.run (Cat.side m, l)) =
        (Ev.gt (Cat.side m) t r.program).toG (Cat.plusProgram r.program).word (Ev.decL (Cat.side m))
          (Ev.decZ (Cat.side m)) := toG_congr _ _ fun k hk => hdz k hk
    have hB := dBodyP_run CP EP KP dZP dLP clP x
    rw [hI, hSd, hTr, hW, hG] at hB
    unfold islandCore
    simp only [wrapOptP_run, dCoreP, hB, Option.map_map]
    congr 1
    funext e
    have hR' : (readsAtTP CP xWs (legAtP xI (xLeg legR) (Program.identity TXB) (natProgram 0)) (natProgram 0)
        (CP.wl.comp (dMP KP))).run x = (Cat.readsAt r.program (leg r i 0) 0 (Cat.wl m)).tokens := by
      rw [readsAtTP_run, tokens_readsAt, hW]
      congr 1
      · funext o a
        rw [legAtP_run]
        simp only [Program.identity_run, natProgram_run]
        rw [xLeg_run legR leg x (by simpa [xR, x, txOf] using hleg)]
        simp [xR, xI, x, txOf]
      · simp [Program.comp_run, hM, CP.wl_run, natProgram_run]
    simp only [Function.comp_apply, consP_run, tokOn_run, portP_run, emptyAddrP_run, hW, hR', tokListProgram_run,
      List.map_cons, List.map_nil, tableTokP_run, Program.comp_run, Program.fanout_run, hSd, hM, projectFirst_run,
      EP.bankP_run, EP.labCu_run, dPortP, dAddrP_run, Program.identity_run, natProgram_run, CExpr.tokens]
    rw [← hI]
    simp [dPorts, islandPortsAt, islandAddr, dListsP_run, hSd, hTr, hW, hM]
  · simp only [hm]; simp [constant_run]

end Prog

end SymPlGH.Paper.Section14Record
