module

public import SymPlGH.Paper.Section14PlusC1ArrCanonMachine
public import SymPlGH.Paper.Section14PlusC1ArrBody

/-!
# The shortened code of the arrangement of the body of a disc (C1), as a program (proof of Lemma 14.36)

The token read by the machine of `ArrValC` is printed from the token, the windows and the word program: the first
string spelled and cut, and the permutations of the strings read off the table of the permutations of the oriented
words (`arrFTokCP`). The machine read from right to left over the tokens of a body prints the items of the
arrangement of the body with its fronts shortened, cut at bounded words (`arrItemsPC_run`). The tokens of the body of
the disc number `t` of the family are found for a construction (C1) with or without a local tensor in its port
(`c1BodyToksAP_run`), so the shortened code of every such body is printed (`c1ArrItemsPC_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (WInfo wIsB windowsOf PB RB oWB BB NB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run)

attribute [local instance] Classical.propDecidable

variable {n N Dn : ℕ} {H : Type} [Group H] [Fintype H] [DecidableEq H] (σ : Fin n → H)
  {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (letterP : Program Letter ℕ PB natBitEncoding)
  (permP : Bool → Program (WordProgram × List SItem) H (prodBitEncoding programBits (listBitEncoding PB))
    (finTypeBits H))

/-! ## The token read by the machine -/

/-- The token and the windows of a token with the windows and the word program. -/
abbrev arrTWP : Program (DTok P × (List WInfo × WordProgram)) (DTok P × List WInfo)
    (prodBitEncoding (dtokBits P) (prodBitEncoding wIsB programBits)) (prodBitEncoding (dtokBits P) wIsB) :=
  (projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _))

/-- The permutation of the string `i` of a token (of its dual where `d`), as a program. -/
def arrPermP (d : Bool) (i : ℕ) : Program (DTok P × (List WInfo × WordProgram)) H
    (prodBitEncoding (dtokBits P) (prodBitEncoding wIsB programBits)) (finTypeBits H) :=
  (permP d).comp (((projectSecond _ _).comp (projectSecond _ _)).fanout ((arrStrSP i).comp arrTWP))

variable (n N H) in
/-- The encoding of the tokens read by the machine. -/
abbrev arrFTokCBits : BitEncoding (ArrFTokC n N H) :=
  prodBitEncoding (finBitEncoding 13) (prodBitEncoding (arrBWBits n N) (prodBitEncoding (finTypeBits H)
    (prodBitEncoding (finTypeBits H) (prodBitEncoding (finTypeBits H) (finTypeBits H)))))

variable (n N) in
/-- **The token read by the machine**, as a program of the token, the windows and the word program. -/
def arrFTokCP : Program (DTok P × (List WInfo × WordProgram)) (ArrFTokC n N H)
    (prodBitEncoding (dtokBits P) (prodBitEncoding wIsB programBits)) (arrFTokCBits n N H) :=
  (arrTagP.comp arrTWP).fanout (((arrStrP n N letterP 0).comp arrTWP).fanout ((arrPermP permP false 0).fanout
    ((arrPermP permP false 1).fanout ((arrPermP permP true 1).fanout (arrPermP permP false 3)))))

theorem arrFTokCP_run (lo : Letter → Fin n) (hlo : ∀ a, letterP.run a = (lo a).val)
    (hperm : ∀ d ws' s, (permP d).run (ws', s) =
      wordPerm σ ((if d then WordNode.dualWord (s.flatMap (portWordAt ws')) else s.flatMap (portWordAt ws')).map lo))
    (t : DTok P) :
    (arrFTokCP n N letterP permP).run (t, (windowsOf N (Cat.plusProgram ws), Cat.plusProgram ws)) =
      arrFTokC (N := N) σ Cat ws lo t := by
  have hs : (arrStrP n N letterP 0).run (t, windowsOf N (Cat.plusProgram ws)) = arrStr Cat ws lo t 0 := by
    simp only [arrStrP, Program.comp_run, Program.fanout_run, projectSecond_run, arrStrSP_run, spellBWP_spell,
      arrLetCutP_run letterP lo hlo, arrStr]
  have hp : ∀ i, (arrPermP permP false i).run (t, (windowsOf N (Cat.plusProgram ws), Cat.plusProgram ws)) =
      arrPerm σ Cat ws lo t i := by
    intro i
    simp only [arrPermP, Program.comp_run, Program.fanout_run, projectSecond_run, projectFirst_run, arrStrSP_run,
      hperm, arrPerm, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hd : (arrPermP permP true 1).run (t, (windowsOf N (Cat.plusProgram ws), Cat.plusProgram ws)) =
      arrDualPerm σ Cat ws lo t 1 := by
    simp only [arrPermP, Program.comp_run, Program.fanout_run, projectSecond_run, projectFirst_run, arrStrSP_run,
      hperm, arrDualPerm, ↓reduceIte, dualStr_eq]
    rfl
  simp only [arrFTokCP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, arrTagP_run, hs,
    hp, hd, arrFTokC]

/-! ## The machine over the tokens of a body -/

variable {I : Type} {eI : BitEncoding I} (toks : Program I (List (DTok P)) eI (dtoksBits P))
  (wins : Program I (List WInfo) eI wIsB) (wsP : Program I WordProgram eI programBits)

variable (n N Dn) in
/-- **The top letter of the stack of the machine** read from right to left over the tokens. -/
def arrTopPC : Program I (ArrValC n N Dn H) eI (stkBits (α := ArrValC n N Dn H)) :=
  let fts : Program I (List (ArrFTokC n N H)) eI (listBitEncoding (arrFTokCBits n N H)) :=
    (reverseFramedList (arrFTokCBits n N H)).comp ((mapFramedList (arrFTokCP n N letterP permP)).comp
      ((attachRetainedToFramedList (dtokBits P) (prodBitEncoding wIsB programBits)).comp
        (toks.fanout (wins.fanout wsP))))
  let st := (finStackP (arrFTokCBits n N H) (arrDfltC n N Dn H) (arrDeltaC n N Dn H σ)).comp
    ((constant eI (listBitEncoding (stkBits (α := ArrValC n N Dn H))) []).fanout fts)
  (selectFramedListGetD (stkBits (α := ArrValC n N Dn H)) (arrDfltC n N Dn H)).comp ((constant eI NB 0).fanout st)

theorem arrTopPC_run (lo : Letter → Fin n) (hlo : ∀ a, letterP.run a = (lo a).val)
    (hperm : ∀ d ws' s, (permP d).run (ws', s) =
      wordPerm σ ((if d then WordNode.dualWord (s.flatMap (portWordAt ws')) else s.flatMap (portWordAt ws')).map lo))
    (x : I) (hw : wins.run x = windowsOf N (Cat.plusProgram ws)) (hws : wsP.run x = Cat.plusProgram ws) :
    (arrTopPC n N Dn σ letterP permP toks wins wsP).run x =
      (((toks.run x).map (arrFTokC (N := N) σ Cat ws lo)).reverse.foldl (arrStepC n N Dn H σ) []).getD 0
        (arrDfltC n N Dn H) := by
  simp only [arrTopPC, Program.comp_run, Program.fanout_run, constant_run, selectFramedListGetD_run, finStackP_run,
    reverseFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, List.map_map, hw, hws,
    List.getD_eq_getElem?_getD]
  have hm : (toks.run x).map ((arrFTokCP n N letterP permP).run ∘
      fun e => (e, (windowsOf N (Cat.plusProgram ws), Cat.plusProgram ws))) =
      (toks.run x).map (arrFTokC σ Cat ws lo) :=
    List.map_congr_left fun t _ => arrFTokCP_run σ Cat ws letterP permP lo hlo hperm t
  rw [hm]

variable (n N Dn) in
/-- **The cut items of the arrangement of a body with its fronts shortened**, as a program. -/
def arrItemsPC : Program I (ArrBItems n N Dn) eI (arrItemsBits n N Dn) :=
  (ofFiniteDomain (stkBits (α := ArrValC n N Dn H)) (arrItemsBits n N Dn) ArrValC.items).comp
    (arrTopPC n N Dn σ letterP permP toks wins wsP)

/-- **The program prints the items of the arrangement of a body with its fronts shortened, cut at bounded words**,
from the tokens of a symbolic body that spells it. -/
theorem arrItemsPC_run (lo : Letter → Fin n) (hlo : ∀ a, letterP.run a = (lo a).val)
    (hperm : ∀ d ws' s, (permP d).run (ws', s) =
      wordPerm σ ((if d then WordNode.dualWord (s.flatMap (portWordAt ws')) else s.flatMap (portWordAt ws')).map lo))
    (x : I) (hw : wins.run x = windowsOf N (Cat.plusProgram ws)) (hws : wsP.run x = Cat.plusProgram ws)
    {bs : SBody P} {b : Body Letter (Section14Composite.Piece P)}
    (hrel : BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) bs b)
    (ht : toks.run x = Body.stoks Cat ws bs) :
    (arrItemsPC n N Dn σ letterP permP toks wins wsP).run x =
      itemsClip (arrCanon σ (arrBodyItems Cat ws lo b, [[]])).1 := by
  simp only [arrItemsPC, Program.comp_run, ofFiniteDomain_run]
  rw [arrTopPC_run σ Cat ws letterP permP toks wins wsP lo hlo hperm x hw hws, ht,
    arrFoldC_body σ Cat ws lo bs b hrel []]
  rfl

/-! ## The tokens of the body of a disc (C1) of the family -/

variable (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (tP : Program I ℕ eI NB)

/-- A token read where the list is empty. -/
def dtokDflt : DTok P := (0, [], none, [], 0)

/-- **The tokens of the body of the disc number `t` of the family**, with or without a local tensor in its port. -/
def c1BodyToksAP : Program I (List (DTok P)) eI (dtoksBits P) :=
  let nd := ndsP toksP tP
  let tag : Program I ℕ eI NB := (projectFirst _ _).comp
    ((selectFramedListGetD (dtokBits P) dtokDflt).comp ((constant eI NB 0).fanout nd))
  ifProgram (lessThan.comp ((constant eI NB 0).fanout tag)) (c1BodyToksP toksP tP)
    ((projectFirst _ _).comp (takeDTreesP (dropP (natProgram 1) nd)))

/-- **The program prints the tokens of the body of the disc number `t` of the family of a disc**, a construction
(C1) with or without a local tensor in its port, from the tokens of a symbolic disc that spells it. -/
theorem c1BodyToksAP_run (x : I) {Δs : SDisc P} {Δ : Disc Letter (Section14Composite.Piece P)}
    (h : DRel Cat ws Δs Δ) (ht : toksP.run x = Disc.stoks Cat ws Δs) {t : ℕ} (htt : tP.run x = t) {p : Word}
    {lam : Option (Term Letter (Section14Composite.Piece P))} {bb : Body Letter (Section14Composite.Piece P)}
    {pos : List Step} (hfam : Δ.family[t]? = some (.local p lam bb, pos)) :
    ∃ bs : SBody P, BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) bs bb ∧
      (c1BodyToksAP toksP tP).run x = Body.stoks Cat ws bs := by
  have hrel := discPrunedFamily_rel (fun _ : SDisc P => false)
    (fun _ : Disc Letter (Section14Composite.Piece P) => false) (fun _ _ _ => rfl) Δs Δ h
  rw [discPrunedFamily_nopr, discPrunedFamily_nopr] at hrel
  have hlen := hrel.length_eq
  have ht' : t < Δ.family.length := (List.getElem?_eq_some_iff.mp hfam).1
  have hts : t < Δs.family.length := by omega
  have hpair := List.forall₂_iff_get.mp hrel |>.2 t hts ht'
  have hget : Δ.family[t] = (.local p lam bb, pos) := (List.getElem?_eq_some_iff.mp hfam).2
  set es := Δs.family[t] with hes
  have hrel1 : DRel Cat ws es.1 (.local p lam bb) := by
    have := hpair.1; simp only [List.get_eq_getElem] at this; rw [hget] at this; exact this
  cases lam with
  | some l =>
      obtain ⟨bs, hbs, hb⟩ := c1BodyToksP_run Cat ws toksP tP x h ht htt hfam
      refine ⟨bs, hbs, ?_⟩
      obtain ⟨ps, ls, bs', hes1⟩ : ∃ ps ls bs, es.1 = .local ps (some ls) bs := by
        rcases hE : es.1 with ⟨ps, _ | ls, bs⟩ | _ | _ | _ | _ <;> rw [hE] at hrel1 <;>
          first | exact ⟨ps, ls, bs, rfl⟩ | exact hrel1.elim
      have hfs : (Δs.family.map Prod.fst)[t]? = some (.local ps (some ls) bs') := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hts]; exact congrArg some hes1
      obtain ⟨rest, hnds⟩ := nds_disc Cat ws Δs [] t _ hfs
      rw [List.append_nil] at hnds
      have htag : (selectFramedListGetD (dtokBits P) dtokDflt).run (0, (ndsP toksP tP).run x) =
          (1, [ps], none, sTermLocals ls, sBodyFrontLen Cat ws bs') := by
        rw [selectFramedListGetD_run, ndsP_run, ht, htt, hnds]
        simp [Disc.stoks]
      simp only [c1BodyToksAP, ifProgram_run, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run,
        htag, lessThan_run]
      simpa using hb
  | none =>
      obtain ⟨ps, bs, hes1⟩ : ∃ ps bs, es.1 = .local ps none bs := by
        rcases hE : es.1 with ⟨ps, _ | ls, bs⟩ | _ | _ | _ | _ <;> rw [hE] at hrel1 <;>
          first | exact ⟨ps, bs, rfl⟩ | exact hrel1.elim
      rw [hes1] at hrel1
      have hfs : (Δs.family.map Prod.fst)[t]? = some (.local ps none bs) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hts]; exact congrArg some hes1
      obtain ⟨rest, hnds⟩ := nds_disc Cat ws Δs [] t _ hfs
      rw [List.append_nil] at hnds
      refine ⟨bs, hrel1.2, ?_⟩
      have htag : (selectFramedListGetD (dtokBits P) dtokDflt).run (0, (ndsP toksP tP).run x) =
          (0, [ps], none, [], sBodyFrontLen Cat ws bs) := by
        rw [selectFramedListGetD_run, ndsP_run, ht, htt, hnds]
        simp [Disc.stoks]
      simp only [c1BodyToksAP, ifProgram_run, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run,
        htag, lessThan_run, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte, takeDTreesP_run,
        dropP_run, natProgram_run, ndsP_run, ht, htt, hnds]
      simp only [Disc.stoks, List.cons_append, List.drop_succ_cons, List.drop_zero]
      rw [takeDTrees_body]
      simp [selectFramedListGetD_run]

/-- **The cut items of the shortened arrangement of the body of the disc number `t` of the family**, with or without
a local tensor in its port. -/
theorem c1ArrItemsPC_run (lo : Letter → Fin n) (hlo : ∀ a, letterP.run a = (lo a).val)
    (hperm : ∀ d ws' s, (permP d).run (ws', s) =
      wordPerm σ ((if d then WordNode.dualWord (s.flatMap (portWordAt ws')) else s.flatMap (portWordAt ws')).map lo))
    (x : I) (hw : wins.run x = windowsOf N (Cat.plusProgram ws)) (hws : wsP.run x = Cat.plusProgram ws)
    {Δs : SDisc P} {Δ : Disc Letter (Section14Composite.Piece P)}
    (h : DRel Cat ws Δs Δ) (ht : toksP.run x = Disc.stoks Cat ws Δs) {t : ℕ} (htt : tP.run x = t) {p : Word}
    {lam : Option (Term Letter (Section14Composite.Piece P))} {bb : Body Letter (Section14Composite.Piece P)}
    {pos : List Step} (hfam : Δ.family[t]? = some (.local p lam bb, pos)) :
    (arrItemsPC n N Dn σ letterP permP (c1BodyToksAP toksP tP) wins wsP).run x =
      itemsClip (arrCanon σ (arrBodyItems Cat ws lo bb, [[]])).1 := by
  obtain ⟨bs, hbs, hb⟩ := c1BodyToksAP_run Cat ws toksP tP x h ht htt hfam
  exact arrItemsPC_run σ Cat ws letterP permP (c1BodyToksAP toksP tP) wins wsP lo hlo hperm x hw hws hbs hb

end SymPlGH.Paper.Section14Record
