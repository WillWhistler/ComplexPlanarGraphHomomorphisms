module

public import SymPlGH.Evaluation.Odd.Record.Row.RowOkSegment
public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefsP
public import SymPlGH.Even.Direct.Seed.SeedProgramKit
public import SymPlGH.Even.Direct.Compile.CompileProgramPieceStep

/-!
# The program of the segment of the ok fibres

Lemmas 12.9 and 15.23 (the programs of the record), with the quotient lemma
(Lemma 12.4).

The fibres of labels on earlier definitions are a program of their items (`labelFibreDefsProgram`). The items of the segment
of the ok fibres are a program of the tokens, of the supports and the labels of the keys at a token, and of the values
of the fibres of a key at a token (`okSegItemsProgram`): at every token and key, the support, the label and the codes of the
values passing the test, the code of the last value at the values failing it (`okSegItemsProgram_run`). The transport
tokens are the tokens of tag `2` (`trToksProgram`), a transport token is the entry of the transport tokens at the number of
the transport tokens below it (`trIdxProgram`, `trToks_getElem_trIdx`), so the ok fibre of a value at a key of a transport
token is at the position of the token (`foldRel_okSeg_tok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef foldDefsBits foldDefBits fibreRefBits frameDefBits
  FoldRel)
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.SeedKit (flatMapWith flatMapWith_run mapWith mapWith_run)
open SymPlGH.Record.Direct.CompileProg (BB ifProgram ifProgram_run eqP eqP_run ltP ltP_run)

section Programs

variable {r : ℕ}

/-- The encoding of an item of the fibres of labels: a support, a label and values. -/
abbrev itemBits (r : ℕ) : BitEncoding (ℕ × ℕ × List (Fin r)) :=
  prodBitEncoding NB (prodBitEncoding NB (listBitEncoding (finBitEncoding r)))

/-- The fibre of a value of an item, the support and the label retained. -/
def itemFibreProgram : Program (Fin r × (ℕ × ℕ)) (FoldDef r) (prodBitEncoding (finBitEncoding r) (prodBitEncoding NB NB))
    (foldDefBits r) :=
  (constant _ frameDefBits []).fanout ((optionSome (fibreRefBits r)).comp
    (((projectFirst _ _).comp (projectSecond _ _)).fanout
      (((projectSecond _ _).comp (projectSecond _ _)).fanout (projectFirst _ _))))

/-- The fibres of the values of an item. -/
def itemFibresProgram : Program (ℕ × ℕ × List (Fin r)) (FoldDefs r) (itemBits r) (foldDefsBits r) :=
  (mapFramedList itemFibreProgram).comp ((attachRetainedToFramedList (finBitEncoding r) (prodBitEncoding NB NB)).comp
    (((projectSecond _ _).comp (projectSecond _ _)).fanout
      ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _)))))

/-- Running `itemFibresProgram` lists the fibre of each value of the item. -/
theorem itemFibresProgram_run (it : ℕ × ℕ × List (Fin r)) :
    itemFibresProgram.run it = it.2.2.map fun a => (([] : List FramePiece), some (it.1, it.2.1, a)) := by
  simp only [itemFibresProgram, itemFibreProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, projectFirst_run, projectSecond_run, List.map_map]
  rfl

variable {I : Type} {eI : BitEncoding I}

/-- **The fibres of labels on earlier definitions as a program** of their items. -/
def labelFibreDefsProgram (itemsP : Program I (List (ℕ × ℕ × List (Fin r))) eI (listBitEncoding (itemBits r))) :
    Program I (FoldDefs r) eI (foldDefsBits r) :=
  (flattenFramedList (foldDefBits r)).comp ((mapFramedList itemFibresProgram).comp itemsP)

/-- Running `labelFibreDefsProgram` gives the label fibre definitions of the items. -/
theorem labelFibreDefsProgram_run (itemsP : Program I (List (ℕ × ℕ × List (Fin r))) eI (listBitEncoding (itemBits r)))
    (i : I) : (labelFibreDefsProgram itemsP).run i = labelFibreDefs (itemsP.run i) := by
  simp only [labelFibreDefsProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run, labelFibreDefs,
    List.flatMap_def]
  congr 1
  exact List.map_congr_left fun it _ => itemFibresProgram_run it

/-- The encoding of a key of the segment at a token with the input: the input, the token and the key. -/
abbrev keyInBits (eI : BitEncoding I) : BitEncoding (I × (ℕ × (ℕ × ℕ))) :=
  prodBitEncoding eI (prodBitEncoding NB (prodBitEncoding NB NB))

/-- **The items of the segment of the ok fibres as a program**: at every token of `toksP` and every key of `keys`, the
support `jBP`, the label `ℓP` and the values `valsProgram` of the key at the token. -/
def okSegItemsProgram (toksP : Program I (List ℕ) eI (listBitEncoding NB)) (keys : List (ℕ × ℕ))
    (jBP ℓP : Program (I × (ℕ × (ℕ × ℕ))) ℕ (keyInBits eI) NB)
    (valsProgram : Program (I × (ℕ × (ℕ × ℕ))) (List (Fin r)) (keyInBits eI) (listBitEncoding (finBitEncoding r))) :
    Program I (List (ℕ × ℕ × List (Fin r))) eI (listBitEncoding (itemBits r)) :=
  let keyP : Program (I × (ℕ × (ℕ × ℕ))) (ℕ × ℕ × List (Fin r)) (keyInBits eI) (itemBits r) :=
    jBP.fanout (ℓP.fanout valsProgram)
  let tokP : Program (ℕ × I) (List (ℕ × ℕ × List (Fin r))) (prodBitEncoding NB eI) (listBitEncoding (itemBits r)) :=
    (mapWith (keyP.comp (((projectSecond _ _).comp (projectSecond _ _)).fanout
      (((projectFirst _ _).comp (projectSecond _ _)).fanout (projectFirst _ _))))).comp
      ((constant _ (listBitEncoding (prodBitEncoding NB NB)) keys).fanout (Program.identity _))
  (flatMapWith tokP).comp (toksP.fanout (Program.identity _))

variable (nP : ℕ) (enc : Fin (nP + 1) → Fin r)

/-- **The program of the items of the segment runs the items of the ok fibres** at the tokens of `toksP`, when the
values of a key at a token are the codes of the values passing the test `okv` and the code of the last value at the
others. -/
theorem okSegItemsProgram_run (toksP : Program I (List ℕ) eI (listBitEncoding NB)) (keys : List (ℕ × ℕ))
    (jBP ℓP : Program (I × (ℕ × (ℕ × ℕ))) ℕ (keyInBits eI) NB)
    (valsProgram : Program (I × (ℕ × (ℕ × ℕ))) (List (Fin r)) (keyInBits eI) (listBitEncoding (finBitEncoding r)))
    (okv : I → ℕ → ℕ × ℕ → Fin nP → Bool)
    (hvals : ∀ i t k, valsProgram.run (i, (t, k)) =
      (List.finRange nP).map fun b => if okv i t k b then enc b.castSucc else enc (Fin.last nP)) (i : I) :
    (okSegItemsProgram toksP keys jBP ℓP valsProgram).run i =
      okSegItems (toksP.run i) keys (fun t k => jBP.run (i, (t, k))) (fun t k => ℓP.run (i, (t, k))) nP enc
        (okv i) := by
  simp only [okSegItemsProgram, Program.comp_run, Program.fanout_run, flatMapWith_run, mapWith_run, constant_run,
    Program.identity_run, projectFirst_run, projectSecond_run, okSegItems, okItems, okSegKeys, List.map_flatMap,
    List.map_map]
  refine List.flatMap_congr fun t _ => List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, hvals]

end Programs

section Tokens

/-- In a list of strictly increasing numbers, the entry at the number of the entries below a member is the member. -/
theorem getElem_countLt {l : List ℕ} (hs : l.Pairwise (· < ·)) {t : ℕ} (ht : t ∈ l) :
    ∃ h : (l.filter fun s => decide (s < t)).length < l.length, l[(l.filter fun s => decide (s < t)).length] = t := by
  induction l with
  | nil => exact absurd ht List.not_mem_nil
  | cons a l ih =>
      have hs' := List.pairwise_cons.mp hs
      by_cases hat : a = t
      · subst hat
        have hnil : (l.filter fun s => decide (s < a)) = [] := List.filter_eq_nil_iff.mpr fun s hsl => by
          have := hs'.1 s hsl
          simp only [decide_eq_true_eq]
          omega
        refine ⟨by simp [hnil], ?_⟩
        simp [hnil]
      · have ht' : t ∈ l := (List.mem_cons.mp ht).resolve_left (Ne.symm hat)
        have hlt : a < t := hs'.1 t ht'
        obtain ⟨h, e⟩ := ih hs'.2 ht'
        have hf : ((a :: l).filter fun s => decide (s < t)) = a :: (l.filter fun s => decide (s < t)) := by
          simp [hlt]
        refine ⟨by rw [hf]; simp only [List.length_cons]; omega, ?_⟩
        simp only [hf, List.length_cons, List.getElem_cons_succ]
        exact e

variable {A C : Type} {eA : BitEncoding A} {eC : BitEncoding C}

/-- The entries of a list passing a test with a retained value. -/
def filterWith (pred : Program (A × C) Bool (prodBitEncoding eA eC) BB) :
    Program (List A × C) (List A) (prodBitEncoding (listBitEncoding eA) eC) (listBitEncoding eA) :=
  flatMapWith (ifProgram pred ((singletonFramedList eA).comp (projectFirst _ _)) (constant _ _ []))

/-- Running `filterWith` filters by the predicate at the context. -/
theorem filterWith_run (pred : Program (A × C) Bool (prodBitEncoding eA eC) BB) (l : List A) (c : C) :
    (filterWith pred).run (l, c) = l.filter fun a => pred.run (a, c) := by
  simp only [filterWith, flatMapWith_run, ifProgram_run, Program.comp_run, projectFirst_run, constant_run]
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      by_cases h : pred.run (a, c) = true
      · simp [h, singletonFramedList_run]
      · simp [h]

variable {E A' : Type} {eE : BitEncoding E} {eA' : BitEncoding A'}

/-- **The transport tokens as a program**: the indices of the tokens whose tag is `2`, in order. -/
def trToksProgram (toksP : Program E (List A') eE (listBitEncoding eA'))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) :
    Program E (List ℕ) eE (listBitEncoding NB) :=
  (filterWith (eqP (tagP.comp ((projectSecond _ _).fanout (projectFirst _ _))) (constant _ NB 2))).comp
    (((mapFramedList (projectFirst NB eA')).comp ((enumerateFramedList eA').comp toksP)).fanout (Program.identity _))

/-- Running `trToksProgram` lists the token positions tagged `2`. -/
theorem trToksProgram_run (toksP : Program E (List A') eE (listBitEncoding eA'))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (e : E) :
    (trToksProgram toksP tagP).run e = (List.range (toksP.run e).length).filter fun t => decide (tagP.run (e, t) = 2) := by
  simp only [trToksProgram, Program.comp_run, Program.fanout_run, Program.identity_run, filterWith_run, eqP_run,
    projectFirst_run, projectSecond_run, constant_run, mapFramedList_run, enumerateFramedList_run]
  congr 1
  apply List.ext_getElem <;> simp

/-- **The position of a token among the transport tokens as a program**: the number of transport tokens below it. -/
def trIdxProgram (toksP : Program E (List A') eE (listBitEncoding eA'))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) :
    Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
  (lengthFramedList NB).comp ((filterWith (ltP (projectFirst _ _) (projectSecond _ _))).comp
    (((trToksProgram toksP tagP).comp (projectFirst _ _)).fanout (projectSecond _ _)))

/-- Running `trIdxProgram` counts the tagged positions before `t`. -/
theorem trIdxProgram_run (toksP : Program E (List A') eE (listBitEncoding eA'))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (e : E) (t : ℕ) :
    (trIdxProgram toksP tagP).run (e, t) = (((trToksProgram toksP tagP).run e).filter fun s => decide (s < t)).length := by
  simp only [trIdxProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, filterWith_run,
    ltP_run, lengthFramedList_run]
  rfl

/-- **A transport token is the entry of the transport tokens at its position.** -/
theorem trToks_getElem_trIdx (toksP : Program E (List A') eE (listBitEncoding eA'))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (e : E) {t : ℕ}
    (ht : t ∈ (trToksProgram toksP tagP).run e) :
    ∃ h : (trIdxProgram toksP tagP).run (e, t) < ((trToksProgram toksP tagP).run e).length,
      ((trToksProgram toksP tagP).run e)[(trIdxProgram toksP tagP).run (e, t)] = t := by
  rw [trIdxProgram_run]
  refine getElem_countLt ?_ ht
  rw [trToksProgram_run]
  exact (List.pairwise_lt_range).filter _

variable {n q r : ℕ} (keys : List (ℕ × ℕ)) (jB ℓ : ℕ → ℕ × ℕ → ℕ) (nP : ℕ) (enc : Fin (nP + 1) → Fin r)
  (okv : ℕ → ℕ × ℕ → Fin nP → Bool) (dom : (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r)
  (dir : ℕ → ℕ × ℕ → (Fin n → Fin q) → Fin (nP + 1)) (base : ℕ → (Fin n → Fin q) → Prop)

/-- **The relation of the ok fibre of a value at a key of a transport token**, at the position of the token among the
transport tokens (`trIdxProgram`): the part of the domain where the direction of the key at the token takes the value and
the value passes the test. -/
theorem foldRel_okSeg_tok (toksP : Program E (List A') eE (listBitEncoding eA'))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (e : E) (pre₀ rest : FoldDefs r) {t i : ℕ}
    (ht : t ∈ (trToksProgram toksP tagP).run e) (hi : i < keys.length) (v : Fin nP) (hb : jB t keys[i] < pre₀.length)
    (henc : Function.Injective enc)
    (hlab : ∀ z, dom z → dir t keys[i] z ≠ Fin.last _ → lab (ℓ t keys[i]) z = enc (dir t keys[i] z))
    (hsupp : ∀ z, FoldRel dom base lab
      (pre₀ ++ (labelFibreDefs (okSegItems ((trToksProgram toksP tagP).run e) keys jB ℓ nP enc okv) ++ rest))
      (jB t keys[i]) z ↔ dom z ∧ dir t keys[i] z ≠ Fin.last _) (z : Fin n → Fin q) :
    FoldRel dom base lab
        (pre₀ ++ (labelFibreDefs (okSegItems ((trToksProgram toksP tagP).run e) keys jB ℓ nP enc okv) ++ rest))
        (pre₀.length + ((trIdxProgram toksP tagP).run (e, t) * keys.length + i) * nP + v) z ↔
      dom z ∧ dir t keys[i] z = v.castSucc ∧ okv t keys[i] v = true := by
  obtain ⟨hm, hget⟩ := trToks_getElem_trIdx toksP tagP e ht
  have e' := foldRel_okSeg ((trToksProgram toksP tagP).run e) keys jB ℓ nP enc okv dom lab dir base pre₀ rest hm hi v
    (by rw [hget]; exact hb) henc (by rw [hget]; exact hlab) (by rw [hget]; exact hsupp) z
  rw [hget] at e'
  exact e'

end Tokens

end SymPlGH.Evaluation.Odd.Record
