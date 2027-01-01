module

public import SymPlGH.Decision.Compile.Bal.Graded.DecComp
public import SymPlGH.Decision.Compile.Bal.Graded.ColShape

/-!
# The checks and the tests of the decoding through the bridges

Section 44 with Section 43 and Theorem 44.4, at a certificate in column form
whose grading part lists bridges. The original problem is that of the layout: its letters are those of the codes of
its words (`origCodes`), its generators the original generators of the layout (`origGens`, the coefficients of the
rows and the images):

* the cut letters of the original letters have input letters (`cutsCovered`);
* the original generators pass their map tests on the letter table (`mapOK`);
* the answer tests of the blocks of the original generators (`genForms`: between the letter lists `gclO` of
  their words, read by their slots) and of the comparisons pass: their memberships are witnessed and their
  identities are further identities (`testB`, `ansTestsAll`);
* at every column of the layout, every decoding entry (`decEntsLay`, on the letter lists of the words of the column
  and of the tested word) has its queries and two decoding slots: further identities `ℓ' = (left factor)` and
  `r' = (right factor)` (`decSlot`), so that the decoded value of an entry is a test of the shape (`decTests`, the
  entry tested at the slots `r'`, `ℓ'` with the identities beside the tested map).

`decOK` is the check, `decTests` the tests; both are computable (`decOK_computable`, `decTests_computable`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Primrec

/-! ### The checks -/

/-- **The original generators of a layout as forms**: each between the letter lists of its words on the letter
table, read by its slot. -/
def genForms (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : List (List ℕ × List ℕ × TM) :=
  (origGens lay).map fun e => (gclO s g e.1, gclO s g e.2.1, LTab.tslot (gclO s g e.1) (gclO s g e.2.1) e.2.2)

/-- **A test as a check**: its memberships are witnessed and its identities are further identities. -/
def testB (s : Shape) (g : GPart) (t : List (List ℕ × List ℕ × List MTok) × List (List MTok × List MTok)) : Bool :=
  t.1.all (witnessed s g) && t.2.all fun e => memE e s.extra

/-- **The answer tests** of the blocks of the original generators and of the comparisons. -/
def ansTestsAll (s : Shape) (g : GPart) (lay : Cols.ColsLayout) :
    List (List (List ℕ × List ℕ × List MTok) × List (List MTok × List MTok)) :=
  (genForms s g lay).flatMap (fun e => blockTestsT (ltabOf s g) g.lets g.wraps g.rules g.fac g.ans g.brg e.1 e.2.1
      e.2.2) ++
    compTestsT (ltabOf s g) g.lets g.wraps g.rules g.fac g.ans g.brg (origCodes lay)

/-- An identity `slot k = ts`. -/
def slotIdOf (ts : List MTok) (e : List MTok × List MTok) : Bool :=
  decide (e.2 = ts) && decide (e.1.length = 1) && decide ((e.1.headD (0, 0, 0)).1 = 0) &&
    decide ((e.1.headD (0, 0, 0)).2.2 = 0)

/-- **The decoding slot of a token list**: the slot `k` of the first identity `k = ts` among the further
identities. -/
def decSlot (s : Shape) (ts : List MTok) : Option ℕ :=
  if s.extra.findIdx (slotIdOf ts) < s.extra.length then
    some ((s.extra.getD (s.extra.findIdx (slotIdOf ts)) default).1.headD (0, 0, 0)).2.1
  else none

/-- **The decoding entries of the columns of a layout** in column form, at its decoding slot and its basis, on the
letter lists of the words of the columns and of the word of the tested literal word. -/
def decEntsLay (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : List DecE :=
  lay.2.1.flatMap fun y => decEnts s g lay.1.2.2.2.1 (gclO s g y.2) (gclO s g lay.toRows.2.2.1) lay.1.2.1 y.1

/-- **The checks of the decoding through the bridges.** -/
def decOK (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : Bool :=
  cutsCovered g.ans g.brg (origCodes lay) && mapOK s g lay && (ansTestsAll s g lay).all (testB s g) &&
    (decEntsLay s g lay).all fun e => queriesPresent s e.1 && (decSlot s e.2.2.1).isSome && (decSlot s e.2.2.2).isSome

/-- **The tests of the decoding entries**: each entry at its two decoding slots, with the identities beside the
tested map. -/
def decTests (s : Shape) (g : GPart) (lay : Cols.ColsLayout) (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) : List TestSpec :=
  (decEntsLay s g lay).map fun e => (e.1, ((decSlot s e.2.2.2).getD 0, (decSlot s e.2.2.1).getD 0), (e.2.1, pairs))

/-! ### The slots -/

/-- If `decSlot` finds slot `k` for a token expression, the identity of slot `k` with that
    expression is among the extra identities of the shape. -/
theorem decSlot_mem {s : Shape} {ts : List MTok} {k : ℕ} (h : decSlot s ts = some k) : ([(0, k, 0)], ts) ∈ s.extra := by
  unfold decSlot at h
  split_ifs at h with hi
  simp only [Option.some.injEq] at h
  have hp := List.findIdx_getElem (w := hi)
  rw [List.getD_eq_getElem _ _ hi] at h
  have hmem := List.getElem_mem hi
  generalize s.extra[s.extra.findIdx (slotIdOf ts)] = e at hp h hmem
  rcases e with ⟨e1, e2⟩
  simp only [slotIdOf, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨rfl, h1⟩, h0⟩, h3⟩ := hp
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h1
  rcases x with ⟨a, b, c⟩
  simp only [List.headD_cons] at h0 h3 h
  subst h0 h3 h
  exact hmem

/-! ### Computability -/

section Comp

variable {α : Type} [Primcodable α]

/-- The arguments of the checks: the shape, the grading part and the layout. -/
abbrev DecL := (Shape × GPart) × Cols.ColsLayout

/-- `gclO` is primitive recursive in its arguments. -/
theorem c_gclO {s : α → Shape} {g : α → GPart} {l : α → List ℕ} (hs : Primrec s) (hg : Primrec g) (hl : Primrec l) :
    Primrec fun a => gclO (s a) (g a) (l a) :=
  gclO_primrec.comp (Primrec.pair (Primrec.pair hs hg) hl)

/-- `genForms` is primitive recursive as a function of the tuple of its arguments. -/
theorem genForms_primrec : Primrec fun x : DecL => genForms x.1.1 x.1.2 x.2 := by
  have h1 : Primrec fun p : DecL × (List ℕ × List ℕ × ℕ) => gclO p.1.1.1 p.1.1.2 p.2.1 :=
    c_gclO (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst)) (fst.comp snd)
  have h2 : Primrec fun p : DecL × (List ℕ × List ℕ × ℕ) => gclO p.1.1.1 p.1.1.2 p.2.2.1 :=
    c_gclO (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst)) (fst.comp (snd.comp snd))
  exact list_map (origGens_primrec.comp snd)
    (Primrec.pair h1 (Primrec.pair h2 (c_tslot h1 h2 (snd.comp (snd.comp snd))))).to₂

/-- `mapOK` is primitive recursive as a function of the tuple of its arguments. -/
theorem mapOK_primrec : Primrec fun x : DecL => mapOK x.1.1 x.1.2 x.2 := by
  have hs : Primrec fun p : DecL × (List ℕ × List ℕ × ℕ) => p.1.1.1 := fst.comp (fst.comp fst)
  have hg : Primrec fun p : DecL × (List ℕ × List ℕ × ℕ) => p.1.1.2 := snd.comp (fst.comp fst)
  have hc : Primrec fun p : DecL × (List ℕ × List ℕ × ℕ) => codesIn p.1.1.1 p.1.1.2 (p.2.1 ++ p.2.2.1) :=
    codesIn_primrec.comp (Primrec.pair (Primrec.pair hs hg) (list_append.comp (fst.comp snd) (fst.comp (snd.comp snd))))
  have hr : Primrec fun p : DecL × (List ℕ × List ℕ × ℕ) =>
      rdIds (ltabOf p.1.1.1 p.1.1.2) (olc p.2.1) (olc p.2.2.1) p.2.2.2 := by
    have h1 := c_ltab hs hg
    have h2 : Primrec fun p : DecL × (List ℕ × List ℕ × ℕ) => olc p.2.1 := olc_primrec.comp (fst.comp snd)
    have h3 : Primrec fun p : DecL × (List ℕ × List ℕ × ℕ) => olc p.2.2.1 :=
      olc_primrec.comp (fst.comp (snd.comp snd))
    have h4 : Primrec fun p : DecL × (List ℕ × List ℕ × ℕ) => p.2.2.2 := snd.comp (snd.comp snd)
    have hq := Primrec.pair h1 (Primrec.pair h2 (Primrec.pair h3 h4))
    have h := pr_rdIds.comp hq
    exact h
  have hm : Primrec fun p : DecL × (List ℕ × List ℕ × ℕ) =>
      (rdIds (ltabOf p.1.1.1 p.1.1.2) (olc p.2.1) (olc p.2.2.1) p.2.2.2).all fun x => memE x p.1.1.1.extra :=
    primrec_all hr (primrec_memE snd (Shape.extra_primrec.comp (fst.comp (fst.comp (fst.comp fst))))).to₂
  have hq : Primrec₂ fun (x : DecL) (e : List ℕ × List ℕ × ℕ) => codesIn x.1.1 x.1.2 (e.1 ++ e.2.1) &&
      (rdIds (ltabOf x.1.1 x.1.2) (olc e.1) (olc e.2.1) e.2.2).all fun y => memE y x.1.1.extra :=
    Primrec.and.comp hc hm
  have h := primrec_all (origGens_primrec.comp snd) hq
  exact h.of_eq fun _ => rfl

/-- `testB` is primitive recursive as a function of the tuple of its arguments. -/
theorem testB_primrec : Primrec fun x : (Shape × GPart) ×
    (List (List ℕ × List ℕ × List MTok) × List (List MTok × List MTok)) => testB x.1.1 x.1.2 x.2 := by
  have h1 : Primrec fun x : (Shape × GPart) × (List (List ℕ × List ℕ × List MTok) × List (List MTok × List MTok)) =>
      x.2.1.all (witnessed x.1.1 x.1.2) :=
    primrec_all (fst.comp snd) (pr_witnessed.comp (Primrec.pair (fst.comp fst) snd)).to₂
  have h2 : Primrec fun x : (Shape × GPart) × (List (List ℕ × List ℕ × List MTok) × List (List MTok × List MTok)) =>
      x.2.2.all fun e => memE e x.1.1.extra :=
    primrec_all (snd.comp snd) (primrec_memE snd (Shape.extra_primrec.comp (fst.comp (fst.comp fst)))).to₂
  exact Primrec.and.comp h1 h2

/-- `ansTestsAll` is primitive recursive as a function of the tuple of its arguments. -/
theorem ansTestsAll_primrec : Primrec fun x : DecL => ansTestsAll x.1.1 x.1.2 x.2 := by
  have hs : Primrec fun x : DecL => x.1.1 := fst.comp fst
  have hg : Primrec fun x : DecL => x.1.2 := snd.comp fst
  have V := c_ltab hs hg
  have lets := GPart.lets_primrec.comp hg
  have W := GPart.wraps_primrec.comp hg
  have rules := GPart.rules_primrec.comp hg
  have fac := GPart.fac_primrec.comp hg
  have ans := GPart.ans_primrec.comp hg
  have brg := GPart.brg_primrec.comp hg
  have hb : Primrec₂ fun (x : DecL) (e : List ℕ × List ℕ × TM) =>
      blockTestsT (ltabOf x.1.1 x.1.2) x.1.2.lets x.1.2.wraps x.1.2.rules x.1.2.fac x.1.2.ans x.1.2.brg e.1 e.2.1
        e.2.2 :=
    (c_blockTestsT (V.comp fst) (lets.comp fst) (W.comp fst) (rules.comp fst) (fac.comp fst) (ans.comp fst)
      (brg.comp fst) (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
  have h1 := list_flatMap genForms_primrec hb
  have h2 := c_compTestsT V lets W rules fac ans brg (origCodes_primrec.comp snd)
  exact list_append.comp h1 h2

/-- The function `slotIdOf` is primitive recursive. -/
theorem slotIdOf_primrec : Primrec₂ slotIdOf := by
  have h2 : Primrec fun x : List MTok × (List MTok × List MTok) => x.2.1 := fst.comp snd
  have hd : Primrec fun x : List MTok × (List MTok × List MTok) => x.2.1.headD ((0, 0, 0) : MTok) := by
    have h := Primrec.option_getD.comp (list_head?.comp h2) (const ((0, 0, 0) : MTok))
    exact h.of_eq fun x => by rw [List.headD_eq_head?_getD]
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.eq.decide.comp (snd.comp snd) fst)
    (Primrec.eq.decide.comp (list_length.comp (fst.comp snd)) (const 1)))
    (Primrec.eq.decide.comp (fst.comp hd) (const 0))) (Primrec.eq.decide.comp (snd.comp (snd.comp hd)) (const 0))).to₂

/-- The function `decSlot` is primitive recursive. -/
theorem decSlot_primrec : Primrec₂ decSlot := by
  have he : Primrec fun x : Shape × List MTok => x.1.extra := Shape.extra_primrec.comp fst
  have hi : Primrec fun x : Shape × List MTok => x.1.extra.findIdx (slotIdOf x.2) :=
    list_findIdx he (slotIdOf_primrec.comp (snd.comp fst) snd).to₂
  have hk : Primrec fun x : Shape × List MTok =>
      ((x.1.extra.getD (x.1.extra.findIdx (slotIdOf x.2)) default).1.headD ((0, 0, 0) : MTok)).2.1 := by
    have hget := (list_getD default).comp he hi
    exact (fst.comp (snd.comp (Primrec.option_getD.comp (list_head?.comp (fst.comp hget)) (const (0, 0, 0))))).of_eq
      fun x => by rw [List.headD_eq_head?_getD]
  exact (Primrec.ite (Primrec.nat_lt.comp hi (list_length.comp he)) (option_some.comp hk) (const none)).to₂

/-- `decEntsLay` is computable as a function of the tuple of its arguments. -/
theorem decEntsLay_computable : Computable fun x : DecL => decEntsLay x.1.1 x.1.2 x.2 := by
  have hy : Computable₂ fun (x : DecL) (y : ℕ × List ℕ) =>
      decEnts x.1.1 x.1.2 x.2.1.2.2.2.1 (gclO x.1.1 x.1.2 y.2) (gclO x.1.1 x.1.2 x.2.toRows.2.2.1) x.2.1.2.1 y.1 := by
    have hs : Primrec fun z : DecL × (ℕ × List ℕ) => z.1.1.1 := fst.comp (fst.comp fst)
    have hg : Primrec fun z : DecL × (ℕ × List ℕ) => z.1.1.2 := snd.comp (fst.comp fst)
    have hA : Primrec fun z : DecL × (ℕ × List ℕ) =>
        (((z.1.1.1, z.1.1.2), (z.1.2.1.2.2.2.1, gclO z.1.1.1 z.1.1.2 z.2.2, gclO z.1.1.1 z.1.1.2 z.1.2.toRows.2.2.1),
          (z.1.2.1.2.1, z.2.1)) : DecArgs) :=
      Primrec.pair (Primrec.pair hs hg)
        (Primrec.pair (Primrec.pair (Cols.cl_bas.comp (snd.comp fst)) (Primrec.pair (c_gclO hs hg
          (snd.comp snd)) (c_gclO hs hg (lay_word.comp (Cols.toRows_primrec.comp (snd.comp fst))))))
          (Primrec.pair (Cols.cl_dec.comp (snd.comp fst)) (fst.comp snd)))
    exact (decEnts_computable.comp hA.to_comp).of_eq fun _ => rfl
  have hl : Computable fun x : DecL => x.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  exact (comp_flatMap hl hy).of_eq fun _ => rfl

/-- `decOK` is computable as a function of the tuple of its arguments. -/
theorem decOK_computable : Computable fun x : DecL => decOK x.1.1 x.1.2 x.2 := by
  have hs : Primrec fun x : DecL => x.1.1 := fst.comp fst
  have hg : Primrec fun x : DecL => x.1.2 := snd.comp fst
  have c1 : Primrec fun x : DecL => cutsCovered x.1.2.ans x.1.2.brg (origCodes x.2) :=
    c_cutsCovered (c_ltab hs hg) (GPart.lets_primrec.comp hg) (GPart.wraps_primrec.comp hg)
      (GPart.rules_primrec.comp hg) (GPart.fac_primrec.comp hg) (GPart.ans_primrec.comp hg)
      (GPart.brg_primrec.comp hg) (origCodes_primrec.comp snd)
  have c2 : Primrec fun x : DecL => (ansTestsAll x.1.1 x.1.2 x.2).all (testB x.1.1 x.1.2) :=
    primrec_all ansTestsAll_primrec (testB_primrec.comp (Primrec.pair (fst.comp fst) snd)).to₂
  have hq : Computable₂ fun (x : DecL) (e : DecE) =>
      queriesPresent x.1.1 e.1 && (decSlot x.1.1 e.2.2.1).isSome && (decSlot x.1.1 e.2.2.2).isSome := by
    have q1 : Computable fun z : DecL × DecE => queriesPresent z.1.1.1 z.2.1 := by
      have hp : Computable fun z : DecL × DecE => ((z.1.1.1, z.2.1) : BlkWArg) :=
        Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) (Computable.fst.comp Computable.snd)
      have h := queriesPresent_computable.comp hp
      exact h
    have q2 : Primrec fun z : DecL × DecE => (decSlot z.1.1.1 z.2.2.2.1).isSome :=
      Primrec.option_isSome.comp (decSlot_primrec.comp (fst.comp (fst.comp fst)) (fst.comp (snd.comp (snd.comp snd))))
    have q3 : Primrec fun z : DecL × DecE => (decSlot z.1.1.1 z.2.2.2.2).isSome :=
      Primrec.option_isSome.comp (decSlot_primrec.comp (fst.comp (fst.comp fst)) (snd.comp (snd.comp (snd.comp snd))))
    exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp q1 q2.to_comp) q3.to_comp).to₂
  have c3 : Computable fun x : DecL => (decEntsLay x.1.1 x.1.2 x.2).all fun e =>
      queriesPresent x.1.1 e.1 && (decSlot x.1.1 e.2.2.1).isSome && (decSlot x.1.1 e.2.2.2).isSome :=
    comp_all decEntsLay_computable hq
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp c1.to_comp
    mapOK_primrec.to_comp) c2.to_comp) c3).of_eq fun _ => rfl

/-- `decTests` is computable as a function of the tuple of its arguments. -/
theorem decTests_computable : Computable fun x : DecL × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
    decTests x.1.1.1 x.1.1.2 x.1.2 x.2 := by
  have hE : Computable fun x : DecL × List ((ℕ × ℕ) × (ℕ × ℕ)) => decEntsLay x.1.1.1 x.1.1.2 x.1.2 :=
    decEntsLay_computable.comp Computable.fst
  have hm : Primrec₂ fun (x : DecL × List ((ℕ × ℕ) × (ℕ × ℕ))) (e : DecE) =>
      ((e.1, ((decSlot x.1.1.1 e.2.2.2).getD 0, (decSlot x.1.1.1 e.2.2.1).getD 0), (e.2.1, x.2)) : TestSpec) := by
    have hs : Primrec fun z : (DecL × List ((ℕ × ℕ) × (ℕ × ℕ))) × DecE => z.1.1.1.1 :=
      fst.comp (fst.comp (fst.comp fst))
    exact (Primrec.pair (fst.comp snd) (Primrec.pair
      (Primrec.pair (Primrec.option_getD.comp (decSlot_primrec.comp hs (snd.comp (snd.comp (snd.comp snd)))) (const 0))
        (Primrec.option_getD.comp (decSlot_primrec.comp hs (fst.comp (snd.comp (snd.comp snd)))) (const 0)))
      (Primrec.pair (fst.comp (snd.comp snd)) (snd.comp fst)))).to₂
  exact (comp_map hE hm.to_comp).of_eq fun _ => rfl

end Comp

end SymPlGH.Decision.Compile.Bal.Graded
