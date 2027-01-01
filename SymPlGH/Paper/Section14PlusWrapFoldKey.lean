module

public import SymPlGH.Paper.Section14PlusWrapFoldSel
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsCatalogue

/-!
# Lemma 14.36, the table of a selected word at either orientation of a key

Only genuine child slots require their name bijections. The name of a node
is needed only for a leaf. At the key, the forward column uses the lift moved
by the node permutation and the reverse column uses the original lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace SymPlGH.Paper.Section14Record.WrapNodes

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations
  SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)
open PlanarCounting.Statement (ExactFieldPresentation)

section Input

variable {G H K U I Nm : Type} [Group G] [Group H] [Fintype G] [Fintype H] [Fintype K] [Fintype U]
  [DecidableEq G] [DecidableEq H] [DecidableEq K] [DecidableEq U] [Fintype Nm] [SMul G Nm]
  {eI : BitEncoding I} {n : ℕ} (cP : Program I DCode eI DB)
  (letterP : Program (I × ℕ) (Fin n) (prodBitEncoding eI NB) (finBitEncoding n))
  (bP : ℕ → Program (I × ℕ) G (prodBitEncoding eI NB) (finTypeBits G))
  (nameP : Program (I × ℕ) Nm (prodBitEncoding eI NB) (finTypeBits Nm))
  (σ : Fin n → H) (dualL : Fin n → Fin n) (slot : Fin n → Nm → H → ℕ)
  {A : Type} (outer : Fin n × ℕ → K → K) (readB : Fin n × ℕ → K → A) (upd : U → A → U)

/-- The permutation of the child at slot c, with the index defaulted to zero. -/
def childPermP (c : ℕ) : Program (I × ℕ) H (prodBitEncoding eI NB) (finTypeBits H) :=
  getDP (slotChildDP (cP.comp (projectFirst _ _)) (projectSecond _ _) (natProgram c))
    ((nodePermTabP σ (nodesLP cP) letterP).comp (projectFirst _ _)) 1

/-- The finite parameters of the selected-word pass. -/
def effInputP : Program (I × ℕ) (EffParam G H K U) (prodBitEncoding eI NB) (finTypeBits _) :=
  let e := (bP 0).fanout ((bP 1).fanout ((childPermP cP letterP σ 0).fanout
    ((childPermP cP letterP σ 1).fanout (letterP.fanout nameP))))
  (ofFiniteDomain _ (finTypeBits (EffParam G H K U)) (fun p =>
    let x := p.2.2.2.2.1
    let nm := p.2.2.2.2.2
    (p.1,p.2.1,p.2.2.1,p.2.2.2.1, fun a l => WrapEffect.both outer readB upd (Prod.map dualL id)
      [(x,slot x (a • nm) ((σ x)⁻¹ * l))]))).comp e

variable {L : ExactFieldPresentation} {R : RecordDatum L} {T : LiftedLetters R n H}
  (D : RibbonDiagram) (letterOf : ℕ → Fin n) {Z : Type} (lv : Z → ℕ → G) (nu : ℕ → Z → Nm)
  (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x) (z : Z)

omit [DecidableEq H] in
theorem childPermP_run (hσ : σ = T.σ) (x : I) (hc : cP.run x = D.code)
    (hl : ∀ i, letterP.run (x,i) = letterOf i) (c i : ℕ) :
    (childPermP cP letterP σ c).run (x,i) =
      nodePerm (T := T) D letterOf ((D.slotChild i c).getD 0) := by
  rw [childPermP, getDP_run, slotChildDP_run, Program.comp_run, Program.comp_run, projectFirst_run,
    projectSecond_run, natProgram_run, hc, slotChildD_code]
  exact nodePermTabP_getD σ (nodesLP cP) letterP hσ D letterOf x (by rw [nodesLP_run, hc]; rfl) hl _

theorem effInputP_spec (hd : Function.Involutive dualL) (hσ : σ = T.σ)
    (hs : ∀ i m l, slot (letterOf i) m l = (slotOf i m l).val) (x : I)
    (hc : cP.run x = D.code) (hl : ∀ i, letterP.run (x,i) = letterOf i)
    (hb : ∀ i c j, D.slotChild i c = some j → (bP c).run (x,i) = D.bSlot (lv z) i c j)
    (hn : ∀ i, D.progNode i = .leaf → nameP.run (x,i) = nu i z) :
    Spec effNil effLeaf effJoin effReuse effRev D
      (fun i => (effInputP cP letterP bP nameP σ dualL slot outer readB upd).run (x,i))
      (effValAt D letterOf dualL lv nu slotOf hrc z outer readB upd) := by
  intro i
  rw [eff_spec D letterOf dualL lv nu slotOf hrc z outer readB upd hd i]
  simp only [effInputP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run,
    childPermP_run cP letterP T.σ D letterOf rfl x hc hl, hl, hσ, hs]
  cases h : D.progNode i with
  | empty => rfl
  | leaf =>
    simp only [effParamAt, effLeaf, hn i h]
  | cat a b =>
    by_cases ha : a < i
    · have h0 : D.slotChild i 0 = some a := by simp [RibbonDiagram.slotChild,h,ha]
      by_cases hbi : b < i
      · have h1 : D.slotChild i 1 = some b := by simp [RibbonDiagram.slotChild,h,hbi]
        simp only [ha,hbi,and_self,↓reduceIte,effParamAt,h0,h1,Option.getD_some,hb _ _ _ h0,hb _ _ _ h1]
        rfl
      · by_cases he : b = i
        · subst b
          simp only [ha,lt_irrefl,and_false,and_self,↓reduceIte,effParamAt,h0,Option.getD_some,hb _ _ _ h0]
          rfl
        · simp [hbi,he]
    · simp [ha]
  | dual a =>
    by_cases ha : a < i
    · have h0 : D.slotChild i 0 = some a := by simp [RibbonDiagram.slotChild,h,ha]
      simp only [ha,↓reduceIte,effParamAt,h0,Option.getD_some,hb _ _ _ h0]
      rfl
    · simp [ha]


/-- The word of a key in outside-in order, paired with the reader numbers. -/
def keySelected (Y : ℕ) (side : Bool) (a : G) (ρ : H) : List (Fin n × ℕ) :=
  if side then
    (selected D letterOf dualL lv nu slotOf hrc Y a z ρ).reverse.map (Prod.map dualL id)
  else selected D letterOf dualL lv nu slotOf hrc Y a z (nodePerm (T := T) D letterOf Y * ρ)

/-- The result for a key. The finite state table is computed only once. -/
def effKeyP (YP : Program I ℕ eI NB) (sideP : Program I Bool eI BB)
    (aP : Program I G eI (finTypeBits G)) (ρP : Program I H eI (finTypeBits H)) :
    Program I (WrapEffect K U) eI (finTypeBits _) :=
  let tab := effTableP (nodesLP cP) (effInputP cP letterP bP nameP σ dualL slot outer readB upd)
  let perm := getDP YP (nodePermTabP σ (nodesLP cP) letterP) 1
  let inp := (getDP YP tab effNil).fanout (sideP.fanout (aP.fanout (ρP.fanout perm)))
  (ofFiniteDomain _ (finTypeBits (WrapEffect K U)) (fun p =>
    let a := p.2.2.1
    let ρ := p.2.2.2.1
    if p.2.1 then (p.1 a ρ).2 else (p.1 a (p.2.2.2.2 * ρ)).1)).comp inp

theorem effKeyP_run (YP : Program I ℕ eI NB) (sideP : Program I Bool eI BB)
    (aP : Program I G eI (finTypeBits G)) (ρP : Program I H eI (finTypeBits H))
    (hd : Function.Involutive dualL) (hσ : σ = T.σ)
    (hs : ∀ i m l, slot (letterOf i) m l = (slotOf i m l).val) (x : I)
    (hc : cP.run x = D.code) (hl : ∀ i, letterP.run (x,i) = letterOf i)
    (hb : ∀ i c j, D.slotChild i c = some j → (bP c).run (x,i) = D.bSlot (lv z) i c j)
    (hn : ∀ i, D.progNode i = .leaf → nameP.run (x,i) = nu i z) :
    (effKeyP cP letterP bP nameP σ dualL slot outer readB upd YP sideP aP ρP).run x =
      WrapEffect.ofList outer readB upd
        (keySelected dualL D letterOf lv nu slotOf hrc z (YP.run x) (sideP.run x) (aP.run x) (ρP.run x)) := by
  have hnodes : (nodesLP cP).run x = D.nodes.map PNode.code := by rw [nodesLP_run,hc]; rfl
  have spec := effInputP_spec cP letterP bP nameP σ dualL slot outer readB upd D letterOf lv nu slotOf hrc z
    hd hσ hs x hc hl hb hn
  have ht := tableP_getD effNil effLeaf effJoin effReuse effRev D _ _ (nodesLP cP)
    (effInputP cP letterP bP nameP σ dualL slot outer readB upd) spec x hnodes (fun _ => rfl) (YP.run x)
  simp only [effKeyP, Program.comp_run, ofFiniteDomain_run, Program.fanout_run, getDP_run, effTableP, ht,
    nodePermTabP_getD σ (nodesLP cP) letterP hσ D letterOf x hnodes hl, keySelected]
  cases sideP.run x <;> rfl

end Input


end SymPlGH.Paper.Section14Record.WrapNodes
