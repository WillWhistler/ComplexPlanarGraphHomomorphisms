module

public import SymPlGH.Paper.Section14RecordPlusEntrySiteTemplates
public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain
public import SymPlGH.Even.Direct.Route.RouteTextKinds

/-!
# The templates of the site streams as programs (Section 14.10; Lemma 14.37)

The template of the site stream of a node (`siteTemplate`) is computed by a program from the context of the node
(`siteTemplateP`), as the template of the expansion is (`templateP`): a leg carries a variable exactly when its tokens
begin with a reader or a selection and do not end in a product (`isReadToks`, `isReadLeg_eq_isReadToks`); the kept
variables of the source of a fixed tensor are read off the kinds of the tokens of its legs (`varKindsProgram`).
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
  WInfo winfo WIB wIsB windowsOf windowsOf_getD)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run revProgram revProgram_run
  enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run isNatProgram isNatProgram_run notP notP_run)
open SymPlGH.Record.Direct.CoreProg (takeP takeP_run)

variable {d : ℕ}

/-! ## The legs carrying a variable, from their tokens -/

/-- The default token. -/
abbrev siteDfltTok : CToken := (10, 0, (0, false), (0, false))

/-- **The test of a leg carrying a variable on its tokens**: the first token a reader or a selection, the last no
product. -/
def isReadToks (ts : List CToken) : Bool :=
  ((ts.getD 0 siteDfltTok).1 == 1 || (ts.getD 0 siteDfltTok).1 == 6) &&
    !((ts.getD (ts.length - 1) siteDfltTok).1 == 8 || (ts.getD (ts.length - 1) siteDfltTok).1 == 9)

theorem getD_last_append_single (l : List CToken) (t : CToken) :
    (l ++ [t]).getD ((l ++ [t]).length - 1) siteDfltTok = t := by
  simp [List.getD_eq_getElem?_getD]

theorem isReadLeg_eq_isReadToks {n : ℕ} {S : CouponSignature n} (c : CExpr S) :
    isReadLeg c = isReadToks c.tokens := by
  cases c with
  | comp f g =>
      simp only [isReadLeg, isReadToks, CExpr.tokens]
      rw [show f.tokens ++ g.tokens ++ [compTok] = (f.tokens ++ g.tokens) ++ [compTok] from rfl,
        getD_last_append_single]
      simp
  | tensor f g =>
      simp only [isReadLeg, isReadToks, CExpr.tokens]
      rw [getD_last_append_single]
      simp
  | select ls =>
      cases ls using List.reverseRecOn with
      | nil => simp [isReadLeg, isReadToks, CExpr.tokens]
      | append_singleton ls a _ =>
          simp only [isReadLeg, isReadToks, CExpr.tokens, List.map_append, List.map_cons, List.map_nil]
          rw [show (6, 0, (0, false), (0, false)) :: (List.map CExpr.letterTok ls ++ [CExpr.letterTok a]) =
              ((6, 0, (0, false), (0, false)) :: List.map CExpr.letterTok ls) ++ [CExpr.letterTok a] from rfl,
            getD_last_append_single]
          simp
  | _ => simp [isReadLeg, isReadToks, CExpr.tokens]

section Progs

variable {Z : Type} {eZ : BitEncoding Z}

/-- The test of a leg carrying a variable on its tokens, as a program. -/
def isReadToksP (t : Program Z (List CToken) eZ TB) : Program Z Bool eZ BB :=
  let hd := (projectFirst NB _).comp (getDP (natProgram 0) t siteDfltTok)
  let lt := (projectFirst NB _).comp (getDP (subP (lengthProgram t) (natProgram 1)) t siteDfltTok)
  ifProgram (ifProgram (isNatProgram hd 1) (constant _ BB true) (isNatProgram hd 6))
    (ifProgram (isNatProgram lt 8) (constant _ BB false) (notP (isNatProgram lt 9))) (constant _ BB false)

@[simp] theorem isReadToksP_run (t : Program Z (List CToken) eZ TB) (z : Z) :
    (isReadToksP t).run z = isReadToks (t.run z) := by
  simp only [isReadToksP, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, getDP_run, natProgram_run, subP_run,
    lengthProgram_run, constant_run, notP_run, isReadToks]
  by_cases h1 : ((t.run z).getD 0 siteDfltTok).1 = 1 <;> by_cases h6 : ((t.run z).getD 0 siteDfltTok).1 = 6 <;>
    by_cases h8 : ((t.run z).getD ((t.run z).length - 1) siteDfltTok).1 = 8 <;>
    by_cases h9 : ((t.run z).getD ((t.run z).length - 1) siteDfltTok).1 = 9 <;> simp_all

end Progs

/-! ## The chain of a reader layer -/

theorem mapIdx_pair_cons_shift {α : Type} (a : α) (l : List α) :
    (a :: l).mapIdx (fun k x => (k, x)) = (0, a) :: (l.mapIdx fun k x => (k, x)).map fun p => (p.1 + 1, p.2) := by
  rw [List.mapIdx_cons]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp

theorem chainLit_legChain {n : ℕ} {S : CouponSignature n} (lg : ℕ → Letter → CExpr S) (c₀ : CExpr S)
    (hc₀ : ∀ f g, c₀ ≠ .tensor f g) : ∀ (off : ℕ) (w : Word),
    chainLit (d := d) (legChain lg c₀ off w) =
      (w.mapIdx fun k a => (k, a)).flatMap fun p =>
        if isReadToks (lg (off + p.1) p.2).tokens then pairLit (d := d) else addLit (d := d)
  | off, [] => by
      cases c₀ <;> first | rfl | exact absurd rfl (hc₀ _ _)
  | off, a :: rest => by
      rw [mapIdx_pair_cons_shift, List.flatMap_cons, List.flatMap_map]
      simp only [legChain, chainLit, Nat.add_zero, isReadLeg_eq_isReadToks]
      rw [chainLit_legChain lg c₀ hc₀ (off + 1) rest]
      congr 1
      apply List.flatMap_congr
      intro p _
      rw [show off + (p.1 + 1) = off + 1 + p.1 by omega]

/-! ## Reading the sites off the tokens -/

/-- The number of public entries of a stream. -/
def pubCount (s : List (SiteEntry d)) : ℕ := (s.filter fun e => match e with | .pub _ => true | .priv _ => false).length

/-- The source of one private entry of a stream after `k` public entries. -/
def privSrc (k : ℕ) : SiteEntry d → List (Option ℕ)
  | .pub _ => []
  | .priv b => [b.map fun b => k - b]

theorem pubCount_pub (f : Option (Fin d)) (s : List (SiteEntry d)) : pubCount (.pub f :: s) = pubCount s + 1 := by
  simp [pubCount, List.filter_cons]

theorem pubCount_priv (b : Option ℕ) (s : List (SiteEntry d)) : pubCount (.priv b :: s) = pubCount s := by
  simp [pubCount, List.filter_cons]

theorem decodeSrc_eq_flatMap : ∀ (s : List (SiteEntry d)) (k : ℕ),
    decodeSrc k s = (s.mapIdx fun j e => (j, e)).flatMap fun p => privSrc (k + pubCount (s.take p.1)) p.2
  | [], _ => rfl
  | e :: s, k => by
      rw [mapIdx_pair_cons_shift, List.flatMap_cons, List.flatMap_map]
      cases e with
      | pub f =>
          simp only [decodeSrc, privSrc, List.nil_append]
          rw [decodeSrc_eq_flatMap s (k + 1)]
          apply List.flatMap_congr
          intro p _
          simp only [List.take_succ_cons, pubCount_pub]
          exact congrArg (fun m => privSrc m p.2) (by omega)
      | priv b =>
          have hrest : decodeSrc k s = (s.mapIdx fun j e => (j, e)).flatMap
              (fun p => privSrc (k + pubCount ((SiteEntry.priv b :: s).take (p.1 + 1))) p.2) := by
            rw [decodeSrc_eq_flatMap s k]
            apply List.flatMap_congr
            intro p _
            simp only [List.take_succ_cons, pubCount_priv]
          cases b with
          | none => show none :: decodeSrc k s = _; rw [hrest]; rfl
          | some b =>
              show some (k - b) :: decodeSrc k s = _
              rw [hrest]
              simp [privSrc, pubCount]

theorem decodeForced_eq_flatMap (s : List (SiteEntry d)) :
    decodeForced s = s.flatMap fun e => match e with | .pub f => [f] | .priv _ => [] := by
  induction s with
  | nil => rfl
  | cons e s ih => cases e <;> simp [decodeForced, ih]

/-- A label of a number, as a program. -/
def finOfNatProgram : Program ℕ (Option (Fin d)) NB (optionBitEncoding (finBitEncoding d)) :=
  (firstOptionalValueForKey NB (finBitEncoding d)).comp ((Program.identity NB).fanout
    ((constant NB (listBitEncoding NB) (List.range d)).fanout
      (constant NB (listBitEncoding (finBitEncoding d)) (List.ofFn fun i : Fin d => i))))

theorem finOfNatProgram_run (a : ℕ) : (finOfNatProgram (d := d)).run a = if h : a < d then some ⟨a, h⟩ else none := by
  simp only [finOfNatProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    firstOptionalValueForKey_run]
  by_cases h : a < d
  · have hi : (List.range d).idxOf a = a := by
      have := (List.nodup_range (n := d)).idxOf_getElem a (by simpa using h)
      simpa using this
    simp [hi, h]
  · simp [h]

section Decode

variable {Z : Type} {eZ : BitEncoding Z}

/-- The number of public tokens of a token list, as a program. -/
def pubCountP (t : Program Z (List CToken) eZ TB) : Program Z ℕ eZ NB :=
  lengthProgram (flatMapWithProgram t (ifProgram (isNatProgram ((projectFirst NB _).comp (entProgram ctokenBits)) 0)
    (constant _ (listBitEncoding BB) [true]) (constant _ (listBitEncoding BB) [])))

theorem pubCountP_run (t : Program Z (List CToken) eZ TB) (z : Z) :
    (pubCountP t).run z = pubCount ((t.run z).map (tokSite (d := d))) := by
  simp only [pubCountP, lengthProgram_run, flatMapWithProgram_run, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run,
    entProgram_run, constant_run, pubCount]
  induction t.run z with
  | nil => rfl
  | cons a l ih =>
      by_cases ha : a.1 = 0 <;> simp [ha, tokSite, List.filter_cons, ih]

/-- **The sources of the private entries of a token list**, as a program. -/
def decodeSrcP (t : Program Z (List CToken) eZ TB) : Program Z (List (Option ℕ)) eZ
    (listBitEncoding (optionBitEncoding NB)) :=
  let tok := (projectSecond NB ctokenBits).comp (entProgram (prodBitEncoding NB ctokenBits))
  let num := (projectFirst NB _).comp ((projectSecond NB _).comp tok)
  let k := pubCountP (takeP ((projectFirst NB ctokenBits).comp (entProgram (prodBitEncoding NB ctokenBits))) (inProgram t))
  flatMapWithProgram (enumProgram t)
    (ifProgram (isNatProgram ((projectFirst NB _).comp tok) 0) (constant _ _ [])
      (singleProgram (ifProgram (isNatProgram num 0) (constant _ (optionBitEncoding NB) none)
        ((optionSome NB).comp (subP k (subP num (natProgram 1)))))))

theorem mapIdx_map_pair {α β : Type} (f : α → β) (l : List α) :
    (l.map f).mapIdx (fun j e => (j, e)) = (l.mapIdx fun j e => (j, e)).map fun p => (p.1, f p.2) := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp

theorem decodeSrcP_run (t : Program Z (List CToken) eZ TB) (z : Z) :
    (decodeSrcP t).run z = decodeSrc 0 ((t.run z).map (tokSite (d := d))) := by
  rw [decodeSrc_eq_flatMap, mapIdx_map_pair]
  simp only [decodeSrcP, flatMapWithProgram_run, enumProgram_run, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, entProgram_run, constant_run, singleProgram_run, optionSome_run, subP_run, natProgram_run]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro p _
  have hk := pubCountP_run (d := d) (takeP ((projectFirst NB ctokenBits).comp (entProgram (prodBitEncoding NB ctokenBits)))
    (inProgram t)) (p, z)
  simp only [takeP_run, Program.comp_run, projectFirst_run, entProgram_run, inProgram_run] at hk
  obtain ⟨j, a⟩ := p
  simp only at hk ⊢
  rw [hk, ← List.map_take, Nat.zero_add]
  by_cases ha : a.1 = 0
  · simp [ha, tokSite, privSrc]
  · by_cases hn : a.2.1 = 0
    · simp [ha, hn, tokSite, privSrc, codeSite]
    · obtain ⟨m, hm⟩ : ∃ m, a.2.1 = m + 1 := ⟨a.2.1 - 1, by omega⟩
      simp [ha, hm, tokSite, privSrc, codeSite]

/-- **The forced labels of the public entries of a token list**, as a program. -/
def decodeForcedP (t : Program Z (List CToken) eZ TB) : Program Z (List (Option (Fin d))) eZ
    (listBitEncoding (optionBitEncoding (finBitEncoding d))) :=
  let num := (projectFirst NB _).comp ((projectSecond NB _).comp (entProgram ctokenBits))
  flatMapWithProgram t (ifProgram (isNatProgram ((projectFirst NB _).comp (entProgram ctokenBits)) 0)
    (singleProgram (ifProgram (isNatProgram num 0) (constant _ (optionBitEncoding (finBitEncoding d)) none)
      (finOfNatProgram.comp (subP num (natProgram 1)))))
    (constant _ _ []))

theorem decodeForcedP_run (t : Program Z (List CToken) eZ TB) (z : Z) :
    (decodeForcedP t).run z = decodeForced ((t.run z).map (tokSite (d := d))) := by
  rw [decodeForced_eq_flatMap, List.flatMap_map]
  simp only [decodeForcedP, flatMapWithProgram_run, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, entProgram_run, constant_run, singleProgram_run, subP_run, natProgram_run, finOfNatProgram_run]
  apply List.flatMap_congr
  intro a _
  by_cases ha : a.1 = 0
  · by_cases hn : a.2.1 = 0
    · simp [ha, hn, tokSite, codeSiteFin, codeSite]
    · obtain ⟨m, hm⟩ : ∃ m, a.2.1 = m + 1 := ⟨a.2.1 - 1, by omega⟩
      simp [ha, hm, tokSite, codeSiteFin, codeSite]
  · simp [ha, tokSite]

end Decode

/-! ## The templates as programs -/

section Fixed

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {X : Type} {eX : BitEncoding X}
  (ws : Program X WordProgram eX programBits)
  (lt : Program ((ℕ × Letter) × X) (List CToken) (prodBitEncoding (prodBitEncoding NB PB) eX) TB)

/-- The literal tokens of a fixed constant list. -/
abbrev litP (t : List CToken) : Program X (List CToken) eX TB := constant eX TB t

/-- **The kept variables of the source of a fixed tensor**, as a program: one kept variable at every kind of the
tokens of its legs. -/
def srcLitP (u : Program X Word eX WB) : Program X (List CToken) eX TB :=
  flatMapWithProgram ((varKindsProgram P.R.letters).comp (readsAtTP CP ws lt (natProgram 0) u))
    (constant _ TB (pairLit (d := d)))

/-- **The chain of the outputs of a fixed tensor**, as a program. -/
def chainLitP (off : Program X ℕ eX NB) (v : Program X Word eX WB) : Program X (List CToken) eX TB :=
  flatMapWithProgram (enumProgram v)
    (ifProgram (isReadToksP (lt.comp (((addP (inProgram off) ((projectFirst NB PB).comp (entProgram _))).fanout
        ((projectSecond NB PB).comp (entProgram _))).fanout (projectSecond _ eX))))
      (constant _ TB (pairLit (d := d))) (constant _ TB (addLit (d := d))))

/-- **The literal stream of a fixed tensor**, as a program. -/
def fixedSiteLitP (u v : Program X Word eX WB) : Program X (List CToken) eX TB :=
  appP (srcLitP (d := d) CP ws lt u) (appP (litP (pairLit (d := d))) (chainLitP (d := d) lt (lengthProgram u) v))

theorem flatMap_const_pairLit {α : Type} (l : List α) :
    (l.flatMap fun _ => pairLit (d := d)) = reflLit (d := d) l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [reflLit, List.replicate_succ, ih]

theorem fixedSiteLitP_run (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (u v : Program X Word eX WB)
    (x : X) (hlt : ∀ o a, lt.run ((o, a), x) = (leg i 0 o a).tokens) :
    (fixedSiteLitP (d := d) CP ws lt u v).run x = fixedSiteLit (d := d) Cat leg (ws.run x) i (u.run x) (v.run x) := by
  have hlt' : (fun o a => lt.run ((o, a), x)) = fun o a => (leg i 0 o a).tokens := by
    funext o a; exact hlt o a
  simp only [fixedSiteLitP, appP_run, srcLitP, chainLitP, flatMapWithProgram_run, Program.comp_run, readsAtTP_run,
    constant_run, enumProgram_run, ifProgram_run, isReadToksP_run, Program.fanout_run, addP_run, inProgram_run, projectFirst_run,
    entProgram_run, projectSecond_run, natProgram_run, lengthProgram_run, fixedSiteLit, hlt']
  rw [← tokens_readsAt, varKindsProgram_tokens, flatMap_const_pairLit, List.length_map]
  congr 2
  rw [readsAt_eq_legChain, chainLit_legChain _ _ (fun f g h => by cases h)]
  apply List.flatMap_congr
  intro p _
  rw [hlt]

end Fixed

/-! ## The template of a node -/

section Node

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB)
  (detTP : Program TX (Option (List Seg)) TXB TmB) (b : ℕ)

/-- The words of the source and the target of a fixed tensor, cut after `b` letters. -/
abbrev xSrcW : Program TX Word TXB WB := legWordWP b xWins (srcNodesP xE)
abbrev xTgtW : Program TX Word TXB WB := legWordWP b xWins (tgtNodesP xE)

/-- **The template of the site stream of a fixed tensor**, as a program. -/
def fixedSTP : Program TX (Option (List Seg)) TXB TmB :=
  obindProgram (CP.fixed.comp ((numP xE 0).fanout ((xSrcW b).fanout (xTgtW b)))) 0
    (litTP (fixedSiteLitP (d := d) CP (inProgram xWs) (legAtP xI (xLeg legR) (projectSecond NB TXB) (natProgram 0))
      (inProgram (flatWP CP (xSrcW b))) (inProgram (flatWP CP (xTgtW b)))))

/-- A template of references to the numbers of the fields of a node. -/
def refsTP (ks : List ℕ) : Program TX (Option (List Seg)) TXB TmB :=
  someSegsP (ks.foldr (fun k acc => SymPlGH.Evaluation.Odd.Record.EvenProg.consP (segInrP (numP xE k)) acc) (constant _ (listBitEncoding segBits) []))

@[simp] theorem refsTP_run (ks : List ℕ) (x : TX) :
    (refsTP ks).run x = some (ks.map fun k => Sum.inr ((xE.run x).fields.2.1.getD k 0)) := by
  unfold refsTP
  induction ks with
  | nil => simp
  | cons k ks ih =>
      simp only [Program.comp_run, optionSome_run, List.foldr_cons, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run,
        segInrP_run, numP_run,
        List.map_cons, Option.some.injEq] at ih ⊢
      exact congrArg _ ih

/-- **The site segment of a side of a rotation**, as a program (`siteSeg`): a kept variable at every kind of the
tokens of a literal segment, a reference unchanged. -/
def siteSegP {Y : Type} {eY : BitEncoding Y} (g : Program Y Seg eY segBits) : Program Y Seg eY segBits :=
  let fl := (injOutP segFieldsBits Seg.fields Seg.fields_injective).comp g
  ifProgram ((projectFirst BB _).comp fl)
    (segInrP ((projectSecond TB NB).comp ((projectSecond BB _).comp fl)))
    (segInlP (flatMapWithProgram ((varKindsProgram P.R.letters).comp ((projectFirst TB NB).comp ((projectSecond BB _).comp fl)))
      (constant _ TB (pairLit (d := d)))))

@[simp] theorem siteSegP_run {Y : Type} {eY : BitEncoding Y} (g : Program Y Seg eY segBits) (y : Y) :
    (siteSegP (P := P) (d := d) g).run y = siteSeg (P := P) (d := d) (g.run y) := by
  have hf : ((injOutP segFieldsBits Seg.fields Seg.fields_injective).comp g).run y = Seg.fields (g.run y) := rfl
  simp only [siteSegP, ifProgram_run, segInrP_run, segInlP_run, Program.comp_run, hf, flatMapWithProgram_run,
    varKindsProgram_run, constant_run, projectFirst_run, projectSecond_run]
  rcases g.run y with t | a <;> simp [Seg.fields, siteSeg]

/-- **The template of the site stream of a rotation of a map**, as a program: the site segments of its two sides and
the reference to the map. -/
def rotMapSTP : Program TX (Option (List Seg)) TXB TmB :=
  let lens := xLens
  let legsL := xLegs
  let e := xE
  obindProgram (envLP legsL e 0) ([], []) <|
  obindProgram (inProgram (envLP legsL e 1)) ([], []) <|
  obindProgram (inProgram (inProgram (envLP legsL e 2))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram lens))) (inProgram (inProgram (inProgram (numP e 3)))) tgtE) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram lens))))
    (subP (sumLenP (inProgram (inProgram (inProgram (inProgram lens)))) (inProgram (inProgram (inProgram srcE)))) (inProgram (inProgram (inProgram (inProgram (numP e 3))))))
    (inProgram (inProgram (inProgram srcE)))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram (inProgram lens)))))
    (subP (sumLenP (inProgram (inProgram (inProgram (inProgram (inProgram lens))))) (inProgram (inProgram (inProgram srcE))))
      (inProgram (inProgram (inProgram (inProgram (inProgram (numP e 3)))))))
    (inProgram (inProgram (inProgram srcE)))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram lens)))))) (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (numP e 3)))))))
    (inProgram (inProgram (inProgram (inProgram tgtE))))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram lens)))))))
    (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (numP e 3))))))))
    (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram tgtE))))))) ([], []) <|
  let ws8 := inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB)
    (inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB) xWs)))))))
  let e8 (k : ℕ) := inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (numP e k))))))))
  let J := inProgram (inProgram (inProgram (inProgram srcE)))
  someSegsP (SymPlGH.Evaluation.Odd.Record.EvenProg.consP
    (siteSegP (P := P) (d := d) (sideSegP CP ws8 J (inProgram (inProgram srcE)) (inProgram tgtE) (e8 1)))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (siteSegP (P := P) (d := d) (sideSegP CP ws8 J (inProgram (inProgram (inProgram srcE))) tgtE (e8 0)))
      (singleProgram (segInrP (e8 2)))))

/-- **The template of the site stream of a node**, as a program (`siteTemplate`). -/
def siteTemplateP : Program TX (Option (List Seg)) TXB TmB :=
  let tg := enodeTagP xE
  ifProgram (isNatProgram tg 2) (refsTP [0, 1]) <| ifProgram (isNatProgram tg 11) (refsTP [0, 1]) <|
  ifProgram (isNatProgram tg 12) (refsTP [0, 1]) <| ifProgram (isNatProgram tg 6) (refsTP [1, 0]) <|
  ifProgram (isNatProgram tg 3) (refsTP [1]) <| ifProgram (isNatProgram tg 7) (refsTP [1]) <|
  ifProgram (isNatProgram tg 4) (refsTP [0]) <| ifProgram (isNatProgram tg 5) (refsTP [0]) <| ifProgram (isNatProgram tg 13) (refsTP [0]) <|
  ifProgram (isNatProgram tg 15) (rotMapSTP (d := d) CP) <|
  ifProgram (isNatProgram tg 1) (litTP (constant _ TB [])) <| ifProgram (isNatProgram tg 14) (litTP (constant _ TB [])) <|
  ifProgram (isNatProgram tg 9) (litTP (constant _ TB (pairLit (d := d)))) <|
  ifProgram (isNatProgram tg 0) (fixedSTP (d := d) CP legR b) <| ifProgram (isNatProgram tg 8) (fixedSTP (d := d) CP legR b) <|
  ifProgram (isNatProgram tg 10) detTP (constant _ TmB none)

variable (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (detT : ℕ → RTree → ℕ → Option (List Seg))

theorem fixedSTP_run (r : Record) (legsL : List (Option (List Item × List Item))) (i : ℕ) (e : ENode)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens) (t : ℕ) (sl gl : List ℕ)
    (he : e = .fixed t sl gl ∨ e = .fixedMap t sl gl)
    (hs : (legWord r.program sl).length ≤ b) (hg : (legWord r.program gl).length ≤ b) :
    (fixedSTP (d := d) CP legR b).run (txOf b r legsL i e) =
      (Cat.fixed t (legWord r.program sl) (legWord r.program gl)).map fun _ =>
        [.inl (fixedSiteLit (d := d) Cat (leg r) r.program i (Cat.flatW (legWord r.program sl))
          (Cat.flatW (legWord r.program gl)))] := by
  have hws : xWs.run (txOf b r legsL i e) = r.program := by simp [xWs, xR, txOf]
  have hw : xWins.run (txOf b r legsL i e) = windowsOf b (xWs.run (txOf b r legsL i e)) := by
    rw [hws]; simp [xWins, txOf]
  have hwU := legWordWP_run b xWins (fun z => xWs.run z) (srcNodesP xE) (txOf b r legsL i e) hw
  have hwV := legWordWP_run b xWins (fun z => xWs.run z) (tgtNodesP xE) (txOf b r legsL i e) hw
  have hfs : (xE.run (txOf b r legsL i e)).fields.2.2.1 = sl ∧ (xE.run (txOf b r legsL i e)).fields.2.2.2.1 = gl ∧
      (xE.run (txOf b r legsL i e)).fields.2.1.getD 0 0 = t := by
    rcases he with he | he <;> simp [he, xE, txOf, ENode.fields]
  have hU : (xSrcW b).run (txOf b r legsL i e) = legWord r.program sl := by
    rw [xSrcW, hwU, hws]
    simp only [srcNodesP, Program.comp_run, enodeFieldsP_run, projectFirst_run, projectSecond_run]
    rw [show (xE.run (txOf b r legsL i e)).fields.2.2.1 = (txOf b r legsL i e).1.2.fields.2.2.1 from rfl] at hfs
    rw [hfs.1]
    exact legWordW_eq b _ _ hs
  have hV : (xTgtW b).run (txOf b r legsL i e) = legWord r.program gl := by
    rw [xTgtW, hwV, hws]
    simp only [tgtNodesP, Program.comp_run, enodeFieldsP_run, projectFirst_run, projectSecond_run]
    rw [show (xE.run (txOf b r legsL i e)).fields.2.2.2.1 = (txOf b r legsL i e).1.2.fields.2.2.2.1 from rfl] at hfs
    rw [hfs.2.1]
    exact legWordW_eq b _ _ hg
  have hnum : (numP xE 0).run (txOf b r legsL i e) = t := by rw [numP_run]; exact hfs.2.2
  have hI : xI.run (txOf b r legsL i e) = i := by simp [xI, txOf]
  have hR : xR.run (txOf b r legsL i e) = r := by simp [xR, txOf]
  unfold fixedSTP
  rw [obindProgram_run]
  simp only [Program.comp_run, Program.fanout_run, CP.fixed_run]
  rw [hnum, hU, hV]
  cases Cat.fixed t (legWord r.program sl) (legWord r.program gl) with
  | none => rfl
  | some k =>
      simp only [Option.map_some, Option.bind_some, singleProgram_run, Program.comp_run, optionSome_run, segInlP_run]
      have := fixedSiteLitP_run (d := d) CP (inProgram xWs) (legAtP xI (xLeg legR) (projectSecond NB TXB) (natProgram 0))
        (leg r) i (inProgram (flatWP CP (xSrcW b))) (inProgram (flatWP CP (xTgtW b))) (k.val, txOf b r legsL i e) (by
          intro o a
          rw [legAtP_run]
          simp only [projectSecond_run, natProgram_run, hI]
          rw [xLeg_run legR leg _ (by intro i j o a; rw [hR]; exact hleg i j o a)]
          rw [hR])
      rw [this]
      simp only [inProgram_run, flatWP_run, hU, hV, hws]

/-- **The program of the template of the site stream of a node** computes the template, when the template of a
detached tree is computed. -/
theorem siteTemplateP_run (r : Record) (legsL : List (Option (List Item × List Item))) (i : ℕ) (e : ENode)
    (hfix : FixedFits r.program b e)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    (hdet : ∀ t w, e = .detached t w → detTP.run (txOf b r legsL i e) = detT i t w) :
    (siteTemplateP (d := d) CP legR detTP b).run (txOf b r legsL i e) =
      siteTemplate (d := d) Cat (leg r) r.program (fun j => legsL.getD j none) detT i e := by
  have hE : xE.run (txOf b r legsL i e) = e := by simp [xE, txOf]
  cases e with
  | fixed t sl gl =>
      have := fixedSTP_run (d := d) CP legR b leg r legsL i _ hleg t sl gl (Or.inl rfl)
        (by simp only [FixedFits] at hfix; omega) (by simp only [FixedFits] at hfix; omega)
      simp only [siteTemplateP, enodeTagP, ifProgram_run, isNatProgram_run, Program.comp_run, enodeFieldsP_run, hE,
        ENode.fields, projectFirst_run, txOf]
      simpa [siteTemplate, txOf] using this
  | fixedMap t sl gl =>
      have := fixedSTP_run (d := d) CP legR b leg r legsL i _ hleg t sl gl (Or.inr rfl)
        (by simp only [FixedFits] at hfix; omega) (by simp only [FixedFits] at hfix; omega)
      simp only [siteTemplateP, enodeTagP, ifProgram_run, isNatProgram_run, Program.comp_run, enodeFieldsP_run, hE,
        ENode.fields, projectFirst_run, txOf]
      simpa [siteTemplate, txOf] using this
  | detached t w =>
      simp only [siteTemplateP, enodeTagP, ifProgram_run, isNatProgram_run, Program.comp_run, enodeFieldsP_run, hE,
        ENode.fields, projectFirst_run]
      simpa [siteTemplate, txOf] using hdet t w rfl
  | rotMap tR tL j k =>
      simp [siteTemplateP, rotMapSTP, enodeTagP, ifProgram_run, isNatProgram_run, hE, ENode.fields, siteTemplate, constant_run,
        txOf, sideSegP_run, Option.map_eq_bind, splitItems_eq, itemsWord_length, word_length]
  | _ =>
      simp [siteTemplateP, enodeTagP, ifProgram_run, isNatProgram_run, hE, ENode.fields, siteTemplate, constant_run, txOf]

end Node

end SymPlGH.Paper.Section14Record
