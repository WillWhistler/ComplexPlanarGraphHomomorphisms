module

public import SymPlGH.Paper.Section14PlusDiscFamilyScansProgram
public import SymPlGH.Paper.Section14PlusC1EntryInputs

/-!
# The positions of the legs of a key of Rule 1, as a program (proof of Lemma 14.36)

The positions of the legs of the code of the arrangement of a body in its front (`c1LegPosE`) need the length of the
front of every disc of the body, of any length. The first token of every disc carries the length of its spelled front,
so one pass over the tokens of a body lists its items with their lengths, a disc with the length of its front and a
leg with the length of its word (`c1LpStep`, `c1LpFold_body`, `c1LpItemsP_run`). The positions of the legs are read off this
list: at every leg the numbers from the sum of the lengths before it, as many as the letters of the leg, at most `K`
(`c1LegPosOfP_run`, `c1LegPosOf_eq_posGo`, `c1PosGo_body`). At a row of the list at the root with seams whose disc is a
construction (C1), the legs have at most `c1SharedN` letters, so one program prints the positions of the legs of the
code of the arrangement of its body (`c1EntryLegPos_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run addP
  addP_run)

section Pass

variable {P : PlusData}

/-! ## The items of a construction (C1) with their lengths -/

/-- **One step of the pass for the items of a construction (C1)**: the stack says, for every part still expected, its
kind and whether its items are listed; a disc is listed with the length of its front, read from its first token, and a
leg with the length of its word. -/
def c1LpStep (lens : List ℕ) (s : List (Bool × ℕ) × List (ℕ × Bool)) (t : DTok P) :
    List (Bool × ℕ) × List (ℕ × Bool) :=
  match s.2 with
  | [] => s
  | (k, c) :: st =>
      if k = 0 then (if c then s.1 ++ [(false, t.2.2.2.2)] else s.1, blPushes t ++ st)
      else if k = 1 then
        if t.1 = 7 then (s.1, (0, c) :: (1, c) :: st)
        else if t.1 = 8 then
          (if c then s.1 ++ [(true, wlenL lens (t.2.1.headD []))] else s.1, (1, c) :: st)
        else (s.1, st)
      else if t.1 = 11 ∨ t.1 = 12 then (s.1, (2, false) :: (2, false) :: st) else (s.1, st)

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The items of a symbolic construction (C1) with their lengths**: a disc with the length of its spelled front, a
leg with the length of its spelled word. -/
def c1SBodyItemsL : SBody P → List (Bool × ℕ)
  | .nil => []
  | .disc d r => (false, sFrontLen Cat ws d) :: c1SBodyItemsL r
  | .leg w r => (true, sWLen Cat ws w) :: c1SBodyItemsL r

theorem c1LpFold_term (lens : List ℕ) : ∀ (l : STerm P) (o : List (Bool × ℕ)) (c : Bool) (st : List (ℕ × Bool)),
    (Term.stoks l).foldl (c1LpStep lens) (o, (2, c) :: st) = (o, st)
  | .atom _, o, c, st => by simp [Term.stoks, c1LpStep]
  | .ident _, o, c, st => by simp [Term.stoks, c1LpStep]
  | .comp g h, o, c, st => by
      simp only [Term.stoks, List.foldl_cons, List.foldl_append, c1LpStep]
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, true_or, ↓reduceIte]
      rw [c1LpFold_term lens g, c1LpFold_term lens h]
  | .tensor g h, o, c, st => by
      simp only [Term.stoks, List.foldl_cons, List.foldl_append, c1LpStep]
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, or_true, ↓reduceIte]
      rw [c1LpFold_term lens g, c1LpFold_term lens h]

variable {Cat ws} {lens : List ℕ}

mutual
/-- **The pass lists a disc with the length of its front**, when listed. -/
theorem c1LpFold_disc (hl : ∀ w, wlenL lens w = sWLen Cat ws w) :
    ∀ (d : SDisc P) (o : List (Bool × ℕ)) (c : Bool) (st : List (ℕ × Bool)),
    (Disc.stoks Cat ws d).foldl (c1LpStep lens) (o, (0, c) :: st) =
      (if c then o ++ [(false, sFrontLen Cat ws d)] else o, st)
  | .local p none b, o, c, st => by
      simp only [Disc.stoks, List.foldl_cons, c1LpStep, ↓reduceIte, blPushes, List.cons_append, List.nil_append]
      rw [c1LpFold_body hl b _ false st]
      simp [sFrontLen]
  | .local p (some l) b, o, c, st => by
      simp only [Disc.stoks, List.foldl_cons, List.foldl_append, c1LpStep, ↓reduceIte, blPushes,
        show (1 : ℕ) ≠ 0 by omega, List.cons_append, List.nil_append]
      rw [c1LpFold_term lens l, c1LpFold_body hl b _ false st]
      simp [sFrontLen]
  | .wrap p X chi d, o, c, st => by
      simp only [Disc.stoks, List.foldl_cons, List.foldl_append, c1LpStep, ↓reduceIte, blPushes,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, List.cons_append, List.nil_append]
      rw [c1LpFold_term lens chi, c1LpFold_disc hl d _ false st]
      simp
  | .bend X, o, c, st => by
      simp [Disc.stoks, c1LpStep, blPushes]
  | .pairing d L Y R pp, o, c, st => by
      simp only [Disc.stoks, List.foldl_cons, c1LpStep, ↓reduceIte, blPushes, show (4 : ℕ) ≠ 0 by omega,
        show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, List.cons_append, List.nil_append]
      rw [c1LpFold_disc hl d _ false st]
      simp [sFrontLen]
  | .bendFront q d X, o, c, st => by
      simp only [Disc.stoks, List.foldl_cons, c1LpStep, ↓reduceIte, blPushes, show (5 : ℕ) ≠ 0 by omega,
        show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 4 by omega, List.cons_append,
        List.nil_append]
      rw [c1LpFold_disc hl d _ false st]
      simp

/-- **The pass lists the items of a construction (C1) with their lengths**, when listed. -/
theorem c1LpFold_body (hl : ∀ w, wlenL lens w = sWLen Cat ws w) :
    ∀ (b : SBody P) (o : List (Bool × ℕ)) (c : Bool) (st : List (ℕ × Bool)),
    (Body.stoks Cat ws b).foldl (c1LpStep lens) (o, (1, c) :: st) = (if c then o ++ c1SBodyItemsL Cat ws b else o, st)
  | .nil, o, c, st => by cases c <;> simp [Body.stoks, c1LpStep, c1SBodyItemsL]
  | .disc d r, o, c, st => by
      simp only [Body.stoks, List.foldl_cons, List.foldl_append, c1LpStep, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [c1LpFold_disc hl d _ c _, c1LpFold_body hl r _ c st]
      cases c <;> simp [c1SBodyItemsL]
  | .leg w r, o, c, st => by
      simp only [Body.stoks, List.foldl_cons, c1LpStep, show (1 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 7 by omega,
        ↓reduceIte, List.headD_cons]
      rw [c1LpFold_body hl r _ c st]
      cases c <;> simp [c1SBodyItemsL, hl]
end

/-! ## The pass as a program -/

/-- The encoding of the lists of items with their lengths. -/
abbrev c1LpItB : BitEncoding (List (Bool × ℕ)) := listBitEncoding (prodBitEncoding BB NB)

/-- The encoding of the states of the pass for the items. -/
abbrev c1LpStB : BitEncoding (List (Bool × ℕ) × List (ℕ × Bool)) :=
  prodBitEncoding c1LpItB (listBitEncoding (prodBitEncoding NB BB))

/-- **One step of the pass for the items of a construction (C1)**, as a program. -/
def c1LpStepP : Program ((List (Bool × ℕ) × List (ℕ × Bool)) × (DTok P × List ℕ)) (List (Bool × ℕ) × List (ℕ × Bool))
    (prodBitEncoding c1LpStB (blElB P)) c1LpStB :=
  let s : Program _ (List (Bool × ℕ) × List (ℕ × Bool)) _ c1LpStB := projectFirst _ _
  let t : Program _ (DTok P) _ (dtokBits P) := (projectFirst _ _).comp (projectSecond _ _)
  let lens : Program _ (List ℕ) _ LNB := (projectSecond _ _).comp (projectSecond _ _)
  let acc : Program _ (List (Bool × ℕ)) _ c1LpItB := (projectFirst _ _).comp s
  let stk : Program _ (List (ℕ × Bool)) _ (listBitEncoding (prodBitEncoding NB BB)) := (projectSecond _ _).comp s
  let fr : Program _ (ℕ × Bool) _ (prodBitEncoding NB BB) := getDP (natProgram 0) stk (0, false)
  let k : Program _ ℕ _ NB := (projectFirst _ _).comp fr
  let c : Program _ Bool _ BB := (projectSecond _ _).comp fr
  let st : Program _ (List (ℕ × Bool)) _ (listBitEncoding (prodBitEncoding NB BB)) := dropP (natProgram 1) stk
  let tag : Program _ ℕ _ NB := (projectFirst _ _).comp t
  let fl : Program _ ℕ _ NB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t)))
  let w0 : Program _ (List SItem) _ swBits :=
    getDP (natProgram 0) ((projectFirst _ _).comp ((projectSecond _ _).comp t)) []
  let fr' (kk : ℕ) (cc : Program _ Bool _ BB) : Program _ (ℕ × Bool) _ (prodBitEncoding NB BB) :=
    (natProgram kk).fanout cc
  let fF : Program _ Bool _ BB := constant _ BB false
  let snoc (bb : Bool) (v : Program _ ℕ _ NB) : Program _ (List (Bool × ℕ)) _ c1LpItB :=
    appP acc (Evaluation.Odd.Record.EvenProg.consP ((constant _ BB bb).fanout v) (constant _ c1LpItB []))
  let pushes : Program _ (List (ℕ × Bool)) _ (listBitEncoding (prodBitEncoding NB BB)) :=
    ifProgram (isNatProgram tag 0) (Evaluation.Odd.Record.EvenProg.consP (fr' 1 fF) st)
    (ifProgram (isNatProgram tag 1) (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF)
      (Evaluation.Odd.Record.EvenProg.consP (fr' 1 fF) st))
    (ifProgram (isNatProgram tag 2) (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF)
      (Evaluation.Odd.Record.EvenProg.consP (fr' 0 fF) st))
    (ifProgram (isNatProgram tag 4) (Evaluation.Odd.Record.EvenProg.consP (fr' 0 fF) st)
    (ifProgram (isNatProgram tag 5) (Evaluation.Odd.Record.EvenProg.consP (fr' 0 fF) st) st))))
  ifProgram (isNatProgram (lengthProgram stk) 0) s
    (ifProgram (isNatProgram k 0) ((ifProgram c (snoc false fl) acc).fanout pushes)
    (ifProgram (isNatProgram k 1)
      (ifProgram (isNatProgram tag 7) (acc.fanout (Evaluation.Odd.Record.EvenProg.consP (fr' 0 c)
        (Evaluation.Odd.Record.EvenProg.consP (fr' 1 c) st)))
      (ifProgram (isNatProgram tag 8) ((ifProgram c (snoc true (wlenP lens w0)) acc).fanout
          (Evaluation.Odd.Record.EvenProg.consP (fr' 1 c) st))
        (acc.fanout st)))
    (ifProgram (isNatProgram tag 11) (acc.fanout (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF)
      (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF) st)))
    (ifProgram (isNatProgram tag 12) (acc.fanout (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF)
      (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF) st)))
      (acc.fanout st)))))

theorem c1LpStepP_run (s : List (Bool × ℕ) × List (ℕ × Bool)) (t : DTok P) (lens : List ℕ) :
    c1LpStepP.run (s, t, lens) = c1LpStep lens s t := by
  obtain ⟨o, st⟩ := s
  rcases st with _ | ⟨⟨k, c⟩, st⟩
  · simp [c1LpStepP, c1LpStep]
  simp only [c1LpStepP, c1LpStep, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true,
    ↓reduceIte, Program.fanout_run, getDP_run, natProgram_run, List.getD_cons_zero, dropP_run, List.drop_succ_cons,
    List.drop_zero, appP_run, wlenP_run, Evaluation.Odd.Record.EvenProg.consP_run, constant_run]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [decide_true, ↓reduceIte, blPushes]
    refine Prod.ext (by cases c <;> rfl) ?_
    simp only
    by_cases h0 : t.1 = 0
    · simp [h0]
    by_cases h1 : t.1 = 1
    · simp [h1]
    by_cases h2 : t.1 = 2
    · simp [h2]
    by_cases h4 : t.1 = 4
    · simp [h4]
    by_cases h5 : t.1 = 5
    · simp [h5]
    · simp [h0, h1, h2, h4, h5]
  · by_cases hk1 : k = 1
    · subst hk1
      by_cases h7 : t.1 = 7
      · simp [h7]
      by_cases h8 : t.1 = 8
      · simp [h8]; cases c <;> simp [List.getD_eq_getElem?_getD, List.head?_eq_getElem?]
      · simp [h7, h8]
    · by_cases h11 : t.1 = 11
      · simp [hk0, hk1, h11]
      by_cases h12 : t.1 = 12
      · simp [hk0, hk1, h12]
      · simp [hk0, hk1, h11, h12]

theorem c1LpStep_size (s : List (Bool × ℕ) × List (ℕ × Bool)) (t : DTok P) (lens : List ℕ) :
    c1LpStB.size (c1LpStep lens s t) ≤ c1LpStB.size s + 8 * (blElB P).size (t, lens) + 80 := by
  obtain ⟨o, st⟩ := s
  obtain ⟨-, h2, h3, h4⟩ := dtok_size_ge t
  have hX : (blElB P).size (t, lens) = 2 * (dtokBits P).size t + 1 + LNB.size lens := by
    simp only [blElB, prodBitEncoding_size]
  have hS : ∀ (o' : List (Bool × ℕ)) (st' : List (ℕ × Bool)), c1LpStB.size (o', st') =
      2 * c1LpItB.size o' + 1 + (listBitEncoding (prodBitEncoding NB BB)).size st' :=
    fun _ _ => by simp only [c1LpStB, prodBitEncoding_size]
  have hb : ∀ b : Bool, BB.size b = 1 := fun b => by cases b <;> rfl
  have hsnoc : ∀ (o' : List (Bool × ℕ)) (b : Bool) (v : ℕ), c1LpItB.size (o' ++ [(b, v)]) =
      c1LpItB.size o' + 2 * (2 * 1 + 1 + natBitEncoding.size v + 1) := by
    intro o' b v
    rw [c1LpItB, lsize_snoc]
    simp only [prodBitEncoding_size, hb]
  have hf : ∀ (k : ℕ) (b : Bool), k ≤ 2 → (prodBitEncoding NB BB).size (k, b) ≤ 6 := by
    intro k b hk
    have h1 : natBitEncoding.size k ≤ natBitEncoding.size 2 := natBitEncoding_size_mono hk
    have h2 : natBitEncoding.size 2 = 2 := by rw [natBitEncoding_size_eq_natSize]; decide
    simp only [prodBitEncoding_size, hb]; simp only [NB] at *; omega
  have hcons : ∀ (f : ℕ × Bool) (l : List (ℕ × Bool)), (listBitEncoding (prodBitEncoding NB BB)).size (f :: l) =
      (listBitEncoding (prodBitEncoding NB BB)).size l + 2 * ((prodBitEncoding NB BB).size f + 1) :=
    fun f l => listBitEncoding_size_cons' _ f l
  rcases st with _ | ⟨⟨k, c⟩, st⟩
  · simp only [c1LpStep]; omega
  have hwl : natBitEncoding.size (wlenL lens (t.2.1.headD [])) ≤ (dtokBits P).size t + LNB.size lens := by
    have := wlenL_natSize_sum_le lens (t.2.1.headD [])
    have := lsize_ge_length sitemBits (t.2.1.headD [])
    simp only [swBits] at h2
    omega
  have hf0 := hf 0 false (by omega)
  have hf1 := hf 1 false (by omega)
  have hf2 := hf 2 false (by omega)
  have hfc0 := hf 0 c (by omega)
  have hfc1 := hf 1 c (by omega)
  have h0 : (listBitEncoding (prodBitEncoding NB BB)).size ((k, c) :: st) =
      (listBitEncoding (prodBitEncoding NB BB)).size st + 2 * ((prodBitEncoding NB BB).size (k, c) + 1) := hcons _ _
  have hkc : 0 ≤ (prodBitEncoding NB BB).size (k, c) := Nat.zero_le _
  simp only [c1LpStep]
  split_ifs <;> simp only [blPushes, List.cons_append, List.nil_append, hcons, hS, hsnoc] <;>
    (try split_ifs) <;> simp only [hcons, hS, hsnoc, List.cons_append, List.nil_append] at * <;> omega

/-- **The items of a construction (C1) with their lengths from its tokens**, as a program. -/
def c1LpItemsP {X : Type} {eX : BitEncoding X} (lensP : Program X (List ℕ) eX LNB)
    (bP : Program X (List (DTok P)) eX (dtoksBits P)) : Program X (List (Bool × ℕ)) eX c1LpItB :=
  (projectFirst _ _).comp ((linFold c1LpStB (blElB P) c1LpStepP 8 80
    (fun s x => by obtain ⟨t, lens⟩ := x; rw [c1LpStepP_run]; exact c1LpStep_size s t lens)).comp
    ((constant _ c1LpStB ([], [(1, true)])).fanout (mapWithProgram bP ((entProgram _).fanout (inProgram lensP)))))

theorem c1LpItemsP_run {X : Type} {eX : BitEncoding X} (lensP : Program X (List ℕ) eX LNB)
    (bP : Program X (List (DTok P)) eX (dtoksBits P)) (x : X) (Cat : PlusCatalogue P) (ws : WordProgram)
    (hl : lensP.run x = wordLens (Cat.plusProgram ws)) (b : SBody P) (hb : bP.run x = Body.stoks Cat ws b) :
    (c1LpItemsP lensP bP).run x = c1SBodyItemsL Cat ws b := by
  simp only [c1LpItemsP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, mapWithProgram_run,
    entProgram_run, inProgram_run, projectFirst_run, hb, hl, List.foldl_map, c1LpStepP_run]
  have hw : ∀ w, wlenL (wordLens (Cat.plusProgram ws)) w = sWLen Cat ws w := fun w => (sWLen_eq ws w).symm
  rw [c1LpFold_body hw b [] true []]
  simp

end Pass

/-! ## The positions of the legs from the items with their lengths -/

section Positions

/-- **The positions of the legs from the items with their lengths**, from the offset `b`: at every leg the numbers
from the sum of the lengths before it, as many as the letters of the leg, at most `K`. -/
def c1PosGo (K : ℕ) : ℕ → List (Bool × ℕ) → List ℕ
  | _, [] => []
  | b, e :: S => (if e.1 then (List.range (min e.2 K)).map (· + b) else []) ++ c1PosGo K (b + e.2) S

/-- The positions of the legs from the items with their lengths, item by item. -/
def c1LegPosOf (K : ℕ) (S : List (Bool × ℕ)) : List ℕ :=
  (S.mapIdx fun j e => if e.1 then (List.range (min e.2 K)).map (· + ((S.map Prod.snd).take j).sum) else []).flatten

theorem c1PosGo_eq_mapIdx (K : ℕ) : ∀ (S : List (Bool × ℕ)) (b : ℕ),
    (S.mapIdx fun j e => if e.1 then (List.range (min e.2 K)).map (· + (b + ((S.map Prod.snd).take j).sum))
      else []).flatten = c1PosGo K b S
  | [], _ => rfl
  | e :: S, b => by
      rw [List.mapIdx_cons, List.flatten_cons, c1PosGo]
      have ih := c1PosGo_eq_mapIdx K S (b + e.2)
      simp only [List.map_cons, List.take_zero, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.sum_cons]
      congr 1
      rw [← ih]
      congr 2
      funext j x
      rw [Nat.add_assoc]

theorem c1LegPosOf_eq_posGo (K : ℕ) (S : List (Bool × ℕ)) : c1LegPosOf K S = c1PosGo K 0 S := by
  rw [← c1PosGo_eq_mapIdx K S 0]
  simp only [c1LegPosOf, Nat.zero_add]

variable {I : Type} {eI : BitEncoding I}

theorem c1_map_mapIdx_pair {α β : Type} (f : ℕ × α → β) (S : List α) :
    (S.mapIdx fun i e => (i, e)).map f = S.mapIdx fun i e => f (i, e) := by
  apply List.ext_getElem <;> simp

/-- **The positions of the legs from the items with their lengths**, as a program. -/
def c1LegPosOfP (K : ℕ) (sp : Program I (List (Bool × ℕ)) eI c1LpItB) : Program I (List ℕ) eI LNB :=
  let j : Program ((ℕ × (Bool × ℕ)) × I) ℕ _ NB := (projectFirst _ _).comp (projectFirst _ _)
  let e : Program ((ℕ × (Bool × ℕ)) × I) (Bool × ℕ) _ (prodBitEncoding BB NB) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let bb : Program ((ℕ × (Bool × ℕ)) × I) Bool _ BB := (projectFirst _ _).comp e
  let l : Program ((ℕ × (Bool × ℕ)) × I) ℕ _ NB := (projectSecond _ _).comp e
  let Ls : Program ((ℕ × (Bool × ℕ)) × I) (List ℕ) _ LNB := (mapFramedList (projectSecond BB NB)).comp (inProgram sp)
  let off : Program ((ℕ × (Bool × ℕ)) × I) ℕ _ NB := naturalListSum.comp ((takeFramedList NB).comp (j.fanout Ls))
  let rng : Program ((ℕ × (Bool × ℕ)) × I) (List ℕ) _ LNB := (framedPrefixRange unitBitEncoding).comp
    (l.fanout (constant _ (listBitEncoding unitBitEncoding) (List.replicate K ())))
  let sh : Program ((ℕ × (Bool × ℕ)) × I) (List ℕ) _ LNB := mapWithProgram rng (addP (entProgram NB) (inProgram off))
  (flattenFramedList NB).comp (mapWithProgram ((enumerateFramedList (prodBitEncoding BB NB)).comp sp)
    (ifProgram bb sh (constant _ LNB [])))

theorem c1LegPosOfP_run (K : ℕ) (sp : Program I (List (Bool × ℕ)) eI c1LpItB) (x : I) :
    (c1LegPosOfP K sp).run x = c1LegPosOf K (sp.run x) := by
  simp only [c1LegPosOfP, c1LegPosOf, Program.comp_run, flattenFramedList_run, mapWithProgram_run,
    enumerateFramedList_run, ifProgram_run, projectFirst_run, projectSecond_run, addP_run, entProgram_run,
    inProgram_run, naturalListSum_run, takeFramedList_run, Program.fanout_run, mapFramedList_run,
    framedPrefixRange_run, constant_run, List.length_replicate]
  have hps : (projectSecond BB NB).run = Prod.snd := funext fun p => by simp
  rw [hps, c1_map_mapIdx_pair]

/-! ## The positions of the legs of the code of a body -/

variable {n : ℕ}

theorem c1IdW_cons_of_ne {n : ℕ} (x : List (Fin n)) : ∀ (ys : List (List (Fin n))), ys ≠ [] → idW (x :: ys) = x ++ idW ys
  | [], h => (h rfl).elim
  | _ :: _, _ => rfl

theorem c1LeafCode_ne_nil : ∀ v : List (Fin n), leafCode v ≠ []
  | [] => by simp [leafCode]
  | [_] => by simp [leafCode]
  | _ :: _ :: _ => by simp [leafCode]

theorem c1IdW_leafCode_length : ∀ v : List (Fin n), (idW (leafCode v)).length = v.length
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
      have ih := c1IdW_leafCode_length (b :: w)
      change (idW ([a] :: leafCode (b :: w))).length = _
      rw [c1IdW_cons_of_ne _ _ (c1LeafCode_ne_nil _), List.length_append, ih]
      simp only [List.length_cons, List.length_nil]
      omega

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} (lo : Letter → Fin n)

/-- **The positions of the legs of the code of the arrangement of a body** are read off the items of a symbolic body
that spells it with their lengths, when its legs have at most `K` letters. -/
theorem c1PosGo_body (K : ℕ) : ∀ (bs : SBody P) (b : Body Letter (Section14Composite.Piece P)),
    BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) bs b →
    (∀ (ws' : List (List (Fin n))) (w : List (Fin n)), ArrItem.leg ws' w ∈ arrBodyItems Cat ws lo b →
      ws'.length ≤ K) →
    ∀ b0 : ℕ, c1PosGo K b0 (c1SBodyItemsL Cat ws bs) = (c1LegPosE (arrBodyItems Cat ws lo b) [[]]).map (· + b0)
  | .nil, .nil, _, _, b0 => by simp [c1SBodyItemsL, c1PosGo, arrBodyItems, c1LegPosE, idW]
  | .disc d r, .disc d' r', h, hK, b0 => by
      have ih := c1PosGo_body K r r' h.2 (fun ws' w hm => hK ws' w (List.mem_cons_of_mem _ hm)) (b0 + sFrontLen Cat ws d)
      simp only [c1SBodyItemsL, c1PosGo, Bool.false_eq_true, ↓reduceIte, List.nil_append, ih, arrBodyItems, c1LegPosE,
        List.map_map, List.length_map, ← sFrontLen_rel d d' h.1]
      congr 1
      funext x
      simp only [Function.comp_apply]
      omega
  | .leg w r, .leg w' r', h, hK, b0 => by
      have ih := c1PosGo_body K r r' h.2 (fun ws' w hm => hK ws' w (List.mem_cons_of_mem _ hm)) (b0 + sWLen Cat ws w)
      have hw : sWLen Cat ws w = w'.length := by rw [sWLen, h.1]
      have hle : w'.length ≤ K := by
        have h1 := hK _ _ List.mem_cons_self
        have h2 := length_leafCode_ge (w'.map lo)
        rw [List.length_map] at h2
        omega
      have hid : (idW (leafCode (w'.map lo))).length = w'.length := by
        rw [c1IdW_leafCode_length, List.length_map]
      rw [hw] at ih
      simp only [c1SBodyItemsL, c1PosGo, ↓reduceIte, ih, arrBodyItems, c1LegPosE, List.map_append, List.map_map, hid,
        hw, Nat.min_eq_left hle]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      omega
  | .nil, .disc _ _, h, _, _ => h.elim
  | .nil, .leg _ _, h, _, _ => h.elim
  | .disc _ _, .nil, h, _, _ => h.elim
  | .disc _ _, .leg _ _, h, _, _ => h.elim
  | .leg _ _, .nil, h, _, _ => h.elim
  | .leg _ _, .disc _ _, h, _, _ => h.elim

/-- **The positions of the legs of the code of the arrangement of a body from its tokens**, as a program. -/
def c1LegPosPC (K : ℕ) (lensP : Program I (List ℕ) eI LNB) (bP : Program I (List (DTok P)) eI (dtoksBits P)) :
    Program I (List ℕ) eI LNB :=
  c1LegPosOfP K (c1LpItemsP lensP bP)

/-- **The program prints the positions of the legs of the code of the arrangement of a body**, from the tokens of a
symbolic body that spells it, when its legs have at most `K` letters. -/
theorem c1LegPosPC_run (K : ℕ) (lensP : Program I (List ℕ) eI LNB) (bP : Program I (List (DTok P)) eI (dtoksBits P))
    (x : I) (hl : lensP.run x = wordLens (Cat.plusProgram ws)) {bs : SBody P}
    {b : Body Letter (Section14Composite.Piece P)}
    (hrel : BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) bs b) (hb : bP.run x = Body.stoks Cat ws bs)
    (hK : ∀ (ws' : List (List (Fin n))) (w : List (Fin n)), ArrItem.leg ws' w ∈ arrBodyItems Cat ws lo b →
      ws'.length ≤ K) :
    (c1LegPosPC K lensP bP).run x = c1LegPosE (arrBodyItems Cat ws lo b) [[]] := by
  rw [c1LegPosPC, c1LegPosOfP_run, c1LpItemsP_run lensP bP x Cat ws hl bs hb, c1LegPosOf_eq_posGo,
    c1PosGo_body lo K bs b hrel hK 0]
  simp

end Positions

/-! ## The positions of the legs of the keys of Rule 1 at the root with seams -/

section Instance

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLensProgram wordLensProgram_run)
open SymPlGH SymPlGH.Core
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod
local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐬𝐜" => plusSeamCands X
/-- The letters of the expansion. -/
local notation "𝐥𝐨" => (plusX X 𝐑 𝐞𝐱).letterOf

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- **The positions of the legs of the code of the arrangement of the body of every entry of Rule 1 at the root with
seams are printed by one program** of the input and the row of the entry (Lemma 14.36): at an outcome, at a row whose
disc is a construction (C1), with or without a local tensor in its port, the positions of the legs in the front of the
code of the arrangement of its body, with the unshortened fronts of its discs. -/
theorem c1EntryLegPos_exists :
    ∃ legPosP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length),
          ∀ (p : Word) (lam : Option (Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            (plusRunList' X H.concrete 𝐬𝐜 x)[t].1 = .local p lam b →
            legPosP.run (x, t) = c1LegPosE (arrBodyItems 𝐂 r.program 𝐥𝐨 b) [[]] := by
  obtain ⟨toksP, htoks⟩ := discRootToksS_exists X H.concrete 𝐬𝐜 H.mapCosts
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  obtain ⟨jp, hj⟩ := plusFamilyRowPS_exists X H
  refine ⟨c1LegPosPC (c1SharedN X) (c1LensP X H) (c1BodyToksAP (toksP.comp (projectFirst _ _)) jp), ?_⟩
  intro x r root h t ht p lam b hb
  obtain ⟨Δs, hΔs, hDR⟩ := sDiscAtS_of_discAt' X H.concrete 𝐬𝐜 h (plusRunDisc'_at_run X H h)
  have hfam := hj x r root h t ht
  rw [hb] at hfam
  obtain ⟨bs, hbs, hbt⟩ := c1BodyToksAP_run 𝐂 r.program (toksP.comp (projectFirst _ _)) jp (x, t) hDR
    (by rw [Program.comp_run, projectFirst_run]; exact htoks x r root h Δs hΔs) rfl hfam
  have hB := c1ArrCanon_bnd X H (N := c1SharedN X) (le_max_left _ _) le_rfl x r root h t ht p lam b hb
  refine c1LegPosPC_run 𝐥𝐨 (c1SharedN X) (c1LensP X H) _ (x, t) ?_ hbs hbt ?_
  · simp only [c1LensP, Program.comp_run, projectFirst_run, plusDiscWsP_run X H.concrete h, wordLensProgram_run]
  · intro ws' w hm
    exact (hB.1.2 _ (List.mem_map.mpr ⟨_, hm, rfl⟩)).1.1

end Instance

end SymPlGH.Paper.Section14Record
