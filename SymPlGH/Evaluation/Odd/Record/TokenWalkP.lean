module

public import SymPlGH.Evaluation.Odd.Record.TokenWalk
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkParams
public import SymPlGH.Evaluation.Odd.Record.Even.EvenNodeSlots
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# The definitions of a fold over the postfix tokens as a program

Lemmas 14.36 and 14.37: the definitions of the nodes read at their sites over the postfix tokens
(`siteDefsT`) are computed by a program on an environment, from which programs read the tokens, the data at a token
and the blocks (`siteDefsProgram`, `siteDefsProgram_run`):

* the pass of the sites is a threaded fold over the data of the tokens from the last down (`sitesStepDP`); a step
  stacks at most one more site and gives one site, and the skip mark is a first token or a token, so every state of the
  fold is linear in the input of the fold (`sitesStepD_sizeBound`);
* the pass runs over the segment of the `m` tokens from a token `a`, the data of its token `p` read at the token `a + p`
  of the environment, the site of the root read off the input on top of the stack (`segSitesProgram`, `segSitesProgram_run`); the
  sites of all the tokens are those of the segment of all of them (`sitesP`);
* the blocks of the tokens are mapped over the tokens with the environment, the start of the definitions and the sites
  retained, and flattened (`tokenBlockProgram`, `siteDefsProgram`);
* a block given by a fixed template of offsets in the blocks of the two arms of a node is placed at those blocks
  (`placeTemplate`, `placeTemplateProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound stateAfter)
open SymPlGH.Record.Direct (liftBits liftPairBits liftBitBound liftPairBits_size_le)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef foldDefsBits foldDefBits framePieceBits)

/-! ## The data of the passes and their bits -/

section Data

/-- **The data of a token read by the pass of the sites**: the token, the first token of its subterm, whether it is a
composite read through its arms, whether it is a tensor product, and the permutations of the input and output words of
the subterm rooted at the token before it. -/
abbrev SiteTok (H : Type) := ℕ × ℕ × Bool × Bool × H × H

/-- The state of the pass of the sites: the stack of sites, the skip mark and the sites given. -/
abbrev SitesSt (H : Type) := List (H × H) × ℕ × List (Option (H × H))

/-- The data retained by the blocks of the tokens: the environment, the start of the definitions and the sites. -/
abbrev BlockRet (E H : Type) := E × ℕ × List (Option (H × H))

variable (H : Type) [Fintype H]

/-- The bits of the data of a token. -/
abbrev siteTokBits : BitEncoding (SiteTok H) :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding BB (liftPairBits H))))

/-- The bits of a state of the pass of the sites. -/
abbrev sitesStBits : BitEncoding (SitesSt H) :=
  prodBitEncoding (listBitEncoding (liftPairBits H))
    (prodBitEncoding NB (listBitEncoding (optionBitEncoding (liftPairBits H))))

/-- The bits of a site of a token: the token, the offset and the site. -/
abbrev siteDBits : BitEncoding (ℕ × ℕ × H × H) := prodBitEncoding NB (prodBitEncoding NB (liftPairBits H))

/-- The bits of the data retained by the blocks of the tokens. -/
abbrev blockRetBits {E : Type} (eE : BitEncoding E) : BitEncoding (BlockRet E H) :=
  prodBitEncoding eE (prodBitEncoding NB (listBitEncoding (optionBitEncoding (liftPairBits H))))

end Data

/-! ## The pass of the sites on the data of the tokens -/

section Step

variable {H : Type} [Group H]

/-- **The sites pushed at the site on top of the stack** by one step of the pass of the sites: those of the first and
second arms of a composite read through its arms, those of the left and right arms of a tensor product (the
permutations of the input and output words of the right arm given); nothing at another root. -/
def sitesPush (c8 c9 : Bool) (pin pout : H) : Option (H × H) → List (H × H)
  | some (ρ, s) =>
      if c8 = true then [(ρ, 1), (ρ, s)]
      else if c9 = true then [(ρ, s), (permLift pout ρ, permTwist pin pout ρ * s)] else []
  | none => []

/-- **One step of the pass of the sites on the data of a token.** -/
def sitesStepD (st : SitesSt H) (x : SiteTok H) : SitesSt H :=
  if st.2.1 ≤ x.1 then (st.1, st.2.1, none :: st.2.2)
  else (sitesPush x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 st.1.head? ++ st.1.tail,
    if (st.1.head?.isSome && !(x.2.2.1 || x.2.2.2.1)) = true then min x.2.1 x.1 else st.2.1, st.1.head? :: st.2.2)

/-- **The data of the token `p`.** -/
def siteTok (tag start : ℕ → ℕ) (isl : ℕ → Bool) (inPt outPt : ℕ → H) (p : ℕ) : SiteTok H :=
  (p, start p, decide (tag p = 8) && !isl p, decide (tag p = 9), inPt (p - 1), outPt (p - 1))

/-- **The step on the data of a token is the step of the pass of the sites.** -/
theorem sitesStepD_siteTok (tag start : ℕ → ℕ) (isl : ℕ → Bool) (inPt outPt : ℕ → H) (p : ℕ) (st : SitesSt H) :
    sitesStepD st (siteTok tag start isl inPt outPt p) = sitesStep tag start isl inPt outPt p st := by
  obtain ⟨K, b, out⟩ := st
  unfold sitesStepD siteTok sitesStep
  dsimp only
  by_cases hb : b ≤ p
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb]
    cases K with
    | nil => simp [sitesPush]
    | cons a K =>
        obtain ⟨ρ, s⟩ := a
        by_cases h8 : tag p = 8
        · by_cases hi : isl p = true
          · simp [sitesPush, h8, hi]
          · simp [sitesPush, h8, hi]
        · by_cases h9 : tag p = 9
          · simp [sitesPush, h9]
          · simp [sitesPush, h8, h9]

variable [Fintype H]

-- the encoding of the input of a step: the state and the data of the token
local notation "XB" => prodBitEncoding (sitesStBits H) (siteTokBits H)

/-- **One step of the pass of the sites as a program.** -/
def sitesStepDP : Program (SitesSt H × SiteTok H) (SitesSt H) XB (sitesStBits H) :=
  let stk : Program (SitesSt H × SiteTok H) (List (H × H)) XB (listBitEncoding (liftPairBits H)) :=
    (projectFirst _ _).comp (projectFirst _ _)
  let mk : Program (SitesSt H × SiteTok H) ℕ XB NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let out : Program (SitesSt H × SiteTok H) (List (Option (H × H))) XB
      (listBitEncoding (optionBitEncoding (liftPairBits H))) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let tp : Program (SitesSt H × SiteTok H) ℕ XB NB := (projectFirst _ _).comp (projectSecond _ _)
  let ts : Program (SitesSt H × SiteTok H) ℕ XB NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let fin : Program (SitesSt H × SiteTok H) (Bool × Bool × H × H) XB
      (prodBitEncoding BB (prodBitEncoding BB (liftPairBits H))) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let hd : Program (SitesSt H × SiteTok H) (Option (H × H)) XB (optionBitEncoding (liftPairBits H)) :=
    (selectOptionalFramedList (liftPairBits H)).comp ((constant _ NB 0).fanout stk)
  let tl : Program (SitesSt H × SiteTok H) (List (H × H)) XB (listBitEncoding (liftPairBits H)) :=
    (dropVariableFramedList (liftPairBits H)).comp ((constant _ NB 1).fanout stk)
  let push : Program (SitesSt H × SiteTok H) (List (H × H)) XB (listBitEncoding (liftPairBits H)) :=
    (ofFiniteDomain (prodBitEncoding (prodBitEncoding BB (prodBitEncoding BB (liftPairBits H)))
      (optionBitEncoding (liftPairBits H))) (listBitEncoding (liftPairBits H))
        fun y => sitesPush y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2).comp (fin.fanout hd)
  let setB : Program (SitesSt H × SiteTok H) Bool XB BB :=
    (ofFiniteDomain (prodBitEncoding (prodBitEncoding BB (prodBitEncoding BB (liftPairBits H)))
      (optionBitEncoding (liftPairBits H))) BB fun y => y.2.isSome && !(y.1.1 || y.1.2.1)).comp (fin.fanout hd)
  let skip := leP mk tp
  (ifProgram skip stk (appP push tl)).fanout ((ifProgram skip mk (ifProgram setB (ifProgram (leP ts tp) ts tp) mk)).fanout
    (consP (ifProgram skip (constant _ (optionBitEncoding (liftPairBits H)) none) hd) out))

/-- Running the site step program performs the site step. -/
@[simp] theorem sitesStepDP_run (st : SitesSt H) (x : SiteTok H) :
    (sitesStepDP (H := H)).run (st, x) = sitesStepD st x := by
  obtain ⟨K, b, out⟩ := st
  obtain ⟨p, sp, c8, c9, pin, pout⟩ := x
  simp only [sitesStepDP, sitesStepD, ifProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, leP_run, appP_run, consP_run, constant_run, selectOptionalFramedList_run,
    dropVariableFramedList_run, ofFiniteDomain_run, List.drop_one, List.head?_eq_getElem?]
  by_cases hb : b ≤ p
  · simp [hb]
  · by_cases hsp : sp ≤ p <;> simp [hb, hsp, min_def]

end Step

/-! ## The sizes of the states of the pass of the sites -/

section Size

variable {H : Type} [Group H] [Fintype H]

omit [Fintype H] in
/-- A site push adds at most two entries. -/
theorem length_sitesPush (c8 c9 : Bool) (pin pout : H) (o : Option (H × H)) :
    (sitesPush c8 c9 pin pout o).length ≤ 2 := by
  cases o with
  | none => simp [sitesPush]
  | some a =>
      obtain ⟨ρ, s⟩ := a
      unfold sitesPush
      split_ifs <;> simp

omit [Fintype H] in
/-- **One step of the pass of the sites** stacks at most one more site, gives one site, and keeps the skip mark or sets
it at most to the token. -/
theorem sitesStepD_bounds (st : SitesSt H) (x : SiteTok H) :
    (sitesStepD st x).1.length ≤ st.1.length + 1 ∧ (sitesStepD st x).2.2.length = st.2.2.length + 1 ∧
      ((sitesStepD st x).2.1 = st.2.1 ∨ (sitesStepD st x).2.1 ≤ x.1) := by
  obtain ⟨K, b, out⟩ := st
  unfold sitesStepD
  dsimp only
  by_cases hb : b ≤ x.1
  · rw [ite_eq_left hb]
    simp
  · rw [ite_eq_right hb]
    refine ⟨?_, by simp, ?_⟩
    · cases K with
      | nil => simp [sitesPush]
      | cons a K =>
          have := length_sitesPush x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 (some a)
          simp only [List.head?_cons, List.tail_cons, List.length_append, List.length_cons]
          omega
    · dsimp only
      split_ifs
      · exact Or.inr (min_le_right _ _)
      · exact Or.inl rfl

omit [Fintype H] in
/-- **The pass of the sites over a list of tokens** stacks at most one more site and gives one site per token, and
leaves the skip mark or a mark at most one of the tokens. -/
theorem foldl_sitesStepD_bounds : ∀ (ds : List (SiteTok H)) (st : SitesSt H),
    (ds.foldl sitesStepD st).1.length ≤ st.1.length + ds.length ∧
      (ds.foldl sitesStepD st).2.2.length = st.2.2.length + ds.length ∧
      ((ds.foldl sitesStepD st).2.1 = st.2.1 ∨ ∃ x ∈ ds, (ds.foldl sitesStepD st).2.1 ≤ x.1)
  | [], st => by simp
  | x :: ds, st => by
      obtain ⟨h1, h2, h3⟩ := sitesStepD_bounds st x
      obtain ⟨i1, i2, i3⟩ := foldl_sitesStepD_bounds ds (sitesStepD st x)
      rw [List.foldl_cons]
      refine ⟨by simp only [List.length_cons]; omega, by rw [i2, h2, List.length_cons]; omega, ?_⟩
      rcases i3 with e | ⟨y, hy, hle⟩
      · rw [e]
        rcases h3 with e' | hle
        · exact Or.inl e'
        · exact Or.inr ⟨x, List.mem_cons_self, hle⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hle⟩

/-- **Every state of the pass of the sites is linear in the input of the fold.** -/
theorem sitesStepD_sizeBound :
    IntermediateStateSizeBound (sitesStBits H) (siteTokBits H) (fun i => sitesStepD i.1 i.2)
      (monomialMajorant (6 * (3 * liftBitBound H + 1) + 18) 1) := by
  intro st entries consumed remaining hsplit
  have hst : stateAfter (fun i : SitesSt H × SiteTok H => sitesStepD i.1 i.2) st consumed =
      consumed.foldl sitesStepD st := rfl
  rw [hst, monomialMajorant_eval, pow_one]
  obtain ⟨h1, h2, h3⟩ := foldl_sitesStepD_bounds consumed st
  generalize consumed.foldl sitesStepD st = st' at h1 h2 h3 ⊢
  obtain ⟨K, b, out⟩ := st
  obtain ⟨K', b', out'⟩ := st'
  dsimp only at h1 h2 h3
  have hE : consumed.length ≤ (listBitEncoding (siteTokBits H)).size entries := by
    have := length_le_listBitEncodingSize (siteTokBits H) entries
    rw [hsplit, List.length_append] at this
    rw [hsplit]
    omega
  have hmark : natBitEncoding.size b' ≤ natBitEncoding.size b + (listBitEncoding (siteTokBits H)).size entries := by
    rcases h3 with e | ⟨x, hx, hle⟩
    · rw [e]
      omega
    · have hxE : (siteTokBits H).size x ≤ (listBitEncoding (siteTokBits H)).size entries :=
        elementSize_le_listBitEncodingSize _ (by rw [hsplit]; exact List.mem_append_left _ hx)
      have h1x : natBitEncoding.size b' ≤ natBitEncoding.size x.1 := natBitEncoding_size_mono hle
      have h2x : natBitEncoding.size x.1 ≤ (siteTokBits H).size x := by
        simp only [siteTokBits, prodBitEncoding_size, NB]
        omega
      omega
  have hstk : (listBitEncoding (liftPairBits H)).size K' ≤ 2 * (K'.length * (3 * liftBitBound H + 1 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun v _ => liftPairBits_size_le v
  have hout : (listBitEncoding (optionBitEncoding (liftPairBits H))).size out' ≤
      2 * (out'.length * (3 * liftBitBound H + 1 + 1 + 1) + 1) := by
    refine listBitEncoding_size_le _ _ _ fun v _ => ?_
    cases v with
    | none => simp
    | some p =>
        have := liftPairBits_size_le p
        simp only [optionBitEncoding_size_some]
        omega
  have hK : K.length ≤ (listBitEncoding (liftPairBits H)).size K := length_le_listBitEncodingSize _ _
  have hO : out.length ≤ (listBitEncoding (optionBitEncoding (liftPairBits H))).size out :=
    length_le_listBitEncodingSize _ _
  simp only [TM2ThreadedListFold.inputEncoding, sitesStBits, prodBitEncoding_size]
  generalize (listBitEncoding (siteTokBits H)).size entries = E at hE hmark ⊢
  generalize liftBitBound H = c at hstk hout ⊢
  generalize (listBitEncoding (liftPairBits H)).size K = L0 at hK ⊢
  generalize (listBitEncoding (optionBitEncoding (liftPairBits H))).size out = O0 at hO ⊢
  generalize (listBitEncoding (liftPairBits H)).size K' = L at hstk ⊢
  generalize (listBitEncoding (optionBitEncoding (liftPairBits H))).size out' = O at hout ⊢
  have hA : K'.length ≤ L0 + E := by omega
  have hB : out'.length ≤ O0 + E := by omega
  generalize K'.length = A at hA hstk
  generalize out'.length = B at hB hout
  have hA' : A * (3 * c + 2) ≤ (L0 + E) * (3 * c + 2) := Nat.mul_le_mul_right _ hA
  have hB' : B * (3 * c + 3) ≤ (O0 + E) * (3 * c + 3) := Nat.mul_le_mul_right _ hB
  nlinarith

/-- **The pass of the sites as a threaded fold over the data of the tokens.** -/
def sitesFoldProgram : Program (SitesSt H × List (SiteTok H)) (SitesSt H)
    (prodBitEncoding (sitesStBits H) (listBitEncoding (siteTokBits H))) (sitesStBits H) :=
  threadedListFold (sitesStBits H) (siteTokBits H) sitesStepDP (6 * (3 * liftBitBound H + 1) + 18) 1 (by
    have h : (sitesStepDP (H := H)).run = fun i => sitesStepD i.1 i.2 := funext fun i => sitesStepDP_run i.1 i.2
    rw [h]
    exact sitesStepD_sizeBound)

/-- Running the site fold program folds the site step. -/
@[simp] theorem sitesFoldProgram_run (st : SitesSt H) (xs : List (SiteTok H)) :
    (sitesFoldProgram (H := H)).run (st, xs) = xs.foldl sitesStepD st := by
  simp only [sitesFoldProgram, threadedListFold_run, TM2ThreadedListFold.foldWords, sitesStepDP_run]

end Size

/-! ## The passes on an environment -/

section Env

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))

/-- **The positions of the entries of a list.** -/
def rangeOfProgram : Program (List A) (List ℕ) (listBitEncoding eA) (listBitEncoding NB) :=
  (mapFramedList (projectFirst NB eA)).comp (enumerateFramedList eA)

/-- Running `rangeOfProgram` gives the index range of the list. -/
@[simp] theorem rangeOfProgram_run (l : List A) : (rangeOfProgram eA).run l = List.range l.length := by
  simp [rangeOfProgram, List.mapIdx_eq_ofFn, List.ofFn_eq_map, Function.comp_def, List.map_coe_finRange_eq_range]

omit [Group H] in
/-- **The data of a token as a program** on the environment. -/
def siteTokProgram : Program (E × ℕ) (SiteTok H) (prodBitEncoding eE NB) (siteTokBits H) :=
  let e : Program (E × ℕ) E (prodBitEncoding eE NB) eE := projectFirst _ _
  let p : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB := projectSecond _ _
  let pm := subP p (constant _ NB 1)
  p.fanout (startP.fanout ((andBP (isNatProgram tagP 8) (notP islP)).fanout ((isNatProgram tagP 9).fanout
    ((inPtP.comp (e.fanout pm)).fanout (outPtP.comp (e.fanout pm))))))

omit [Group H] in
/-- Running `siteTokProgram` computes the site token at a position. -/
@[simp] theorem siteTokProgram_run (e : E) (p : ℕ) :
    (siteTokProgram eE tagP startP islP inPtP outPtP).run (e, p) =
      siteTok (fun q => tagP.run (e, q)) (fun q => startP.run (e, q)) (fun q => islP.run (e, q))
        (fun q => inPtP.run (e, q)) (fun q => outPtP.run (e, q)) p := by
  simp [siteTokProgram, siteTok]

/-! ### The segment of the tokens of a subterm -/

/-- **The bits of the environment of a segment of the tokens**: the environment, the first token `a` of the segment
and its number `m` of tokens. -/
abbrev segEnvBits : BitEncoding (E × ℕ × ℕ) := prodBitEncoding eE (prodBitEncoding NB NB)

/-- **The token of the environment at a token of a segment**: the token `p` of the segment starting at `a` is the token
`a + p`. -/
def segAtProgram : Program ((E × ℕ × ℕ) × ℕ) (E × ℕ) (prodBitEncoding (segEnvBits eE) NB) (prodBitEncoding eE NB) :=
  ((projectFirst _ _).comp (projectFirst _ _)).fanout
    (addP ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))) (projectSecond _ _))

/-- Running `segAtProgram` shifts the position by the segment start. -/
@[simp] theorem segAtProgram_run (e : E) (a m p : ℕ) : (segAtProgram eE).run ((e, a, m), p) = (e, a + p) := by
  simp [segAtProgram]

/-- **The tokens of a segment**: the `m` tokens of the environment from the token `a`. -/
def segToksProgram : Program (E × ℕ × ℕ) (List A) (segEnvBits eE) (listBitEncoding eA) :=
  (takeFramedList eA).comp (((projectSecond _ _).comp (projectSecond _ _)).fanout ((dropVariableFramedList eA).comp
    (((projectFirst _ _).comp (projectSecond _ _)).fanout (toksP.comp (projectFirst _ _)))))

/-- Running `segToksProgram` gives the segment of the tokens. -/
@[simp] theorem segToksProgram_run (e : E) (a m : ℕ) :
    (segToksProgram eE eA toksP).run (e, a, m) = ((toksP.run e).drop a).take m := by
  simp [segToksProgram]

/-- The tag of a token of a segment. -/
def segTagProgram : Program ((E × ℕ × ℕ) × ℕ) ℕ (prodBitEncoding (segEnvBits eE) NB) NB := tagP.comp (segAtProgram eE)

/-- Running `segTagProgram` reads the tag at the shifted position. -/
@[simp] theorem segTagProgram_run (e : E) (a m p : ℕ) : (segTagProgram eE tagP).run ((e, a, m), p) = tagP.run (e, a + p) := by
  simp [segTagProgram]

/-- **The first token of the subterm at a token of a segment**, counted from the first token of the segment. -/
def segStartProgram : Program ((E × ℕ × ℕ) × ℕ) ℕ (prodBitEncoding (segEnvBits eE) NB) NB :=
  subP (startP.comp (segAtProgram eE)) ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))

/-- Running `segStartProgram` reads the start at the shifted position, relative to the segment. -/
@[simp] theorem segStartProgram_run (e : E) (a m p : ℕ) :
    (segStartProgram eE startP).run ((e, a, m), p) = startP.run (e, a + p) - a := by
  simp [segStartProgram]

/-- The offset of the word nodes at a token of a segment. -/
def segOffProgram : Program ((E × ℕ × ℕ) × ℕ) ℕ (prodBitEncoding (segEnvBits eE) NB) NB := offP.comp (segAtProgram eE)

/-- Running `segOffProgram` reads the offset at the shifted position. -/
@[simp] theorem segOffProgram_run (e : E) (a m p : ℕ) : (segOffProgram eE offP).run ((e, a, m), p) = offP.run (e, a + p) := by
  simp [segOffProgram]

/-- Whether the node at a token of a segment is read as one block. -/
def segIslProgram : Program ((E × ℕ × ℕ) × ℕ) Bool (prodBitEncoding (segEnvBits eE) NB) BB := islP.comp (segAtProgram eE)

/-- Running `segIslProgram` reads the island flag at the shifted position. -/
@[simp] theorem segIslProgram_run (e : E) (a m p : ℕ) : (segIslProgram eE islP).run ((e, a, m), p) = islP.run (e, a + p) := by
  simp [segIslProgram]

omit [Group H] in
/-- The permutation of the input word of the subterm at a token of a segment. -/
def segInPtProgram : Program ((E × ℕ × ℕ) × ℕ) H (prodBitEncoding (segEnvBits eE) NB) (liftBits H) :=
  inPtP.comp (segAtProgram eE)

omit [Group H] in
/-- Running `segInPtProgram` reads the input point at the shifted position. -/
@[simp] theorem segInPtProgram_run (e : E) (a m p : ℕ) :
    (segInPtProgram eE inPtP).run ((e, a, m), p) = inPtP.run (e, a + p) := by
  simp [segInPtProgram]

omit [Group H] in
/-- The permutation of the output word of the subterm at a token of a segment. -/
def segOutPtProgram : Program ((E × ℕ × ℕ) × ℕ) H (prodBitEncoding (segEnvBits eE) NB) (liftBits H) :=
  outPtP.comp (segAtProgram eE)

omit [Group H] in
/-- Running `segOutPtProgram` reads the output point at the shifted position. -/
@[simp] theorem segOutPtProgram_run (e : E) (a m p : ℕ) :
    (segOutPtProgram eE outPtP).run ((e, a, m), p) = outPtP.run (e, a + p) := by
  simp [segOutPtProgram]

/-- **The sites of the tokens of a segment as a program**: the pass of the sites over the data of the tokens of the
segment, from the last down, the site of the root read off the input on top of the stack and the skip mark above the
tokens. -/
def segSitesProgram : Program ((E × ℕ × ℕ) × (H × H)) (List (Option (H × H)))
    (prodBitEncoding (segEnvBits eE) (liftPairBits H)) (listBitEncoding (optionBitEncoding (liftPairBits H))) :=
  let g : Program ((E × ℕ × ℕ) × (H × H)) (E × ℕ × ℕ) (prodBitEncoding (segEnvBits eE) (liftPairBits H))
      (segEnvBits eE) := projectFirst _ _
  let tk := (segToksProgram eE eA toksP).comp g
  let init : Program ((E × ℕ × ℕ) × (H × H)) (SitesSt H) (prodBitEncoding (segEnvBits eE) (liftPairBits H))
      (sitesStBits H) :=
    (singleProgram (projectSecond _ _)).fanout (((lengthFramedList eA).comp tk).fanout (constant _ _ []))
  let toks : Program ((E × ℕ × ℕ) × (H × H)) (List (SiteTok H)) (prodBitEncoding (segEnvBits eE) (liftPairBits H))
      (listBitEncoding (siteTokBits H)) :=
    (retainedWordRow (siteTokProgram (segEnvBits eE) (segTagProgram eE tagP) (segStartProgram eE startP) (segIslProgram eE islP)
      (segInPtProgram eE inPtP) (segOutPtProgram eE outPtP))).comp (g.fanout ((reverseFramedList NB).comp ((rangeOfProgram eA).comp tk)))
  (projectSecond _ _).comp ((projectSecond _ _).comp (sitesFoldProgram.comp (init.fanout toks)))

/-- **The program of the sites of a segment gives the sites of its tokens** (`tokenSites`) at the data read from the
environment at the tokens of the segment. -/
theorem segSitesProgram_run (e : E) (a m : ℕ) (ρ σ : H) :
    (segSitesProgram eE eA toksP tagP startP islP inPtP outPtP).run ((e, a, m), (ρ, σ)) =
      tokenSites (fun p => tagP.run (e, a + p)) (fun p => startP.run (e, a + p) - a) (fun p => islP.run (e, a + p))
        (fun p => inPtP.run (e, a + p)) (fun p => outPtP.run (e, a + p))
        (((toksP.run e).drop a).take m).length ρ σ := by
  simp only [segSitesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, singleProgram_run,
    constant_run, lengthFramedList_run, retainedWordRow_run, reverseFramedList_run, rangeOfProgram_run, sitesFoldProgram_run,
    siteTokProgram_run, segToksProgram_run, segTagProgram_run, segStartProgram_run, segIslProgram_run, segInPtProgram_run, segOutPtProgram_run]
  unfold tokenSites
  rw [List.foldl_map, List.foldl_reverse, List.range_eq_range']
  simp only [sitesStepD_siteTok]

/-- **The sites of the tokens as a program**: the sites of the segment of all the tokens of the environment, the site
`(ρ₀, σ₀)` of the root on top of the stack. -/
def sitesP (ρ₀ σ₀ : H) : Program E (List (Option (H × H))) eE (listBitEncoding (optionBitEncoding (liftPairBits H))) :=
  (segSitesProgram eE eA toksP tagP startP islP inPtP outPtP).comp (((Program.identity eE).fanout ((constant eE NB 0).fanout
    ((lengthFramedList eA).comp toksP))).fanout (constant eE (liftPairBits H) (ρ₀, σ₀)))

/-- **The program of the sites gives the sites of the tokens** (`tokenSites`) at the data read from the
environment. -/
theorem sitesP_run (ρ₀ σ₀ : H) (e : E) :
    (sitesP eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run e =
      tokenSites (fun q => tagP.run (e, q)) (fun q => startP.run (e, q)) (fun q => islP.run (e, q))
        (fun q => inPtP.run (e, q)) (fun q => outPtP.run (e, q)) (toksP.run e).length ρ₀ σ₀ := by
  simp only [sitesP, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run, lengthFramedList_run,
    segSitesProgram_run, Nat.zero_add, Nat.sub_zero, List.drop_zero, List.take_length]

omit [Group H] in
/-- **The number of tokens with a site before a token, as a program.** -/
def siteCountProgram {I : Type} {eI : BitEncoding I}
    (sites : Program I (List (Option (H × H))) eI (listBitEncoding (optionBitEncoding (liftPairBits H))))
    (j : Program I ℕ eI NB) : Program I ℕ eI NB :=
  (lengthFramedList _).comp ((filterFramedList (optionIsSome (liftPairBits H))).comp
    ((takeFramedList _).comp (j.fanout sites)))

omit [Group H] in
/-- Running `siteCountProgram` computes the site count. -/
@[simp] theorem siteCountProgram_run {I : Type} {eI : BitEncoding I}
    (sites : Program I (List (Option (H × H))) eI (listBitEncoding (optionBitEncoding (liftPairBits H))))
    (j : Program I ℕ eI NB) (i : I) :
    (siteCountProgram sites j).run i = siteCount (sites.run i) (j.run i) := by
  simp only [siteCountProgram, siteCount, Program.comp_run, Program.fanout_run, takeFramedList_run, filterFramedList_run,
    lengthFramedList_run, List.countP_eq_length_filter]
  rfl

variable {r₀ : ℕ} (W : ℕ)
  (blockCP blockTP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀)
    (prodBitEncoding eE (prodBitEncoding (siteDBits H) (prodBitEncoding NB NB))) (foldDefsBits r₀))
  (blockLP : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r₀) (prodBitEncoding eE (siteDBits H)) (foldDefsBits r₀))

omit [Group H] in
/-- **The block of a token as a program**, on the environment, the start of the definitions and the sites, every block
of width `W`. -/
def tokenBlockProgram : Program (BlockRet E H × ℕ) (FoldDefs r₀) (prodBitEncoding (blockRetBits H eE) NB) (foldDefsBits r₀) :=
  let I := prodBitEncoding (liftPairBits H) (prodBitEncoding (blockRetBits H eE) NB)
  let e : Program ((H × H) × (BlockRet E H × ℕ)) E I eE :=
    (projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let base : Program ((H × H) × (BlockRet E H × ℕ)) ℕ I NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _)))
  let sites : Program ((H × H) × (BlockRet E H × ℕ)) (List (Option (H × H))) I
      (listBitEncoding (optionBitEncoding (liftPairBits H))) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _)))
  let p : Program ((H × H) × (BlockRet E H × ℕ)) ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  let ρs : Program ((H × H) × (BlockRet E H × ℕ)) (H × H) I (liftPairBits H) := projectFirst _ _
  let pm := subP p (constant _ NB 1)
  let tg := tagP.comp (e.fanout p)
  let site := p.fanout ((offP.comp (e.fanout (startP.comp (e.fanout p)))).fanout ρs)
  let bf := addP base (multiplication.comp ((constant _ NB W).fanout
    (siteCountProgram sites (subP (startP.comp (e.fanout pm)) (constant _ NB 1)))))
  let bg := addP base (multiplication.comp ((constant _ NB W).fanout (siteCountProgram sites pm)))
  let withSite := ifProgram (andBP (isNatProgram tg 8) (notP (islP.comp (e.fanout p))))
    (blockCP.comp (e.fanout (site.fanout (bf.fanout bg))))
    (ifProgram (isNatProgram tg 9) (blockTP.comp (e.fanout (site.fanout (bf.fanout bg)))) (blockLP.comp (e.fanout site)))
  optCaseE (getDP (projectSecond _ _) ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))) none)
    withSite (constant _ _ [])

omit [Group H] in
/-- Running `tokenBlockProgram` computes the token block. -/
@[simp] theorem tokenBlockProgram_run (e : E) (base : ℕ) (sites : List (Option (H × H))) (p : ℕ) :
    (tokenBlockProgram eE tagP startP offP islP W blockCP blockTP blockLP).run ((e, base, sites), p) =
      tokenBlock W base (fun q => tagP.run (e, q)) (fun q => startP.run (e, q)) (fun q => islP.run (e, q))
        (fun q => offP.run (e, q)) sites (fun x bf bg => blockCP.run (e, (x, (bf, bg))))
        (fun x bf bg => blockTP.run (e, (x, (bf, bg)))) (fun x => blockLP.run (e, x)) p := by
  unfold tokenBlockProgram tokenBlock
  rw [optCaseE_run]
  simp only [getDP_run, Program.comp_run, projectFirst_run, projectSecond_run]
  cases sites.getD p none with
  | none => simp
  | some a =>
      obtain ⟨ρ, s⟩ := a
      simp only [ifProgram_run, andBP_run, isNatProgram_run, notP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, addP_run, subP_run, constant_run, multiplication_run, siteCountProgram_run]
      by_cases h8 : tagP.run (e, p) = 8
      · by_cases hi : islP.run (e, p) = true
        · simp [h8, hi]
        · simp [h8, hi]
      · by_cases h9 : tagP.run (e, p) = 9
        · simp [h9]
        · simp [h8, h9]

omit [Group H] in
/-- **The blocks of the tokens as a program**: the block of every token of the environment, in their order. -/
def siteDefsProgram : Program (BlockRet E H) (FoldDefs r₀) (blockRetBits H eE) (foldDefsBits r₀) :=
  (flattenFramedList (foldDefBits r₀)).comp ((retainedWordRow (tokenBlockProgram eE tagP startP offP islP W blockCP blockTP
    blockLP)).comp ((Program.identity (blockRetBits H eE)).fanout ((rangeOfProgram eA).comp (toksP.comp (projectFirst _ _)))))

omit [Group H] in
/-- **The program of the blocks gives the definitions over the tokens** (`siteDefsT`) at the data read from the
environment. -/
theorem siteDefsProgram_run (e : E) (base : ℕ) (sites : List (Option (H × H))) :
    (siteDefsProgram eE eA toksP tagP startP offP islP W blockCP blockTP blockLP).run (e, base, sites) =
      siteDefsT W (fun q => tagP.run (e, q)) (fun q => startP.run (e, q)) (fun q => islP.run (e, q))
        (fun q => offP.run (e, q)) (fun x bf bg => blockCP.run (e, (x, (bf, bg))))
        (fun x bf bg => blockTP.run (e, (x, (bf, bg)))) (fun x => blockLP.run (e, x)) base (toksP.run e).length
        sites := by
  simp only [siteDefsProgram, Program.comp_run, Program.fanout_run, Program.identity_run, projectFirst_run,
    flattenFramedList_run, retainedWordRow_run, rangeOfProgram_run, tokenBlockProgram_run]
  unfold siteDefsT
  rw [List.flatMap_def, List.range_eq_range']

end Env

/-! ## Blocks from templates of offsets -/

section Templates

variable {r₀ : ℕ}

/-- **A template placed at two blocks**: every reference of a piece of a definition of the template, an offset in the
first or the second block, names the definition at that offset of the block starting at `a` or at `b`. -/
def placeTemplate (a b : ℕ) (tmpl : List (List (List (Bool × ℕ)))) : FoldDefs r₀ :=
  tmpl.map fun pcs => (pcs.map fun pc => (([] : List ℕ), pc.map fun x => (if x.1 then b else a) + x.2), none)

/-- **A template placed at two blocks, as a program.** -/
def placeTemplateProgram {I : Type} {eI : BitEncoding I} (a b : Program I ℕ eI NB)
    (tmpl : Program I (List (List (List (Bool × ℕ)))) eI
      (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding BB NB))))) :
    Program I (FoldDefs r₀) eI (foldDefsBits r₀) :=
  let XR := prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding BB NB)
  let refP : Program ((ℕ × ℕ) × (Bool × ℕ)) ℕ XR NB :=
    addP (ifProgram ((projectFirst _ _).comp (projectSecond _ _)) ((projectSecond _ _).comp (projectFirst _ _))
      ((projectFirst _ _).comp (projectFirst _ _))) ((projectSecond _ _).comp (projectSecond _ _))
  let pieceP : Program ((ℕ × ℕ) × List (Bool × ℕ)) FramePiece
      (prodBitEncoding (prodBitEncoding NB NB) (listBitEncoding (prodBitEncoding BB NB))) framePieceBits :=
    (constant _ (listBitEncoding NB) []).fanout (retainedWordRow refP)
  let defP : Program ((ℕ × ℕ) × List (List (Bool × ℕ))) (FoldDef r₀)
      (prodBitEncoding (prodBitEncoding NB NB) (listBitEncoding (listBitEncoding (prodBitEncoding BB NB))))
      (foldDefBits r₀) :=
    (retainedWordRow pieceP).fanout (constant _ _ none)
  (retainedWordRow defP).comp ((a.fanout b).fanout tmpl)

/-- Running `placeTemplateProgram` places the template. -/
@[simp] theorem placeTemplateProgram_run {I : Type} {eI : BitEncoding I} (a b : Program I ℕ eI NB)
    (tmpl : Program I (List (List (List (Bool × ℕ)))) eI
      (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding BB NB))))) (i : I) :
    (placeTemplateProgram (r₀ := r₀) a b tmpl).run i = placeTemplate (a.run i) (b.run i) (tmpl.run i) := by
  simp [placeTemplateProgram, placeTemplate]

end Templates

end SymPlGH.Evaluation.Odd.Record.EvenProg
