module

public import SymPlGH.Even.Direct.OrbitKeysProgBits
public import SymPlGH.Even.Direct.CircleCutsProgram
public import SymPlGH.Even.Direct.Core.CoreWordLens
public import SymPlGH.Even.Direct.Core.CoreCross

/-!
# The recipe of an owner with its target bent back, as programs

See Lemma 14.34.

The data of an owner read by the reconstruction of its keys, as programs of the word program and the recipe: the
word addresses of the recipe (`addrsP`), the blocks of its words (`blocksP`), the length of its target (`tgtLenProgram`),
the word program with the target three times and the recipe with its target bent back (`extWordsProgram`, `extRecipeProgram`),
and the cuts of its circles with no letter set apart (`ownerCutsP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Record.Direct.CutGraph (tgtBlocks tgtBlocksProgram tgtBlocksProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB WPB cutsB ifProgram ifProgram_run capAddrsProgram capAddrsProgram_run
  ownerCutsProgram ownerCutsProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run mapWithProgram mapWithProgram_run flatMapWithProgram
  flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run eqP eqP_run lengthProgram lengthProgram_run takeP takeP_run enumProgram enumProgram_run
  flattenProgram flattenProgram_run exprTokensP exprTokensP_run catNodeP catNodeP_run dualNodeP dualNodeP_run exprCupProgram
  exprCupProgram_run exprIdProgram exprIdProgram_run exprCapProgram exprCapProgram_run exprCompProgram exprCompProgram_run exprTensorProgram exprTensorProgram_run
  wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run appP appP_run singleProgram singleProgram_run consP consP_run getDP
  getDP_run leP leP_run)

/-- The encoding of a word program with a recipe. -/
abbrev wRB : BitEncoding (WordProgram × SymPlGH.Record.Direct.Expr) := prodBitEncoding WPB exprBits

/-- Mapping after pairing with indices is an indexed map. -/
alias map_enum_mapIdx := SymPlGH.Record.Direct.CompileProg.map_mapIdx_pair

/-! ## The word addresses of a recipe -/

/-- The word addresses of a token: the two words of a coupon, the word of a leaf, none at a composite. -/
def tokAddrs (t : Token) : List ℕ := if t.1 = 0 then [t.2.2.1, t.2.2.2] else if t.1 ≤ 3 then [t.2.1] else []

/-- The addresses of a recipe are the addresses of its tokens. -/
theorem addresses_eq_serialize : ∀ r : SymPlGH.Record.Direct.Expr, r.addresses = r.serialize.flatMap tokAddrs
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by
      simp only [Expr.addresses, Expr.serialize, List.flatMap_append, addresses_eq_serialize f,
        addresses_eq_serialize g]
      simp [tokAddrs]
  | .tensor f g => by
      simp only [Expr.addresses, Expr.serialize, List.flatMap_append, addresses_eq_serialize f,
        addresses_eq_serialize g]
      simp [tokAddrs]

/-- **The word addresses of a recipe**, as a program. -/
def addrsP : Program SymPlGH.Record.Direct.Expr (List ℕ) exprBits LNB :=
  let E := prodBitEncoding tokenBits exprBits
  let tag : Program _ ℕ E NB := (projectFirst NB _).comp (entProgram _)
  let a1 : Program _ ℕ E NB := (projectFirst NB _).comp ((projectSecond NB _).comp (entProgram _))
  let a2 : Program _ ℕ E NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    (entProgram _)))
  let a3 : Program _ ℕ E NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    (entProgram _)))
  flatMapWithProgram exprTokensP (ifProgram (eqP tag (natProgram 0)) (consP a2 (singleProgram a3))
    (ifProgram (leP tag (natProgram 3)) (singleProgram a1) (constant E LNB [])))

/-- Running the program `addrsP` on `r` returns `r.addresses`. -/
theorem addrsP_run (r : SymPlGH.Record.Direct.Expr) : addrsP.run r = r.addresses := by
  rw [addresses_eq_serialize]
  simp only [addrsP, flatMapWithProgram_run, exprTokensP_run]
  refine List.flatMap_congr fun t _ => ?_
  simp only [ifProgram_run, eqP_run, natProgram_run, leP_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run,
    consP_run, singleProgram_run, constant_run, tokAddrs]
  by_cases h0 : t.1 = 0
  · simp [h0]
  · by_cases h3 : t.1 ≤ 3 <;> simp [h0, h3]

/-! ## The blocks of the words of a recipe -/

/-- The blocks of a list of addresses start at the partial sums of the word lengths. -/
theorem blocksFrom_eq_mapIdx (ws : WordProgram) : ∀ (base : ℕ) (as : List ℕ), blocksFrom ws base as =
    as.mapIdx fun i a => (a, base + ((as.take i).map fun a => (ws.word a).length).sum, (ws.word a).length)
  | _, [] => rfl
  | base, a :: as => by
      rw [blocksFrom, blocksFrom_eq_mapIdx ws (base + (ws.word a).length) as, List.mapIdx_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.map_cons,
        List.sum_cons, Nat.add_assoc]

/-- **The blocks of the words of a recipe**, as a program of the word program and the recipe. -/
def blocksP : Program (WordProgram × SymPlGH.Record.Direct.Expr) (List (ℕ × ℕ × ℕ)) wRB RepsB :=
  let I := wRB
  let as : Program _ (List ℕ) I LNB := addrsP.comp (projectSecond _ _)
  let lens : Program _ (List ℕ) I LNB := wordLensProgram.comp (projectFirst _ _)
  let E := prodBitEncoding (prodBitEncoding NB NB) I
  let k : Program _ ℕ E NB := (projectFirst NB NB).comp (entProgram _)
  let a : Program _ ℕ E NB := (projectSecond NB NB).comp (entProgram _)
  let E2 := prodBitEncoding NB E
  let len2 : Program _ ℕ E2 NB := getDP (entProgram NB) (inProgram (inProgram lens)) 0
  let base : Program _ ℕ E NB := naturalListSum.comp (mapWithProgram (takeP k (inProgram as)) len2)
  mapWithProgram (enumProgram as) (a.fanout (base.fanout (getDP a (inProgram lens) 0)))

/-- Running the program `blocksP` on `(ws, r)` returns `blocksFrom ws 0 r.addresses`. -/
theorem blocksP_run (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) :
    blocksP.run (ws, r) = blocksFrom ws 0 r.addresses := by
  rw [blocksFrom_eq_mapIdx]
  simp only [blocksP, mapWithProgram_run, enumProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, addrsP_run,
    Program.fanout_run, entProgram_run, inProgram_run, getDP_run, wordLensProgram_run, takeP_run]
  rw [map_enum_mapIdx]
  refine congrArg (fun f => r.addresses.mapIdx f) (funext fun i => funext fun a => ?_)
  simp only [naturalListSum_run, Nat.zero_add, word_length]

/-! ## The length of the target -/

/-- The target length of a recipe is the total length of the words of its target blocks. -/
theorem tgtLen_eq_blocks (ws : WordProgram) : ∀ r : SymPlGH.Record.Direct.Expr,
    r.tgtLen ws = ((tgtBlocks r).map fun b => (ws.word b.1).length).sum
  | .coupon _ _ _ => by simp [Expr.tgtLen, tgtBlocks]
  | .identity _ => by simp [Expr.tgtLen, tgtBlocks]
  | .cup _ => by simp [Expr.tgtLen, tgtBlocks]; omega
  | .cap _ => rfl
  | .comp _ g => by simp only [Expr.tgtLen, tgtBlocks, tgtLen_eq_blocks ws g]
  | .tensor f g => by
      simp only [Expr.tgtLen, tgtBlocks, tgtLen_eq_blocks ws f, tgtLen_eq_blocks ws g, List.map_append,
        List.sum_append]

/-- **The length of the target of a recipe**, as a program of the word program and the recipe. -/
def tgtLenProgram : Program (WordProgram × SymPlGH.Record.Direct.Expr) ℕ wRB NB :=
  let I := wRB
  let lens : Program _ (List ℕ) I LNB := wordLensProgram.comp (projectFirst _ _)
  let E := prodBitEncoding (prodBitEncoding NB BB) I
  naturalListSum.comp (mapWithProgram (tgtBlocksProgram.comp (projectSecond _ _))
    (getDP ((projectFirst NB BB).comp (entProgram _)) (inProgram lens) 0 : Program _ ℕ E NB))

/-- Running the program `tgtLenProgram` on `(ws, r)` returns `(r.tgtPos ws).length`. -/
theorem tgtLenProgram_run (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) :
    tgtLenProgram.run (ws, r) = (r.tgtPos ws).length := by
  rw [Expr.length_tgtPos, tgtLen_eq_blocks]
  simp only [tgtLenProgram, naturalListSum_run, Program.comp_run, mapWithProgram_run, projectFirst_run, projectSecond_run,
    tgtBlocksProgram_run, entProgram_run, inProgram_run, getDP_run, wordLensProgram_run, word_length]

/-! ## The word program and the recipe with the target bent back -/

/-- The address of the target word, as a program. -/
def tgtAddrProgram : Program (WordProgram × SymPlGH.Record.Direct.Expr) ℕ wRB NB :=
  addP (lengthProgram (projectFirst _ _)) (natMulProgram (natProgram 2) (lengthProgram (tgtBlocksProgram.comp (projectSecond _ _))))

/-- Running the program `tgtAddrProgram` on `(ws, r)` returns `tgtAddr ws r`. -/
theorem tgtAddrProgram_run (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) : tgtAddrProgram.run (ws, r) = tgtAddr ws r := by
  simp [tgtAddrProgram, tgtAddr, tgtBlocksProgram_run]

/-- **The word program with the target three times**, as a program. -/
def extWordsProgram : Program (WordProgram × SymPlGH.Record.Direct.Expr) WordProgram wRB WPB :=
  let I := wRB
  let ws : Program _ WordProgram I WPB := projectFirst _ _
  let base : Program _ ℕ I NB := lengthProgram ws
  let bl : Program _ (List (ℕ × Bool)) I (listBitEncoding (prodBitEncoding NB BB)) :=
    tgtBlocksProgram.comp (projectSecond _ _)
  let E := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) I
  let i : Program _ ℕ E NB := (projectFirst NB _).comp (entProgram _)
  let b1 : Program _ ℕ E NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (entProgram _))
  let b2 : Program _ Bool E BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (entProgram _))
  let i2 : Program _ ℕ E NB := natMulProgram (natProgram 2) i
  let node2 : Program _ (WordNode ℕ ℕ) E wordNodeBits :=
    catNodeP (addP (inProgram base) i2) (ifProgram b2 (addP (addP (inProgram base) (natProgram 1)) i2) b1)
  let nodes : Program _ WordProgram I WPB := flatMapWithProgram (enumProgram bl) (consP (dualNodeP b1) (singleProgram node2))
  let last : Program _ (WordNode ℕ ℕ) I wordNodeBits := catNodeP tgtAddrProgram base
  appP ws (consP (constant I wordNodeBits WordNode.empty) (appP nodes (consP last (singleProgram last))))

/-- Running the program `extWordsProgram` on `(ws, r)` returns `extWords ws r`. -/
theorem extWordsProgram_run (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) : extWordsProgram.run (ws, r) = extWords ws r := by
  simp only [extWordsProgram, appP_run, consP_run, singleProgram_run, constant_run, flatMapWithProgram_run, enumProgram_run,
    Program.comp_run, projectFirst_run, projectSecond_run, tgtBlocksProgram_run, catNodeP_run, dualNodeP_run,
    tgtAddrProgram_run, lengthProgram_run]
  rw [List.flatMap_def, map_enum_mapIdx]
  simp only [extWords, tgtProg, tgtNodes, entProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, inProgram_run,
    addP_run, natMulProgram_run, natProgram_run, lengthProgram_run, ifProgram_run, List.append_assoc, List.cons_append]

/-- **The recipe with its target bent back**, as a program. -/
def extRecipeProgram : Program (WordProgram × SymPlGH.Record.Direct.Expr) SymPlGH.Record.Direct.Expr wRB exprBits :=
  exprCompProgram (exprTensorProgram (exprCupProgram tgtAddrProgram) (projectSecond _ _))
    (exprTensorProgram (exprIdProgram (addP tgtAddrProgram (natProgram 1))) (exprCapProgram (addP tgtAddrProgram (natProgram 2))))

/-- Running the program `extRecipeProgram` on `(ws, r)` returns `extRecipe ws r`. -/
theorem extRecipeProgram_run (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) :
    extRecipeProgram.run (ws, r) = extRecipe ws r := by
  simp [extRecipeProgram, extRecipe, tgtAddrProgram_run]

/-! ## The cuts of an owner -/

section Cuts

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {I : OrbitIds listOne tsrc noRail}
  (O : OrbitIdPrograms I)

/-- **The cuts of the circles of an owner with no letter set apart**, as a program, input `((ws, r), D)`. -/
def ownerCutsP : Program ((WordProgram × SymPlGH.Record.Direct.Expr) × List Unit) (List (ℕ × ℕ)) firstsInB cutsB :=
  ownerCutsProgram.comp (O.firsts.fanout (capAddrsProgram.comp ((projectSecond _ _).comp (projectFirst _ _))))

/-- **The program gives the cuts of the circles**, for an owner typed for its circles with at most as many
identifiers as the unary bound. -/
theorem ownerCutsP_run (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) (D : List Unit)
    (hr : r.CircleTyped ws listOne tsrc) (hD : I.count ws r ≤ D.length) :
    (ownerCutsP O).run ((ws, r), D) = ownerCuts listOne tsrc ws r := by
  simp only [ownerCutsP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    capAddrsProgram_run, ownerCutsProgram_run]
  rw [O.firsts_run ws r D hr (fun _ => rfl) hD, ownerCuts_capFirsts I (fun _ => rfl) hr hD]
  rfl

end Cuts

end SymPlGH.Record.Direct.OrbitKeys
