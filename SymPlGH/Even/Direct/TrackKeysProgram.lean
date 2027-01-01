module

public import SymPlGH.Even.Direct.Cut.CutReadsP3

/-!
# The keys of the oracle values of the nodes as a program

Lemmas 14.34 and 14.37 (the oracle of the instrumented elimination is keyed by
the word nodes of the nodes). At an owner the keys are the word nodes of its recipe whose oracle value is present: the
tables of list `1` with a value, the read cups, and the read caps off the rails (`passTurns`). At the oracle values of
the route (`routeTabVOf`) a transport, a strip and a leaf of an island core always have a value, and another table of
list `1` has one exactly when its table has an entry; so the keys are the word nodes at which the owner reads its
segments (`passTurns_fst_route`). Those are computed from numbers (`ownerSegsK`), and the word nodes they report do not
depend on the first coordinate of the block of the owner (`leafSegsK_fst`, `ownerSegsK_fst`). So one program computes
the keys of every node from the state, the table of word nodes and the table of the word nodes of the readers of the
read inputs (`keysOfProgram`, `keysOfProgram_run`): none at a coupon node, the word nodes of the segments at an owner. Under the
agreement of the data with every owner (`KeySegFacts`) these are the keys of the oracle values of the decorated replay
(`keysOfK_eq`, `keysOfP_run_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB WPB LNB tableB ifProgram ifProgram_run WInfo windowsOf wIsB windowsProgram
  windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run enumProgram enumProgram_run)
open SymPlGH.Record.Direct.JoinProg (jCtxB jctxProgram jctxProgram_run)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The keys of the route are the word nodes of the read segments -/

section Turns

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (p : MacroState) (v : MacroVertex) (vi : ℕ) (r : Recipe)
  (cw cv : ℕ → List AccTerm)

/-- **The keys of the oracle values of the route are the word nodes of the read segments** (Lemma 14.34): at the
oracle values of the route a transport, a strip and a leaf of an island core always have a value, and another table
of list `1` has one exactly when its table has an entry, as its segments are read; the read cups and the read caps off
the rails alike, at the same offsets. -/
theorem passTurns_fst_route : ∀ (r' : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    (passTurns NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p v) rail
        r' offW offV ms).map Prod.fst =
      (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW).map Prod.fst
  | .coupon l s t, offW, offV, ms => by
      simp only [passTurns, passReadSegs]
      by_cases hl : NT.listOne l = true
      · rw [ite_eq_left hl, ite_eq_left hl]
        by_cases htl : l = transportLabel
        · rw [routeTabVOf_transport hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf
            (stripLetterVal Dd.segsAt) p v htl, ite_eq_left htl]
          rfl
        · rw [ite_eq_right htl]
          unfold routeTabVOf
          rw [ite_eq_right htl]
          cases hco : coreOf l with
          | none => cases X.table l _ _ <;> rfl
          | some k =>
              cases k with
              | cl sg ch => cases X.table l _ _ <;> rfl
              | cu sg => cases X.table l _ _ <;> rfl
              | dp sg => cases X.table l _ _ <;> rfl
              | sl sg => rfl
              | dl sg => rfl
      · rw [ite_eq_right hl, ite_eq_right hl]
        rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap w, offW, _, ms => by
      simp only [passTurns, passReadSegs]
      split_ifs <;> rfl
  | .comp f g, offW, offV, ms => by
      simp only [passTurns, passReadSegs, List.map_append]
      rw [passTurns_fst_route f, passTurns_fst_route g]
  | .tensor f g, offW, offV, ms => by
      simp only [passTurns, passReadSegs, List.map_append]
      rw [passTurns_fst_route f, passTurns_fst_route g]

end Turns

/-! ## The word nodes of the segments from numbers -/

section Base

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail0 : Bool) (c : JCtx) (listOne : ℕ → Bool)
  (kd : ℕ → ℕ) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ) (wins : List WInfo)
  (wct iwt : List (ℕ × ℕ))

/-- **The word nodes of the segments of a leaf from numbers do not depend on the first coordinate of the block.** -/
theorem leafSegsK_fst (inw : ℕ → ℕ → ℕ → ℕ) (base0 base1 o : ℕ) (e : Recipe) :
    (leafSegsK rail0 c base0 listOne kd tl xt bw K wins wct inw o e).map Prod.fst =
      (leafSegsK rail0 c base1 listOne kd tl xt bw K wins wct inw o e).map Prod.fst := by
  cases e with
  | coupon l s t => simp only [leafSegsK]; split_ifs <;> simp
  | identity _ => rfl
  | cup _ => simp [leafSegsK]
  | cap _ => simp only [leafSegsK]; split_ifs <;> simp
  | comp _ _ => rfl
  | tensor _ _ => rfl

/-- **The word nodes of the segments of an owner from numbers do not depend on the first coordinate of the block.** -/
theorem ownerSegsK_fst (base0 base1 : ℕ) (r : Recipe) :
    (ownerSegsK rail0 c base0 listOne kd tl xt bw K wins wct iwt r).map Prod.fst =
      (ownerSegsK rail0 c base1 listOne kd tl xt bw K wins wct iwt r).map Prod.fst := by
  unfold ownerSegsK
  rw [List.map_flatMap, List.map_flatMap]
  exact List.flatMap_congr fun eo _ =>
    leafSegsK_fst rail0 c listOne kd tl xt bw K wins wct _ base0 base1 eo.2 eo.1

end Base

/-! ## The keys of the nodes -/

section Keys

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool) (listOne : ℕ → Bool) (kd : ℕ → ℕ)
  (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)

/-- **The keys of the oracle values of the nodes, from numbers** (Lemma 14.34): none at a coupon node, at an owner the
word nodes of its segments from numbers, the block taken at `0`, with the table of word nodes `wct` and the table `iwt`
of the word nodes of the readers of the read inputs. -/
def keysOfK (p : MacroState) (wct iwt : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range p.1.2.2.length).map fun v =>
    if isOwner (vertexAt p v) then
      (ownerSegsK (rail (0, false)) (ctxOf rail p.1.1 (recipeOf (vertexAt p v))) 0 listOne kd tl xt bw K
        (windowsOf bw p.1.1) wct iwt (recipeOf (vertexAt p v))).map Prod.fst
    else []

variable {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {coreOf : ℕ → Option CoreKind}

/-- **The keys from numbers are the keys of the oracle values of the decorated replay** when the data agree with every
owner (`KeySegFacts`), the rails are closed under duals and the recipe words have distinct addresses. -/
theorem keysOfK_eq {p : MacroState} {wct iwt : List (ℕ × ℕ)} (hrail : ∀ a, rail (dualLetter a) = rail a)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) (hL : ∀ l, listOne l = NT.listOne l)
    (hkd : ∀ l, kd l = coreKindCode (coreOf l))
    (hF : ∀ v r, (vertexAt p v).1 = .inr r → KeySegFacts X NT Dd hpos tl coreOf p xt bw K wct iwt r) :
    keysOfK rail listOne kd tl xt bw K p wct iwt = (List.range p.1.2.2.length).map fun v =>
      (decoTurnsOf X NT Dd hpos tl coreOf rail p (vertexAt p v)).map Prod.fst := by
  unfold keysOfK
  apply List.map_congr_left
  intro v hv
  have hv' : v < p.1.2.2.length := List.mem_range.mp hv
  cases hvx : (vertexAt p v).1 with
  | inl l => simp [isOwner, hvx, decoTurnsOf, nodeTurnsOf]
  | inr r =>
      have ho : isOwner (vertexAt p v) = true := by simp [isOwner, hvx]
      have hrec : recipeOf (vertexAt p v) = r := by simp [recipeOf, hvx]
      rw [ite_eq_left ho, hrec, ownerSegsK_fst _ _ _ _ _ _ _ _ _ _ _ 0 (endTotal rail p + vertexOff rail p v),
        ownerSegsK_eq hrail hnd hv' hvx hL hkd (hF v r hvx)]
      simp only [decoTurnsOf, nodeTurnsOf, hvx]
      exact (passTurns_fst_route X NT Dd hpos tl coreOf rail p (vertexAt p v) v r _ _ r 0 0 []).symm

end Keys

/-! ## The program -/

section Program

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (listOneP : Program ℕ Bool NB BB)
  (kdP : Program ℕ ℕ NB NB) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)

/-- The input of the program of the keys: the state, the table of word nodes and the table of the word nodes of the
readers of the read inputs. -/
abbrev KIn := MacroState × (List (ℕ × ℕ) × List (ℕ × ℕ))
/-- The encoding of the input of the program of the keys. -/
abbrev KInB : BitEncoding KIn := prodBitEncoding macroStateBits (prodBitEncoding PLB PLB)

/-- **The keys of the oracle values of the nodes as a program**, input `(state, (table of word nodes, table of the
word nodes of the readers of the read inputs))` (`keysOfK`). -/
def keysOfProgram : Program KIn (List (List ℕ)) KInB (listBitEncoding LNB) :=
  let ws : Program KIn WordProgram KInB WPB := (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let verts : Program KIn (List MacroVertex) KInB (listBitEncoding macroVertexBits) :=
    (projectSecond tableB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))
  let tabs : Program KIn (List (ℕ × ℕ) × List (ℕ × ℕ)) KInB (prodBitEncoding PLB PLB) := projectSecond _ _
  let E := prodBitEncoding (prodBitEncoding NB macroVertexBits) KInB
  let vert : Program _ MacroVertex E macroVertexBits := (projectSecond NB _).comp (entProgram _)
  let rc : Program _ Recipe E exprBits := recipeOfProgram vert
  let ctx : Program _ LCx E lCxB :=
    (((jctxProgram railP).comp ((inProgram ws).fanout rc)).fanout (natProgram 0)).fanout
      (((windowsProgram bw).comp (inProgram ws)).fanout (inProgram tabs))
  let keys : Program _ (List ℕ) E LNB :=
    mapWithProgram ((ownerSegsProgram railP listOneP kdP tl xt bw K).comp (rc.fanout ctx)) (fstK (entProgram _))
  mapWithProgram (enumProgram verts) (ifProgram (isOwnerProgram vert) keys (constant _ LNB []))

/-- Running the program `keysOfProgram railP listOneP kdP tl xt bw K` on `(p, (wct, iwt))` returns
`keysOfK railP.run listOneP.run kdP.run tl xt bw K p wct iwt`. -/
theorem keysOfProgram_run (p : MacroState) (wct iwt : List (ℕ × ℕ)) :
    (keysOfProgram railP listOneP kdP tl xt bw K).run (p, (wct, iwt)) =
      keysOfK railP.run listOneP.run kdP.run tl xt bw K p wct iwt := by
  simp only [keysOfProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, projectFirst_run, projectSecond_run]
  rw [mapIdx_pair_eq_range _ (.inl 0, []), List.map_map]
  unfold keysOfK
  simp only [vertexAt]
  apply List.map_congr_left
  intro v _
  by_cases h : isOwner (p.1.2.2.getD v (Sum.inl 0, [])) = true
  · simp only [Function.comp_apply, ifProgram_run, isOwnerProgram_run, Program.comp_run, projectSecond_run, entProgram_run, h,
      ↓reduceIte, mapWithProgram_run, Program.fanout_run, recipeOfProgram_run, jctxProgram_run, inProgram_run, projectFirst_run,
      natProgram_run, windowsProgram_run, ownerSegsProgram_run, fstK_run]
  · simp only [Function.comp_apply, ifProgram_run, isOwnerProgram_run, Program.comp_run, projectSecond_run, entProgram_run, h,
      Bool.false_eq_true, ↓reduceIte, constant_run]

variable {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {coreOf : ℕ → Option CoreKind}

/-- **The program computes the keys of the oracle values of the decorated replay** (Lemmas 14.34 and 14.37) when the
data
agree with every owner (`KeySegFacts`), the rails `rail` of the program are closed under duals, the labels of list `1`
and the kinds of the cores are those of the programs and the recipe words have distinct addresses: the field `keys` of
`TrackNodeTables.Of`. -/
theorem keysOfP_run_of {rail : Letter → Bool} {p : MacroState} {wct iwt : List (ℕ × ℕ)}
    (hRP : ∀ a, railP.run a = rail a) (hrail : ∀ a, rail (dualLetter a) = rail a) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hL : ∀ l, listOneP.run l = NT.listOne l) (hkd : ∀ l, kdP.run l = coreKindCode (coreOf l))
    (hF : ∀ v r, (vertexAt p v).1 = .inr r → KeySegFacts X NT Dd hpos tl coreOf p xt bw K wct iwt r) :
    (keysOfProgram railP listOneP kdP tl xt bw K).run (p, (wct, iwt)) = (List.range p.1.2.2.length).map fun v =>
      (decoTurnsOf X NT Dd hpos tl coreOf rail p (vertexAt p v)).map Prod.fst := by
  have e : railP.run = rail := funext hRP
  rw [keysOfProgram_run, e]
  exact keysOfK_eq rail listOneP.run kdP.run tl xt bw K hrail hnd hL hkd hF

end Program

end SymPlGH.Record.Direct.CutGraph
