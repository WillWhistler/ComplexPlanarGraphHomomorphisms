module

public import SymPlGH.Evaluation.Odd.Record.WalkVisitFrames

/-!
# The output selected word of an island core along the walk at the lifts

Section 14 (the hook of an island core at its input and output selected
words) and Lemma 14.37 (Section 14), at the lifts of the letters (Section 14).

The walk at the lifts reaches an island core with the frame of kind `0` of the core on top; its next step pushes the
frame of the output-only walk of the core and the frame of the end of the core (`stepG_visit_island`), and after the
steps of the output-only walk of the core (`stepsO`: four per composite or tensor product and one more,
`stepsO_count`) its output selected word is on top of the results (`walk_outL`). That word is the output selected word
passed to the hook of the core. So it is read off the walk fold from the root: after the first step at which the frame
of the core is on top (`visitIdxProgram`), one more step and the steps of the output-only walk of the core (`stepsOP`), the
first result (`islandSvProgram`, `islandSvP_run_visit`). The first step is at most the step at which `visit_reached` finds
the core, which is followed by all the steps of the core within the steps of the walk (`visitIdx_le`, `visit_end_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

/-! ## The steps of the output-only walk from the tokens -/

section Steps

variable {n : ℕ} {S : CouponSignature n}

/-- The count of a token among the tokens of the composites and the tensor products. -/
def tokCompCount (t : CToken) : ℕ := if t.1 = 8 ∨ t.1 = 9 then 1 else 0

/-- **The steps of the output-only walk of a subterm, from its tokens**: four per composite or tensor product (one
token each, tagged `8` or `9`), and one more. -/
theorem stepsO_count : ∀ s : CExpr S, stepsO s = 4 * (s.tokens.map tokCompCount).sum + 1
  | .comp f g => by
      rw [stepsO, stepsO_count f, stepsO_count g]
      simp only [SymPlGH.Record.Direct.CExpr.tokens, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, tokCompCount]
      simp
      omega
  | .tensor f g => by
      rw [stepsO, stepsO_count f, stepsO_count g]
      simp only [SymPlGH.Record.Direct.CExpr.tokens, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, tokCompCount]
      simp
      omega
  | .occ _ => by simp [stepsO, SymPlGH.Record.Direct.CExpr.tokens, tokCompCount]
  | .read _ => by simp [stepsO, SymPlGH.Record.Direct.CExpr.tokens, tokCompCount]
  | .table _ _ _ => by simp [stepsO, SymPlGH.Record.Direct.CExpr.tokens, tokCompCount]
  | .identity _ => by simp [stepsO, SymPlGH.Record.Direct.CExpr.tokens, tokCompCount]
  | .cup _ => by simp [stepsO, SymPlGH.Record.Direct.CExpr.tokens, tokCompCount]
  | .cap _ => by simp [stepsO, SymPlGH.Record.Direct.CExpr.tokens, tokCompCount]
  | .select ls => by
      have h : ((ls.map SymPlGH.Record.Direct.CExpr.letterTok).map tokCompCount).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
        rfl
      simp only [stepsO, SymPlGH.Record.Direct.CExpr.tokens, List.map_cons, List.sum_cons, h]
      simp [tokCompCount]

variable {E : Type} (eE : BitEncoding E)
  (sliceP : Program (E × ℕ) (List CToken) (prodBitEncoding eE NB) (listBitEncoding ctokenBits))

/-- The count of a token as a program. -/
def tokCompCountProgram : Program CToken ℕ ctokenBits NB :=
  let tag : Program CToken ℕ ctokenBits NB := projectFirst _ _
  ifProgram (orBP (isNatProgram tag 8) (isNatProgram tag 9)) (constant _ NB 1) (constant _ NB 0)

/-- Running `tokCompCountProgram` counts the composite tokens. -/
@[simp] theorem tokCompCountProgram_run (t : CToken) : tokCompCountProgram.run t = tokCompCount t := by
  unfold tokCompCountProgram tokCompCount
  by_cases h8 : t.1 = 8
  · simp [h8]
  · by_cases h9 : t.1 = 9
    · simp [h9]
    · simp [h8, h9]

/-- **The steps of the output-only walk of the subterm at a token, from its tokens** (`stepsO_count`). -/
def stepsOP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
  let c : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
    naturalListSum.comp ((mapFramedList tokCompCountProgram).comp sliceP)
  addP (addP (addP c c) (addP c c)) (constant _ NB 1)

/-- Running `stepsOP` computes the output steps. -/
theorem stepsOP_run (env : E) (p : ℕ) {s : CExpr S} (hs : sliceP.run (env, p) = s.tokens) :
    (stepsOP eE sliceP).run (env, p) = stepsO s := by
  have hc : (tokCompCountProgram.run : CToken → ℕ) = tokCompCount := funext tokCompCountProgram_run
  simp [stepsOP, hs, stepsO_count s, hc]
  omega

end Steps

/-! ## The output selected word of an island core as a program -/

section Programs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] {readers : Fin n → ℕ}
  {St : Type} [Inhabited St] (eSt : BitEncoding St) (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  {E : Type} (eE : BitEncoding E) (act : H → R.Perms → R.Perms)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (leafRP leafOP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (Fin M.blocks → T.Entry) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBits eSt T LB))
  (islandColP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (colBits T LB))
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt) (reset : E × WgSt (LiftSt H R.Perms) St T) (Cf ef : ℕ)
  (sliceP : Program (E × ℕ) (List CToken) (prodBitEncoding eE NB) (listBitEncoding ctokenBits))

/-- The walk fold at the lifts with all its data. -/
local notation "WFP" => walkFoldPL eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP
  islandColP tkP drP ctProgram reset Cf ef

/-- The encoding of the input of the search: the environment with the initial state, the fuel and a token. -/
local notation "XI" => prodBitEncoding (prodBitEncoding (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB))
  (listBitEncoding unitBitEncoding)) NB

/-- The frames on top of the walk at the lifts after `0, 1, …` steps, one per unit of the fuel. -/
def topsProgram : Program (((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ) (List (WFrame (LiftSt H R.Perms) St)) XI
    (listBitEncoding (wgFrBits (liftStBits R H) eSt)) :=
  let us : Program _ (List Unit) XI (listBitEncoding unitBitEncoding) := (projectSecond _ _).comp (projectFirst _ _)
  (mapFramedList (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP
    islandColP tkP drP ctProgram reset Cf ef)).comp
      ((attachRetainedToFramedList (prodBitEncoding NB unitBitEncoding) XI).comp
        (((enumerateFramedList unitBitEncoding).comp us).fanout (Program.identity XI)))

/-- Running `topsProgram` computes the island tops. -/
theorem topsProgram_run (x : ((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ) :
    (topsProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef).run x =
      (x.1.2.mapIdx fun i u => (i, u)).map fun a => (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP
        outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram reset Cf ef).run (a, x) := by
  simp only [topsProgram, Program.comp_run, Program.fanout_run, Program.identity_run, mapFramedList_run,
    attachRetainedToFramedList_run, enumerateFramedList_run, projectFirst_run, projectSecond_run, List.map_map]
  rfl

omit [Group H] [Fintype H] [Inhabited St] in
/-- At the first position passing a test lies a value passing it. -/
theorem getElem_findIdx_of_eq {α : Type} {p : α → Bool} {l : List α} {i : ℕ} (hi : l.findIdx p = i)
    (h : i < l.length) : p l[i] = true := by
  subst hi
  exact List.findIdx_getElem

/-- **The first step at which a frame of kind `0` at the token is on top of the walk at the lifts.** -/
def visitIdxProgram : Program (((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ) ℕ XI NB :=
  (firstIndexFramedList BB).comp ((constant _ BB true).fanout ((mapFramedList (nodeTestProgram eSt T LB eE)).comp
    ((attachRetainedToFramedList (wgFrBits (liftStBits R H) eSt) XI).comp
      ((topsProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef).fanout (Program.identity XI)))))

/-- Running `visitIdxProgram` computes the visit index. -/
theorem visitIdxProgram_run (x : ((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ) :
    (visitIdxProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef).run x =
      ((topsProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef).run x).findIdx fun fr => (nodeTestProgram eSt T LB eE).run (fr, x) := by
  simp only [visitIdxProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    firstIndexFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, List.map_map]
  simp only [List.idxOf, List.findIdx_map]
  congr 1

/-- **The output selected word of the island core at a token**: the output of the first result of the walk at the
lifts after the first step at which the frame of the core is on top, one more step and the steps of the output-only
walk of the core. -/
def islandSvProgram : Program (((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ) St XI eSt :=
  let x0 : Program _ (E × WgSt (LiftSt H R.Perms) St T) XI (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB)) :=
    (projectFirst _ _).comp (projectFirst _ _)
  let us : Program _ (List Unit) XI (listBitEncoding unitBitEncoding) := (projectSecond _ _).comp (projectFirst _ _)
  let m : Program _ ℕ XI NB := addP (visitIdxProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP
    leafRP leafOP islandColP tkP drP ctProgram reset Cf ef) (addP (constant _ NB 1)
      ((stepsOP eE sliceP).comp (((projectFirst _ _).comp x0).fanout (projectSecond _ _))))
  let rs : Program _ (List (WRes (Fin M.blocks → T.Entry) St)) XI (listBitEncoding (wgRsBits eSt T LB)) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp
      ((WFP).comp (x0.fanout ((takeFramedList unitBitEncoding).comp (m.fanout us)))))
  (projectFirst _ _).comp ((projectSecond _ _).comp (getDP (constant _ NB 0) rs (noneCol T, default, 0)))

/-- Running `islandSvProgram` computes the island state values. -/
theorem islandSvProgram_run (x : ((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ) :
    (islandSvProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef sliceP).run x =
      (((WFP).run (x.1.1, x.1.2.take ((visitIdxProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP
        leafRP leafOP islandColP tkP drP ctProgram reset Cf ef).run x + (1 + (stepsOP eE sliceP).run (x.1.1.1, x.2))))).2.2
          |>.getD 0 (noneCol T, default, 0)).2.1 := by
  simp [islandSvProgram]

end Programs

/-! ## The output selected word at an island core reached from the root -/

section Runs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] {readers : Fin n → ℕ}
  {St : Type} [Inhabited St] (eSt : BitEncoding St) (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  {E : Type} (eE : BitEncoding E) (act : H → R.Perms → R.Perms)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (leafRP leafOP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (Fin M.blocks → T.Entry) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBits eSt T LB))
  (islandColP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (colBits T LB))
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt) (reset : E × WgSt (LiftSt H R.Perms) St T) (Cf ef : ℕ)
  (sliceP : Program (E × ℕ) (List CToken) (prodBitEncoding eE NB) (listBitEncoding ctokenBits))

local notation "WFP" => walkFoldPL eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP
  islandColP tkP drP ctProgram reset Cf ef

variable {d : ℕ} {code : R.Perms ↪ Fin d} {inProgram outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {isIslandC : CExpr S → Bool} {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d}
  {z : Z} {Inv : (AL z).Sel → Prop} {y : List (Fin d)} {enc : (AL z).Sel → St}
  {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Fin M.blocks → T.Entry}
  {C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Prop}
  {C' : CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → Prop} {lift : Fin n → H}

/-- **The first step at which the frame of a node is on top is at most a step at which it is on top.** -/
theorem visitIdx_le (x : ((E × WgSt (LiftSt H R.Perms) St T) × List Unit) × ℕ) {k : ℕ} (hk : k < x.1.2.length)
    (htest : (nodeTestProgram eSt T LB eE).run ((topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP
      leafRP leafOP islandColP tkP drP ctProgram reset Cf ef).run ((k, x.1.2[k]), x), x) = true) :
    (visitIdxProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef).run x ≤ k := by
  rw [visitIdxProgram_run, topsProgram_run]
  by_contra hlt
  have h := List.not_of_lt_findIdx (Nat.lt_of_not_le hlt)
  simp only [List.getElem_map, List.getElem_mapIdx] at h
  rw [htest] at h
  exact Bool.noConfusion h

/-- **The steps of an island core end within the steps of the walk**: the output-only walk of an island core after
the step of its visit ends before the walk, the visit at most `stepsF s` steps before the end. -/
theorem islandEnd_le {i k m N : ℕ} {f g : CExpr S} (hi : i ≤ k) (hk : k + stepsF isIslandC carries (.comp f g) ≤ m)
    (hm : m ≤ N) (hI : isIslandC (.comp f g) = true) : i + (1 + stepsO (CExpr.comp f g)) ≤ N := by
  have : stepsF isIslandC carries (.comp f g) = stepsO (CExpr.comp f g) + 2 := by simp [stepsF, hI]
  omega

/-- **The program of the output selected word of an island core returns its output selected word** (Lemma 14.37 and
Section 14): at the environment of the walk at the lifts with the frame of the root, where the leaf programs compute
the leaf functions, the programs of the terms their operations, and the walk fold on the first `i` units of a fuel of
at least the steps of the walk iterates the walk `i` times, at the token of the root of an island core reached from
the root whose tokens are read off the environment, the program returns the output selected word of the core at its
codes, offset, right lift and input selection, the word passed to the hook of the core. -/
theorem islandSvP_run_visit (env : E)
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y (fun p => tagP.run (env, p))
      (fun p => startP.run (env, p)) (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p))
      (fun p => inPP.run (env, p)) (fun p => outPP.run (env, p)) (fun p ρ => topP.run (env, (p, ρ)))
      (fun p => islP.run (env, p)) (fun p => occP.run (env, p)) v₀.node)
    (lv : WalkLeavesL code act inProgram outP ws (AL z) (HoutL z) T HL carries isIslandC enc Inv C C' y
      (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (env, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) v₀.node)
    (ops : WalkOpsL act (AL z) (HoutL z) enc Inv lift (fun σ n => tkP.run (env, (σ, n)))
      (fun σ n => drP.run (env, (σ, n))) (fun g l τ => mvSP.run (env, (g, (l, τ)))) (fun a b => ctProgram.run (a, b)))
    (hact1 : ∀ t, act t 1 = 1) (hact' : ∀ g, act 1 g = g)
    (hone : CompRelifts code act inProgram outP ws (AL z) (HoutL z) carries isIslandC Inv C C' lift)
    {st₀ : LiftSt H R.Perms} {σ₀ : (AL z).Sel}
    (h₀ : VisitAt inProgram AL v₀ z Inv y v₀ 0 0 st₀ σ₀)
    (hfl₀ : FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift v₀.node (yseg y 0 v₀.node) v₀.off
      st₀.1 st₀.2.1 st₀.2.2 σ₀)
    (us : List Unit) (hus : stepsF isIslandC carries v₀.node ≤ us.length)
    (hfold : ∀ i, i ≤ us.length →
      (WFP).run ((env, ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us.take i) =
        (env, (wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
          drP ctProgram env)^[i] ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])))
    {v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries isIslandC v₀ v q) {f g : CExpr S}
    (hn : v.node = .comp f g) (hI : isIslandC (.comp f g) = true)
    (hslice : sliceP.run (env, rootAt q v.node) = v.node.tokens) :
    (islandSvProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef sliceP).run (((env, ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us),
          rootAt q v.node) =
      enc (outOL code act inProgram outP ws (AL z) (HoutL z) v.node (v.y z) v.off v.ρ (v.σ z)) := by
  have hW := wStepLE_eq eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP
    tkP drP ctProgram env
  set X := (((env, ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])), us), rootAt q v.node) with hX
  have htop : ∀ i, i ≤ us.length → ∀ u : Unit,
      (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset Cf ef).run ((i, u), X) =
        ((wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
          ctProgram env)^[i] ([(0, rootAt 0 v₀.node, 0, v₀.off, st₀, enc σ₀)], [])).1.getD 0 (idleFrame R H) := by
    intro i hi u
    rw [topAfterProgram_run, hfold i hi]
  obtain ⟨k, K, Rs, vb, st, σ, he, hk, hvis, hfl⟩ := visit_reached lay lv ops hact1 hact' hone h₀ hfl₀ hv
  rw [← hW] at he
  have hpos := stepsF_pos (isIslandC := isIslandC) (carries := carries) v.node
  have hklt : k < us.length := by omega
  have htk : (nodeTestProgram eSt T LB eE).run ((topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP
      leafRP leafOP islandColP tkP drP ctProgram reset Cf ef).run ((k, us[k]), X), X) = true := by
    rw [htop k hklt.le, he]
    simp [nodeTestProgram_run, hX]
  have hik := visitIdx_le eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP
    tkP drP ctProgram reset Cf ef X hklt htk
  set i := (visitIdxProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
    drP ctProgram reset Cf ef).run X with hi
  have hlen : i + (1 + stepsO (CExpr.comp f g)) ≤ us.length := islandEnd_le hik (by rwa [hn] at hk) hus hI
  have hix : ((us.mapIdx fun j u => (j, u)).map fun a => (topAfterProgram eSt T LB eE act tagP startP nVP iLP islP occP inPP
      outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram reset Cf ef).run (a, X)).findIdx
        (fun fr => (nodeTestProgram eSt T LB eE).run (fr, X)) = i := by
    rw [hi, visitIdxProgram_run, topsProgram_run]
  have hti := getElem_findIdx_of_eq hix (by simp only [List.length_map, List.length_mapIdx]; omega)
  simp only [List.getElem_map, List.getElem_mapIdx] at hti
  rw [htop i (by omega)] at hti
  obtain ⟨Kf, Rf, heq, hgood⟩ := trace_visits lay lv ops hact1 hact' hone v₀.node v₀ 0 0 st₀ σ₀ [] []
    rfl RowVisitsAt.root h₀
    hfl₀ i (by omega)
  rw [← hW] at heq
  simp only [List.append_nil] at heq
  rw [heq] at hti
  cases Kf with
  | nil => simp [idleFrame, nodeTestProgram_run] at hti
  | cons fr Kf =>
      simp only [List.getD_cons_zero, nodeTestProgram_run] at hti
      obtain ⟨h0, htok⟩ := of_decide_eq_true hti
      obtain ⟨v', q', hv', vb', st', σ', rfl, hvis'⟩ := hgood fr List.mem_cons_self h0
      have hl := tokens_length_pos v.node
      have hl' := tokens_length_pos v'.node
      simp only [rootAt, hX] at htok
      obtain ⟨hvv, hqq⟩ := RowVisitsAt.eq_of_end v₀.node v₀ rfl hv' hv (by omega)
      subst v' q'
      have hs' : SubAt v₀.node 0 0 (.comp f g) q vb' := hn ▸ hvis'.1
      have hσ' : Inv σ' := hvis'.2.2.1
      have h8 : tagP.run (env, rootAt q (CExpr.comp f g)) = 8 := lay.tag_comp f g q vb' hs'
      have hisl : islP.run (env, rootAt q (CExpr.comp f g)) = true := by
        rw [lay.island_comp f g q vb' hs']
        exact hI
      have hM : liftMvI (fun p => inPP.run (env, p)) (fun g l τ => mvSP.run (env, (g, (l, τ))))
          (rootAt q (CExpr.comp f g)) st'
          (enc σ') = enc ((AL z).move st'.2.1 (permLift (inProgram (CExpr.comp f g)) st'.1) σ') := by
        rw [liftMvI, lay.inP_root _ q vb' hs', ops.mv_enc _ _ _ hσ']
      have hflv : FlowOutL code act inProgram outP ws (AL z) (HoutL z) C' (CExpr.comp f g) (yseg y vb' (CExpr.comp f g))
          v.off (liftCompR (rootAt q (CExpr.comp f g)) st').1
          ((AL z).move st'.2.1 (permLift (inProgram (CExpr.comp f g)) st'.1) σ') := by
        have h1 := hfl
        rw [hn] at h1
        simp only [FlowIL, hI, ↓reduceIte] at h1
        have e1 := hvis.2.2.2.1
        have e2 := hvis.2.2.2.2
        have e3 := hvis.2.1
        have e1' := hvis'.2.2.2.1
        have e2' := hvis'.2.2.2.2
        have e3' := hvis'.2.1
        rw [hn] at e1 e2 e1' e2'
        rw [e1, e2, e3] at h1
        simp only [liftCompR]
        rw [e1', e2', e3']
        exact h1
      rw [islandSvProgram_run, ← hi]
      simp only [hX]
      rw [stepsOP_run eE sliceP env _ hslice, hn, hfold _ hlen,
        show i + (1 + stepsO (CExpr.comp f g)) = stepsO (CExpr.comp f g) + 1 + i by omega,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, heq, hW]
      have hwo := walk_outL lay lv ops
      unfold wStepL at hwo ⊢
      rw [hn] at htok ⊢
      rw [stepG_visit_island h8 hisl, hM, hwo (CExpr.comp f g) q vb' hs' v.off
        (liftCompR (rootAt q (CExpr.comp f g)) st') _ _ Rf (ops.inv_move _ _ _ hσ') hflv]
      have e1' := hvis'.2.2.2.1
      have e2' := hvis'.2.2.2.2
      have e3' := hvis'.2.1
      rw [hn] at e1' e2'
      simp only [resOL, List.getD_cons_zero]
      rw [e1', e2']
      simp only [liftCompR, e3']

end Runs

end SymPlGH.Evaluation.Odd.Record.EvenProg
