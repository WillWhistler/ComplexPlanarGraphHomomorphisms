module

public import SymPlGH.Even.Direct.Core.CoreTag0A
public import SymPlGH.Even.Direct.Core.CoreTag1Prog

/-!
# The move of tag 0 in the case A as one program

Lemmas 14.8, 14.23 and 14.34. The move of
case A (`ReplayTable.tag0StateA`) reads the live map at the darts `dz`, `dx` and `dx'` and at the vertices of `dx` and
`dx'` (`t0Ctx`, on the input of the move of tag 1, whose fourth dart it does not read), and the drawing data of a table
at them. On a state with a ledger, a table and these darts it is one program (`tag0AP`): the writer stage by stage
(`t0WriteProgram`: the empty word, the two relisted COPY nodes, the contraction of the stem of `z`, the pass of the corner of
`x` over the path, the clearings of `x` and `x'`, the fusion), the events (`t0EventsProgram`) and the ledger kept
(`tag0AP_run`). The program of the pass renames the old ribbons of the passed leaves by `passName`, which agrees with
`tag0Rename` on them, and a pass reads its renaming only there (`ReplayTable.passStep_congr`). Read off a state and a
row (`t0CtxProgram`, `readDataTabProgram`) it is the move of case A at the state and the row (`tag0ACP`, `tag0ACP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A pass reads its renaming on the old ribbons of the passed leaves only** (Section 14): two renamings that agree
there write the same drawing. -/
theorem passStep_congr (m : Macro) (s : Bool) {σ σ' : ℕ → ℕ} (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ)
    (h : ∀ e ∈ fs.flatMap leafOld, σ e = σ' e) :
    T.passStep m s σ fs ℓ a b h₀ g B B' e₀ = T.passStep m s σ' fs ℓ a b h₀ g B B' e₀ := by
  have cross : (pathCrossings fs).map (fun p => (σ p.1,p.2)) = (pathCrossings fs).map (fun p => (σ' p.1,p.2)) :=
    List.map_congr_left fun q hq => by rw [h _ ((pathCrossings_perm fs).subset (List.mem_map_of_mem hq))]
  have leaves : fs.map (renameLeaf σ) = fs.map (renameLeaf σ') := by
    refine List.map_congr_left fun f hf => ?_
    have hin : σ f.input = σ' f.input := h _ (List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_self⟩)
    have hl : f.links.map (fun l => (σ l.1,σ l.2.1,l.2.2.1,l.2.2.2)) =
        f.links.map (fun l => (σ' l.1,σ' l.2.1,l.2.2.1,l.2.2.2)) := by
      refine List.map_congr_left fun l hl => ?_
      have y₁ : σ l.1 = σ' l.1 :=
        h _ (List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)⟩)
      have y₂ : σ l.2.1 = σ' l.2.1 :=
        h _ (List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)⟩)
      rw [y₁,y₂]
    simp only [renameLeaf,hin,hl]
  have fresh : ∀ ad : ℕ → ℕ, (fs.flatMap leafOld).map (fun e => (σ e,ad e)) =
      (fs.flatMap leafOld).map (fun e => (σ' e,ad e)) := fun ad =>
    List.map_congr_left fun e he => by rw [h e he]
  unfold passStep bundlePassNodes bundlePassFresh unbundleNode
  rw [cross,leaves,fresh]

/-- **An optional pass reads its renaming on the old ribbons of the passed leaves only.** -/
theorem passOpt_congr (m : Macro) (s : Bool) {σ σ' : ℕ → ℕ} (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ)
    (h : ∀ e ∈ fs.flatMap leafOld, σ e = σ' e) :
    T.passOpt m s σ fs ℓ a b h₀ g B B' e₀ = T.passOpt m s σ' fs ℓ a b h₀ g B B' e₀ := by
  unfold passOpt
  split_ifs
  · rfl
  · exact T.passStep_congr m s fs ℓ a b h₀ g B B' e₀ h

end ReplayTable

namespace CoreProg

open SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  getDP getDP_run notP notP_run)

/-! ## All the ribbons of a fringe leaf renamed -/

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- The renaming of the three ribbons of a link. -/
def renameLinkAllProgram (σ : RenProgram I eI) : Program (StripLink × I) StripLink (prodBitEncoding LinkB eI) LinkB :=
  let l := entProgram (eI := eI) LinkB
  let y₁ := (projectFirst NB _).comp l
  let y₂ := (projectFirst NB _).comp ((projectSecond NB _).comp l)
  let nx := (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp l))
  let fr := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp l))
  (renAtProgram (liftRenP σ) y₁).fanout ((renAtProgram (liftRenP σ) y₂).fanout ((renAtProgram (liftRenP σ) nx).fanout fr))

/-- Running the program `renameLinkAllProgram σ` on `(l, i)` returns `(σ.run (l.1, i), σ.run (l.2.1, i),
σ.run (l.2.2.1, i), l.2.2.2)`. -/
@[simp] theorem renameLinkAllProgram_run (σ : RenProgram I eI) (l : StripLink) (i : I) :
    (renameLinkAllProgram σ).run (l, i) = (σ.run (l.1, i), σ.run (l.2.1, i), σ.run (l.2.2.1, i), l.2.2.2) := rfl

/-- **A fringe leaf with all its ribbons renamed** (`FringeLeaf.renameAll`). -/
def renameAllProgram (σ : RenProgram I eI) (f : Program I FringeLeaf eI fLB) : Program I FringeLeaf eI fLB :=
  mkLeafProgram (leafShoreProgram f) (leafDecoderProgram f) (renAtProgram σ (leafInputProgram f)) (renAtProgram σ (leafLegProgram f))
    (mapWithProgram (leafLinksProgram f) (renameLinkAllProgram σ)) (renAtProgram σ (leafHostInProgram f)) (renAtProgram σ (leafHostOutProgram f))

/-- Running the program `renameAllProgram σ f` on `i` returns `(f.run i).renameAll (fun e => σ.run (e,
i))`. -/
@[simp] theorem renameAllProgram_run (σ : RenProgram I eI) (f : Program I FringeLeaf eI fLB) (i : I) :
    (renameAllProgram σ f).run i = (f.run i).renameAll (fun e => σ.run (e, i)) := by
  simp only [renameAllProgram, mkLeafProgram_run, leafShoreProgram_run, leafDecoderProgram_run, renAtProgram_run, leafInputProgram_run, leafLegProgram_run,
    mapWithProgram_run, leafLinksProgram_run, renameLinkAllProgram_run, leafHostInProgram_run, leafHostOutProgram_run, FringeLeaf.renameAll]

end Generic

/-! ## The darts of the move -/

/-- **The darts the move of case A reads off the live map**, on the input of the move of tag 1: `dz`, `dx`, `dx'`,
and `dz` again in the fourth place, which the move does not read. -/
def t0Ctx (M : LiveMap) (d : ℕ) : T1Ctx :=
  (dartCtx M (M.degreeTwoBlack d), dartCtx M (M.pair (M.rot (M.degreeTwoBlack d))),
    dartCtx M (M.face (M.degreeTwoBlack d)), dartCtx M (M.degreeTwoBlack d))

/-- The first context of the move of tag 0 is the context of the degree-two black dart. -/
@[simp] theorem t0Ctx_z (M : LiveMap) (d : ℕ) : (t0Ctx M d).1 = dartCtx M (M.degreeTwoBlack d) := rfl
/-- The second context of the move of tag 0 is the context of the pair of the rotated black dart. -/
@[simp] theorem t0Ctx_x (M : LiveMap) (d : ℕ) :
    (t0Ctx M d).2.1 = dartCtx M (M.pair (M.rot (M.degreeTwoBlack d))) := rfl
/-- The third context of the move of tag 0 is the context of the face of the black dart. -/
@[simp] theorem t0Ctx_x' (M : LiveMap) (d : ℕ) : (t0Ctx M d).2.2.1 = dartCtx M (M.face (M.degreeTwoBlack d)) := rfl

section Stages

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The dart `dz` of the degree-two vertex. -/
def t0Z : Program (T1In G k) DartCtx (t1InB G k) dartCB := t1D
/-- The dart `dx` of the corner of `x`. -/
def t0X : Program (T1In G k) DartCtx (t1InB G k) dartCB := t1E
/-- The dart `dx'` of the corner of `x'`. -/
def t0X' : Program (T1In G k) DartCtx (t1InB G k) dartCB := t1Bx

/-- Running the program `t0Z` on `y` returns `y.2.2.1`. -/
@[simp] theorem t0Z_run (y : T1In G k) : t0Z.run y = y.2.2.1 := rfl
/-- Running the program `t0X` on `y` returns `y.2.2.2.1`. -/
@[simp] theorem t0X_run (y : T1In G k) : t0X.run y = y.2.2.2.1 := rfl
/-- Running the program `t0X'` on `y` returns `y.2.2.2.2.1`. -/
@[simp] theorem t0X'_run (y : T1In G k) : t0X'.run y = y.2.2.2.2.1 := rfl

/-- The other legs of the COPY node of `x`, read from the root of `dx`. -/
def t0OsxProgram : Program (T1In G k) (List ℕ) (t1InB G k) nsB :=
  dropP (natProgram 1) (rotateAtProgram (t1Root (dcI t0X)) (t1Legs (dcV t0X)))

/-- The other legs of the COPY node of `x'`, read from the root of `dx'`. -/
def t0Osx'P : Program (T1In G k) (List ℕ) (t1InB G k) nsB :=
  dropP (natProgram 1) (rotateAtProgram (t1Root (dcI t0X')) (t1Legs (dcV t0X')))

/-- The renaming by the contraction of the stem of `z` (`mergeRename (stemPairs …)`). -/
def t0RhoP : RenProgram (T1In G k) (t1InB G k) :=
  mergeRenameProgram.comp ((entProgram NB).fanout (inProgram (stemPairsProgram.comp ((t1HostIn (dcI t0Z)).fanout
    ((hostNameProgram (dcN t0Z)).fanout (t1Stem (dcI t0Z)))))))

/-- The path passed by the corner of `x` (`tag0PathA`). -/
def t0FsProgram : Program (T1In G k) (List FringeLeaf) (t1InB G k) fLsB :=
  appP (t1Fringe (dcI t0X)) (mapWithProgram (t1Fringe (dcI t0Z)) (renameAllProgram (liftRenP t0RhoP) (entProgram fLB)))

/-- The renaming of the passed old ribbons (`tag0Rename`). -/
def t0RenP : RenProgram (T1In G k) (t1InB G k) :=
  let olds : Program (ℕ × T1In G k) (List ℕ) (prodBitEncoding NB (t1InB G k)) nsB := inProgram (pathOldProgram t0FsProgram)
  sweepNameProgram (inProgram t1B) (natProgram 0) (addP (natProgram 3) (ifProgram (memP (entProgram NB) olds) (idxOfProgram (entProgram NB) olds)
    (addP (lengthProgram olds) (entProgram NB))))

/-- The host ribbon read by the corner of `x'` before the move, renamed by the contraction of `z`. -/
def t0BxProgram : Program (T1In G k) ℕ (t1InB G k) NB := renAtProgram t0RhoP (t1HostIn (dcI t0X'))

/-- The host ribbon read by the corner of `x` after the pass (`passIn`). -/
def t0CinProgram : Program (T1In G k) ℕ (t1InB G k) NB :=
  ifProgram (isNilProgram t0FsProgram) (t1HostIn (dcI t0X)) (hostNameProgram (dcN t0X))

/-- The stem of `x` after the pass (`passLinks`). -/
def t0LxProgram : Program (T1In G k) (List StripLink) (t1InB G k) linksB :=
  ifProgram (isNilProgram t0FsProgram) (t1Stem (dcI t0X)) (appP (t1Stem (dcI t0X))
    (singleProgram ((t1Sw 0 1).fanout ((t1Sw 0 2).fanout ((t1Sw 0 0).fanout (constant _ BB true))))))

/-- The clearing chain at `x`. -/
def t0TxProgram : Program (T1In G k) (List (ℕ × ℕ × ℕ)) (t1InB G k) tripsB := clearChainProgram t1B (natProgram 2) t0OsxProgram (natProgram 0)
/-- The clearing chain at `x'`. -/
def t0Tx'P : Program (T1In G k) (List (ℕ × ℕ × ℕ)) (t1InB G k) tripsB := clearChainProgram t1B (natProgram 3) t0Osx'P (natProgram 0)

variable (C : CoreLabels)

/-- The drawing with the empty word and the two relisted COPY nodes. -/
def t0M₁P : Program (T1In G k) Macro (t1InB G k) MB :=
  permCopyPC C (permCopyPC C (extendEmptyProgram.comp t1M) (t1Legs (dcV t0X)) (consP (t1Root (dcI t0X)) t0OsxProgram))
    (t1Legs (dcV t0X')) (consP (t1Root (dcI t0X')) t0Osx'P)

/-- The drawing after the contraction of the stem of `z` (`ReplayTable.tag0ZA`). -/
def t0MzProgram : Program (T1In G k) Macro (t1InB G k) MB :=
  stemMergeProgram C (t0M₁P C) (notP (dcS t0X)) ((t1Root (dcI t0Z)).fanout ((t1Stem (dcI t0Z)).fanout
    ((t1HostIn (dcI t0Z)).fanout (hostNameProgram (dcN t0Z)))))

/-- The drawing after the pass of the corner of `x` (`ReplayTable.tag0PassA`, up to the renaming of `passName`). -/
def t0MPP : Program (T1In G k) Macro (t1InB G k) MB :=
  (passOptProgram C).comp ((t0MzProgram C).fanout ((dcS t0X).fanout ((t1B.fanout (natProgram 0)).fanout (t0FsProgram.fanout
    ((linkEndProgram (t1Root (dcI t0X)) (t1Stem (dcI t0X))).fanout ((t1HostIn (dcI t0X)).fanout (t0BxProgram.fanout
      ((hostNameProgram (dcN t0X)).fanout ((t1Sw 0 0).fanout ((t1Sw 0 1).fanout ((t1Sw 0 2).fanout t1E₀)))))))))))

/-- The drawing after the clearings of `x` and `x'`. -/
def t0M₃P : Program (T1In G k) Macro (t1InB G k) MB :=
  clearOptPC C (clearOptPC C (t0MPP C) (dcS t0X) (t1Root (dcI t0X)) t0LxProgram t0TxProgram (t1Sw 2 0)
      (chainOutProgram (t1Sw 2 0) t0TxProgram) t1E₀) (dcS t0X) (t1Root (dcI t0X')) (t1Stem (dcI t0X')) t0Tx'P (t1Sw 3 0)
    (chainOutProgram (t1Sw 3 0) t0Tx'P) t1E₀

/-- **The drawing of the move of case A** (`ReplayTable.tag0WriteASwept`): after the clearings, the two COPY nodes and
the two corners fused, the legs of the fused COPY node reordered, and the leg of the fused corner exchanged with the leg
of `x'`. -/
def t0WriteProgram : Program (T1In G k) Macro (t1InB G k) MB :=
  let ℓ := linkEndProgram (t1Root (dcI t0X)) t0LxProgram
  let ℓ' := linkEndProgram (t1Root (dcI t0X')) (t1Stem (dcI t0X'))
  let o := ifProgram (isNilProgram t0LxProgram) t0OsxProgram (chainNewsProgram t0TxProgram)
  let o' := ifProgram (isNilProgram (t1Stem (dcI t0X'))) t0Osx'P (chainNewsProgram t0Tx'P)
  let s := dcS t0X
  let R := consP (copyNodeProgram C (consP ℓ o)) (consP (copyNodeProgram C (consP ℓ' o')) (consP (cornerAtShoreProgram C s ℓ t0CinProgram t0BxProgram)
    (singleProgram (cornerAtShoreProgram C s ℓ' t0BxProgram (hostNameProgram (dcN t0X'))))))
  let R' := consP (copyNodeProgram C (consP ℓ (appP o o'))) (singleProgram (cornerAtShoreProgram C s ℓ t0CinProgram (hostNameProgram (dcN t0X'))))
  let Is := consP ℓ (consP ℓ' (singleProgram t0BxProgram))
  let fresh := singleProgram (ℓ.fanout (lookupDP ℓ (ribsProgram (t0M₃P C)) (natProgram 0)))
  swapMacroProgram (permCopyPC C (replaceProgram (t0M₃P C) R R' Is fresh) (consP ℓ (appP o o')) (consP ℓ (appP o' o))) ℓ ℓ'

/-- **The events of the move of case A** (`ReplayTable.tag0EventsA`). -/
def t0EventsProgram : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  let ev₀ := ifProgram (isNilProgram t0FsProgram) (constant _ _ [])
    (passEventsProgram (evCtxProgram t1M t1B (natProgram 1) (natProgram 3)) t0RenP t0FsProgram (t1Sw 0 1) (t1Sw 0 2))
  let ev₁ := clearStepEventsProgram (t0MPP C) t1B (natProgram 2) t0OsxProgram t0LxProgram
  let ev₂ := clearStepEventsProgram t1M t1B (natProgram 3) t0Osx'P (t1Stem (dcI t0X'))
  appP (appP ev₀ ev₁) ev₂

/-- **The move of tag 0 in the case A as one program**: the state after the move and the ledger kept. -/
def tag0AP : Program (T1In G k) (MacroState × ScalarLedger G k) (t1InB G k)
    (prodBitEncoding MSB (scalarLedgerBits G k)) :=
  (afterMoveProgram t1S (t0WriteProgram C) (t0EventsProgram C)).fanout t1Led

end Stages

section Runs

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (d : ℕ) (s : MacroState)
  (led : ScalarLedger G k) (t : DataTab)

/-- Running the program returns the legs at the `x` vertex rotated to the root, without the root. -/
theorem t0OsxProgram_run : (t0OsxProgram (G := G) (k := k)).run ((s,led),(t,t0Ctx M d)) =
    (rotateAt (tabRoot t (M.pair (M.rot (M.degreeTwoBlack d))))
      (tabLegs t (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail := by
  simp only [t0OsxProgram,dropP_run,natProgram_run,rotateAtProgram_run,t1Root_run,t1Legs_run,dcI_run,dcV_run,t0X_run,
    t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx,
    List.drop_one]

/-- Running the program returns the legs at the `x'` vertex rotated to the root, without the root. -/
theorem t0Osx'P_run : (t0Osx'P (G := G) (k := k)).run ((s,led),(t,t0Ctx M d)) =
    (rotateAt (tabRoot t (M.face (M.degreeTwoBlack d))) (tabLegs t (M.vertex (M.face (M.degreeTwoBlack d))))).tail := by
  simp only [t0Osx'P,dropP_run,natProgram_run,rotateAtProgram_run,t1Root_run,t1Legs_run,dcI_run,dcV_run,t0X'_run,
    t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx,
    List.drop_one]

/-- Running the program `t0RhoP` on `(e,((s,led),(t,t0Ctx M d)))` returns the value of `mergeRename`
given in the statement. -/
theorem t0RhoP_run (e : ℕ) : (t0RhoP (G := G) (k := k)).run (e,((s,led),(t,t0Ctx M d))) =
    mergeRename (stemPairs (tabHostIn t (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (tabStem t (M.degreeTwoBlack d))) e := by
  simp only [t0RhoP,Program.comp_run,Program.fanout_run,entProgram_run,inProgram_run,stemPairsProgram_run,mergeRenameProgram_run,
    t1HostIn_run,hostNameProgram_run,t1Stem_run,dcI_run,dcN_run,t0Z_run,t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx]

/-- Running the program `t0FsProgram` on `((s,led),(t,t0Ctx M d))` returns `tag0PathA M (tabHostIn t)
(tabStem t) (tabFringe t) d`. -/
theorem t0FsProgram_run : (t0FsProgram (G := G) (k := k)).run ((s,led),(t,t0Ctx M d)) =
    tag0PathA M (tabHostIn t) (tabStem t) (tabFringe t) d := by
  simp only [t0FsProgram,appP_run,t1Fringe_run,mapWithProgram_run,renameAllProgram_run,liftRenP_run,entProgram_run,t0RhoP_run,dcI_run,
    t0X_run,t0Z_run,t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx,tag0PathA]

/-- Running the program `t0RenP` on `(e,((s,led),(t,t0Ctx M d)))` returns `tag0Rename M (tabHostIn
t) (tabStem t) (tabFringe t) d s.freshBase e`. -/
theorem t0RenP_run (e : ℕ) : (t0RenP (G := G) (k := k)).run (e,((s,led),(t,t0Ctx M d))) =
    tag0Rename M (tabHostIn t) (tabStem t) (tabFringe t) d s.freshBase e := by
  simp only [t0RenP,sweepNameProgram_run,inProgram_run,natProgram_run,addP_run,ifProgram_run,memP_run,idxOfProgram_run,entProgram_run,lengthProgram_run,
    pathOldProgram_run,t0FsProgram_run,t1B_run,tag0Rename,oldIndex,decide_eq_true_eq]

/-- Running the program `t0BxProgram` on `((s,led),(t,t0Ctx M d))` returns the value of `mergeRename`
given in the statement. -/
theorem t0BxProgram_run : (t0BxProgram (G := G) (k := k)).run ((s,led),(t,t0Ctx M d)) =
    mergeRename (stemPairs (tabHostIn t (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (tabStem t (M.degreeTwoBlack d))) (tabHostIn t (M.face (M.degreeTwoBlack d))) := by
  simp only [t0BxProgram,renAtProgram_run,t0RhoP_run,t1HostIn_run,dcI_run,t0X'_run,t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx]

/-- Running the program `t0MzProgram (ofTable T)` on `((s,led),(t,t0Ctx M d))` returns `T.tag0ZA M
(tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) d s.1`. -/
theorem t0MzProgram_run : (t0MzProgram (G := G) (k := k) (ofTable T)).run ((s,led),(t,t0Ctx M d)) =
    T.tag0ZA M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) d s.1 := by
  simp only [t0MzProgram,t0M₁P,stemMergeProgram_run,permCopyPC_run,Program.comp_run,Program.fanout_run,extendEmptyProgram_run,
    t1M_run,consP_run,t1Legs_run,t1Root_run,t1Stem_run,t1HostIn_run,hostNameProgram_run,notP_run,dcI_run,dcV_run,dcS_run,
    dcN_run,t0X_run,t0X'_run,t0Z_run,t0OsxProgram_run,t0Osx'P_run,regionOf_ofTable,ReplayTable.permCopy,
    t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx]
  rfl

/-- Running the program `t0MPP (ofTable T)` on `((s,led),(t,t0Ctx M d))` returns the value of
`T.tag0PassA` given in the statement. -/
theorem t0MPP_run : (t0MPP (G := G) (k := k) (ofTable T)).run ((s,led),(t,t0Ctx M d)) =
    T.tag0PassA M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  simp only [t0MPP,Program.comp_run,Program.fanout_run,passOptProgram_run,t0MzProgram_run,dcS_run,t1B_run,natProgram_run,t0FsProgram_run,
    linkEndProgram_run,t1Root_run,t1Stem_run,t1HostIn_run,dcI_run,t0BxProgram_run,hostNameProgram_run,dcN_run,t1Sw_run,t1E₀_run,
    t0X_run,t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx]
  unfold ReplayTable.tag0PassA
  refine T.passOpt_congr _ _ _ _ _ _ _ _ _ _ _ fun e he => ?_
  simp only [passName,tag0Rename,oldIndex,he,↓reduceIte]

/-- Running the program `t0LxProgram` on `((s,led),(t,t0Ctx M d))` returns the value of `passLinks` given
in the statement. -/
theorem t0LxProgram_run : (t0LxProgram (G := G) (k := k)).run ((s,led),(t,t0Ctx M d)) =
    passLinks (tag0PathA M (tabHostIn t) (tabStem t) (tabFringe t) d) (tabStem t (M.pair (M.rot (M.degreeTwoBlack d))))
      (sweepName s.freshBase 0 0) (sweepName s.freshBase 0 1) (sweepName s.freshBase 0 2) := by
  simp only [t0LxProgram,ifProgram_run,isNilProgram_run,t0FsProgram_run,t1Stem_run,appP_run,singleProgram_run,Program.fanout_run,t1Sw_run,
    constant_run,dcI_run,t0X_run,t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx,passLinks,decide_eq_true_eq]

/-- Running the program `t0CinProgram` on `((s,led),(t,t0Ctx M d))` returns the value of `passIn` given in
the statement. -/
theorem t0CinProgram_run : (t0CinProgram (G := G) (k := k)).run ((s,led),(t,t0Ctx M d)) =
    passIn (tag0PathA M (tabHostIn t) (tabStem t) (tabFringe t) d) (tabHostIn t (M.pair (M.rot (M.degreeTwoBlack d))))
      (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) := by
  simp only [t0CinProgram,ifProgram_run,isNilProgram_run,t0FsProgram_run,t1HostIn_run,hostNameProgram_run,dcI_run,dcN_run,t0X_run,
    t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx,
    passIn,decide_eq_true_eq]

/-- Running the program `t0TxProgram` on `((s,led),(t,t0Ctx M d))` returns `chainXA M (tabLegs t) (tabRoot
t) d s.freshBase`. -/
theorem t0TxProgram_run : (t0TxProgram (G := G) (k := k)).run ((s,led),(t,t0Ctx M d)) =
    chainXA M (tabLegs t) (tabRoot t) d s.freshBase := by
  simp only [t0TxProgram,clearChainProgram_run,t1B_run,natProgram_run,t0OsxProgram_run,chainXA]

/-- Running the program `t0Tx'P` on `((s,led),(t,t0Ctx M d))` returns `chainX'A M (tabLegs t)
(tabRoot t) d s.freshBase`. -/
theorem t0Tx'P_run : (t0Tx'P (G := G) (k := k)).run ((s,led),(t,t0Ctx M d)) =
    chainX'A M (tabLegs t) (tabRoot t) d s.freshBase := by
  simp only [t0Tx'P,clearChainProgram_run,t1B_run,natProgram_run,t0Osx'P_run,chainX'A]

/-- Running the program `t0M₃P (ofTable T)` on `((s,led),(t,t0Ctx M d))` returns the value of
`T.clearOpt` given in the statement. -/
theorem t0M₃P_run : (t0M₃P (G := G) (k := k) (ofTable T)).run ((s,led),(t,t0Ctx M d)) =
    T.clearOpt (T.tag0ClearXA M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1)
      (M.shore (M.pair (M.rot (M.degreeTwoBlack d)))) (tabRoot t (M.face (M.degreeTwoBlack d)))
      (tabStem t (M.face (M.degreeTwoBlack d))) (chainX'A M (tabLegs t) (tabRoot t) d s.freshBase)
      (sweepName s.freshBase 3 0)
      (chainOut (sweepName s.freshBase 3 0) (chainX'A M (tabLegs t) (tabRoot t) d s.freshBase))
      s.1.1.length := by
  simp only [t0M₃P,clearOptPC_run,t0MPP_run,dcS_run,t1Root_run,t1Stem_run,dcI_run,t0LxProgram_run,t0TxProgram_run,t0Tx'P_run,
    t1Sw_run,chainOutProgram_run,t1E₀_run,t0X_run,t0X'_run,t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx]
  rfl

/-- Running the program `t0WriteProgram (ofTable T)` on `((s,led),(t,t0Ctx M d))` returns the value of
`T.tag0WriteASwept` given in the statement. -/
theorem t0WriteProgram_run : (t0WriteProgram (G := G) (k := k) (ofTable T)).run ((s,led),(t,t0Ctx M d)) =
    T.tag0WriteASwept M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  simp only [t0WriteProgram,swapMacroProgram_run,permCopyPC_run,replaceProgram_run,consP_run,singleProgram_run,appP_run,copyNodeProgram_run,
    cornerAtShoreProgram_run,Program.fanout_run,lookupDP_run,ribsProgram_run,natProgram_run,hostNameProgram_run,dcN_run,dcS_run,dcI_run,
    t0X_run,t0X'_run,linkEndProgram_run,t1Root_run,t1Stem_run,ifProgram_run,isNilProgram_run,chainNewsProgram_run,t0LxProgram_run,t0TxProgram_run,
    t0Tx'P_run,t0OsxProgram_run,t0Osx'P_run,t0CinProgram_run,t0BxProgram_run,t0M₃P_run,t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx,decide_eq_true_eq]
  rfl

/-- Running the program `t0EventsProgram (ofTable T)` on `((s,led),(t,t0Ctx M d))` returns the value of
`T.tag0EventsA` given in the statement. -/
theorem t0EventsProgram_run : (t0EventsProgram (G := G) (k := k) (ofTable T)).run ((s,led),(t,t0Ctx M d)) =
    T.tag0EventsA M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  simp only [t0EventsProgram,appP_run,ifProgram_run,isNilProgram_run,constant_run,passEventsProgram_run,evCtxProgram_run,evCtx_len,evCtx_tmp,
    t0RenP_run,t0FsProgram_run,t1M_run,t1B_run,t1Sw_run,clearStepEventsProgram_run,t0MPP_run,natProgram_run,t0OsxProgram_run,t0Osx'P_run,
    t0LxProgram_run,t1Stem_run,dcI_run,t0X'_run,t0Ctx_z,t0Ctx_x,t0Ctx_x',dartCtx,decide_eq_true_eq]
  rfl

/-- Running the program of the move of tag 0 in the case A returns the state written by the move. -/
theorem tag0AP_run : (tag0AP (G := G) (k := k) (ofTable T)).run ((s,led),(t,t0Ctx M d)) =
    (T.tag0StateA M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s,led) := by
  simp only [tag0AP,Program.fanout_run,afterMoveProgram_run,t0WriteProgram_run,t0EventsProgram_run,t1S_run,t1Led_run]
  rfl

end Runs

/-! ## The move at a state and a row -/

section Core

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The darts of the move of case A, read at the row** (`t0Ctx` of the live map read at the row). -/
def t0CtxProgram (C : CoreLabels) : Program (CoreI G k) T1Ctx (coreIB G k) t1CB :=
  (cDartCtxProgram C (cDz C)).fanout ((cDartCtxProgram C (cDx C)).fanout ((cDartCtxProgram C (cDx' C)).fanout (cDartCtxProgram C (cDz C))))

/-- Running the program `t0CtxProgram C` on `(s,step)` returns `t0Ctx (readMap C s.1.1.2.2 step) (stepDart
step)`. -/
theorem t0CtxProgram_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (t0CtxProgram C).run (s,step) = t0Ctx (readMap C s.1.1.2.2 step) (stepDart step) := by
  simp only [t0CtxProgram,Program.fanout_run,cDartCtxProgram_run,cDz_run,cDx_run,cDx'_run,t0Ctx]

/-- **The program of the move of case A at a state and a row**: the move on the state, its table and the darts read
at the row. -/
def tag0ACP (C : CoreLabels) :
    Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k) :=
  (tag0AP C).comp (cState.fanout ((readDataTabProgram C).fanout (t0CtxProgram C)))

/-- **The program of the move of case A at a state and a row is the move** (`tag0ACore`). -/
theorem tag0ACP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) : (tag0ACP (ofTable T)).run (s,step) = tag0ACore T s step := by
  simp only [tag0ACP,Program.comp_run,Program.fanout_run,readDataTabProgram_run,t0CtxProgram_run,cState,projectFirst_run]
  rw [tag0AP_run]
  rfl

end Core

end CoreProg

end SymPlGH.Record.Direct
