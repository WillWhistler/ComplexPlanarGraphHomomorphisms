module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripPassL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftOps

/-!
# The pass of the stored values at the lifts as a program

Lemma 14.37, at the lifts of the letters.

The pass at the lifts (`stripTabsL`) is a capped fold over the nodes of the decorated program of one step
(`stripPassStepPL`): the step appends the tables of the next node, its inner ports with the lifts at the port keys
(the port steps of the pass over the datum at the ports `π × H × H`, `portStepProgram`) and its stored values at the lifts
at the keys (`valStepPL`), read off the context, the tables of the earlier nodes and the node (`nodeTabRawL`, equal to
`nodeTabL` at a context fitting the program, `nodeTabRawL_eq`). The stored values at the lifts weigh at most the
letter bound plus the node, so the fold never reaches its cap (`stripCapCL`) and the program runs the pass
(`stripPassPL_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter decoNodeBits decoNodeCode liftBits
  liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run lensOf lensOf_getD)
open SymPlGH.Complexity.TM2ThreadedListFold

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Encodings and look-ups -/

section LookL

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {π : Type} [DecidableEq π] (eπ : BitEncoding π)
  (ports : List π) {H : Type} [Group H] [Fintype H] [DecidableEq H] {I : Type} {eI : BitEncoding I}

variable (R M H) in
/-- The encoding of a key of a stored value at the lifts. -/
abbrev skeyLBits : BitEncoding (SKeyL R M H π) :=
  prodBitEncoding BB (prodBitEncoding permsBits (prodBitEncoding permsBits (prodBitEncoding eπ
    (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H) (prodBitEncoding permsBits
      (prodBitEncoding (liftBits H) (finBitEncoding M.blocks))))))))

variable (H) in
/-- The encoding of a port with the permutations of a far and of a dual word. -/
abbrev portLBits : BitEncoding (π × H × H) := prodBitEncoding eπ (liftPairBits H)

/-- **The stored value at the lifts of a node at a key, read off the tables, as a program** (`svLookL`). -/
def svLookLP (tabs : Program I (List (NTab PT (π × H × H))) eI (listBitEncoding (ntabBits PT LB (portLBits eπ H))))
    (i : Program I ℕ eI NB) (k : Program I (SKeyL R M H π) eI (skeyLBits R M eπ H)) :
    Program I (StripVal PT) eI (svBits PT LB) :=
  let l : Program I (List (StripVal PT)) eI (listBitEncoding (svBits PT LB)) :=
    (projectSecond _ _).comp (getDP i tabs ([], []))
  let idx : Program I ℕ eI NB := (firstIndexFramedList (skeyLBits R M eπ H)).comp
    (k.fanout (constant _ (listBitEncoding (skeyLBits R M eπ H)) (sKeysL R M ports)))
  let col : Program I (Fin M.blocks) eI (finBitEncoding M.blocks) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
        k)))))))
  optCaseE ((selectOptionalFramedList (svBits PT LB)).comp (idx.fanout l)) (projectFirst _ _) (idValProgram PT LB col)

omit [Group H] in
/-- The lookup program of stored values at the lifts returns the stored value of the table of the node at the key. -/
theorem svLookLP_run
    (tabs : Program I (List (NTab PT (π × H × H))) eI (listBitEncoding (ntabBits PT LB (portLBits eπ H))))
    (i : Program I ℕ eI NB) (k : Program I (SKeyL R M H π) eI (skeyLBits R M eπ H)) (x : I) :
    (svLookLP PT LB eπ ports tabs i k).run x = svLookL PT ports (tabs.run x) (i.run x) (k.run x) := by
  unfold svLookLP svLookL
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, firstIndexFramedList_run, constant_run, getDP_run,
    projectSecond_run, selectOptionalFramedList_run, idValProgram_run, List.getD_eq_getElem?_getD]
  cases ((tabs.run x).getD (i.run x) ([], [])).2[(sKeysL R M ports).idxOf (k.run x)]? <;> rfl

/-- **The inner port with the lifts after a node, read off the tables, as a program** (`liftLook`). -/
def liftLookProgram (tabs : Program I (List (NTab PT (π × H × H))) eI (listBitEncoding (ntabBits PT LB (portLBits eπ H))))
    (i : Program I ℕ eI NB) (b : Program I Bool eI BB) (Q : Program I π eI eπ) :
    Program I (π × H × H) eI (portLBits eπ H) :=
  ptLookProgram PT LB (portLBits eπ H) (portsL ports) tabs i b (Q.fanout (constant _ (liftPairBits H) (1, 1)))

/-- The lookup program of the stored lifted ports returns the stored port of the node at the side and the port. -/
theorem liftLookProgram_run
    (tabs : Program I (List (NTab PT (π × H × H))) eI (listBitEncoding (ntabBits PT LB (portLBits eπ H))))
    (i : Program I ℕ eI NB) (b : Program I Bool eI BB) (Q : Program I π eI eπ) (x : I) :
    (liftLookProgram PT LB eπ ports tabs i b Q).run x = liftLook PT ports (tabs.run x) (i.run x) (b.run x) (Q.run x) := by
  unfold liftLookProgram liftLook
  rw [ptLookProgram_run]
  rfl

end LookL

/-! ## The steps of the pass at the lifts -/

section StepL

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {α π : Type} [DecidableEq π]
  (eα : BitEncoding α) (eπ : BitEncoding π) (ports : List π)
  (nextPort : α → π → π) (wl : Letter → α) {R₀ : RecordDatum L} (far dualL : α → π → Fin R₀.letters)
  (portW : π → List (Fin R₀.letters)) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  {readers : Fin R₀.letters → ℕ} (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b)))
  (lift : Fin R₀.letters → H)
  (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (gateEL : α → π → H → R.Perms → H → PT.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → PT.Entry) (tC : R.Perms)

/-- **The stored value at the lifts of a node at a key**, from the context, the tables of the nodes before it and the
node (the model of the step). -/
def valStepRawL (C : PassCtx R) (tabs : List (NTab PT (π × H × H))) (n : DecoNode) (k : SKeyL R M H π) :
    StripVal PT :=
  match k with
  | (b, g, g', Q, lam, ρ, h, s, c) =>
    match n with
    | .cat l r =>
        if l < tabs.length then
          if r < tabs.length then
            (if b then
              (if C.1.2.1.getD l 0 = 0 then svLookL PT ports tabs r (b, g, g', Q, lam, ρ, h, s, c)
              else compVal PT
                (svLookL PT ports tabs l (b, g, g', Q,
                  permLift (liftLook PT ports tabs r b (liftLook PT ports tabs l b Q).1).2.1 lam, ρ, h, s, c))
                (svLookL PT ports tabs r (b, g, g', (liftLook PT ports tabs l b Q).1, lam,
                  permLift (liftLook PT ports tabs l b Q).2.2 ρ, 1, 1,
                  (svLookL PT ports tabs l (b, g, g', Q,
                    permLift (liftLook PT ports tabs r b (liftLook PT ports tabs l b Q).1).2.1 lam, ρ, h, s,
                    c)).1)))
            else
              (if C.1.2.1.getD r 0 = 0 then svLookL PT ports tabs l (b, g, g', Q, lam, ρ, h, s, c)
              else compVal PT
                (svLookL PT ports tabs r (b, g, g', Q,
                  permLift (liftLook PT ports tabs l b (liftLook PT ports tabs r b Q).1).2.1 lam, ρ, h, s, c))
                (svLookL PT ports tabs l (b, g, g', (liftLook PT ports tabs r b Q).1, lam,
                  permLift (liftLook PT ports tabs r b Q).2.2 ρ, 1, 1,
                  (svLookL PT ports tabs r (b, g, g', Q,
                    permLift (liftLook PT ports tabs l b (liftLook PT ports tabs r b Q).1).2.1 lam, ρ, h, s,
                    c)).1))))
          else svLookL PT ports tabs l (b, g, g', Q, lam, ρ, h, s, c)
        else if r < tabs.length then svLookL PT ports tabs r (b, g, g', Q, lam, ρ, h, s, c) else idVal PT c
    | .dual i => if i < tabs.length then svLookL PT ports tabs i (!b, g, g', Q, lam, ρ, h, s, c) else idVal PT c
    | .deco hd i =>
        if i < tabs.length then
          svLookL PT ports tabs i (b, g * C.1.2.2.getD hd 1, g' * C.1.2.2.getD hd 1, Q, lam, ρ, h, s, c)
        else idVal PT c
    | .letter p =>
        match nodeSelAt C.2 tabs.length g b, nodeSelAt C.2 tabs.length g' (!b) with
        | some f, some e => letterValL dualL nextPort portW lift PT gateEL idEL tC (wl (nodeLetter (.letter p) b)) Q
            (sF f) (sD e) lam ρ h s c
        | _, _ => idVal PT c
    | .empty => idVal PT c

/-- **The tables at the lifts of a node** from the context, the tables of the nodes before it and the node (the model
of the step). -/
def nodeTabRawL (C : PassCtx R) (tabs : List (NTab PT (π × H × H))) (n : DecoNode) : NTab PT (π × H × H) :=
  ((pKeys (portsL ports)).map fun q =>
      portStepRaw PT (portsL ports) (stripLiftStep nextPort far dualL lift) wl tabs n q.1 q.2,
    (sKeysL R M ports).map fun k => valStepRawL PT ports nextPort wl dualL portW lift sF sD gateEL idEL tC C tabs n k)

local notation "SX" => stinBits PT LB (portLBits eπ H)
local notation "SI" => StIn PT (π × H × H)

variable (stepLP : Program (α × (π × H × H)) (π × H × H) (prodBitEncoding eα (portLBits eπ H)) (portLBits eπ H))
  (wlP : Program Letter α letterBits eα)
  (sFP sDP : Program (Σ a : Fin R.letters, Fin (R.readerCount a)) (Σ b : Fin R₀.letters, Fin (readers b)) slotBits
    eS)
  (gateELP : Program (α × π × H × R.Perms × H) PT.LEntry
    (prodBitEncoding eα (prodBitEncoding eπ (prodBitEncoding (liftBits H) (prodBitEncoding permsBits
      (liftBits H))))) (plBits PT LB))
  (idELP : Program ((Σ b : Fin R₀.letters, Fin (readers b)) × R.Perms × H × H × Fin M.blocks) PT.Entry
    (prodBitEncoding eS (prodBitEncoding permsBits (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H)
      (finBitEncoding M.blocks))))) (peBits PT LB))
  (muP : Program (α × π × H × H) H (prodBitEncoding eα (prodBitEncoding eπ (liftPairBits H))) (liftBits H))

/-- The carried lift `permLift p ρ`, as a program. -/
def permLiftProgram : Program (H × H) H (liftPairBits H) (liftBits H) := ofFiniteDomain _ _ fun p => permLift p.1 p.2

omit [DecidableEq H] in
/-- The program of the lift of a pair of lifts returns `permLift`. -/
@[simp] theorem permLiftProgram_run (p : H × H) : (permLiftProgram (H := H)).run p = permLift p.1 p.2 := rfl

/-- **The stored value of one letter at the lifts as a program** (`letterValL`), from programs for the letter, the
port, the far and dual selected letters, the left lift of the output of the child, the right lift, the label, the
twist and the column, the lift of the far identity read by `muP`. -/
def letterValLP {I : Type} {eI : BitEncoding I} (a : Program I α eI eα) (Q : Program I π eI eπ)
    (f d : Program I (Σ b : Fin R₀.letters, Fin (readers b)) eI eS) (lam ρ : Program I H eI (liftBits H))
    (h : Program I R.Perms eI permsBits) (s : Program I H eI (liftBits H))
    (c : Program I (Fin M.blocks) eI (finBitEncoding M.blocks)) : Program I (StripVal PT) eI (svBits PT LB) :=
  let G : Program I PT.LEntry eI (plBits PT LB) := gateELP.comp (a.fanout (Q.fanout (ρ.fanout (h.fanout s))))
  let mu : Program I H eI (liftBits H) := muP.comp (a.fanout (Q.fanout (lam.fanout ρ)))
  let F : Program I (Fin M.blocks → PT.Entry) eI (pcolBits PT LB) :=
    pColTableProgram PT LB fun c₂ => idELP.comp (f.fanout ((constant _ permsBits tC).fanout (mu.fanout (lam.fanout
      (constant _ (finBitEncoding M.blocks) c₂)))))
  let e : Program I PT.Entry eI (peBits PT LB) :=
    idELP.comp (d.fanout ((constant _ permsBits 1).fanout ((constant _ (liftBits H) 1).fanout (ρ.fanout c))))
  let at₁ (y : Program I PT.Entry eI (peBits PT LB)) : Program I PT.Entry eI (peBits PT LB) :=
    (pCompEP PT LB).comp (G.fanout ((pTensEP PT LB).comp (F.fanout y)))
  let lr := prodBitEncoding LB.bits (finBitEncoding PT.n)
  let J := prodBitEncoding lr (prodBitEncoding (optionBitEncoding lr) eI)
  let gr : Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) (Λ × Fin PT.n) J lr := projectFirst _ _
  let inp : Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) I J eI :=
    (projectSecond _ _).comp (projectSecond _ _)
  let yP : Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) PT.Entry J (peBits PT LB) :=
    (optionSome _).comp ((optionSome _).comp gr)
  let atI (x : Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) PT.Entry J (peBits PT LB)) :
      Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) PT.Entry J (peBits PT LB) :=
    (pCompEP PT LB).comp ((G.comp inp).fanout ((pTensEP PT LB).comp ((F.comp inp).fanout
      ((pTensEP PT LB).comp ((pColTableProgram PT LB fun _ => x).fanout yP)))))
  let some₂ : Program ((Λ × Fin PT.n) × (Option (Λ × Fin PT.n) × I)) (StripVal PT) J (svBits PT LB) :=
    ((ofFiniteDomain (finBitEncoding PT.n) (finBitEncoding M.blocks) PT.outLeft).comp
        ((projectSecond _ _).comp gr)).fanout
      ((atI (constant _ (peBits PT LB) none)).fanout ((atI (constant _ (peBits PT LB) (some none))).fanout
        (tableFixedPrograms _ (peBits PT LB) fun r => atI (constant _ (peBits PT LB) (some (some (1, r)))))))
  let other : Program I (StripVal PT) eI (svBits PT LB) :=
    c.fanout ((at₁ e).fanout ((at₁ e).fanout (tableFixedPrograms _ (peBits PT LB) fun _ => at₁ e)))
  optCaseE e (optCaseE (projectFirst _ _) some₂ (other.comp (projectSecond _ _))) other

omit [DecidableEq π] [DecidableEq H] in
/-- The program of the strip value of one letter at the lifts computes that strip value, given programs of the gates,
the identity entries and the lifts. -/
theorem letterValLP_run (hgate : ∀ a Q ρ h s, gateELP.run (a, Q, ρ, h, s) = gateEL a Q ρ h s)
    (hid : ∀ x t lam ρ c, idELP.run (x, t, lam, ρ, c) = idEL x t lam ρ c)
    (hmu : ∀ a Q lam ρ, muP.run (a, Q, lam, ρ) = lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ)
    {I : Type} {eI : BitEncoding I} (a : Program I α eI eα) (Q : Program I π eI eπ)
    (f d : Program I (Σ b : Fin R₀.letters, Fin (readers b)) eI eS) (lam ρ : Program I H eI (liftBits H))
    (h : Program I R.Perms eI permsBits) (s : Program I H eI (liftBits H))
    (c : Program I (Fin M.blocks) eI (finBitEncoding M.blocks)) (x : I) :
    (letterValLP PT LB eα eπ eS tC gateELP idELP muP a Q f d lam ρ h s c).run x =
      letterValL dualL nextPort portW lift PT gateEL idEL tC (a.run x) (Q.run x) (f.run x) (d.run x) (lam.run x)
        (ρ.run x) (h.run x) (s.run x) (c.run x) := by
  unfold letterValLP letterValL
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, constant_run, hid]
  rcases hd : idEL (d.run x) 1 1 (ρ.run x) (c.run x) with _ | _ | ⟨g₂, r'⟩
  · simp [pCompEP_run, pTensEP_run, hgate, hid, hmu, pColTableProgram_run, hd, tableFixedPrograms_run_fun]
  · simp only
    rw [optCaseE_run]
    simp [pCompEP_run, pTensEP_run, hgate, hid, hmu, pColTableProgram_run, hd, tableFixedPrograms_run_fun]
  · simp only
    rw [optCaseE_run]
    simp [pCompEP_run, pTensEP_run, hgate, hid, hmu, pColTableProgram_run, tableFixedPrograms_run_fun]

/-- **The stored value at the lifts of the node of a step at a key** (`valStepRawL`), as a program. -/
def valStepPL (k : SKeyL R M H π) : Program SI (StripVal PT) SX (svBits PT LB) :=
  let j := stJ PT LB (portLBits eπ H)
  let a1 := stA1 PT LB (portLBits eπ H)
  let a2 := stA2 PT LB (portLBits eπ H)
  let tag := stTag PT LB (portLBits eπ H)
  let tabs := stTabs PT LB (portLBits eπ H)
  let kC : Program SI (SKeyL R M H π) SX (skeyLBits R M eπ H) := constant _ _ k
  let sv (i : Program SI ℕ SX NB) (kk : Program SI (SKeyL R M H π) SX (skeyLBits R M eπ H)) :
      Program SI (StripVal PT) SX (svBits PT LB) := svLookLP PT LB eπ ports tabs i kk
  let lk (i : Program SI ℕ SX NB) (Q : Program SI π SX eπ) : Program SI (π × H × H) SX (portLBits eπ H) :=
    liftLookProgram PT LB eπ ports tabs i (constant _ BB k.1) Q
  let QC : Program SI π SX eπ := constant _ eπ k.2.2.2.1
  let idV : Program SI (StripVal PT) SX (svBits PT LB) := constant _ _ (idVal PT k.2.2.2.2.2.2.2.2)
  let inner (first second : Program SI ℕ SX NB) : Program SI (StripVal PT) SX (svBits PT LB) :=
    let inQ : Program SI π SX eπ := (projectFirst _ _).comp (lk first QC)
    let lam₁ : Program SI H SX (liftBits H) :=
      permLiftProgram.comp (((projectFirst _ _).comp ((projectSecond _ _).comp (lk second inQ))).fanout
        (constant _ (liftBits H) k.2.2.2.2.1))
    let ρ₂ : Program SI H SX (liftBits H) :=
      permLiftProgram.comp (((projectSecond _ _).comp ((projectSecond _ _).comp (lk first QC))).fanout
        (constant _ (liftBits H) k.2.2.2.2.2.1))
    let k₁ : Program SI (SKeyL R M H π) SX (skeyLBits R M eπ H) :=
      (constant _ BB k.1).fanout ((constant _ permsBits k.2.1).fanout ((constant _ permsBits k.2.2.1).fanout
        (QC.fanout (lam₁.fanout (constant _ (prodBitEncoding (liftBits H) (prodBitEncoding permsBits
          (prodBitEncoding (liftBits H) (finBitEncoding M.blocks)))) k.2.2.2.2.2)))))
    let v₁ := sv first k₁
    let k₂ : Program SI (SKeyL R M H π) SX (skeyLBits R M eπ H) :=
      (constant _ BB k.1).fanout ((constant _ permsBits k.2.1).fanout ((constant _ permsBits k.2.2.1).fanout
        (inQ.fanout ((constant _ (liftBits H) k.2.2.2.2.1).fanout (ρ₂.fanout ((constant _ permsBits 1).fanout
          ((constant _ (liftBits H) 1).fanout ((projectFirst _ _).comp v₁))))))))
    ifProgram (isNatProgram (getDP first (stLens PT LB (portLBits eπ H)) 0) 0) (sv second kC)
      ((compValProgram PT LB).comp (v₁.fanout (sv second k₂)))
  let catP : Program SI (StripVal PT) SX (svBits PT LB) := if k.1 then inner a1 a2 else inner a2 a1
  let kDual : Program SI (SKeyL R M H π) SX (skeyLBits R M eπ H) := constant _ _ (!k.1, k.2)
  let dv : Program SI R.Perms SX permsBits := getDP a1 (stVals PT LB (portLBits eπ H)) 1
  let kDeco : Program SI (SKeyL R M H π) SX (skeyLBits R M eπ H) :=
    (constant _ BB k.1).fanout ((permMulProgram.comp ((constant _ permsBits k.2.1).fanout dv)).fanout
      ((permMulProgram.comp ((constant _ permsBits k.2.2.1).fanout dv)).fanout
        (constant _ (prodBitEncoding eπ (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H)
          (prodBitEncoding permsBits (prodBitEncoding (liftBits H) (finBitEncoding M.blocks)))))) k.2.2.2)))
  let SL := Σ a : Fin R.letters, Fin (R.readerCount a)
  let inp : Program (SL × (SL × SI)) SI (prodBitEncoding slotBits (prodBitEncoding slotBits SX)) SX :=
    (projectSecond _ _).comp (projectSecond _ _)
  let both : Program (SL × (SL × SI)) (StripVal PT) (prodBitEncoding slotBits (prodBitEncoding slotBits SX))
      (svBits PT LB) :=
    letterValLP PT LB eα eπ eS tC gateELP idELP muP (wlP.comp ((stLetter PT LB (portLBits eπ H) k.1).comp inp))
      (constant _ eπ k.2.2.2.1) (sFP.comp ((projectFirst _ _).comp (projectSecond _ _))) (sDP.comp (projectFirst _ _))
      (constant _ (liftBits H) k.2.2.2.2.1) (constant _ (liftBits H) k.2.2.2.2.2.1)
      (constant _ permsBits k.2.2.2.2.2.2.1) (constant _ (liftBits H) k.2.2.2.2.2.2.2.1)
      (constant _ (finBitEncoding M.blocks) k.2.2.2.2.2.2.2.2)
  let letterP : Program SI (StripVal PT) SX (svBits PT LB) :=
    optCaseE (stSel PT LB (portLBits eπ H) k.2.1 k.1)
      (optCaseE ((stSel PT LB (portLBits eπ H) k.2.2.1 (!k.1)).comp (projectSecond _ _)) both
        (idV.comp (projectSecond _ _))) idV
  ifProgram (isNatProgram tag 2) (ifProgram (ltP a1 j) (ifProgram (ltP a2 j) catP (sv a1 kC)) (ifProgram (ltP a2 j) (sv a2 kC) idV))
    (ifProgram (isNatProgram tag 3) (ifProgram (ltP a1 j) (sv a1 kDual) idV)
      (ifProgram (isNatProgram tag 4) (ifProgram (ltP a2 j) (sv a2 kDeco) idV)
        (ifProgram (isNatProgram tag 1) letterP idV)))

/-- **The tables at the lifts of the node of a step** (`nodeTabRawL`), as a program. -/
def nodeTabPL : Program SI (NTab PT (π × H × H)) SX (ntabBits PT LB (portLBits eπ H)) :=
  (listFixedPrograms _ (portLBits eπ H) ((pKeys (portsL ports)).map fun q =>
      portStepProgram PT LB eα (portLBits eπ H) (portsL ports) stepLP wlP q)).fanout
    (listFixedPrograms _ (svBits PT LB) ((sKeysL R M ports).map fun k =>
      valStepPL PT LB eα eπ ports eS tC wlP sFP sDP gateELP idELP muP k))

/-- **One step of the pass at the lifts**: the context kept and the tables of the node appended. -/
def stripPassStepPL : Program SI (PassCtx R × List (NTab PT (π × H × H))) SX
    (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB (portLBits eπ H)))) :=
  let st : Program SI (PassCtx R × List (NTab PT (π × H × H))) SX
      (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB (portLBits eπ H)))) :=
    projectFirst _ decoNodeBits
  ((projectFirst (passCtxBits R) _).comp st).fanout (appP ((projectSecond (passCtxBits R) _).comp st)
    (singleProgram (nodeTabPL PT LB eα eπ ports eS tC stepLP wlP sFP sDP gateELP idELP muP)))

variable {nextPort wl far dualL portW lift sF sD gateEL idEL stepLP wlP sFP sDP gateELP idELP muP}

/-- The program of a stored value at the lifts of a node computes the raw stored value. -/
theorem valStepPL_run (hgate : ∀ a Q ρ h s, gateELP.run (a, Q, ρ, h, s) = gateEL a Q ρ h s)
    (hid : ∀ x t lam ρ c, idELP.run (x, t, lam, ρ, c) = idEL x t lam ρ c)
    (hmu : ∀ a Q lam ρ, muP.run (a, Q, lam, ρ) = lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ)
    (hwl : ∀ x, wlP.run x = wl x) (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s)
    (k : SKeyL R M H π) (C : PassCtx R) (tabs : List (NTab PT (π × H × H))) (n : DecoNode) :
    (valStepPL PT LB eα eπ ports eS tC wlP sFP sDP gateELP idELP muP k).run ((C, tabs), n) =
      valStepRawL PT ports nextPort wl dualL portW lift sF sD gateEL idEL tC C tabs n k := by
  obtain ⟨b, g, g', Q, lam, ρ, h, s, c⟩ := k
  cases n with
  | empty => simp [valStepPL, valStepRawL, decoNodeCode]
  | letter p =>
      obtain ⟨⟨x, o⟩, ⟨y, z⟩⟩ := p
      simp only [valStepPL, valStepRawL, ifProgram_run, isNatProgram_run, stTag_run, decoNodeCode, Nat.reduceEqDiff,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, optCaseE_run, stSel_run, Program.comp_run,
        projectSecond_run]
      rcases nodeSelAt C.2 tabs.length g b with _ | f <;> rcases nodeSelAt C.2 tabs.length g' (!b) with _ | e <;>
        simp [letterValLP_run PT LB eα eπ nextPort dualL portW eS lift gateEL idEL tC gateELP idELP muP hgate hid
          hmu, hwl, hsF, hsD, nodeLetter, decoNodeCode]
  | cat l r =>
      simp only [valStepPL, valStepRawL, ifProgram_run, isNatProgram_run, stTag_run, stA1_run, stA2_run, stJ_run, ltP_run,
        decoNodeCode, decide_true, ↓reduceIte]
      by_cases h1 : l < tabs.length <;> by_cases h2 : r < tabs.length <;> cases b <;>
        simp [h1, h2, svLookLP_run, liftLookProgram_run, getDP_run, decoNodeCode]
  | dual i =>
      simp only [valStepPL, valStepRawL, ifProgram_run, isNatProgram_run, stTag_run, stA1_run, stJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < tabs.length <;> simp [h1, svLookLP_run, decoNodeCode]
  | deco hd i =>
      simp only [valStepPL, valStepRawL, ifProgram_run, isNatProgram_run, stTag_run, stA1_run, stA2_run, stJ_run, ltP_run,
        decoNodeCode]
      by_cases h1 : i < tabs.length <;> simp [h1, svLookLP_run, getDP_run, decoNodeCode]

/-- The program of the table at the lifts of a node computes the node table. -/
theorem nodeTabPL_run (hstep : ∀ a x, stepLP.run (a, x) = stripLiftStep nextPort far dualL lift a x)
    (hgate : ∀ a Q ρ h s, gateELP.run (a, Q, ρ, h, s) = gateEL a Q ρ h s)
    (hid : ∀ x t lam ρ c, idELP.run (x, t, lam, ρ, c) = idEL x t lam ρ c)
    (hmu : ∀ a Q lam ρ, muP.run (a, Q, lam, ρ) = lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ)
    (hwl : ∀ x, wlP.run x = wl x) (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s) (C : PassCtx R)
    (tabs : List (NTab PT (π × H × H))) (n : DecoNode) :
    (nodeTabPL PT LB eα eπ ports eS tC stepLP wlP sFP sDP gateELP idELP muP).run ((C, tabs), n) =
      nodeTabRawL PT ports nextPort wl far dualL portW lift sF sD gateEL idEL tC C tabs n := by
  simp only [nodeTabPL, nodeTabRawL, Program.fanout_run, listFixedPrograms_run, List.map_map, Function.comp_def]
  congr 1
  · exact List.map_congr_left fun q _ => portStepProgram_run PT LB eα (portLBits eπ H) (portsL ports) hstep hwl q C tabs n
  · exact List.map_congr_left fun k _ =>
      valStepPL_run PT LB eα eπ ports eS tC hgate hid hmu hwl hsF hsD k C tabs n

/-- One step of the pass program at the lifts appends the table of the next node. -/
theorem stripPassStepPL_run (hstep : ∀ a x, stepLP.run (a, x) = stripLiftStep nextPort far dualL lift a x)
    (hgate : ∀ a Q ρ h s, gateELP.run (a, Q, ρ, h, s) = gateEL a Q ρ h s)
    (hid : ∀ x t lam ρ c, idELP.run (x, t, lam, ρ, c) = idEL x t lam ρ c)
    (hmu : ∀ a Q lam ρ, muP.run (a, Q, lam, ρ) = lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ)
    (hwl : ∀ x, wlP.run x = wl x) (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s) (C : PassCtx R)
    (tabs : List (NTab PT (π × H × H))) (n : DecoNode) :
    (stripPassStepPL PT LB eα eπ ports eS tC stepLP wlP sFP sDP gateELP idELP muP).run ((C, tabs), n) =
      (C, tabs ++ [nodeTabRawL PT ports nextPort wl far dualL portW lift sF sD gateEL idEL tC C tabs n]) := by
  simp only [stripPassStepPL, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, appP_run,
    singleProgram_run]
  rw [nodeTabPL_run PT LB eα eπ ports eS tC hstep hgate hid hmu hwl hsF hsD]

end StepL

/-! ## The model of a step at the lifts is the step of the pass -/

section ModelL

variable {PT : ProbeTables M hsize Λ val} {α π : Type} [DecidableEq π] {ports : List π}
  {nextPort : α → π → π} {wl : Letter → α} {R₀ : RecordDatum L} {far dualL : α → π → Fin R₀.letters}
  {portW : π → List (Fin R₀.letters)} {H : Type} [Group H] [Fintype H] [DecidableEq H]
  {readers : Fin R₀.letters → ℕ} {lift : Fin R₀.letters → H}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
  {gateEL : α → π → H → R.Perms → H → PT.LEntry}
  {idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → PT.Entry} {tC : R.Perms}

/-- **The model of a step at the lifts at the next node is the step of the pass at the lifts**, at a context fitting
the program and the reading with the slot data of the program. -/
theorem nodeTabRawL_eq (D : DecoReading R) {K : ℕ} (hK : 1 ≤ K) (C : PassCtx R) (hC : C.1.Fits D)
    (hsl : ∀ j, C.2.getD j emptySlots = wordSlots K D (C.1.1.word j)) (tabs : List (NTab PT (π × H × H))) :
    nodeTabRawL PT ports nextPort wl far dualL portW lift sF sD gateEL idEL tC C tabs (C.1.1.node tabs.length) =
      nodeTabL PT C.1.1 D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports tabs tabs.length := by
  obtain ⟨⟨P, lens, vals⟩, sl⟩ := C
  obtain ⟨hlens, hvals⟩ := hC
  simp only at hlens hvals hsl ⊢
  subst hlens
  unfold nodeTabRawL nodeTabL
  have hL : ∀ j, (lensOf P).getD j 0 = P.len j := fun j => lensOf_getD P j
  have hsel : ∀ (p : Letter × (ℕ × ℕ)), P.node tabs.length = .letter p → ∀ (g : R.Perms) (b : Bool),
      nodeSelAt sl tabs.length g b =
        some (D.selOf g (if b then (p.1, p.2, []) else DecoLetter.dual (p.1, p.2, []))) := by
    intro p hn g b
    have hlen : P.len tabs.length ≤ K := by rw [len_letter hn]; exact hK
    have e := denToks_tokens K P D sl hsl (.ref tabs.length g b) hlen
    unfold nodeSelAt
    rw [show [refTok tabs.length g b] = (DecoSel.ref (R := R) tabs.length g b).tokens from (tokens_ref _ _ _).symm, e,
      DecoSel.den_ref, decoWordAt_letter hn]
    rfl
  congr 1
  · refine List.map_congr_left fun q _ => ?_
    obtain ⟨b, Q⟩ := q
    unfold portStepRaw portStep
    generalize hn : P.node tabs.length = nd
    cases nd with
    | empty =>
        simp only [stripWord, decoWordAt_empty hn]
        rfl
    | letter p =>
        simp only [stripWord, decoWordAt_letter hn, List.map_cons, List.map_nil, nodeLetter_eq]
        rfl
    | cat l r => rfl
    | dual i => rfl
    | deco hd i => rfl
  · refine List.map_congr_left fun k _ => ?_
    obtain ⟨b, g, g', Q, lam, ρ, h, s, c⟩ := k
    unfold valStepRawL valStepL
    generalize hn : P.node tabs.length = nd
    cases nd with
    | empty =>
        simp only [decoWordAt_empty hn]
    | letter p =>
        simp only [decoWordAt_letter hn]
        rw [hsel p hn g b, hsel p hn g' (!b), nodeLetter_eq]
        cases b <;> simp [DecoLetter.dual]
    | cat l r =>
        simp only [hL]
    | dual i => rfl
    | deco hd i =>
        simp only [hvals]

end ModelL

/-! ## The fold of the steps at the lifts is the pass at the lifts -/

section FoldL

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {α π : Type} [DecidableEq π]
  (eα : BitEncoding α) (eπ : BitEncoding π) (ports : List π) {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  [DecidableEq H] {readers : Fin R₀.letters → ℕ} (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b)))
  (tC : R.Perms)
  {nextPort : α → π → π} {wl : Letter → α} {far dualL : α → π → Fin R₀.letters} {portW : π → List (Fin R₀.letters)}
  {lift : Fin R₀.letters → H}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
  {gateEL : α → π → H → R.Perms → H → PT.LEntry}
  {idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → PT.Entry}
  {stepLP : Program (α × (π × H × H)) (π × H × H) (prodBitEncoding eα (portLBits eπ H)) (portLBits eπ H)}
  {wlP : Program Letter α letterBits eα}
  {sFP sDP : Program (Σ a : Fin R.letters, Fin (R.readerCount a)) (Σ b : Fin R₀.letters, Fin (readers b)) slotBits
    eS}
  {gateELP : Program (α × π × H × R.Perms × H) PT.LEntry
    (prodBitEncoding eα (prodBitEncoding eπ (prodBitEncoding (liftBits H) (prodBitEncoding permsBits
      (liftBits H))))) (plBits PT LB)}
  {idELP : Program ((Σ b : Fin R₀.letters, Fin (readers b)) × R.Perms × H × H × Fin M.blocks) PT.Entry
    (prodBitEncoding eS (prodBitEncoding permsBits (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H)
      (finBitEncoding M.blocks))))) (peBits PT LB)}
  {muP : Program (α × π × H × H) H (prodBitEncoding eα (prodBitEncoding eπ (liftPairBits H))) (liftBits H)}
  (hstep : ∀ a x, stepLP.run (a, x) = stripLiftStep nextPort far dualL lift a x)
  (hgate : ∀ a Q ρ h s, gateELP.run (a, Q, ρ, h, s) = gateEL a Q ρ h s)
  (hid : ∀ x t lam ρ c, idELP.run (x, t, lam, ρ, c) = idEL x t lam ρ c)
  (hmu : ∀ a Q lam ρ, muP.run (a, Q, lam, ρ) = lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ)
  (hwl : ∀ x, wlP.run x = wl x) (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s)

include hstep hgate hid hmu hwl hsF hsD in
/-- **The fold of the steps at the lifts over the first `m` nodes is the pass at the lifts over them.** -/
theorem stripStepL_foldl (D : DecoReading R) {K : ℕ} (hK : 1 ≤ K) (C : PassCtx R) (hC : C.1.Fits D)
    (hsl : ∀ j, C.2.getD j emptySlots = wordSlots K D (C.1.1.word j)) :
    ∀ m, m ≤ C.1.1.length →
      (List.take m C.1.1).foldl
          (fun st n => (stripPassStepPL PT LB eα eπ ports eS tC stepLP wlP sFP sDP gateELP idELP muP).run (st, n))
          (C, []) =
        (C, stripTabsL PT C.1.1 D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports m)
  | 0, _ => rfl
  | m + 1, hm => by
      rw [List.take_add_one, List.foldl_append, stripStepL_foldl D hK C hC hsl m (by omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
      rw [stripPassStepPL_run PT LB eα eπ ports eS tC hstep hgate hid hmu hwl hsF hsD]
      have hlen := length_stripTabsL PT C.1.1 D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports m
      have hnode : C.1.1[m]'(by omega) =
          C.1.1.node (stripTabsL PT C.1.1 D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports m).length := by
        rw [hlen]
        simp [DecoProgram.node, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < C.1.1.length by omega)]
      rw [hnode, nodeTabRawL_eq D hK C hC hsl, hlen]
      rfl

end FoldL

/-! ## The cap of the fold at the lifts -/

section CapL

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {π : Type} (eπ : BitEncoding π) (ports : List π)
  (H : Type) [Fintype H]

/-- **A bound of the size of the tables at the lifts of a node** whose ports lie in the list of the ports with the
lifts and whose stored values weigh at most `w`. -/
def ntabBndL (w : ℕ) : ℕ :=
  2 * (2 * ((pKeys (portsL (H := H) ports)).length * (portK (portLBits eπ H) (portsL (H := H) ports) + 1) + 1)) +
    1 + 2 * ((sKeysL (H := H) R M ports).length * (svBnd PT LB w + 1) + 1)

variable {H}

/-- A table at the lifts with its ports in the lifted ports, values of weight at most `w` and full lengths has
encoding size at most `ntabBndL w`. -/
theorem ntabL_size_le (t : NTab PT (π × H × H)) {w : ℕ} (hp : ∀ Q ∈ t.1, Q ∈ portsL ports)
    (hpl : t.1.length = (pKeys (portsL (H := H) ports)).length) (hv : ∀ v ∈ t.2, storedW PT LB v ≤ w)
    (hvl : t.2.length = (sKeysL (H := H) R M ports).length) :
    (ntabBits PT LB (portLBits eπ H)).size t ≤ ntabBndL PT LB eπ ports H w := by
  obtain ⟨ps, vs⟩ := t
  simp only at hp hpl hv hvl
  have h1 := listBitEncoding_size_le (portLBits eπ H) ps (portK (portLBits eπ H) (portsL ports)) fun Q hQ =>
    size_le_portK (portLBits eπ H) (portsL ports) (hp Q hQ)
  have h2 := listBitEncoding_size_le (svBits PT LB) vs (svBnd PT LB w) fun v hv' =>
    svBits_size_le v (by rw [svWt_eq_storedW]; exact hv v hv')
  simp only [ntabBits, prodBitEncoding_size, ntabBndL]
  rw [hpl] at h1
  rw [hvl] at h2
  omega

/-- The table bound at the lifts grows linearly in the weight. -/
theorem ntabBndL_add (w n : ℕ) :
    ntabBndL PT LB eπ ports H (w + n) =
      ntabBndL PT LB eπ ports H w + 2 * (sKeysL (H := H) R M ports).length * svSlope PT LB * n := by
  simp only [ntabBndL, svBnd_add]
  ring

variable (H) in
/-- **The constant of the cap of the pass at the lifts**, for gates of weight at most `WG` and identities of weight at
most `WI`. -/
def stripCapCL (WG WI : ℕ) : ℕ :=
  2 * ntabBndL PT LB eπ ports H (letterW PT LB WG WI) + 4 * (sKeysL (H := H) R M ports).length * svSlope PT LB + 8

end CapL

/-! ## The pass at the lifts as a program -/

section PassPL

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {α π : Type} [DecidableEq π]
  (eα : BitEncoding α) (eπ : BitEncoding π) (ports : List π) {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  [DecidableEq H] {readers : Fin R₀.letters → ℕ} (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b)))
  (tC : R.Perms)
  (stepLP : Program (α × (π × H × H)) (π × H × H) (prodBitEncoding eα (portLBits eπ H)) (portLBits eπ H))
  (wlP : Program Letter α letterBits eα)
  (sFP sDP : Program (Σ a : Fin R.letters, Fin (R.readerCount a)) (Σ b : Fin R₀.letters, Fin (readers b)) slotBits
    eS)
  (gateELP : Program (α × π × H × R.Perms × H) PT.LEntry
    (prodBitEncoding eα (prodBitEncoding eπ (prodBitEncoding (liftBits H) (prodBitEncoding permsBits
      (liftBits H))))) (plBits PT LB))
  (idELP : Program ((Σ b : Fin R₀.letters, Fin (readers b)) × R.Perms × H × H × Fin M.blocks) PT.Entry
    (prodBitEncoding eS (prodBitEncoding permsBits (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H)
      (finBitEncoding M.blocks))))) (peBits PT LB))
  (muP : Program (α × π × H × H) H (prodBitEncoding eα (prodBitEncoding eπ (liftPairBits H))) (liftBits H))
  (WG WI : ℕ)

/-- **The pass of the stored values at the lifts as a program** (`stripTabsL`): a capped fold of the step over the
nodes of the program, from the context and no tables. -/
def stripPassPL : Program (PassCtx R × DecoProgram) (List (NTab PT (π × H × H)))
    (prodBitEncoding (passCtxBits R) (listBitEncoding decoNodeBits))
    (listBitEncoding (ntabBits PT LB (portLBits eπ H))) :=
  (projectSecond _ _).comp ((boundedFold (prodBitEncoding (passCtxBits R)
      (listBitEncoding (ntabBits PT LB (portLBits eπ H)))) decoNodeBits
    (stripPassStepPL PT LB eα eπ ports eS tC stepLP wlP sFP sDP gateELP idELP muP)
      (((([], [], []), []), []) : PassCtx R × List (NTab PT (π × H × H))) (stripCapCL PT LB eπ ports H WG WI) 2).comp
      (((projectFirst _ _).fanout (constant _ _ [])).fanout (projectSecond _ _)))

variable {PT LB eα eπ ports eS tC WG WI}
variable {nextPort : α → π → π} {wl : Letter → α} {far dualL : α → π → Fin R₀.letters}
  {portW : π → List (Fin R₀.letters)} {lift : Fin R₀.letters → H}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
  {gateEL : α → π → H → R.Perms → H → PT.LEntry}
  {idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → PT.Entry}
  {stepLP wlP sFP sDP gateELP idELP muP}

/-- The inner ports of the tables at the lifts of a node are those of the memo, at the ports with the lifts of a list
closed under the next ports. -/
theorem portStepL_eq_portMemo {PD : DecoProgram} {D : DecoReading R}
    (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports) (i : ℕ) (b : Bool) {x : π × H × H} (hx : x ∈ portsL ports) :
    portStep PT PD (stripLiftStep nextPort far dualL lift) wl (portsL ports)
        (stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports i) i b x =
      portMemo PD (stripLiftStep nextPort far dualL lift) wl i b x := by
  have h := (stripPassL_correct (PT := PT) (PD := PD) (D := D) (wl := wl) (portW := portW) (sF := sF) (sD := sD)
    (gateEL := gateEL) (idEL := idEL) (tC := tC) (far := far) (dualL := dualL) (lift := lift) hport (i + 1) i
    (by omega)).1 b x hx
  unfold ptLook at h
  rw [stripTabsL_getD_self] at h
  unfold nodeTabL at h
  rw [getD_map_idxOf _ (fun q => portStep PT PD (stripLiftStep nextPort far dualL lift) wl (portsL ports) _ i q.1 q.2)
    (mem_pKeys hx b)] at h
  exact h

/-- The stored values of the tables at the lifts of a node are those of the memo, at the ports of a list closed under
the next ports. -/
theorem valStepL_eq_stripMemoL {PD : DecoProgram} {D : DecoReading R}
    (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports) (i : ℕ) (b : Bool) (g g' : R.Perms) {Q : π} (hQ : Q ∈ ports)
    (lam ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) :
    valStepL PT PD D nextPort wl dualL portW lift sF sD gateEL idEL tC ports
        (stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports i) i
        (b, g, g', Q, lam, ρ, h, s, c) =
      stripMemoL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC i b g g' Q lam ρ h s c := by
  have e := (stripPassL_correct (PT := PT) (PD := PD) (D := D) (wl := wl) (portW := portW) (sF := sF) (sD := sD)
    (gateEL := gateEL) (idEL := idEL) (tC := tC) (far := far) (dualL := dualL) (lift := lift) hport (i + 1) i
    (by omega)).2 b g g' Q lam ρ h s c hQ
  unfold svLookL at e
  rw [stripTabsL_getD_self] at e
  unfold nodeTabL at e
  rw [getD_map_idxOf _ (fun k => valStepL PT PD D nextPort wl dualL portW lift sF sD gateEL idEL tC ports _ i k)
    (mem_sKeysL hQ b g g' lam ρ h s c)] at e
  exact e

/-- **The tables of the pass at the lifts hold ports with lifts of the list and stored values of bounded weight**, at
a list of ports closed under the next ports. -/
theorem stripTabsL_ok {PD : DecoProgram} {D : DecoReading R} (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports)
    (hG : ∀ a Q ρ h s, PT.plw LB.wt (gateEL a Q ρ h s) ≤ WG)
    (hI : ∀ x t lam ρ c, PT.pew LB.wt (idEL x t lam ρ c) ≤ WI) :
    ∀ n, ∀ t ∈ stripTabsL PT PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports n,
      (∀ Q ∈ t.1, Q ∈ portsL ports) ∧ t.1.length = (pKeys (portsL (H := H) ports)).length ∧
        (∀ v ∈ t.2, storedW PT LB v ≤ letterW PT LB WG WI + n) ∧ t.2.length = (sKeysL (H := H) R M ports).length
  | 0, t, ht => by simp [stripTabsL] at ht
  | n + 1, t, ht => by
      simp only [stripTabsL, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · obtain ⟨h1, h2, h3, h4⟩ := stripTabsL_ok hport hG hI n t ht
        exact ⟨h1, h2, fun v hv => le_trans (h3 v hv) (by omega), h4⟩
      · refine ⟨fun Q hQ => ?_, by simp [nodeTabL], fun v hv => ?_, by simp [nodeTabL]⟩
        · simp only [nodeTabL, List.mem_map] at hQ
          obtain ⟨⟨b, x⟩, hq, rfl⟩ := hQ
          have hx : x ∈ portsL ports := by
            simp only [pKeys, List.mem_flatMap, List.mem_map] at hq
            obtain ⟨_, _, _, hm, he⟩ := hq
            cases he
            exact hm
          rw [portStepL_eq_portMemo hport n b hx, portMemo_spec]
          exact innerPort_mem (portsL_closed hport) _ x hx
        · simp only [nodeTabL, List.mem_map] at hv
          obtain ⟨⟨b, g, g', Q', lam, ρ, h, s, c⟩, hk, rfl⟩ := hv
          have hQ' : Q' ∈ ports := by
            simp only [sKeysL, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hk
            obtain ⟨_, _, _, _, _, hm, _, _, _, _, _, he⟩ := hk
            cases he
            exact hm
          rw [valStepL_eq_stripMemoL hport n b g g' hQ' lam ρ h s c]
          exact le_trans (storedW_stripMemoL_le_index hG hI n b g g' Q' lam ρ h s c) (by omega)

/-- **The program of the pass at the lifts runs the pass at the lifts** at a context fitting the program and the
reading with the slot data of the program, on a list of ports closed under the next ports, for gates of weight at most
`WG` and identities of weight at most `WI`. -/
theorem stripPassPL_run (hstep : ∀ a x, stepLP.run (a, x) = stripLiftStep nextPort far dualL lift a x)
    (hgate : ∀ a Q ρ h s, gateELP.run (a, Q, ρ, h, s) = gateEL a Q ρ h s)
    (hid : ∀ x t lam ρ c, idELP.run (x, t, lam, ρ, c) = idEL x t lam ρ c)
    (hmu : ∀ a Q lam ρ, muP.run (a, Q, lam, ρ) = lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ)
    (hwl : ∀ x, wlP.run x = wl x) (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s)
    (hport : ∀ a Q, Q ∈ ports → nextPort a Q ∈ ports) (hG : ∀ a Q ρ h s, PT.plw LB.wt (gateEL a Q ρ h s) ≤ WG)
    (hI : ∀ x t lam ρ c, PT.pew LB.wt (idEL x t lam ρ c) ≤ WI) (D : DecoReading R) {K : ℕ} (hK : 1 ≤ K)
    (C : PassCtx R) (hC : C.1.Fits D) (hsl : ∀ j, C.2.getD j emptySlots = wordSlots K D (C.1.1.word j)) :
    (stripPassPL PT LB eα eπ ports eS tC stepLP wlP sFP sDP gateELP idELP muP WG WI).run (C, C.1.1) =
      stripTabsL PT C.1.1 D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports C.1.1.length := by
  have hfold := stripStepL_foldl PT LB eα eπ ports eS tC hstep hgate hid hmu hwl hsF hsD D hK C hC hsl
  have e1 : (stripPassPL PT LB eα eπ ports eS tC stepLP wlP sFP sDP gateELP idELP muP WG WI).run (C, C.1.1) =
      ((boundedFold (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB (portLBits eπ H))))
        decoNodeBits (stripPassStepPL PT LB eα eπ ports eS tC stepLP wlP sFP sDP gateELP idELP muP)
        (((([], [], []), []), []) : PassCtx R × List (NTab PT (π × H × H))) (stripCapCL PT LB eπ ports H WG WI)
          2).run ((C, []), C.1.1)).2 := rfl
  rw [e1, boundedFold_run]
  · have := hfold C.1.1.length le_rfl
    rw [List.take_length] at this
    rw [this]
  · intro consumed remaining hsplit
    have hm : consumed.length ≤ C.1.1.length := by
      have := congrArg List.length hsplit
      simp only [List.length_append] at this
      omega
    have htake : consumed = List.take consumed.length C.1.1 := by
      rw [hsplit, List.take_left' rfl]
    have hst : stateAfter (stripPassStepPL PT LB eα eπ ports eS tC stepLP wlP sFP sDP gateELP idELP muP).run
        (C, []) consumed =
        (C, stripTabsL PT C.1.1 D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports consumed.length) := by
      unfold stateAfter
      conv_lhs => rw [htake]
      exact hfold consumed.length hm
    rw [hst]
    set N := (prodBitEncoding (prodBitEncoding (passCtxBits R)
      (listBitEncoding (ntabBits PT LB (portLBits eπ H)))) (listBitEncoding decoNodeBits)).size ((C, []), C.1.1)
      with hN
    have eN : N = 2 * (2 * (passCtxBits R).size C + 1 +
        (listBitEncoding (ntabBits PT LB (portLBits eπ H))).size []) + 1 +
        (listBitEncoding decoNodeBits).size C.1.1 := by
      rw [hN, prodBitEncoding_size, prodBitEncoding_size]
    have hlenP : C.1.1.length ≤ (listBitEncoding decoNodeBits).size C.1.1 :=
      length_le_listBitEncodingSize decoNodeBits C.1.1
    have hS : (passCtxBits R).size C ≤ N := by omega
    have hn : C.1.1.length ≤ N := by omega
    have hj : (stripTabsL PT C.1.1 D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports
        consumed.length).length ≤ N := by
      rw [length_stripTabsL]; omega
    have hT : ∀ t ∈ stripTabsL PT C.1.1 D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports
        consumed.length, (ntabBits PT LB (portLBits eπ H)).size t ≤
          ntabBndL PT LB eπ ports H (letterW PT LB WG WI) + 2 * (sKeysL (H := H) R M ports).length *
            svSlope PT LB * C.1.1.length := by
      intro t ht
      obtain ⟨h1, h2, h3, h4⟩ := stripTabsL_ok hport hG hI consumed.length t ht
      rw [← ntabBndL_add]
      exact ntabL_size_le PT LB eπ ports t h1 h2 (fun v hv => le_trans (h3 v hv) (by omega)) h4
    have hL := listBitEncoding_size_le (ntabBits PT LB (portLBits eπ H)) _ _ hT
    have esz : (prodBitEncoding (passCtxBits R) (listBitEncoding (ntabBits PT LB (portLBits eπ H)))).size
        (C, stripTabsL PT C.1.1 D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports consumed.length) =
        2 * (passCtxBits R).size C + 1 + (listBitEncoding (ntabBits PT LB (portLBits eπ H))).size
          (stripTabsL PT C.1.1 D nextPort wl far dualL portW lift sF sD gateEL idEL tC ports consumed.length) :=
      prodBitEncoding_size _ _ _
    rw [esz]
    have hcap := stripCap_arith (A := ntabBndL PT LB eπ ports H (letterW PT LB WG WI))
      (B := (sKeysL (H := H) R M ports).length * svSlope PT LB) hS hj hn
    have e2 : 2 * ((sKeysL (H := H) R M ports).length * svSlope PT LB) * C.1.1.length =
        2 * (sKeysL (H := H) R M ports).length * svSlope PT LB * C.1.1.length := by ring
    rw [e2] at hcap
    unfold stripCapCL
    have e3 : 4 * ((sKeysL (H := H) R M ports).length * svSlope PT LB) =
        4 * (sKeysL (H := H) R M ports).length * svSlope PT LB := by ring
    rw [e3] at hcap
    omega

end PassPL

end SymPlGH.Evaluation.Odd.Record.EvenProg
