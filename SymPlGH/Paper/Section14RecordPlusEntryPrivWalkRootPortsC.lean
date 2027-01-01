module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootPlusShapeP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPForms
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkHLeaf
public import SymPlGH.Even.Direct.PortsInC

/-!
# The boundary words and the island cores of the evaluation expression of `D⁺` (Section 14.10)

An expression whose leaves outside the island cores have their boundary words in a class `good₀`, with no closure label
at their tables, and whose island cores are of the enlarged form with summed decoder legs and boundary words in `good₀`,
has its boundary words in `good₀` outside its island cores and its island cores of that form
(`leavesOut_portsCoresC`).

The evaluation expression of a covered record has its leaves outside the island cores with a property `Lf`
(`leavesOut_evalWithGAtP`, as `leavesOut_evalWithGAt`) with `Lf` asked at the identities and the cups only at the ports
of a class `Pid`, at the readers and the transports only of the transported bank currents, at the occurrences only of the fixed tensors,
and at the legs only of the letters of a class `Pl` holding at the letters of the bank wires and of the sources of the
fixed tensors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Boundary words and island cores from the leaves outside the cores -/

section Ports

variable {n : ℕ} {S : CouponSignature n} (Xc : CompressedExpansion S) (ws : WordProgram) (good₀ : Fin n → Prop)
  (closeL localL stripL leafL : ℕ → Bool) (sm : Fin n → Bool) (lo : Letter → Fin n)
  {Lf Core : CExpr S → Prop}
  (hLt : ∀ l a b, Lf (.table l a b) → closeL l = false)
  (hLb : ∀ s, Lf s → CExpr.BoundaryIn Xc ws good₀ s)
  (hCo : ∀ s, Core s → IslandCoreCK closeL localL stripL leafL s ∧ EnlargedLegsC sm lo ws s ∧
    CExpr.BoundaryIn Xc ws good₀ s)

include hLt hLb hCo in
/-- **An expression with its leaves outside the island cores in `good₀` has its boundary words in `good₀` outside its
island cores, and its island cores of the enlarged form with summed decoder legs**, when
the tables outside the cores carry no closure label and the cores have their boundary words in `good₀`. -/
theorem leavesOut_portsCoresC : ∀ c : CExpr S, LeavesOut (isIslandC closeL) Lf Core c →
    CExpr.BoundaryIn Xc ws good₀ c ∧ CExpr.PortsInC (isIslandC closeL) Xc ws good₀ c ∧
      CExpr.CoresC closeL localL stripL leafL sm lo ws c
  | .comp f g, h => by
      by_cases hi : isIslandC closeL (.comp f g) = true
      · rcases h with ⟨-, hc⟩ | ⟨hf, -⟩
        · obtain ⟨h1, h2, h3⟩ := hCo _ hc
          refine ⟨h3, ?_, ?_⟩
          · unfold CExpr.PortsInC
            simp only [hi, ↓reduceIte]
            exact h3
          · unfold CExpr.CoresC
            simp only [hi, ↓reduceIte]
            exact ⟨h1, h2⟩
        · obtain ⟨l, a, b, rfl, hl⟩ := isIslandC_comp_table hi
          rw [hLt l a b hf] at hl
          cases hl
      · have hi' : isIslandC closeL (.comp f g) = false := by simpa using hi
        rcases h with ⟨h1, -⟩ | ⟨hf, hg⟩
        · exact absurd h1 hi
        have ihf := leavesOut_portsCoresC f hf
        have ihg := leavesOut_portsCoresC g hg
        refine ⟨CExpr.boundaryIn_of (CExpr.srcIn_comp ihf.1.src_in) (CExpr.tgtIn_comp ihg.1.tgt_in), ?_, ?_⟩
        · unfold CExpr.PortsInC
          simp only [hi', Bool.false_eq_true, ↓reduceIte]
          exact ⟨ihf.2.1, ihg.2.1⟩
        · unfold CExpr.CoresC
          simp only [hi', Bool.false_eq_true, ↓reduceIte]
          exact ⟨ihf.2.2, ihg.2.2⟩
  | .tensor f g, h => by
      have ihf := leavesOut_portsCoresC f h.1
      have ihg := leavesOut_portsCoresC g h.2
      exact ⟨CExpr.boundaryIn_of (CExpr.srcIn_tensor ihf.1.src_in ihg.1.src_in)
        (CExpr.tgtIn_tensor ihf.1.tgt_in ihg.1.tgt_in), ⟨ihf.2.1, ihg.2.1⟩, ⟨ihf.2.2, ihg.2.2⟩⟩
  | .occ _, h => ⟨hLb _ h, hLb _ h, trivial⟩
  | .read _, h => ⟨hLb _ h, hLb _ h, trivial⟩
  | .select _, h => ⟨hLb _ h, hLb _ h, trivial⟩
  | .table _ _ _, h => ⟨hLb _ h, hLb _ h, trivial⟩
  | .identity _, h => ⟨hLb _ h, hLb _ h, trivial⟩
  | .cup _, h => ⟨hLb _ h, hLb _ h, trivial⟩
  | .cap _, h => ⟨hLb _ h, hLb _ h, trivial⟩

end Ports

/-! ## The evaluation expression, the identities and cups at a class of ports -/

section Eval

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {island : CExpr P.R.signature → Bool} {Lf Core : CExpr P.R.signature → Prop}

/-- The reader layer of a word of letters of the class `Pl` has its leaves outside the cores with `Lf` when the legs at
such letters and the identity of the empty word have. -/
theorem leavesOut_readsAtP (ws : WordProgram) (Pl : Letter → Prop)
    (hidE : Lf (.identity (Cat.emptyAddr ws, false)))
    (hleg : ∀ i j o a, Pl a → LeavesOut island Lf Core (leg i j o a)) (i j : ℕ) :
    ∀ (offset : ℕ) (w : Word), (∀ a ∈ w, Pl a) → LeavesOut island Lf Core (Cat.readsAt ws (leg i j) offset w)
  | _, [], _ => hidE
  | offset, a :: rest, h => LeavesOut.tensor (hleg i j offset a (h a List.mem_cons_self))
      (leavesOut_readsAtP ws Pl hidE hleg i j (offset + 1) rest (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- **The evaluation expression of a covered record has its leaves outside the island cores with `Lf`**
(`leavesOut_evalWithGAt`), with `Lf` asked at the identities and the cups at the ports of a class `Pid`, at the
readers of the transported bank currents, at the occurrences of the fixed tensors, and at the legs of the letters of a
class `Pl`. -/
theorem leavesOut_evalWithGAtP (r : Record) (hcov : r.Covered Cat K) (Pok Pid : ℕ × Bool → Prop)
    (Pl : Letter → Prop)
    (hid : ∀ p, Pid p → Lf (.identity p)) (hcup : ∀ p, Pid p → Lf (.cup p))
    (hread : ∀ (Y : Word) (M : ℕ), Cat.bank M → Lf (.read (P.X.letterOf (Cat.trW Y M, false))))
    (hcapP : ∀ q, Pok q → Lf (.cap q)) (hflip : ∀ q, Pok q → Pok (q.1, !q.2)) (hPid : ∀ q, Pok q → Pid q)
    (hPidE : Pid (Cat.emptyAddr r.program, false))
    (htrB : ∀ (a : ℕ × Bool) (M : ℕ) (Y : Word), Pok a → Cat.bank M →
      Lf (.table Cat.transLabel (Cat.transAddr r.program a.1 a.2 (M, false) true, false)
        (Cat.transAddr r.program a.1 a.2 (Cat.trW Y M, false) false, false)))
    (hPidB : ∀ M b, Cat.bank M → Pid (Cat.leafAddr r.program (M, b), false))
    (hcapW : ∀ (a : Letter) (x : Letter), x ∈ Cat.wl a → Lf (.cap (Cat.leafAddr r.program (x.1, false), false)))
    (hPidW : ∀ (a x : Letter), x ∈ Cat.wl a → Pid (Cat.leafAddr r.program x, false))
    (hleg : ∀ i j o a, Pl a → LeavesOut island Lf Core (leg i j o a))
    (hPlB : ∀ t w, ∀ a ∈ evalBankWord Cat K r.program t w, Pl a)
    (hPlF : ∀ t s g k, Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      ∀ a ∈ Cat.flatW (legWord r.program s), Pl a)
    (hocc : ∀ t s g k, Cat.fixed t (legWord r.program s) (legWord r.program g) = some k → Lf (.occ k))
    (hsel : ∀ t s g k, Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      Lf (.select ((Cat.flatW (legWord r.program g)).map P.X.letterOf)))
    (hPitem : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, ∀ q ∈ Cat.itemPorts r.program it, Pok q)
    (hPflat : ∀ p b, p < r.program.length → Pok (Cat.flatAddr r.program p, b))
    (hcore : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree) (core : CExpr P.R.signature),
      r.exprs[i]? = some (.detached t w) → evalDetached Cat Ev K r.program t w = some sg →
      islandCore (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
        (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1))
        (Ev.bankP r.program sg.2.1) (sg.2.2.toG (Cat.plusProgram r.program).word (Ev.decL sg.1) (Ev.decZ sg.1)) =
          some core → island core = true ∧ Core core) :
    LeavesOut island Lf Core (Record.evalWithG Cat Ev K leg r).2 := by
  have hidE : Lf (.identity (Cat.emptyAddr r.program, false)) := hid _ hPidE
  refine evalWithG_allAt Cat Ev K leg (LeavesOut island Lf Core) r hidE ?_
  intro env i e c hie henv hc
  have he : e ∈ r.exprs := List.mem_of_getElem? hie
  cases e
  case detached t w =>
      simp only [evalNode] at hc
      unfold evalIsland at hc
      obtain ⟨sg, hsg, h⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨core, hcr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hi, hC⟩ := hcore i t w sg core hie hsg hcr
      obtain ⟨e', -, rfl⟩ := islandCore_eq _ hcr
      exact LeavesOut.tensor hidE (LeavesOut.comp
        (leavesOut_readsAtP Cat leg r.program Pl hidE hleg i 0 0 _ (hPlB t w)) (LeavesOut.core hi hC))
  case fixed t s g =>
      simp only [evalNode] at hc
      unfold evalFixed at hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact LeavesOut.comp (leavesOut_readsAtP Cat leg r.program Pl hidE hleg i 0 0 _ (hPlF t s g k hk))
        (LeavesOut.comp (hocc t s g k hk) (hsel t s g k hk))
  case fixedMap t s g =>
      simp only [evalNode] at hc
      unfold evalFixed at hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact LeavesOut.comp (leavesOut_readsAtP Cat leg r.program Pl hidE hleg i 0 0 _ (hPlF t s g k hk))
        (LeavesOut.comp (hocc t s g k hk) (hsel t s g k hk))
  all_goals
    simp only [evalNode] at hc
    refine PlusCatalogue.leavesOut_nodePlusP r.program Pok Pid hid hcup hread hcapP hflip hPid hPidE htrB hPidB
      hcapW hPidW leg K (r.exprLegs K) env henv hPitem hPflat i _ (hcov _ he) ?_ ?_ ?_ c hc
    all_goals (intros; simp)

end Eval

end SymPlGH.Paper.Section14Record
