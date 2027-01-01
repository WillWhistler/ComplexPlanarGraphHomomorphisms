module

public import SymPlGH.Even.Direct.Lifted.LiftedAgreeBridge
public import SymPlGH.Even.Direct.TD.TDCapCancelL
public import SymPlGH.Even.Direct.Route.RouteTDCaps
public import SymPlGH.Even.Direct.Lifted.LiftedRouteReads

/-!
# The paired runs agree at the caps of the lifted elimination at the typed datum

Lemmas 14.23 and 14.34, read at the lifts of Lemmas 14.34 and 14.37.

At a cap state of the lifted elimination whose runs are typed at the lifts of its row (`PortsTypedL`), whose members
read only its variables (`MemVarsIn`) and whose equations of the frames the twists `ν` solve at the leaves of its
occurrences, the paired runs agree at the lift of the cap (`capAgreeEL_td`): the agreement among the members and the
read entries are those of a ranked state with its read runs listed (`capReady_agree`), the four reads of every read pair
cancel at the carried lifts (`capCancelL_td_at`, the runs typed by `capRunsTypedL_of_segTyped`), and admissibility at
the twists `ν` passes back through the cap (`admCapStepL_td`). Along an elimination of ranked nodes with their read runs
listed whose cap states are typed at the lifts of the elimination and whose equations of the frames, each read at the
leaves of its step, the twists `ν` solve, the paired runs agree at every cap (`agreeAllL_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

namespace AccTerm

/-- **The equations of the frames of a cap read only the variables of its pairs.** -/
theorem varsBelow_capFrameEqs {n : ℕ} : ∀ (m : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ m →
    (∀ q ∈ ps, VarsBelow n q.1 ∧ VarsBelow n q.2) → ∀ e ∈ capFrameEqs ps, VarsBelow n e.2
  | _, [], _, _, e, he => by simp [capFrameEqs] at he
  | 0, _ :: _, h, _, _, _ => absurd h (by simp)
  | m + 1, (a, b) :: rest, h, hps, e, he => by
      rw [capFrameEqs] at he
      have hab := hps (a, b) List.mem_cons_self
      rcases List.mem_append.mp he with h1 | h1
      · rcases hf : frameOf a with _ | ⟨P, j⟩
        · simp [hf] at h1
        · simp only [hf, Option.map_some, Option.toList_some, List.mem_singleton] at h1
          subst h1
          exact ⟨varsBelow_frameOf (P := P) (j := j) a hf hab.1, hab.2⟩
      · refine varsBelow_capFrameEqs m _ (by simp at h ⊢; omega) (fun q hq => ?_) e h1
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        have hr' := hps r (List.mem_cons_of_mem _ hr)
        exact ⟨varsBelow_pairSubst hab.1 hab.2 hr'.1, varsBelow_pairSubst hab.1 hab.2 hr'.2⟩

end AccTerm

/-- **The substitution of a cap keeps the values at twists that satisfy its equations** (as `eval_capSubst_of_eqs`), at
any leaves. -/
theorem eval_capSubst_of_eqsAt {H : Type} [Group H] (l ν : ℕ → H) :
    ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n →
      (∀ e ∈ capFrameEqs ps, e.2.eval l ν = ν e.1) →
      ∀ c, (capSubst ps c).eval l ν = c.eval l ν
  | _, [], _, _, c => by rw [capSubst_nil]; rfl
  | 0, _ :: _, h, _, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, h, hν, c => by
      rw [capSubst_cons, Function.comp_apply, eval_capSubst_of_eqsAt l ν n _ (by simp at h ⊢; omega)
        fun e he => hν e (by rw [capFrameEqs]; exact List.mem_append_right _ he)]
      unfold pairSubst
      rcases hf : frameOf a with _ | ⟨P, j⟩
      · rfl
      · have hj : (AccTerm.mul (.inv P) b).eval l ν = ν j :=
          hν (j, .mul (.inv P) b) (by rw [capFrameEqs, hf]; simp)
        show (AccTerm.subst j (.mul (.inv P) b) c).eval _ _ = _
        rw [AccTerm.eval_subst, hj, Function.update_eq_self]

section Caps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]

/-- **The pairs of a cap read only the variables of the state** when its members do. -/
theorem capPairs_varsBelow (ent : ℕ × Bool → List Bool) {p' : ℕ × Bool} {row : List (ℕ × Bool)}
    {x : NodeW R₀} (h : MemVarsIn (row, x)) :
    ∀ q ∈ capPairs ent p' x, q.1.VarsBelow (CExpr.varKinds x.1).length ∧
      q.2.VarsBelow (CExpr.varKinds x.1).length := by
  have hmem : ∀ ms ∈ x.2.1, ∀ m ∈ ms, m.VarsBelow (CExpr.varKinds x.1).length := h
  have hhead : ∀ (l : List (List AccTerm)), (∀ ms ∈ l, ∀ m ∈ ms, m.VarsBelow (CExpr.varKinds x.1).length) →
      ∀ a ∈ l.headD [], a.VarsBelow (CExpr.varKinds x.1).length := by
    intro l hl a ha
    cases l with
    | nil => simp at ha
    | cons u t => exact hl u List.mem_cons_self a ha
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have h2 := (List.of_mem_zip hr).2
  have ha := hhead _ hmem _ (List.of_mem_zip h2).1
  have hb := hhead _ (fun ms hms => hmem ms (List.mem_of_mem_drop hms)) _
    (List.mem_reverse.mp (List.of_mem_zip h2).2)
  by_cases h1 : r.1 = true
  · simp only [h1, ↓reduceIte]
    exact ⟨ha, hb⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hb, ha⟩

end Caps

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (outP : CExpr R₀.signature → H)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (ν : ℕ → H)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

omit [Fintype H] in
variable {T outP X ws} in
/-- The leaves admissible at a state read at `ρ` are, below its variables, the leaves of its occurrences. -/
theorem twistLeaves_leafTwAt (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) {ρ : H}
    {c : CExpr R₀.signature} {leaf : ℕ → 𝕄} (h : TwistLeavesAdm hτ outP ρ c leaf) :
    ∀ j < (CExpr.varKinds c).length, (leaf j).right = leafTwAt T X ws c ρ j := by
  intro j hj
  rw [h j hj]
  unfold leafTwAt
  rw [show outP = outPC T X ws from funext hout]

/-- **Admissibility at the typed datum passes back through a cap at the lifts** (as `admCapStep_td`) whose equations of
the frames the twists `ν` solve at the leaves of the occurrences of the state: the leaves keep their twists, and every
frame of the state takes a member of the twist of the frame. -/
theorem admCapStepL_td (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (ρ : H) (row : List (ℕ × Bool))
    (p' : ℕ × Bool) {row' : List (ℕ × Bool)} (x : NodeW R₀) (hmv : MemVarsIn (row', x))
    (hν : ∀ e ∈ capFrameEqs (capPairs ent p' x), ν e.1 = e.2.eval (leafTwAt T X ws x.1 ρ) ν) :
    AdmCapStepL 𝓡 (AdmTD hτ outP ν) e0 addr ent ρ row p' x := by
  intro leaf fr fr' hA hsub
  have hlv : TwistLeavesAdm hτ outP ρ x.1 leaf := by
    intro i hi
    have hi' : i < nVars (capNode e0 addr p' row x.1) := by
      simp only [nVars, varKinds_capNode]; exact hi
    rw [hA.1 i hi']
    congr 2
    rw [show outP = outPC T X ws from funext hout, occLifts_capNode]
  refine ⟨hlv, fun f => ?_⟩
  have e1 : fr' f = (capF ent p' x (.frame f)).eval leaf fr := (hsub (.frame f)).symm
  have hm := AccTerm.map_eval (SemidirectProduct.rightHom) leaf fr (capF ent p' x (.frame f))
  simp only [SemidirectProduct.rightHom_eq_right] at hm
  have hr : (fun j => (fr j).right) = ν := funext hA.2
  rw [e1]
  refine hm.trans ?_
  rw [hr]
  have hVB := AccTerm.varsBelow_capFrameEqs _ (capPairs ent p' x) le_rfl (capPairs_varsBelow ent hmv)
  refine eval_capSubst_of_eqsAt _ ν _ (capPairs ent p' x) le_rfl (fun e he => ?_) (.frame f)
  rw [hν e he]
  exact AccTerm.eval_congr_leaves (twistLeaves_leafTwAt hτ hout hlv) ν e.2 (hVB e he)

/-- **The runs of a cap state typed at the lifts of its row are typed at every admissible value** (the premise of
`capCancelL_td_at`), when its members read only its variables. -/
theorem capTypedL_of_portsTypedL (hX : X.letterOf = lo) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    {ρ : H} {row : List (ℕ × Bool)} {p' : ℕ × Bool} {x : NodeW R₀}
    (hP : PortsTypedL T X ws st (fun h => (pv h).right) P segs addr ν ρ ((p'.1, !p'.2) :: p' :: row, x))
    (hmv : MemVarsIn ((p'.1, !p'.2) :: p' :: row, x))
    (hl0 : (x.2.1.headD []).length = (segs p'.1).length)
    (hl1 : ((x.2.1.drop 1).headD []).length = (segs p'.1).length) :
    ∀ leaf fr : ℕ → 𝕄, AdmTD hτ outP ν ρ x.1 leaf fr →
      (∀ i < (segs p'.1).length, TypesPort T lo st (fun h => (pv h).right) P
        ((portSegsW segs (p'.1, !p'.2)).getD i (0, false))
        ((id (runLiftL P 𝓡 (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs
          (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ)) (p'.1, !p'.2) i) : H) *
            (((x.2.1.headD []).getD i .one).eval leaf fr).right)) ∧
      (∀ j < (segs p'.1).length, TypesPort T lo st (fun h => (pv h).right) P ((portSegsW segs p').getD j (0, false))
        ((id (runLiftL P 𝓡 (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs
          (permLift (rowPermL outP addr row) ρ) p' j) : H) *
            ((((x.2.1.drop 1).headD []).getD j .one).eval leaf fr).right)) := by
  intro leaf fr hA
  have hmem : ∀ ms ∈ x.2.1, ∀ m ∈ ms, m.VarsBelow (CExpr.varKinds x.1).length := hmv
  refine capRunsTypedL_of_segTyped T lo tl loT hτ pv D₀ untyped hcount P κ st X hX hout addr segs
    (fun _ _ l f => l = leaf ∧ f = fr) (lf := fun i => (leaf i).right) (ν := ν) ρ row (fun k i hidx => ?_)
    (fun l f h => ⟨fun i => by rw [h.1], fun f' => by rw [h.2]; exact hA.2 f'⟩) hl0 hl1 leaf fr ⟨rfl, rfl⟩
  have h := hP k i hidx
  unfold StRun at h
  rw [AccTerm.eval_congr_leaves (twistLeaves_leafTwAt hτ hout hA.1) ν _ (AccTerm.varsBelow_getD_getD hmem k i)]
  exact h

/-- **The paired runs agree at a cap of the lifted elimination at the typed datum** (Lemmas 14.23 and 14.34): at a cap
state ready for the cap, typed at the lifts of its row read at `ρ`, its members reading only its variables and its
equations of the frames solved by `ν` at the leaves of its occurrences. -/
theorem capAgreeEL_td (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (hX : X.letterOf = lo)
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hPL : PortLiftsL P 𝓡 outP (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr)
    (rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ)
    (mE : ∀ e b, ∀ i < (segs e).length,
      (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
    (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
    (entLen : ∀ q, (ent q).length = (segs q.1).length)
    {ρ : H} {row : List (ℕ × Bool)} {p' : ℕ × Bool} {x : NodeW R₀}
    (hready : CapReady P segs ent rd rankOf rr p' x)
    (hP : PortsTypedL T X ws st (fun h => (pv h).right) P segs addr ν ρ ((p'.1, !p'.2) :: p' :: row, x))
    (hmv : MemVarsIn ((p'.1, !p'.2) :: p' :: row, x))
    (hν : ∀ e ∈ capFrameEqs (capPairs ent p' x), ν e.1 = e.2.eval (leafTwAt T X ws x.1 ρ) ν) :
    CapAgreeEL outP P 𝓡 (AdmTD hτ outP ν)
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs e0 addr ent
      (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H)) rd ρ row p' x := by
  obtain ⟨hag, hrd⟩ := capReady_agree P segs ent rd mE rankOf rr mR entLen 𝕄 hready
  refine ⟨hag, hrd, fun hl0 hl1 => ?_, admCapStepL_td T lo tl loT hτ pv D₀ untyped hcount P κ X ws outP e0 addr ent ν
    hout ρ row p' x hmv hν⟩
  exact capCancelL_td_at T lo tl loT hτ pv D₀ untyped hcount P κ st I outP (AdmTD hτ outP ν) _ segs addr ent hPL ρ row
    (capTypedL_of_portsTypedL T lo tl loT hτ pv D₀ untyped hcount P κ st X ws outP segs addr ν hX hout hP hmv hl0 hl1)
    hrd hl0 hl1

end TD

/-! ## Along the elimination -/

section Members

variable {L' : ExactFieldPresentation} {R' : RecordDatum L'} (segs' : ℕ → List (ℕ × Bool)) (e0' : ℕ)
  (addr' : ℕ → ℕ) (ent' : ℕ × Bool → List Bool)

/-- Rotations keep the members of a state reading only its variables. -/
theorem memVarsIn_rotKW : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R'), MemVarsIn s →
    MemVarsIn (rotKW segs' e0' addr' k s)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      rw [rotKW]
      exact memVarsIn_rotKW k _ (memVarsIn_rot (segs := segs') (e0 := e0') (addr := addr') (row' := p :: row) h)

/-- One step of the elimination keeps the members of the nodes reading only their variables. -/
theorem memVarsIn_elimStepW (nodes : List (List (ℕ × Bool) × NodeW R')) (h : ∀ n ∈ nodes, MemVarsIn n) :
    ∀ n ∈ elimStepW segs' e0' addr' ent' nodes, MemVarsIn n := by
  unfold elimStepW
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact memVarsIn_cap (segs := segs') (e0 := e0') (addr := addr') (ent := ent')
          (memVarsIn_rotKW segs' e0' addr' _ x (h x (perm.symm.subset List.mem_cons_self)))
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · have hx := memVarsIn_rotKW segs' e0' addr' (x.1.idxOf (p.1, p.2) + 1) x
        (h x (perm.symm.subset List.mem_cons_self))
      have hy := memVarsIn_rotKW segs' e0' addr' (y.1.idxOf (p.1, !p.2)) y
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
      exact memVarsIn_cap (segs := segs') (e0 := e0') (addr := addr') (ent := ent')
        (memVarsIn_rotKW segs' e0' addr' _ _ (memVarsIn_tensor (rx' := []) (ry' := []) hx hy))
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

end Members

section TDAll

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (outP : CExpr R₀.signature → H)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (ν : ℕ → H)
  (rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

omit [Fintype H] in
/-- **The cap of one step of the elimination at its lift**: the cap state ready for it, typed at the lifts of its
row, its members reading only its variables and its equations of the frames solved at the leaves of the step. -/
theorem capStepProgram_lifted (lam : List (ℕ × Bool) → H) (nodes : List (List (ℕ × Bool) × NodeW R₀))
    (hmv : ∀ n ∈ nodes, MemVarsIn n)
    (hP : CapPortsStepL T X ws st (fun h => (pv h).right) P segs e0 addr ent ν lam nodes)
    (hsol : ∀ q ∈ stepFrameEqs segs e0 addr ent nodes,
      ν q.1 = q.2.eval (stepLeafAt T X ws segs e0 addr ent lam nodes) ν) :
    CapStepP segs e0 addr (fun p' x =>
      PortsTypedL T X ws st (fun h => (pv h).right) P segs addr ν (stepCapLift segs e0 addr ent lam nodes)
        ((p'.1, !p'.2) :: p' :: capRowL segs e0 addr ent nodes, x) ∧
      MemVarsIn ((p'.1, !p'.2) :: p' :: capRowL segs e0 addr ent nodes, x) ∧
      ∀ e ∈ capFrameEqs (capPairs ent p' x),
        ν e.1 = e.2.eval (leafTwAt T X ws x.1 (stepCapLift segs e0 addr ent lam nodes)) ν) nodes := by
  unfold CapStepP
  unfold CapPortsStepL at hP
  unfold stepFrameEqs stepLeafAt at hsol
  unfold stepCapLift capRowL
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · simp only [hf] at hP hsol ⊢
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · trivial
    · simp only [hc] at hP hsol ⊢
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hrow : (rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x).1 =
          ((p.1, !p.2).1, !(p.1, !p.2).2) :: (p.1, !p.2) ::
            (capLoopW segs e0 addr ent p.1 p.2 x).1 := by
        simp only [capLoopW, rotKW_fst, Bool.not_not]
        rw [show ((p.1, p.2) : ℕ × Bool) = p from rfl, hR']
        rfl
      have hmv' := memVarsIn_rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x
        (hmv x (perm.symm.subset List.mem_cons_self))
      rw [← hrow]
      exact ⟨hP, hmv', hsol⟩
  · simp only [hf] at hP hsol ⊢
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hrow : (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
        ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
          tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2
            (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2)).1 =
        ((p.1, !p.2).1, !(p.1, !p.2).2) :: (p.1, !p.2) :: (fuseNodesW segs e0 addr ent p.1 p.2 x y).1 := by
      simp only [fuseNodesW, rotKW_fst, Bool.not_not]
      rw [fuse_row (e := p.1) (b := p.2) hp hq]
      rfl
    have hx := memVarsIn_rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x
      (hmv x (perm.symm.subset List.mem_cons_self))
    have hy := memVarsIn_rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y
      (hmv y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hmv' := memVarsIn_rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
      ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
        tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2 (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2)
      (memVarsIn_tensor (rx' := []) (ry' := []) hx hy)
    rw [← hrow]
    exact ⟨hP, hmv', hsol⟩

/-- **The paired runs agree at the caps of the lifted elimination at the typed datum** (Lemmas 14.23, 14.34 and 14.37):
along the first `k` steps of an elimination of ranked nodes with their read runs listed and their members reading only
their variables, whose cap states are typed at the lifts of the elimination and whose equations of the frames, each read
at the leaves of its step, the twists `ν` solve. -/
theorem agreeAllL_td (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (hX : X.letterOf = lo)
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hPL : PortLiftsL P 𝓡 outP (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr)
    (mE : ∀ e b, ∀ i < (segs e).length,
      (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
    (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
    (entLen : ∀ q, (ent q).length = (segs q.1).length) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R₀)), UInv P segs ent rd rankOf rr nodes →
      (∀ n ∈ nodes, MemVarsIn n) →
      CapPortsAllL T X ws st (fun h => (pv h).right) P segs e0 addr ent ν k nodes →
      (∀ q ∈ elimFrameEqsV segs e0 addr ent (elimLeaf T X ws segs e0 addr ent) k nodes,
        ν q.1 = q.2.1.eval q.2.2 ν) →
      AgreeAllL T outP X ws P 𝓡 (AdmTD hτ outP ν)
        (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs e0 addr ent
        (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H)) rd k nodes := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; trivial
  | succ k ih =>
      intro nodes hu hmv hP hsol
      refine (agreeAllL_iff_capAllPL T X ws outP P 𝓡 (AdmTD hτ outP ν)
        (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs e0 addr ent
        (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H)) rd (k + 1) nodes).mpr ⟨?_,
        (agreeAllL_iff_capAllPL T X ws outP P 𝓡 (AdmTD hτ outP ν)
        (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs e0 addr ent
        (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H)) rd k _).mp
        (ih _ (uInv_elimStepW P segs ent rd rankOf rr mE mR entLen e0 addr nodes hu)
          (memVarsIn_elimStepW segs e0 addr ent nodes hmv) hP.2
          (fun q hq => hsol q (by rw [elimFrameEqsV]; exact List.mem_append_right _ hq)))⟩
      have hs1 := solves_of_withLeaf (ν := ν) (v := elimLeaf T X ws segs e0 addr ent k nodes)
        (eqs := stepFrameEqs segs e0 addr ent nodes) (fun q hq => hsol q (by
        rw [elimFrameEqsV]; exact List.mem_append_left _ hq))
      have hL := capStepProgram_lifted T hτ pv P st X ws segs e0 addr ent ν
        (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent nodes)) nodes hmv hP.1 hs1
      refine capStepProgram_mono segs e0 addr (fun p' x h => ?_) nodes
        (capStepProgram_and segs e0 addr nodes (capStepProgram_ready P segs ent rd rankOf rr e0 addr nodes hu) hL)
      obtain ⟨hr, hPt, hm, hν⟩ := h
      exact capAgreeEL_td T lo tl loT hτ pv D₀ untyped hcount P κ st X ws outP segs e0 addr ent ν I hX hout hPL rd
        rankOf rr mE mR entLen hr hPt hm hν

end TDAll

end SymPlGH.Record.Direct
