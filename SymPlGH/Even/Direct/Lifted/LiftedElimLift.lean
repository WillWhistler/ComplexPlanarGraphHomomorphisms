module

public import SymPlGH.Even.Direct.Lifted.LiftedElimCapState
public import SymPlGH.Even.Direct.Lifted.LiftedElimPerms
public import SymPlGH.Even.Direct.Replay.ReplayOracleLift
public import SymPlGH.Even.Direct.Elim.ElimFrameTyping
public import SymPlGH.Even.Direct.TD.TDLiftedRuns

/-!
# The invariant at the lifts through the elimination

Lemmas 14.23, 14.34 and 14.37, read at the lifts. The
hypotheses of the steps at the lifts (`StepHypsL`) are those of the readings (the letters and lifts of the runs, the
readers of the cups and caps, the dual law and the dual step law), the input and output permutations of the nodes,
the move of the cup into the cap by the top label (`RotMoveL`), and the readings of the variables, the carried
positions and admissibility passing to the parts of rotations, caps and tensor products at their lifts. The paired
runs at a cap agree, or carry a read entry whose reads cancel at the lift of the cap (`CapAgreeEL`); along the
elimination this is `AgreeAllL`. Every state is read at its lift in the elimination (Lemma 14.34, `elimLift`), computed
from the end: after the last step every node at the lift one, a rotation reading its state at the left lift of the
rotated port, a tensor product reading its first factor at the left lift of the row of the second, a cap keeping the
lift. The rotations, fusions and caps of loops keep states in order at these lifts (`stateOK_rotKWL`,
`stateIn_fuseNodesWL`, `stateIn_capLoopWL`), so does the elimination (`stateIn_eliminateWL`), and the compiled state is
in order at the lift one with the empty row (`stateIn_finalL`): its turn tuple is compatible there (`compat_finalL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section LiftL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  (Fit : H → List (ℕ × Bool) → NodeWG R₀.signature R₀ → Prop)

/-- **The hypotheses of the steps of the invariant at the lifts** (as `StepHypsR`, read at the lifts of Lemma 14.34):
the letters of the runs, the lifts of the ports and the readers of the cups and caps at the lifts, the readers reading
the empty word as empty, the input and output permutations of the nodes those of their words, the mate law of the
letters, the lifts fixing the label `1`, the dual law and the dual step law of the reading, the move of the cup into the
cap by the top label of a rotated state (`RotMoveL`), the readings of the variables, the carried positions and
admissibility passing to the parts of rotations, caps and tensor products at their lifts, the read pairs carried at the
carried lifts `cl` (`CarriedPairsL`), and the empty word. -/
structure StepHypsL : Prop where
  letters : RunLettersL T X ws P mr outP pl segs addr
  ports : PortLiftsL P mr outP pl segs addr
  words : WordLiftsL P mr outP wv pl addr
  wordsEmpty : ∀ lam J, wv lam J (.lit []) = []
  inPerm : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)
  outPerm : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)
  mate : ∀ x : Letter, T.σ (X.letterOf (x.1, !x.2)) = (T.σ (X.letterOf x))⁻¹
  act1 : ∀ t, act t 1 = 1
  dual : mr.DualLaw
  stepDual : mr.StepDual
  move : RotMoveL T code act inProgram outP X ws P mr Adm pl segs addr Rd
  rdRot : ∀ ρ leaf p row c y, Rd ρ leaf (rotNode e0 addr p row c) y →
    Rd (permLift (portPermL outP addr p) ρ) leaf c (y.take (nVars c))
  crRot : ∀ ρ p row c y j i h, Cr ρ (rotNode e0 addr p row c) y j i h →
    Cr (permLift (portPermL outP addr p) ρ) c (y.take (nVars c)) j i h
  admRot : ∀ ρ p row c leaf fr, Adm ρ (rotNode e0 addr p row c) leaf fr →
    Adm (permLift (portPermL outP addr p) ρ) c leaf fr
  rdCap : ∀ ρ leaf p' row c y, Rd ρ leaf (capNode e0 addr p' row c) y → Rd ρ leaf c (y.take (nVars c))
  crCap : ∀ ρ p' row c y j i h, Cr ρ (capNode e0 addr p' row c) y j i h → Cr ρ c (y.take (nVars c)) j i h
  crSlot : CarriedPairsL P mr cl Cr
  rdTensor : ∀ ρ leaf f g y, Rd ρ leaf (.tensor f g) y →
    Rd (permLift (outP g) ρ) leaf f (y.take (nVars f)) ∧ Rd ρ (fun i => leaf (i + nVars f)) g (y.drop (nVars f))
  crL : ∀ ρ f g y j i h, i < nVars f → Cr ρ (.tensor f g) y j i h →
    Cr (permLift (outP g) ρ) f (y.take (nVars f)) j i h
  crR : ∀ ρ f g y j i h, Cr ρ (.tensor f g) y j (i + nVars f) h → Cr ρ g (y.drop (nVars f)) j i h
  admTensor : ∀ ρ f g leaf fr, Adm ρ (.tensor f g) leaf fr →
    Adm (permLift (outP g) ρ) f leaf fr ∧ Adm ρ g (fun i => leaf (i + nVars f)) fr
  empty : portWordAt ws (e0, false) = []

/-- **Admissibility passes back through the cap at the lifts** of the first two ports of a state followed by the rest
`row`, at the right lift `ρ` of the state. -/
def AdmCapStepL (ρ : H) (row : List (ℕ × Bool)) (p' : ℕ × Bool) (x : NodeWG R₀.signature R₀) : Prop :=
  ∀ (leaf fr fr' : ℕ → mr.M), Adm ρ (capNode e0 addr p' row x.1) leaf fr →
    (∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr') → Adm ρ x.1 leaf fr'

variable (rd : ℕ × Bool → List Bool) in
/-- **The paired runs at a cap agree, or start a strand at its read with a read entry, at the lift of the cap** (as
`CapAgreeEM`): the agreement among the members, the read entries, once the runs of the two ends have the numbers of
the segments, the cancellation of the four reads at the lift `ρ` (`CapCancelL`), and admissibility passing back
through the cap (`AdmCapStepL`). -/
def CapAgreeEL (ρ : H) (row : List (ℕ × Bool)) (p' : ℕ × Bool) (x : NodeWG R₀.signature R₀) : Prop :=
  CapAgreeRG ent rd mr.M p' x ∧ CapReadsG mr.M P segs ent p' x ∧
    ((x.2.1.headD []).length = (segs p'.1).length → ((x.2.1.drop 1).headD []).length = (segs p'.1).length →
      CapCancelL P mr outP Adm pl segs addr ent cl ρ row p' x) ∧ AdmCapStepL mr Adm e0 addr ent ρ row p' x

/-- **A state in order with no input at its right lift** (as `StateInR`). -/
def StateInL (ρ : H) (Hs : List (ℕ × Bool) × NodeWG R₀.signature R₀) : Prop :=
  inLen ws Hs.2.1 = 0 ∧
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr ρ Hs.1 Hs.2

variable (rd : ℕ × Bool → List Bool) in
/-- The paired runs at the cap of one step of the elimination agree, or start a strand at its read with a read entry,
at the lift `lam` of the node the step produces. -/
def AgreeStepL (lam : List (ℕ × Bool) → H) (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀)) : Prop :=
  match fuseSplit nodes with
  | some (p, x, y, _) =>
      CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd (lam (fuseNodesW segs e0 addr ent p.1 p.2 x y).1)
        (fuseNodesW segs e0 addr ent p.1 p.2 x y).1 (p.1, !p.2)
        (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
        ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
          tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2
            (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2)).2
  | none =>
      match capSplit nodes with
      | some (p, x, _) =>
        CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd (lam (capLoopW segs e0 addr ent p.1 p.2 x).1)
          (capLoopW segs e0 addr ent p.1 p.2 x).1 (p.1, !p.2) (rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x).2
      | none => True

variable (rd : ℕ × Bool → List Bool) in
/-- The paired runs at the caps of the first `k` steps of the elimination agree, or start a strand at its read with a
read entry, at the lifts of the elimination (`elimLift`). -/
def AgreeAllL : ℕ → List (List (ℕ × Bool) × NodeWG R₀.signature R₀) → Prop
  | 0, _ => True
  | k + 1, nodes =>
      AgreeStepL outP P mr Adm pl segs e0 addr ent cl rd
        (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent nodes)) nodes ∧
      AgreeAllL k (elimStepW segs e0 addr ent nodes)

variable {T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs e0 addr ent
  cl Rd Cr}

/-- The output permutation of a tensor is the product in reverse order. -/
theorem outProgram_tensor (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (f g : CExpr R₀.signature) :
    outP (.tensor f g) = outP g * outP f := by
  rw [hout, hout, hout]
  simp only [outLettersC, wordPerm_append]

/-- The left lift of a port is the left lift of its word. -/
theorem permLift_portPermL (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (p : ℕ × Bool) (ρ : H) :
    permLift (portPermL outP addr p) ρ = leftLift T.σ (portWordLetters X ws addr p) ρ := by
  show (outP _)⁻¹ * ρ = _
  rw [hout]
  rfl

/-- The left lift of a row is the left lift of its word. -/
theorem permLift_rowPermL (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (row : List (ℕ × Bool)) (ρ : H) :
    permLift (rowPermL outP addr row) ρ = leftLift T.σ (rowWordLetters X ws addr row) ρ := by
  rw [permLift, rowPermL_eq T addr hout]
  rfl

/-- **A state in order at the lifts whose permutations of words compose has no input and the output of its row.** -/
theorem permsRowL_of_stateIn {ρ : H} {s : List (ℕ × Bool) × NodeWG R₀.signature R₀} (hp : PermsL inProgram outP s.2.1)
    (h : StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr ρ s) : PermsRowL ws inProgram outP addr (mapSnd Prod.fst s) :=
  ⟨hp, h.1, h.2.2.2.2.1⟩

/-- **The permutations of the words compose after rotations** of a state in order at the lifts. -/
theorem permsL_rotKWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr) (k : ℕ)
    {ρ : H} {s : List (ℕ × Bool) × NodeWG R₀.signature R₀} (hp : PermsL inProgram outP s.2.1)
    (h : StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr ρ s) : PermsL inProgram outP (rotKW segs e0 addr k s).2.1 :=
  permsL_rotKW T X e0 addr hyp.inPerm hyp.outPerm hyp.mate hyp.empty segs k (permsRowL_of_stateIn hp h)

/-- **The permutations of the words compose after a step of the elimination** of states in order at the lifts. -/
theorem permsL_elimStepWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    (lam : List (ℕ × Bool) → H) (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀))
    (hp : ∀ n ∈ nodes, PermsL inProgram outP n.2.1)
    (h : ∀ n ∈ nodes, StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv
      pl segs addr Rd Cr (lam n.1) n) :
    ∀ n ∈ elimStepW segs e0 addr ent nodes, PermsL inProgram outP n.2.1 :=
  permsL_elimStepW T X e0 addr hyp.inPerm hyp.outPerm hyp.mate hyp.empty segs ent nodes fun n hn =>
    permsRowL_of_stateIn (hp n hn) (h n hn)

/-- Iterated rotation keeps the state admissible at the lifts. -/
theorem stateOK_rotKWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr) :
    ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeWG R₀.signature R₀) (ρ : H), CapsRead X ws letterCup addr s.1 →
      PermsL inProgram outP s.2.1 →
      StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
        Rd Cr (rotLiftBack T X ws addr k s.1 ρ) s →
      StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
        Rd Cr ρ (rotKW segs e0 addr k s)
  | 0, _, _, _, _, h => h
  | _ + 1, ([], _), _, _, _, h => h
  | k + 1, (p :: row, c), ρ, hc, hp, h =>
      stateOK_rotKWL hyp k (row ++ [p], rotNodeW segs e0 addr p row c) ρ (capsRead_rotKW 1 (p :: row, c) hc)
        (permsL_rotNode e0 addr hyp.inPerm hyp.outPerm hyp.mate hyp.empty hp h.1 h.2.2.2.2.1)
        ⟨inLen_rotNode e0 addr ws p row c.1,
          stateOK_rotNodeWL hreaders code hr act couponOutL carries tabC tabF e0 hyp.dual hyp.stepDual hyp.inPerm
            hyp.outPerm hyp.letters hyp.ports hyp.words hyp.wordsEmpty hyp.act1 hyp.move hyp.rdRot hyp.crRot
            hyp.admRot hyp.empty h.1 hp (hc p List.mem_cons_self)
            (by rw [permLift_portPermL hyp.outPerm]; exact h.2)⟩

/-- The tensor keeps the state invariant at the lifts. -/
theorem stateIn_tensorWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr) {ρ : H}
    {x y : List (ℕ × Bool) × NodeWG R₀.signature R₀}
    (hx : StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) x)
    (hy : StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ y) :
    StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr ρ (x.1 ++ y.1, tensorW x.2 y.2) :=
  ⟨show inLen ws x.2.1 + inLen ws y.2.1 = 0 by rw [hx.1, hy.1],
    stateOK_tensorWL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr wv pl segs addr
      (outProgram_tensor hyp.outPerm) hyp.rdTensor hyp.crL hyp.crR hyp.admTensor
      (by rw [permLift_rowPermL hyp.outPerm]; exact hx.2) hy.2⟩

/-- **The fusion keeps the invariant at the lifts** when the paired runs at its cap agree or carry a read entry
whose four reads cancel: the two nodes at the lifts before the rotations, the tensor product and the cap of the
fusion (`stepLiftBack`), the fused node at its lift `lam`. -/
theorem stateIn_fuseNodesWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    (lam : List (ℕ × Bool) → H) (e : ℕ) (b : Bool) {rd : ℕ × Bool → List Bool}
    {x y : List (ℕ × Bool) × NodeWG R₀.signature R₀}
    (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1) (cx : CapsRead X ws letterCup addr x.1)
    (cy : CapsRead X ws letterCup addr y.1) (px : PermsL inProgram outP x.2.1) (py : PermsL inProgram outP y.2.1)
    (hx : StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr (rotLiftBack T X ws addr (x.1.idxOf (e, b) + 1) x.1
        (leftLift T.σ (rowWordLetters X ws addr (rotKW segs e0 addr (y.1.idxOf (e, !b)) y).1)
          (fuseLiftBack T X ws segs e0 addr ent lam (e, b) x y))) x)
    (hy : StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr (rotLiftBack T X ws addr (y.1.idxOf (e, !b)) y.1 (fuseLiftBack T X ws segs e0 addr ent lam (e, b) x y))
      y)
    (hag : CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd (lam (fuseNodesW segs e0 addr ent e b x y).1)
      (fuseNodesW segs e0 addr ent e b x y).1 (e, !b) (rotKW segs e0 addr
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1.length - 1)
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).1,
        tensorW (rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).2 (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).2)).2) :
    StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr (lam (fuseNodesW segs e0 addr ent e b x y).1) (fuseNodesW segs e0 addr ent e b x y) := by
  set x' := rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x with hx'
  set y' := rotKW segs e0 addr (y.1.idxOf (e,!b)) y with hy'
  set t := rotKW segs e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) with ht
  have ix' := stateOK_rotKWL hyp (x.1.idxOf (e,b) + 1) x _ cx px hx
  have iy' := stateOK_rotKWL hyp (y.1.idxOf (e,!b)) y _ cy py hy
  have cxy : CapsRead X ws letterCup addr (x'.1 ++ y'.1) := fun q hq =>
    (List.mem_append.mp hq).elim (capsRead_rotKW _ x cx q) (capsRead_rotKW _ y cy q)
  have it := stateOK_rotKWL hyp (x'.1.length - 1) _ (lam (fuseNodesW segs e0 addr ent e b x y).1) cxy
    (permsL_tensor hyp.inPerm hyp.outPerm (permsL_rotKWL hyp _ px hx) (permsL_rotKWL hyp _ py hy))
    (stateIn_tensorWL hyp ix' iy')
  have ct := capsRead_rotKW (segs := segs) (e0 := e0) (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) cxy
  have hrow : t.1 = (e, b) :: (e, !b) :: t.1.drop 2 := by
    rw [ht, rotKW_fst, hx', hy', rotKW_fst, rotKW_fst, fuse_row hex hey]
    rfl
  have hrow' : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [Bool.not_not]; exact hrow
  have hcap := ct (e, !b) (by rw [hrow]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨i0, i1⟩ := it
  rw [hrow'] at i1
  obtain ⟨hl0, hl1⟩ := lengths_of_forall₂ i1.1
  exact ⟨show inLen ws t.2.1 = 0 from i0,
    stateOK_capNodeWL hreaders code hr act couponOutL carries tabC tabF e0 ent hyp.dual hyp.stepDual hyp.inPerm
      hyp.outPerm hyp.empty hyp.letters hyp.ports hyp.words hyp.wordsEmpty hyp.act1 hyp.rdCap hyp.crCap hyp.crSlot
      hag.2.2.2 hcap i1 hag.2.1 (hag.2.2.1 hl0 hl1)⟩

/-- **The cap of a loop keeps the invariant at the lifts** when the paired runs agree or carry a read entry whose
four reads cancel: the node at the lift before the rotations of the loop, the capped node at its lift `lam`. -/
theorem stateIn_capLoopWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    (lam : List (ℕ × Bool) → H) (e : ℕ) (b : Bool) {rd : ℕ × Bool → List Bool}
    {x : List (ℕ × Bool) × NodeWG R₀.signature R₀}
    {rest : List (ℕ × Bool)} (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest)
    (cx : CapsRead X ws letterCup addr x.1) (px : PermsL inProgram outP x.2.1)
    (hx : StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr (rotLiftBack T X ws addr (x.1.idxOf (e, b)) x.1 (lam (capLoopW segs e0 addr ent e b x).1)) x)
    (hag : CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd (lam (capLoopW segs e0 addr ent e b x).1)
      (capLoopW segs e0 addr ent e b x).1 (e, !b) (rotKW segs e0 addr (x.1.idxOf (e, b)) x).2) :
    StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr (lam (capLoopW segs e0 addr ent e b x).1) (capLoopW segs e0 addr ent e b x) := by
  set x' := rotKW segs e0 addr (x.1.idxOf (e, b)) x with hx'
  have ix' := stateOK_rotKWL hyp (x.1.idxOf (e, b)) x _ cx px hx
  have hrow : x'.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: x'.1.drop 2 := by
    rw [hx', rotKW_fst, hadj, Bool.not_not]
    rfl
  have hcap := capsRead_rotKW (segs := segs) (e0 := e0) (x.1.idxOf (e, b)) x cx (e, !b)
    (by rw [← hx', hrow]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨i0, i1⟩ := ix'
  rw [hrow] at i1
  obtain ⟨hl0, hl1⟩ := lengths_of_forall₂ i1.1
  exact ⟨show inLen ws x'.2.1 = 0 from i0,
    stateOK_capNodeWL hreaders code hr act couponOutL carries tabC tabF e0 ent hyp.dual hyp.stepDual hyp.inPerm
      hyp.outPerm hyp.empty hyp.letters hyp.ports hyp.words hyp.wordsEmpty hyp.act1 hyp.rdCap hyp.crCap hyp.crSlot
      hag.2.2.2 hcap i1 hag.2.1 (hag.2.2.1 hl0 hl1)⟩

/-- **One step of the elimination keeps every state in order at the lifts**: the nodes before the step at the lifts
pulled back from the lifts `lam` after it (`stepLiftBack`), the ports of the nodes distinct. -/
theorem stateIn_elimStepWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    (lam : List (ℕ × Bool) → H) {rd : ℕ × Bool → List Bool}
    (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀)) (hnd : (nodes.flatMap Prod.fst).Nodup)
    (hcr : ∀ n ∈ nodes, CapsRead X ws letterCup addr n.1) (hpm : ∀ n ∈ nodes, PermsL inProgram outP n.2.1)
    (h : ∀ n ∈ nodes, StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv
      pl segs addr Rd Cr (stepLiftBack T X ws segs e0 addr ent lam nodes n.1) n)
    (hag : AgreeStepL outP P mr Adm pl segs e0 addr ent cl rd lam nodes) :
    ∀ n ∈ elimStepW segs e0 addr ent nodes,
      StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
        Rd Cr (lam n.1) n := by
  unfold elimStepW
  unfold AgreeStepL at hag
  unfold stepLiftBack at h
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · simp only [hf] at hag h ⊢
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · simp only [hc] at h
      exact h
    · simp only [hc] at hag h ⊢
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hnd' : (x.1 ++ rest.flatMap Prod.fst).Nodup := by
        simpa [List.flatMap_cons] using hnd.perm (perm.flatMap_right Prod.fst)
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · have hx := h x (perm.symm.subset List.mem_cons_self)
        simp only [↓reduceIte] at hx
        exact stateIn_capLoopWL hyp lam p.1 p.2 hR' (hcr x (perm.symm.subset List.mem_cons_self))
          (hpm x (perm.symm.subset List.mem_cons_self)) hx hag
      · have hn' := h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
        simpa only [row_ne_of_nodup hnd' hp hn, ↓reduceIte] using hn'
  · simp only [hf] at hag h ⊢
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hnd' : (x.1 ++ (y :: rest).flatMap Prod.fst).Nodup := by
      simpa [List.flatMap_cons] using hnd.perm (perm.flatMap_right Prod.fst)
    have hnd'' : (y.1 ++ rest.flatMap Prod.fst).Nodup := by
      rw [List.flatMap_cons] at hnd'
      exact (List.nodup_append.mp hnd').2.1
    have hyx : y.1 ≠ x.1 := row_ne_of_nodup hnd' hp List.mem_cons_self
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · have hx := h x (perm.symm.subset List.mem_cons_self)
      have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [↓reduceIte] at hx
      simp only [hyx, ↓reduceIte] at hy
      exact stateIn_fuseNodesWL hyp lam p.1 p.2 hp hq (hcr x (perm.symm.subset List.mem_cons_self))
        (hcr y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hpm x (perm.symm.subset List.mem_cons_self))
        (hpm y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))) hx hy hag
    · have hn' := h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))
      simpa only [row_ne_of_nodup hnd' hp (List.mem_cons_of_mem _ hn), row_ne_of_nodup hnd'' hq hn,
        ↓reduceIte] using hn'

/-- **The elimination keeps every state in order at the lifts**: the nodes at the lifts of the elimination (`elimLift`),
every node after the last step at the lift one, the ports of the nodes distinct and the permutations of their words
composing. -/
theorem stateIn_eliminateWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    {rd : ℕ × Bool → List Bool} :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀)), (nodes.flatMap Prod.fst).Nodup →
      (∀ n ∈ nodes, CapsRead X ws letterCup addr n.1) → (∀ n ∈ nodes, PermsL inProgram outP n.2.1) →
      (∀ n ∈ nodes, StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv
        pl segs addr Rd Cr (elimLift T X ws segs e0 addr ent k nodes n.1) n) →
      AgreeAllL T outP X ws P mr Adm pl segs e0 addr ent cl rd k nodes →
      ∀ n ∈ eliminateW segs e0 addr ent k nodes,
        StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
          Rd Cr 1 n
  | 0, _, _, _, _, h, _ => h
  | k + 1, nodes, hnd, hc, hp, h, hag =>
      stateIn_eliminateWL hyp k _ (portsNodup_elimStepW nodes hnd) (capsRead_elimStepW nodes hc)
        (permsL_elimStepWL hyp _ nodes hp h)
        (stateIn_elimStepWL hyp _ nodes hnd hc hp h hag.1) hag.2

/-- The empty closure (the identity on the empty word) is in order at every lift. -/
theorem stateIn_close_nilL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr) (ρ : H) :
    StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr ρ ([], closeNodesW e0 ([] : List (List (ℕ × Bool) × NodeWG R₀.signature R₀))) := by
  have h0 : ∀ (leaf fr : ℕ → mr.M), (SelAlg.explicit RT).den (nodeOL mr outP wv ρ leaf fr
      (closeNodesW e0 ([] : List (List (ℕ × Bool) × NodeWG R₀.signature R₀))) 0) = [] :=
    fun _ _ => hyp.wordsEmpty ρ (.identity (e0, false))
  refine ⟨show (portWordAt ws (e0, false)).length = 0 by rw [hyp.empty]; rfl, .nil,
    ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, fun _ h => absurd h List.not_mem_nil, ?_,
    fun leaf fr _ => ⟨by rw [h0 leaf fr]; rfl, trivial⟩, fun _ _ _ _ _ _ => ⟨trivial, rfl, rfl⟩⟩
  show outP (.identity (e0, false)) = 1
  rw [hyp.outPerm]
  simp [outLettersC, hyp.empty]

/-- **The closure of states with empty rows in order at the lift one is in order there.** -/
theorem stateIn_closeNodesWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr) :
    ∀ nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀), (∀ n ∈ nodes, n.1 = []) →
      (∀ n ∈ nodes, StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv
        pl segs addr Rd Cr 1 n) →
      StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
        Rd Cr 1 (nodes.flatMap Prod.fst, closeNodesW e0 nodes)
  | [], _, _ => stateIn_close_nilL hyp 1
  | x :: rest, hr0, h => by
      have hrest : rest.flatMap Prod.fst = [] :=
        List.flatMap_eq_nil_iff.mpr fun n hn => hr0 n (List.mem_cons_of_mem _ hn)
      have hx := h x List.mem_cons_self
      have hx' : StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
          segs addr Rd Cr (leftLift T.σ (rowWordLetters X ws addr (rest.flatMap Prod.fst)) 1) x := by
        rw [hrest]
        simpa [leftLift, rowWordLetters, rowWord] using hx
      have := stateIn_tensorWL hyp hx'
        (stateIn_closeNodesWL hyp rest (fun n hn => hr0 n (List.mem_cons_of_mem _ hn))
          fun n hn => h n (List.mem_cons_of_mem _ hn))
      simpa only [List.flatMap_cons, closeNodesW] using this

/-- **The compiled state is in order at the lift one** (Lemmas 14.23, 14.34 and 14.37):
the closure of the eliminated nodes, once every row is empty, from the nodes at the lifts of the elimination, the
permutations of their words composing. -/
theorem stateIn_finalL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    {rd : ℕ × Bool → List Bool} (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀))
    (hnd : (nodes.flatMap Prod.fst).Nodup) (hc : ∀ n ∈ nodes, CapsRead X ws letterCup addr n.1)
    (hp : ∀ n ∈ nodes, PermsL inProgram outP n.2.1)
    (h : ∀ n ∈ nodes, StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv
      pl segs addr Rd Cr (elimLift T X ws segs e0 addr ent k nodes n.1) n)
    (hag : AgreeAllL T outP X ws P mr Adm pl segs e0 addr ent cl rd k nodes)
    (hrows : (eliminateW segs e0 addr ent k nodes).flatMap Prod.fst = []) :
    StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr 1 ([], closeNodesW e0 (eliminateW segs e0 addr ent k nodes)) := by
  have := stateIn_closeNodesWL hyp _ (List.flatMap_eq_nil_iff.mp hrows)
    (stateIn_eliminateWL hyp k nodes hnd hc hp h hag)
  rwa [hrows] at this

/-- **The turn tuple of the compiled state is compatible at the lift one** (Section 12): at every
admissible value of the leaves and frames, every reading of its variables and every value of its frames at which its
carried positions hold, all at the lift one. -/
theorem compat_finalL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    {rd : ℕ × Bool → List Bool} (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀))
    (hnd : (nodes.flatMap Prod.fst).Nodup) (hc : ∀ n ∈ nodes, CapsRead X ws letterCup addr n.1)
    (hp : ∀ n ∈ nodes, PermsL inProgram outP n.2.1)
    (h : ∀ n ∈ nodes, StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv
      pl segs addr Rd Cr (elimLift T X ws segs e0 addr ent k nodes n.1) n)
    (hag : AgreeAllL T outP X ws P mr Adm pl segs e0 addr ent cl rd k nodes)
    (hrows : (eliminateW segs e0 addr ent k nodes).flatMap Prod.fst = []) (leaf fr : ℕ → mr.M) (y : List (Fin d))
    (hA : Adm 1 (closeNodesW e0 (eliminateW segs e0 addr ent k nodes)).1 leaf fr)
    (hR : Rd 1 leaf (closeNodesW e0 (eliminateW segs e0 addr ent k nodes)).1 y)
    (hC : ∀ e ∈ (closeNodesW e0 (eliminateW segs e0 addr ent k nodes)).2.2.2,
      Cr 1 (closeNodesW e0 (eliminateW segs e0 addr ent k nodes)).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF 1
      (closeNodesW e0 (eliminateW segs e0 addr ent k nodes)).1 y
      (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv 1 leaf fr
        (closeNodesW e0 (eliminateW segs e0 addr ent k nodes))) (closeNodesW e0 (eliminateW segs e0 addr ent k nodes)).1
        0) [] :=
  ((stateIn_finalL hyp k nodes hnd hc hp h hag hrows).2.2.2.2.2.2 leaf fr y hA hR hC).1

end LiftL

end SymPlGH.Record.Direct
