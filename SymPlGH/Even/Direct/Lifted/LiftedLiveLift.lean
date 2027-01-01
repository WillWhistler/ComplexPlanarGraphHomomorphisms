module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveCap
public import SymPlGH.Even.Direct.Lifted.LiftedElimLift
public import SymPlGH.Even.Direct.Replay.ReplayLiveLift

/-!
# The live invariant along the instrumented elimination at the lifts

Lemmas 14.23 and 14.34, read in the labelled frame. The steps of the elimination with the starts
(`rotKM`, `fuseNodesM`, `capLoopM`,
`elimStepM`, `eliminateM`, `closeNodesM`) keep every state live at the lifts (`LiveInL`), under the hypotheses of the
live steps at the lifts (`LiveHypsL`), when the paired runs at every cap agree in the group of the members with
admissibility passing back through the cap (`AgreeAllL`) and the read entries of every cap hold when its two ends read
the same slots (`LiveAllL`). The compiled state is live (`liveIn_finalL`), and at an empty row the carried positions
of a live state hold at every compatible turn tuple at its lift reading the starts (`carried_of_liveInL`). Every
state is read at its lift in the elimination (`elimLift`), as in `stateIn_eliminateWL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section LiveLiftL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (D₀ : DecoReading R₀) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)
  (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **The hypotheses of the live steps at the lifts** (as `LiveHyps`): the dual law and the dual step law of the
reading, the letters and the lifts of the ports, the input and output permutations of the nodes those of their words,
the mate law of the letters, the lifts fixing the label `1`, the move of the cup into the cap by the top label of a
rotated state (`RotMoveL`), the readings of the variables and admissibility passing to the parts of rotations, caps and
tensor products at their lifts, the carried positions passing from the parts, the empty word, the mirrored tags of the
two ends of every ribbon and their opposite entering flags. -/
structure LiveHypsL : Prop where
  dual : mr.DualLaw
  stepDual : mr.StepDual
  inPerm : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)
  outPerm : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)
  mate : ∀ x : Letter, T.σ (X.letterOf (x.1, !x.2)) = (T.σ (X.letterOf x))⁻¹
  letters : RunLettersL T X ws P mr outP pl segs addr
  ports : PortLiftsL P mr outP pl segs addr
  act1 : ∀ t, act t 1 = 1
  move : RotMoveL T code act inProgram outP X ws P mr Adm pl segs addr Rd
  rdRot : ∀ ρ leaf p row c y, Rd ρ leaf (rotNode e0 addr p row c) y →
    Rd (permLift (portPermL outP addr p) ρ) leaf c (y.take (nVars c))
  crRot : ∀ ρ p row c y j i h, Cr (permLift (portPermL outP addr p) ρ) c (y.take (nVars c)) j i h →
    Cr ρ (rotNode e0 addr p row c) y j i h
  admRot : ∀ ρ p row c leaf fr, Adm ρ (rotNode e0 addr p row c) leaf fr →
    Adm (permLift (portPermL outP addr p) ρ) c leaf fr
  rdCap : ∀ ρ leaf p' row c y, Rd ρ leaf (capNode e0 addr p' row c) y → Rd ρ leaf c (y.take (nVars c))
  crCap : ∀ ρ p' row c y j i h, Cr ρ c (y.take (nVars c)) j i h → Cr ρ (capNode e0 addr p' row c) y j i h
  rdTensor : ∀ ρ leaf f g y, Rd ρ leaf (.tensor f g) y →
    Rd (permLift (outP g) ρ) leaf f (y.take (nVars f)) ∧ Rd ρ (fun i => leaf (i + nVars f)) g (y.drop (nVars f))
  crL : ∀ ρ f g y j i h, i < nVars f → Cr (permLift (outP g) ρ) f (y.take (nVars f)) j i h →
    Cr ρ (.tensor f g) y j i h
  crR : ∀ ρ f g y j i h, Cr ρ g (y.drop (nVars f)) j i h → Cr ρ (.tensor f g) y j (i + nVars f) h
  admTensor : ∀ ρ f g leaf fr, Adm ρ (.tensor f g) leaf fr →
    Adm (permLift (outP g) ρ) f leaf fr ∧ Adm ρ g (fun i => leaf (i + nVars f)) fr
  empty : portWordAt ws (e0, false) = []
  mirror : TagsMirror P segs ent rr
  entFlip : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false

/-- The read entries hold at the cap of one step of the elimination when its two ends read the same slots, at the lift
`lam` of the node the step produces. -/
def LiveStepL (lam : List (ℕ × Bool) → H) (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀)) : Prop :=
  match fuseSplit nodes with
  | some (p, x, y, _) =>
      CapLiveL P mr outP Adm pl segs addr ent Cr (lam (fuseNodesW segs e0 addr ent p.1 p.2 x y).1)
        (fuseNodesW segs e0 addr ent p.1 p.2 x y).1 (p.1, !p.2)
        (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
        ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
          tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2
            (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2)).2
  | none =>
      match capSplit nodes with
      | some (p, x, _) =>
        CapLiveL P mr outP Adm pl segs addr ent Cr (lam (capLoopW segs e0 addr ent p.1 p.2 x).1)
          (capLoopW segs e0 addr ent p.1 p.2 x).1 (p.1, !p.2) (rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x).2
      | none => True

/-- The read entries hold at the caps of the first `k` steps of the elimination when their two ends read the same
slots, at the lifts of the elimination (`elimLift`). -/
def LiveAllL : ℕ → List (List (ℕ × Bool) × NodeWG R₀.signature R₀) → Prop
  | 0, _ => True
  | k + 1, nodes =>
      LiveStepL outP P mr Adm pl segs e0 addr ent Cr
        (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent nodes)) nodes ∧
      LiveAllL k (elimStepW segs e0 addr ent nodes)

/-- **A live state at its right lift with its starts and no input.** -/
def LiveInL (ρ : H) (Hs : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks)) : Prop :=
  inLen ws Hs.2.1.1 = 0 ∧
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr
      ent rd rr Rd Cr ρ Hs.1 Hs.2.1 Hs.2.2

variable {T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs e0 addr ent rd
  rr cl Rd Cr}

/-- **A live state at the lifts whose permutations of words compose has no input and the output of its row.** -/
theorem permsRowL_of_liveIn {ρ : H} {s : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks)}
    (hp : PermsL inProgram outP s.2.1.1)
    (h : LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr ρ s) : PermsRowL ws inProgram outP addr (mapSnd Prod.fst (mapSnd Prod.fst s)) :=
  ⟨hp, h.1, h.2.2.2.2.1⟩

/-- **The permutations of the words compose after rotations** of a live state at the lifts. -/
theorem permsL_rotKML (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr) (k : ℕ)
    {ρ : H} {s : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks)} (hp : PermsL inProgram outP s.2.1.1)
    (h : LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr ρ s) : PermsL inProgram outP (rotKM segs e0 addr k s).2.1.1 := by
  rw [rotKM_snd]
  exact permsL_rotKW T X e0 addr hyp.inPerm hyp.outPerm hyp.mate hyp.empty segs k (permsRowL_of_liveIn hp h)

/-- **The permutations of the words compose after a step of the elimination** of live states at the lifts. -/
theorem permsL_elimStepML (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr)
    (lam : List (ℕ × Bool) → H) (nodes : List (List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks)))
    (hp : ∀ n ∈ nodes, PermsL inProgram outP n.2.1.1)
    (h : ∀ n ∈ nodes, LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl
      segs addr ent rd rr Rd Cr (lam n.1) n) :
    ∀ n ∈ elimStepM segs ent e0 addr nodes, PermsL inProgram outP n.2.1.1 := by
  intro n hn
  have hm : mapSnd Prod.fst n ∈ elimStepW segs e0 addr ent (nodes.map (mapSnd Prod.fst)) := by
    rw [← elimStepM_map]
    exact List.mem_map_of_mem hn
  refine permsL_elimStepW T X e0 addr hyp.inPerm hyp.outPerm hyp.mate hyp.empty segs ent _ (fun m hm' => ?_) _ hm
  obtain ⟨n0, hn0, rfl⟩ := List.mem_map.mp hm'
  exact permsRowL_of_liveIn (hp n0 hn0) (h n0 hn0)

/-- Iterated rotation keeps the live invariant at the lifts. -/
theorem liveIn_rotKML (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr) :
    ∀ (k : ℕ) (s : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks)) (ρ : H),
      CapsRead X ws letterCup addr s.1 → PermsL inProgram outP s.2.1.1 →
      LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd
        rr Rd Cr (rotLiftBack T X ws addr k s.1 ρ) s →
      LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd
        rr Rd Cr ρ (rotKM segs e0 addr k s)
  | 0, _, _, _, _, h => h
  | _ + 1, ([], _), _, _, _, h => h
  | k + 1, (p :: row, c), ρ, hc, hp, h =>
      liveIn_rotKML hyp k (row ++ [p], (rotNodeW segs e0 addr p row c.1, rotMarks c.2)) ρ
        (capsRead_rotKW (segs := segs) (e0 := e0) 1 (p :: row, c.1) hc)
        (permsL_rotNode e0 addr hyp.inPerm hyp.outPerm hyp.mate hyp.empty hp h.1 h.2.2.2.2.1)
        ⟨inLen_rotNode e0 addr ws p row c.1.1,
          liveOK_rotNodeWL e0 hyp.dual hyp.stepDual hyp.outPerm hyp.letters hyp.ports hyp.act1 hyp.move hyp.rdRot
            hyp.crRot hyp.admRot hyp.empty h.1 hp (hc p List.mem_cons_self)
            (by rw [permLift_portPermL hyp.outPerm]; exact h.2)⟩

/-- The tensor keeps the live invariant at the lifts. -/
theorem liveIn_tensorL (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr) {ρ : H}
    {x y : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks)}
    (hx : LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) x)
    (hy : LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr ρ y) :
    LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd rr
      Rd Cr ρ (x.1 ++ y.1, (tensorW x.2.1 y.2.1, tensorMarks x.2.1.1 x.2.2 y.2.2)) :=
  ⟨show inLen ws x.2.1.1 + inLen ws y.2.1.1 = 0 by rw [hx.1, hy.1],
    liveOK_tensorWL (outProgram_tensor hyp.outPerm) hyp.rdTensor hyp.crL hyp.crR hyp.admTensor
      (by rw [permLift_rowPermL hyp.outPerm]; exact hx.2) hy.2⟩

/-- Capping a node keeps the live invariant at the lifts. -/
theorem liveIn_capNodeML (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr) {ρ : H}
    {p' : ℕ × Bool} {t : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks)}
    (hrow : t.1 = (p'.1, !p'.2) :: p' :: t.1.drop 2)
    (hcap : nTurns X ws letterCup (.cap (portAt addr p')) =
      (portWordAt ws (portAt addr p')).length + (portWordAt ws (portAt addr p')).length)
    (ht : LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr ρ t)
    (hag : CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd ρ (t.1.drop 2) p' t.2.1)
    (hlive : CapLiveL P mr outP Adm pl segs addr ent Cr ρ (t.1.drop 2) p' t.2.1) :
    LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd rr
      Rd Cr ρ (t.1.drop 2, (capNodeW segs e0 addr ent p' (t.1.drop 2) t.2.1, t.2.2)) := by
  obtain ⟨i0, i1⟩ := ht
  rw [hrow] at i1
  exact ⟨show inLen ws t.2.1.1 = 0 from i0,
    liveOK_capNodeWL e0 hyp.dual hyp.stepDual hyp.outPerm hyp.empty hyp.letters hyp.ports hyp.act1 hyp.rdCap hyp.crCap
      hag.2.2.2 hcap (hyp.mirror p') (fun i hi => hyp.entFlip p'.1 p'.2 i hi) i1 hag.1 hlive⟩

/-- **The fusion keeps the live invariant at the lifts**: the two nodes at the lifts before the rotations, the tensor
product and the cap of the fusion (`stepLiftBack`), the fused node at its lift `lam`. -/
theorem liveIn_fuseNodesML (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr)
    (lam : List (ℕ × Bool) → H) (e : ℕ)
    (b : Bool) {x y : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks)} (hex : (e, b) ∈ x.1)
    (hey : (e, !b) ∈ y.1) (cx : CapsRead X ws letterCup addr x.1) (cy : CapsRead X ws letterCup addr y.1)
    (px : PermsL inProgram outP x.2.1.1) (py : PermsL inProgram outP y.2.1.1)
    (hx : LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr (rotLiftBack T X ws addr (x.1.idxOf (e, b) + 1) x.1
        (leftLift T.σ (rowWordLetters X ws addr (rotKW segs e0 addr (y.1.idxOf (e, !b)) (mapSnd Prod.fst y)).1)
          (fuseLiftBack T X ws segs e0 addr ent lam (e, b) (mapSnd Prod.fst x) (mapSnd Prod.fst y)))) x)
    (hy : LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr (rotLiftBack T X ws addr (y.1.idxOf (e, !b)) y.1
        (fuseLiftBack T X ws segs e0 addr ent lam (e, b) (mapSnd Prod.fst x) (mapSnd Prod.fst y))) y)
    (hag : CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd
      (lam (fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1)
      (fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1 (e, !b) (rotKW segs e0 addr
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) (mapSnd Prod.fst x)).1.length - 1)
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) (mapSnd Prod.fst x)).1 ++
        (rotKW segs e0 addr (y.1.idxOf (e,!b)) (mapSnd Prod.fst y)).1,
        tensorW (rotKW segs e0 addr (x.1.idxOf (e,b) + 1) (mapSnd Prod.fst x)).2
          (rotKW segs e0 addr (y.1.idxOf (e,!b)) (mapSnd Prod.fst y)).2)).2)
    (hlive : CapLiveL P mr outP Adm pl segs addr ent Cr
      (lam (fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1)
      (fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1 (e, !b) (rotKW segs e0 addr
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) (mapSnd Prod.fst x)).1.length - 1)
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) (mapSnd Prod.fst x)).1 ++
        (rotKW segs e0 addr (y.1.idxOf (e,!b)) (mapSnd Prod.fst y)).1,
        tensorW (rotKW segs e0 addr (x.1.idxOf (e,b) + 1) (mapSnd Prod.fst x)).2
          (rotKW segs e0 addr (y.1.idxOf (e,!b)) (mapSnd Prod.fst y)).2)).2) :
    LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd rr
      Rd Cr (lam (fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1)
      (fuseNodesM segs ent e0 addr e b x y) := by
  set ρ0 := lam (fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1 with hρ0
  set x' := rotKM segs e0 addr (x.1.idxOf (e,b) + 1) x with hx'
  set y' := rotKM segs e0 addr (y.1.idxOf (e,!b)) y with hy'
  set t := rotKM segs e0 addr (x'.1.length - 1)
    (x'.1 ++ y'.1, (tensorW x'.2.1 y'.2.1, tensorMarks x'.2.1.1 x'.2.2 y'.2.2)) with ht
  have eF : fuseLiftBack T X ws segs e0 addr ent lam (e, b) (mapSnd Prod.fst x) (mapSnd Prod.fst y) =
      rotLiftBack T X ws addr (x'.1.length - 1) (x'.1 ++ y'.1) ρ0 := by
    simp only [fuseLiftBack, hx', hy', rotKM_fst, hρ0]
  have ey : (rotKW segs e0 addr (y.1.idxOf (e, !b)) (mapSnd Prod.fst y)).1 = y'.1 := by rw [hy', rotKM_fst]
  rw [eF, ey] at hx
  rw [eF] at hy
  have px' := permsL_rotKML hyp (x.1.idxOf (e,b) + 1) px hx
  have py' := permsL_rotKML hyp (y.1.idxOf (e,!b)) py hy
  have ix' := liveIn_rotKML hyp (x.1.idxOf (e,b) + 1) x _ cx px hx
  have iy' := liveIn_rotKML hyp (y.1.idxOf (e,!b)) y _ cy py hy
  have cx' : CapsRead X ws letterCup addr x'.1 := by
    rw [hx', rotKM_fst]; exact capsRead_rotKW (segs := segs) (e0 := e0) _ (mapSnd Prod.fst x) cx
  have cy' : CapsRead X ws letterCup addr y'.1 := by
    rw [hy', rotKM_fst]; exact capsRead_rotKW (segs := segs) (e0 := e0) _ (mapSnd Prod.fst y) cy
  have cxy : CapsRead X ws letterCup addr (x'.1 ++ y'.1) := fun q hq => (List.mem_append.mp hq).elim (cx' q) (cy' q)
  have it := liveIn_rotKML hyp (x'.1.length - 1) _ ρ0 cxy (permsL_tensor hyp.inPerm hyp.outPerm px' py')
    (liveIn_tensorL hyp ix' iy')
  have ct : CapsRead X ws letterCup addr t.1 := by
    rw [ht, rotKM_fst]; exact capsRead_rotKW (segs := segs) (e0 := e0) _ _ cxy
  have hrow : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [Bool.not_not, ht, rotKM_fst, hx', hy']
    simp only [mapSnd, rotKM_fst, rotKW_fst]
    rw [fuse_row hex hey]
    rfl
  have hrt : t.1.drop 2 = (fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1 :=
    congrArg Prod.fst (fuseNodesM_map segs ent e0 addr e b x y)
  have hag' : CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd ρ0 (t.1.drop 2) (e, !b) t.2.1 := by
    rw [hrt, ht, rotKM_snd, hx', hy']
    simpa only [mapSnd, rotKM_fst, rotKM_snd] using hag
  have hlive' : CapLiveL P mr outP Adm pl segs addr ent Cr ρ0 (t.1.drop 2) (e, !b) t.2.1 := by
    rw [hrt, ht, rotKM_snd, hx', hy']
    simpa only [mapSnd, rotKM_fst, rotKM_snd] using hlive
  exact liveIn_capNodeML hyp hrow (ct (e, !b) (by rw [hrow]; exact List.mem_cons_of_mem _ List.mem_cons_self)) it
    hag' hlive'

/-- **The cap of a loop keeps the live invariant at the lifts**: the node at the lift before the rotations of the
loop, the capped node at its lift `lam`. -/
theorem liveIn_capLoopML (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr)
    (lam : List (ℕ × Bool) → H) (e : ℕ)
    (b : Bool) {x : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks)} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest) (cx : CapsRead X ws letterCup addr x.1)
    (px : PermsL inProgram outP x.2.1.1)
    (hx : LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr (rotLiftBack T X ws addr (x.1.idxOf (e, b)) x.1
        (lam (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1)) x)
    (hag : CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd
      (lam (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1)
      (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1 (e, !b)
      (rotKW segs e0 addr (x.1.idxOf (e, b)) (mapSnd Prod.fst x)).2)
    (hlive : CapLiveL P mr outP Adm pl segs addr ent Cr (lam (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1)
      (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1 (e, !b)
      (rotKW segs e0 addr (x.1.idxOf (e, b)) (mapSnd Prod.fst x)).2) :
    LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd rr
      Rd Cr (lam (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1) (capLoopM segs ent e0 addr e b x) := by
  set ρ0 := lam (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1 with hρ0
  set x' := rotKM segs e0 addr (x.1.idxOf (e, b)) x with hx'
  have ix' := liveIn_rotKML hyp (x.1.idxOf (e, b)) x ρ0 cx px hx
  have hrow : x'.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: x'.1.drop 2 := by
    rw [hx', rotKM_fst, rotKW_fst]
    rw [hadj, Bool.not_not]
    rfl
  have hrt : x'.1.drop 2 = (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1 :=
    congrArg Prod.fst (capLoopM_map segs ent e0 addr e b x)
  have hag' : CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd ρ0 (x'.1.drop 2) (e, !b) x'.2.1 := by
    rw [hrt, hx', rotKM_snd]; exact hag
  have hlive' : CapLiveL P mr outP Adm pl segs addr ent Cr ρ0 (x'.1.drop 2) (e, !b) x'.2.1 := by
    rw [hrt, hx', rotKM_snd]; exact hlive
  have cx' : CapsRead X ws letterCup addr x'.1 := by
    rw [hx', rotKM_fst]; exact capsRead_rotKW (segs := segs) (e0 := e0) _ (mapSnd Prod.fst x) cx
  exact liveIn_capNodeML hyp hrow (cx' (e, !b) (by rw [hrow]; exact List.mem_cons_of_mem _ List.mem_cons_self)) ix'
    hag' hlive'

/-- **One step of the elimination keeps every state live at the lifts**: the nodes before the step at the lifts pulled
back from the lifts `lam` after it (`stepLiftBack`), the ports of the nodes distinct. -/
theorem liveIn_elimStepML (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr)
    (lam : List (ℕ × Bool) → H)
    (nodes : List (List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks))) (hnd : (nodes.flatMap Prod.fst).Nodup)
    (hcr : ∀ n ∈ nodes, CapsRead X ws letterCup addr n.1) (hpm : ∀ n ∈ nodes, PermsL inProgram outP n.2.1.1)
    (h : ∀ n ∈ nodes, LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl
      segs addr ent rd rr Rd Cr (stepLiftBack T X ws segs e0 addr ent lam (nodes.map (mapSnd Prod.fst)) n.1) n)
    (hag : AgreeStepL outP P mr Adm pl segs e0 addr ent cl rd lam (nodes.map (mapSnd Prod.fst)))
    (hlv : LiveStepL outP P mr Adm pl segs e0 addr ent Cr lam (nodes.map (mapSnd Prod.fst))) :
    ∀ n ∈ elimStepM segs ent e0 addr nodes,
      LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd
        rr Rd Cr (lam n.1) n := by
  unfold elimStepM
  unfold AgreeStepL at hag
  unfold LiveStepL at hlv
  unfold stepLiftBack at h
  rw [fuseSplit_mapSnd] at hag hlv h
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · simp only [hf, Option.map_none] at hag hlv h ⊢
    rw [capSplit_mapSnd] at hag hlv h
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · simp only [hc, Option.map_none] at h
      exact h
    · simp only [hc, Option.map_some] at hag hlv h ⊢
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hnd' : (x.1 ++ rest.flatMap Prod.fst).Nodup := by
        simpa [List.flatMap_cons] using hnd.perm (perm.flatMap_right Prod.fst)
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · have hx := h x (perm.symm.subset List.mem_cons_self)
        simp only [↓reduceIte] at hx
        rw [show (capLoopM segs ent e0 addr p.1 p.2 x).1 = (capLoopW segs e0 addr ent p.1 p.2 (mapSnd Prod.fst x)).1
          from congrArg Prod.fst (capLoopM_map segs ent e0 addr p.1 p.2 x)]
        exact liveIn_capLoopML hyp lam p.1 p.2 hR' (hcr x (perm.symm.subset List.mem_cons_self))
          (hpm x (perm.symm.subset List.mem_cons_self)) hx hag hlv
      · have hn' := h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
        simpa only [row_ne_of_nodup hnd' hp hn, ↓reduceIte] using hn'
  · simp only [hf, Option.map_some] at hag hlv h ⊢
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
      rw [show (fuseNodesM segs ent e0 addr p.1 p.2 x y).1 =
          (fuseNodesW segs e0 addr ent p.1 p.2 (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1
        from congrArg Prod.fst (fuseNodesM_map segs ent e0 addr p.1 p.2 x y)]
      exact liveIn_fuseNodesML hyp lam p.1 p.2 hp hq (hcr x (perm.symm.subset List.mem_cons_self))
        (hcr y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hpm x (perm.symm.subset List.mem_cons_self))
        (hpm y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))) hx hy hag hlv
    · have hn' := h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))
      simpa only [row_ne_of_nodup hnd' hp (List.mem_cons_of_mem _ hn), row_ne_of_nodup hnd'' hq hn,
        ↓reduceIte] using hn'

/-- **The elimination keeps every state live at the lifts**: the nodes at the lifts of the elimination (`elimLift`),
every node after the last step at the lift one, the ports of the nodes distinct and the permutations of their words
composing. -/
theorem liveIn_eliminateML (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks))),
      (nodes.flatMap Prod.fst).Nodup → (∀ n ∈ nodes, CapsRead X ws letterCup addr n.1) →
      (∀ n ∈ nodes, PermsL inProgram outP n.2.1.1) →
      (∀ n ∈ nodes, LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl
        segs addr ent rd rr Rd Cr (elimLift T X ws segs e0 addr ent k (nodes.map (mapSnd Prod.fst)) n.1) n) →
      AgreeAllL T outP X ws P mr Adm pl segs e0 addr ent cl rd k (nodes.map (mapSnd Prod.fst)) →
      LiveAllL T outP X ws P mr Adm pl segs e0 addr ent Cr k (nodes.map (mapSnd Prod.fst)) →
      ∀ n ∈ eliminateM segs ent e0 addr k nodes,
        LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
          rd rr Rd Cr 1 n
  | 0, _, _, _, _, h, _, _ => h
  | k + 1, nodes, hnd, hcr, hp, h, hag, hlv => by
      have hnd' : ((elimStepM segs ent e0 addr nodes).flatMap Prod.fst).Nodup := by
        have := portsNodup_elimStepW (segs := segs) (e0 := e0) (addr := addr) (ent := ent)
          (nodes.map (mapSnd Prod.fst)) (by rw [flatMap_fst_mapSnd]; exact hnd)
        rwa [← elimStepM_map, flatMap_fst_mapSnd] at this
      have hp' := permsL_elimStepML hyp _ nodes hp h
      have hs := liveIn_elimStepML hyp _ nodes hnd hcr hp h hag.1 hlv.1
      rw [← elimStepM_map] at hs
      exact liveIn_eliminateML hyp k _ hnd' (capsRead_elimStepM nodes hcr) hp' hs
        (by rw [elimStepM_map]; exact hag.2) (by rw [elimStepM_map]; exact hlv.2)

/-- The empty closure (the identity on the empty word) is live at every lift. -/
theorem liveIn_close_nilL (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr) (ρ : H) :
    LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd rr
      Rd Cr ρ ([], closeNodesM e0 []) := by
  refine ⟨show (portWordAt ws (e0, false)).length = 0 by rw [hyp.empty]; rfl, .nil,
    fun _ h => absurd h List.not_mem_nil, ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
    ?_, fun _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ _ k hk => ?_, fun _ e h => ?_, fun k hk => ?_⟩⟩
  · exact outProgram_idRow (T := T) (X := X) (ws := ws) e0 addr hyp.outPerm hyp.empty []
  · exact absurd hk (by simp [rowTags])
  · exact absurd h List.not_mem_nil
  · exact absurd hk (by simp [rowTags])

/-- **The closure of live states with empty rows at the lift one is live there.** -/
theorem liveIn_closeNodesML (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr) :
    ∀ nodes : List (List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks)), (∀ n ∈ nodes, n.1 = []) →
      (∀ n ∈ nodes, LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl
        segs addr ent rd rr Rd Cr 1 n) →
      LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd
        rr Rd Cr 1 (nodes.flatMap Prod.fst, closeNodesM e0 nodes)
  | [], _, _ => liveIn_close_nilL hyp 1
  | x :: rest, hr0, h => by
      have hrest : rest.flatMap Prod.fst = [] :=
        List.flatMap_eq_nil_iff.mpr fun n hn => hr0 n (List.mem_cons_of_mem _ hn)
      have hx := h x List.mem_cons_self
      have hx' : LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs
          addr ent rd rr Rd Cr (leftLift T.σ (rowWordLetters X ws addr (rest.flatMap Prod.fst)) 1) x := by
        rw [hrest]
        simpa [leftLift, rowWordLetters, rowWord] using hx
      have := liveIn_tensorL hyp (y := (rest.flatMap Prod.fst, closeNodesM e0 rest)) hx'
        (liveIn_closeNodesML hyp rest (fun n hn => hr0 n (List.mem_cons_of_mem _ hn))
          fun n hn => h n (List.mem_cons_of_mem _ hn))
      simpa only [List.flatMap_cons, closeNodesM] using this

/-- **The compiled state is live at the lift one**: the closure of the eliminated nodes, once every row is empty, from
the nodes at the lifts of the elimination. -/
theorem liveIn_finalL (hyp : LiveHypsL T code act inProgram outP X ws P mr Adm pl segs e0 addr ent rr Rd Cr) (k : ℕ)
    (nodes : List (List (ℕ × Bool) × (NodeWG R₀.signature R₀ × StartMarks))) (hnd : (nodes.flatMap Prod.fst).Nodup)
    (hcr : ∀ n ∈ nodes, CapsRead X ws letterCup addr n.1) (hp : ∀ n ∈ nodes, PermsL inProgram outP n.2.1.1)
    (h : ∀ n ∈ nodes, LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl
      segs addr ent rd rr Rd Cr (elimLift T X ws segs e0 addr ent k (nodes.map (mapSnd Prod.fst)) n.1) n)
    (hag : AgreeAllL T outP X ws P mr Adm pl segs e0 addr ent cl rd k (nodes.map (mapSnd Prod.fst)))
    (hlv : LiveAllL T outP X ws P mr Adm pl segs e0 addr ent Cr k (nodes.map (mapSnd Prod.fst)))
    (hrows : (eliminateM segs ent e0 addr k nodes).flatMap Prod.fst = []) :
    LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd rr
      Rd Cr 1 ([], closeNodesM e0 (eliminateM segs ent e0 addr k nodes)) := by
  have := liveIn_closeNodesML hyp _ (List.flatMap_eq_nil_iff.mp hrows)
    (liveIn_eliminateML hyp k nodes hnd hcr hp h hag hlv)
  rwa [hrows] at this

/-- **The carried positions of a live state with an empty row hold at its lift** at every compatible turn tuple at
that lift reading the starts. -/
theorem carried_of_liveInL {ρ : H} {x : NodeWG R₀.signature R₀ × StartMarks}
    (hx : LiveInL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr ρ ([], x))
    (leaf fr : ℕ → mr.M) (y t : List (Fin d)) (hA : Adm ρ x.1.1 leaf fr)
    (hR : Rd ρ leaf x.1.1 y)
    (hS : StartPrem X ws letterCup D₀ x.2 x.1.1 y t) (ht : t.length = nTurns X ws letterCup x.1.1)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ x.1.1 y t []) :
    ∀ e ∈ x.1.2.2.2, Cr ρ x.1.1 y e.2.1 e.2.2 (e.1.eval leaf fr) :=
  (hx.2.2.2.2.2 leaf fr y t hA hR hS ht hc).2.2.1 fun k hk => absurd hk (by simp [rowTags])

end LiveLiftL

end SymPlGH.Record.Direct
