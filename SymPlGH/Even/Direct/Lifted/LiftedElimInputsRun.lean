module

public import SymPlGH.Even.Direct.Lifted.LiftedElimInputs

/-!
# The inputs of the transports of the compiled state at the lifts

Lemma 14.34 (the decorated input words of the transports), read in the labelled frame. The two runs
of the elimination (the oracle
values and the inputs of the transports) are run together on pairs of states over one row (`elimStepPW`, `eliminatePW`):
the fusions and caps of loops act on each run (`fusePairW`, `capLoopPairW`), and the two projections are the two runs
(`elimStepPW_fst`, `elimStepPW_snd`). Every pair is read at the lift of its first run in the elimination (Lemma 14.34,
`elimLift`). The rotations, fusions and caps of loops keep the pairs in order for the inputs at these lifts, besides the
first run in order (`InPairL`), so does the elimination, and the closure of the eliminated pairs reads, at the lift one,
the inputs of the second run at the transports of the compiled expression (`inputs_finalL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## The two runs on pairs of states -/

section Pairs

variable {n : ℕ} {S : CouponSignature n} {R : RecordDatum L} (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ)
  (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- **The fusion of two pairs of states** along the ribbon `e`: the fusion of each run, the row of the first. -/
def fusePairW (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × (NodeWG S R × NodeWG S R)) :
    List (ℕ × Bool) × (NodeWG S R × NodeWG S R) :=
  ((fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1,
    (fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).2,
    (fuseNodesW segs e0 addr ent e b (mapSnd Prod.snd x) (mapSnd Prod.snd y)).2)

/-- **The cap of a loop of a pair of states**: the cap of each run, the row of the first. -/
def capLoopPairW (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × (NodeWG S R × NodeWG S R)) :
    List (ℕ × Bool) × (NodeWG S R × NodeWG S R) :=
  ((capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1, (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).2,
    (capLoopW segs e0 addr ent e b (mapSnd Prod.snd x)).2)

/-- **One step of the elimination on pairs of states.** -/
def elimStepPW (nodes : List (List (ℕ × Bool) × (NodeWG S R × NodeWG S R))) :
    List (List (ℕ × Bool) × (NodeWG S R × NodeWG S R)) :=
  match fuseSplit nodes with
  | some (p, x, y, rest) => fusePairW segs e0 addr ent p.1 p.2 x y :: rest
  | none =>
    match capSplit nodes with
    | some (p, x, rest) => capLoopPairW segs e0 addr ent p.1 p.2 x :: rest
    | none => nodes

/-- `k` steps of the elimination on pairs of states. -/
def eliminatePW : ℕ → List (List (ℕ × Bool) × (NodeWG S R × NodeWG S R)) →
    List (List (ℕ × Bool) × (NodeWG S R × NodeWG S R))
  | 0, nodes => nodes
  | k + 1, nodes => eliminatePW k (elimStepPW segs e0 addr ent nodes)

/-- Rotating a node does not depend on its payload for the row. -/
theorem rotKW_fst_congr (k : ℕ) (r : List (ℕ × Bool)) (a b : NodeWG S R) :
    (rotKW segs e0 addr k (r, a)).1 = (rotKW segs e0 addr k (r, b)).1 := by
  rw [rotKW_fst, rotKW_fst]

/-- The row of a fusion depends only on the rows of the two nodes. -/
theorem fuseNodesW_fst_congr (e : ℕ) (b : Bool) (r s : List (ℕ × Bool)) (a a' c c' : NodeWG S R) :
    (fuseNodesW segs e0 addr ent e b (r, a) (s, c)).1 = (fuseNodesW segs e0 addr ent e b (r, a') (s, c')).1 := by
  simp only [fuseNodesW, rotKW_fst]

/-- The row of the cap of a loop depends only on the row of the node. -/
theorem capLoopW_fst_congr (e : ℕ) (b : Bool) (r : List (ℕ × Bool)) (a a' : NodeWG S R) :
    (capLoopW segs e0 addr ent e b (r, a)).1 = (capLoopW segs e0 addr ent e b (r, a')).1 := by
  simp only [capLoopW, rotKW_fst]

/-- **The first run of the elimination on pairs is the elimination of the first states.** -/
theorem elimStepPW_fst (nodes : List (List (ℕ × Bool) × (NodeWG S R × NodeWG S R))) :
    (elimStepPW segs e0 addr ent nodes).map (mapSnd Prod.fst) =
      elimStepW segs e0 addr ent (nodes.map (mapSnd Prod.fst)) := by
  unfold elimStepPW elimStepW
  rw [fuseSplit_mapSnd]
  cases fuseSplit nodes with
  | some q =>
      obtain ⟨p, x, y, rest⟩ := q
      rfl
  | none =>
      simp only [Option.map_none]
      rw [capSplit_mapSnd]
      cases capSplit nodes with
      | some q =>
          obtain ⟨p, x, rest⟩ := q
          rfl
      | none => rfl

/-- **The second run of the elimination on pairs is the elimination of the second states.** -/
theorem elimStepPW_snd (nodes : List (List (ℕ × Bool) × (NodeWG S R × NodeWG S R))) :
    (elimStepPW segs e0 addr ent nodes).map (mapSnd Prod.snd) =
      elimStepW segs e0 addr ent (nodes.map (mapSnd Prod.snd)) := by
  unfold elimStepPW elimStepW
  rw [fuseSplit_mapSnd]
  cases fuseSplit nodes with
  | some q =>
      obtain ⟨p, ⟨r, a, a'⟩, ⟨s, c, c'⟩, rest⟩ := q
      simp only [Option.map_some, List.map_cons, mapSnd, fusePairW]
      rw [fuseNodesW_fst_congr segs e0 addr ent p.1 p.2 r s a a' c c']
  | none =>
      simp only [Option.map_none]
      rw [capSplit_mapSnd]
      cases capSplit nodes with
      | some q =>
          obtain ⟨p, ⟨r, a, a'⟩, rest⟩ := q
          simp only [Option.map_some, List.map_cons, mapSnd, capLoopPairW]
          rw [capLoopW_fst_congr segs e0 addr ent p.1 p.2 r a a']
      | none => rfl

/-- The paired elimination projects to the elimination of the first components. -/
theorem eliminatePW_fst : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeWG S R × NodeWG S R))),
    (eliminatePW segs e0 addr ent k nodes).map (mapSnd Prod.fst) =
      eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst))
  | 0, _ => rfl
  | k + 1, nodes => by
      rw [eliminatePW, eliminateW, eliminatePW_fst k, elimStepPW_fst]

/-- The paired elimination projects to the elimination of the second components. -/
theorem eliminatePW_snd : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeWG S R × NodeWG S R))),
    (eliminatePW segs e0 addr ent k nodes).map (mapSnd Prod.snd) =
      eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.snd))
  | 0, _ => rfl
  | k + 1, nodes => by
      rw [eliminatePW, eliminateW, eliminatePW_snd k, elimStepPW_snd]

end Pairs

/-! ## The pairs in order through the elimination -/

section PairsL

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
  (trLabel : ℕ) (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv iv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (U : SelWord RT → TSel R₀.readerCount)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)


/-- **A pair of states in order at its right lift `ρ`**: the first with no input and in order at `ρ`, the pair in
order for the inputs of the transports at `ρ`. -/
def InPairL (ρ : H) (z : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × NodeWG R₀.signature R₀)) : Prop :=
  StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr Rd Cr
    ρ (mapSnd Prod.fst z) ∧
  ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U Rd Cr
    ρ z.2.1 z.2.2

variable {T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr Adm wv iv U pl segs
  e0 addr ent cl Rd Cr}

/-- Iterated rotation keeps the inputs admissible at the lifts. -/
theorem inputsOK_rotKWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr) :
    ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeWG R₀.signature R₀) (s' : NodeWG R₀.signature R₀) (ρ : H),
      CapsRead X ws letterCup addr s.1 → PermsL inProgram outP s.2.1 →
      StateInL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
        Rd Cr (rotLiftBack T X ws addr k s.1 ρ) s →
      ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U Rd Cr
        (rotLiftBack T X ws addr k s.1 ρ) s.2 s' →
      ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U Rd Cr
        ρ (rotKW segs e0 addr k s).2 (rotKW segs e0 addr k (s.1, s')).2
  | 0, _, _, _, _, _, _, h => h
  | _ + 1, ([], _), _, _, _, _, _, h => h
  | k + 1, (p :: row, c), c', ρ, hc, hp, hs, h =>
      inputsOK_rotKWL hyp k (row ++ [p], rotNodeW segs e0 addr p row c) (rotNodeW segs e0 addr p row c') ρ
        (capsRead_rotKW 1 (p :: row, c) hc) (permsL_rotKWL hyp 1 hp hs)
        (stateOK_rotKWL hyp 1 (p :: row, c) (rotLiftBack T X ws addr k (row ++ [p]) ρ) hc hp hs)
        (inputsOK_rotNodeWL (ρ := rotLiftBack T X ws addr k (row ++ [p]) ρ) hyp.wordsEmpty hyp.rdRot hyp.crRot
          hyp.admRot hs.1 (by rw [permLift_portPermL hyp.outPerm]; exact hs.2)
          (stateOK_rotKWL hyp 1 (p :: row, c) (rotLiftBack T X ws addr k (row ++ [p]) ρ) hc hp hs).2
          (by rw [permLift_portPermL hyp.outPerm]; exact h))

/-- **The fusion keeps the pairs in order at the lifts** when the paired runs at its cap agree or carry a read entry
whose four reads cancel: the two pairs at the lifts before the rotations, the tensor product and the cap of the fusion,
the fused pair at its lift `lam`. -/
theorem inPair_fusePairWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    (lam : List (ℕ × Bool) → H) (e : ℕ) (b : Bool) {rd : ℕ × Bool → List Bool}
    {x y : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × NodeWG R₀.signature R₀)}
    (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1) (cx : CapsRead X ws letterCup addr x.1)
    (cy : CapsRead X ws letterCup addr y.1) (px : PermsL inProgram outP (mapSnd Prod.fst x).2.1)
    (py : PermsL inProgram outP (mapSnd Prod.fst y).2.1)
    (hx : InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr Adm wv iv U
      pl segs addr Rd Cr (rotLiftBack T X ws addr ((mapSnd Prod.fst x).1.idxOf (e, b) + 1) (mapSnd Prod.fst x).1
        (leftLift T.σ (rowWordLetters X ws addr
          (rotKW segs e0 addr ((mapSnd Prod.fst y).1.idxOf (e, !b)) (mapSnd Prod.fst y)).1)
          (fuseLiftBack T X ws segs e0 addr ent lam (e, b) (mapSnd Prod.fst x) (mapSnd Prod.fst y)))) x)
    (hy : InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr Adm wv iv U
      pl segs addr Rd Cr (rotLiftBack T X ws addr ((mapSnd Prod.fst y).1.idxOf (e, !b)) (mapSnd Prod.fst y).1
        (fuseLiftBack T X ws segs e0 addr ent lam (e, b) (mapSnd Prod.fst x) (mapSnd Prod.fst y))) y)
    (hag : CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd
      (lam (fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1)
      (fuseNodesW segs e0 addr ent e b (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1 (e, !b) (rotKW segs e0 addr
      ((rotKW segs e0 addr ((mapSnd Prod.fst x).1.idxOf (e,b) + 1) (mapSnd Prod.fst x)).1.length - 1)
      ((rotKW segs e0 addr ((mapSnd Prod.fst x).1.idxOf (e,b) + 1) (mapSnd Prod.fst x)).1 ++
        (rotKW segs e0 addr ((mapSnd Prod.fst y).1.idxOf (e,!b)) (mapSnd Prod.fst y)).1,
        tensorW (rotKW segs e0 addr ((mapSnd Prod.fst x).1.idxOf (e,b) + 1) (mapSnd Prod.fst x)).2
          (rotKW segs e0 addr ((mapSnd Prod.fst y).1.idxOf (e,!b)) (mapSnd Prod.fst y)).2)).2) :
    InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr Adm wv iv U pl
      segs addr Rd Cr (lam (fusePairW segs e0 addr ent e b x y).1) (fusePairW segs e0 addr ent e b x y) := by
  refine ⟨stateIn_fuseNodesWL hyp lam e b hex hey cx cy px py hx.1 hy.1 hag, ?_⟩
  obtain ⟨r, a, a'⟩ := x
  obtain ⟨s, c, c'⟩ := y
  obtain ⟨sx, ix⟩ := hx
  obtain ⟨sy, iy⟩ := hy
  set kx := r.idxOf (e, b) + 1 with hkx
  set ky := s.idxOf (e, !b) with hky
  set ρc := lam (fuseNodesW segs e0 addr ent e b (r, a) (s, c)).1 with hρc
  set ρf := fuseLiftBack T X ws segs e0 addr ent lam (e, b) (r, a) (s, c) with hρf
  set ρx := leftLift T.σ (rowWordLetters X ws addr (rotKW segs e0 addr ky (s, c)).1) ρf with hρx
  have sx' := stateOK_rotKWL hyp kx (r, a) ρx cx px sx
  have sy' := stateOK_rotKWL hyp ky (s, c) ρf cy py sy
  have ix' := inputsOK_rotKWL hyp kx (r, a) a' ρx cx px sx ix
  have iy' := inputsOK_rotKWL hyp ky (s, c) c' ρf cy py sy iy
  set xr := rotKW segs e0 addr kx (r, a) with hxr
  set yr := rotKW segs e0 addr ky (s, c) with hyr
  have cxy : CapsRead X ws letterCup addr (xr.1 ++ yr.1) := fun q hq =>
    (List.mem_append.mp hq).elim (capsRead_rotKW _ (r, a) cx q) (capsRead_rotKW _ (s, c) cy q)
  have st := stateIn_tensorWL hyp sx' sy'
  have itens := inputsOK_tensorWL hyp.rdTensor hyp.crL hyp.crR hyp.admTensor
    (by rw [permLift_rowPermL hyp.outPerm]; exact sx'.2) sy'.2 (by rw [permLift_rowPermL hyp.outPerm]; exact ix') iy'
  have ptens : PermsL inProgram outP (tensorW xr.2 yr.2).1 :=
    permsL_tensor hyp.inPerm hyp.outPerm (permsL_rotKWL hyp _ px sx) (permsL_rotKWL hyp _ py sy)
  have it := inputsOK_rotKWL hyp (xr.1.length - 1) (xr.1 ++ yr.1, tensorW xr.2 yr.2) _ ρc cxy ptens st itens
  have stt := stateOK_rotKWL hyp (xr.1.length - 1) (xr.1 ++ yr.1, tensorW xr.2 yr.2) ρc cxy ptens st
  have key := inputsOK_capNodeWL (row := (rotKW segs e0 addr (xr.1.length - 1)
      (xr.1 ++ yr.1, tensorW xr.2 yr.2)).1.drop 2) (p' := (e, !b)) (ent := ent) hyp.wordsEmpty hyp.rdCap hyp.crCap
    hag.2.2.2 stt.2 it
  show ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U Rd
    Cr ρc (fuseNodesW segs e0 addr ent e b (r, a) (s, c)).2 (fuseNodesW segs e0 addr ent e b (r, a') (s, c')).2
  simp only [fuseNodesW]
  rw [rotKW_fst_congr segs e0 addr kx r a' a, rotKW_fst_congr segs e0 addr ky s c' c]
  convert key using 3
  exact rotKW_fst_congr segs e0 addr _ _ _ _

/-- **The cap of a loop keeps the pairs in order at the lifts** when the paired runs agree or carry a read entry
whose four reads cancel: the pair at the lift before the rotations of the loop, the capped pair at its lift `lam`. -/
theorem inPair_capLoopPairWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    (lam : List (ℕ × Bool) → H) (e : ℕ) (b : Bool) {rd : ℕ × Bool → List Bool}
    {x : List (ℕ × Bool) × (NodeWG R₀.signature R₀ × NodeWG R₀.signature R₀)} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest)
    (cx : CapsRead X ws letterCup addr x.1) (px : PermsL inProgram outP (mapSnd Prod.fst x).2.1)
    (hx : InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr Adm wv iv U
      pl segs addr Rd Cr (rotLiftBack T X ws addr ((mapSnd Prod.fst x).1.idxOf (e, b)) (mapSnd Prod.fst x).1
        (lam (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1)) x)
    (hag : CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd
      (lam (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1)
      (capLoopW segs e0 addr ent e b (mapSnd Prod.fst x)).1 (e, !b)
      (rotKW segs e0 addr ((mapSnd Prod.fst x).1.idxOf (e, b)) (mapSnd Prod.fst x)).2) :
    InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr Adm wv iv U pl
      segs addr Rd Cr (lam (capLoopPairW segs e0 addr ent e b x).1) (capLoopPairW segs e0 addr ent e b x) := by
  refine ⟨stateIn_capLoopWL hyp lam e b hadj cx px hx.1 hag, ?_⟩
  obtain ⟨r, a, a'⟩ := x
  obtain ⟨sx, ix⟩ := hx
  set k := r.idxOf (e, b) with hk
  set ρc := lam (capLoopW segs e0 addr ent e b (r, a)).1 with hρc
  have sx' := stateOK_rotKWL hyp k (r, a) ρc cx px sx
  have ix' := inputsOK_rotKWL hyp k (r, a) a' ρc cx px sx ix
  have key := inputsOK_capNodeWL (row := (rotKW segs e0 addr k (r, a)).1.drop 2) (p' := (e, !b)) (ent := ent)
    hyp.wordsEmpty hyp.rdCap hyp.crCap hag.2.2.2 sx'.2 ix'
  show ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U Rd
    Cr ρc (capLoopW segs e0 addr ent e b (r, a)).2 (capLoopW segs e0 addr ent e b (r, a')).2
  simp only [capLoopW]
  rw [rotKW_fst_congr segs e0 addr k r a' a]
  exact key

/-- **One step of the elimination keeps every pair in order at the lifts**: the pairs before the step at the lifts
pulled back from the lifts `lam` after it (`stepLiftBack` of the first run), the ports of the pairs distinct. -/
theorem inPair_elimStepPWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    (lam : List (ℕ × Bool) → H) {rd : ℕ × Bool → List Bool}
    (nodes : List (List (ℕ × Bool) × (NodeWG R₀.signature R₀ × NodeWG R₀.signature R₀)))
    (hnd : (nodes.flatMap Prod.fst).Nodup) (hcr : ∀ z ∈ nodes, CapsRead X ws letterCup addr z.1)
    (hpm : ∀ z ∈ nodes, PermsL inProgram outP (mapSnd Prod.fst z).2.1)
    (h : ∀ z ∈ nodes, InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr
      Adm wv iv U pl segs addr Rd Cr (stepLiftBack T X ws segs e0 addr ent lam (nodes.map (mapSnd Prod.fst)) z.1) z)
    (hag : AgreeStepL outP P mr Adm pl segs e0 addr ent cl rd lam (nodes.map (mapSnd Prod.fst))) :
    ∀ z ∈ elimStepPW segs e0 addr ent nodes,
      InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr Adm wv iv U pl
        segs addr Rd Cr (lam z.1) z := by
  unfold elimStepPW
  unfold AgreeStepL at hag
  unfold stepLiftBack at h
  rw [fuseSplit_mapSnd] at hag h
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · simp only [hf, Option.map_none] at hag h ⊢
    rw [capSplit_mapSnd] at hag h
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · simp only [hc, Option.map_none] at h
      exact h
    · simp only [hc, Option.map_some] at hag h ⊢
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hnd' : (x.1 ++ rest.flatMap Prod.fst).Nodup := by
        simpa [List.flatMap_cons] using hnd.perm (perm.flatMap_right Prod.fst)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · have hx := h x (perm.symm.subset List.mem_cons_self)
        simp only [↓reduceIte] at hx
        exact inPair_capLoopPairWL hyp lam p.1 p.2 hR' (hcr x (perm.symm.subset List.mem_cons_self))
          (hpm x (perm.symm.subset List.mem_cons_self)) hx hag
      · have hn' := h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
        simpa only [row_ne_of_nodup hnd' hp hz, ↓reduceIte] using hn'
  · simp only [hf, Option.map_some] at hag h ⊢
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hnd' : (x.1 ++ (y :: rest).flatMap Prod.fst).Nodup := by
      simpa [List.flatMap_cons] using hnd.perm (perm.flatMap_right Prod.fst)
    have hnd'' : (y.1 ++ rest.flatMap Prod.fst).Nodup := by
      rw [List.flatMap_cons] at hnd'
      exact (List.nodup_append.mp hnd').2.1
    have hyx : y.1 ≠ x.1 := row_ne_of_nodup hnd' hp List.mem_cons_self
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · have hx := h x (perm.symm.subset List.mem_cons_self)
      have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [↓reduceIte] at hx
      simp only [hyx, ↓reduceIte] at hy
      exact inPair_fusePairWL hyp lam p.1 p.2 hp hq (hcr x (perm.symm.subset List.mem_cons_self))
        (hcr y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hpm x (perm.symm.subset List.mem_cons_self))
        (hpm y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))) hx hy hag
    · have hn' := h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
      simpa only [row_ne_of_nodup hnd' hp (List.mem_cons_of_mem _ hz), row_ne_of_nodup hnd'' hq hz,
        ↓reduceIte] using hn'

/-- **The elimination keeps every pair in order at the lifts**: the pairs at the lifts of the elimination of the first
run (`elimLift`), every pair after the last step at the lift one, the ports of the pairs distinct and the permutations
of the words of the first run composing. -/
theorem inPair_eliminatePWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    {rd : ℕ × Bool → List Bool} :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeWG R₀.signature R₀ × NodeWG R₀.signature R₀))),
      (nodes.flatMap Prod.fst).Nodup → (∀ z ∈ nodes, CapsRead X ws letterCup addr z.1) →
      (∀ z ∈ nodes, PermsL inProgram outP (mapSnd Prod.fst z).2.1) →
      (∀ z ∈ nodes, InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr
        Adm wv iv U pl segs addr Rd Cr (elimLift T X ws segs e0 addr ent k (nodes.map (mapSnd Prod.fst)) z.1) z) →
      AgreeAllL T outP X ws P mr Adm pl segs e0 addr ent cl rd k (nodes.map (mapSnd Prod.fst)) →
      ∀ z ∈ eliminatePW segs e0 addr ent k nodes,
        InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr Adm wv iv U pl
          segs addr Rd Cr 1 z
  | 0, _, _, _, _, h, _ => h
  | k + 1, nodes, hnd, hc, hp, h, hag => by
      have e1 := elimStepPW_fst segs e0 addr ent nodes
      have hmem : ∀ z ∈ elimStepPW segs e0 addr ent nodes,
          mapSnd Prod.fst z ∈ elimStepW segs e0 addr ent (nodes.map (mapSnd Prod.fst)) := fun z hz => by
        rw [← e1]; exact List.mem_map_of_mem hz
      have hfst : ∀ n ∈ nodes.map (mapSnd Prod.fst), ∃ z ∈ nodes, n = mapSnd Prod.fst z := fun n hn => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hn
        exact ⟨z, hz, rfl⟩
      have hnd1 : ((nodes.map (mapSnd Prod.fst)).flatMap Prod.fst).Nodup := by rw [flatMap_mapSnd]; exact hnd
      have hnd' : ((elimStepPW segs e0 addr ent nodes).flatMap Prod.fst).Nodup := by
        rw [← flatMap_mapSnd (g := Prod.fst), e1]
        exact portsNodup_elimStepW _ hnd1
      have hc' : ∀ z ∈ elimStepPW segs e0 addr ent nodes, CapsRead X ws letterCup addr z.1 := fun z hz =>
        capsRead_elimStepW _ (fun n hn => by
          obtain ⟨z', hz', rfl⟩ := hfst n hn
          exact hc z' hz') _ (hmem z hz)
      have hp' : ∀ z ∈ elimStepPW segs e0 addr ent nodes, PermsL inProgram outP (mapSnd Prod.fst z).2.1 := fun z hz =>
        permsL_elimStepWL hyp _ (nodes.map (mapSnd Prod.fst))
          (fun n hn => by obtain ⟨z', hz', rfl⟩ := hfst n hn; exact hp z' hz')
          (fun n hn => by obtain ⟨z', hz', rfl⟩ := hfst n hn; exact (h z' hz').1) _ (hmem z hz)
      have step := inPair_elimStepPWL hyp (elimLift T X ws segs e0 addr ent k
        (elimStepW segs e0 addr ent (nodes.map (mapSnd Prod.fst)))) nodes hnd hc hp h hag.1
      rw [← e1] at step
      have hag2 := hag.2
      rw [← e1] at hag2
      exact inPair_eliminatePWL hyp k _ hnd' hc' hp' step hag2

/-- **The closure of pairs with empty rows in order at the lift one is in order for the inputs there.** -/
theorem inputs_closePWL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr) :
    ∀ nodes : List (List (ℕ × Bool) × (NodeWG R₀.signature R₀ × NodeWG R₀.signature R₀)), (∀ z ∈ nodes, z.1 = []) →
      (∀ z ∈ nodes, InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr
        Adm wv iv U pl segs addr Rd Cr 1 z) →
      ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U Rd Cr
        1 (closeNodesW e0 (nodes.map (mapSnd Prod.fst))) (closeNodesW e0 (nodes.map (mapSnd Prod.snd)))
  | [], _, _ => ⟨⟨rfl, rfl, rfl⟩, ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩,
      fun _ _ _ _ _ _ => trivial⟩
  | z :: rest, hr0, h => by
      have hr := inputs_closePWL hyp rest (fun n hn => hr0 n (List.mem_cons_of_mem _ hn))
        fun n hn => h n (List.mem_cons_of_mem _ hn)
      have sr := stateIn_closeNodesWL hyp (rest.map (mapSnd Prod.fst))
        (fun n hn => by
          obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hn
          exact hr0 z' (List.mem_cons_of_mem _ hz'))
        fun n hn => by
          obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hn
          exact (h z' (List.mem_cons_of_mem _ hz')).1
      have hrest : (rest.map (mapSnd Prod.fst)).flatMap Prod.fst = [] :=
        List.flatMap_eq_nil_iff.mpr fun n hn => by
          obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hn
          exact hr0 z' (List.mem_cons_of_mem _ hz')
      have hl : permLift (rowPermL outP addr ((rest.map (mapSnd Prod.fst)).flatMap Prod.fst)) (1 : H) = 1 := by
        rw [hrest]; simp [permLift, rowPermL]
      have hz := h z List.mem_cons_self
      exact inputsOK_tensorWL hyp.rdTensor hyp.crL hyp.crR hyp.admTensor (by rw [hl]; exact hz.1.2) sr.2
        (by rw [hl]; exact hz.2) hr

/-- **The inputs of the transports of the compiled state at the lift one** (Lemma 14.34): once
every row of the eliminated pairs is empty, from the pairs at the lifts of the elimination of the first run, at every
admissible value of the leaves and frames, every reading of its variables and every value of its frames at which its
carried positions hold, all at the lift one, the carried positions at the input of every transport of the closure of
the eliminated first run, at its oracle turn tuple, are the words of the closure of the eliminated second run. -/
theorem inputs_finalL (hyp : StepHypsL T code act inProgram outP X ws P mr Adm wv pl segs e0 addr cl Rd Cr)
    {rd : ℕ × Bool → List Bool} (k : ℕ)
    (nodes : List (List (ℕ × Bool) × (NodeWG R₀.signature R₀ × NodeWG R₀.signature R₀)))
    (hnd : (nodes.flatMap Prod.fst).Nodup) (hc : ∀ z ∈ nodes, CapsRead X ws letterCup addr z.1)
    (hp : ∀ z ∈ nodes, PermsL inProgram outP (mapSnd Prod.fst z).2.1)
    (h : ∀ z ∈ nodes, InPairL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF trLabel P mr
      Adm wv iv U pl segs addr Rd Cr (elimLift T X ws segs e0 addr ent k (nodes.map (mapSnd Prod.fst)) z.1) z)
    (hag : AgreeAllL T outP X ws P mr Adm pl segs e0 addr ent cl rd k (nodes.map (mapSnd Prod.fst)))
    (hrows : (eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst))).flatMap Prod.fst = [])
    (leaf fr : ℕ → mr.M) (y : List (Fin d))
    (hA : Adm 1 (closeNodesW e0 (eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst)))).1 leaf fr)
    (hR : Rd 1 leaf (closeNodesW e0 (eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst)))).1 y)
    (hC : ∀ e ∈ (closeNodesW e0 (eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst)))).2.2.2,
      Cr 1 (closeNodesW e0 (eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst)))).1 y e.2.1 e.2.2
        (e.1.eval leaf fr)) :
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel
      (fun j => U (nodeOL mr outP iv 1 leaf fr
        (closeNodesW e0 (eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.snd)))) j)) 1
      (closeNodesW e0 (eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst)))).1 y
      (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv 1 leaf fr
        (closeNodesW e0 (eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst)))))
        (closeNodesW e0 (eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst)))).1 0) 0 [] := by
  have hrows' : ∀ z ∈ eliminatePW segs e0 addr ent k nodes, z.1 = [] := fun z hz => by
    have hm : mapSnd Prod.fst z ∈ eliminateW segs e0 addr ent k (nodes.map (mapSnd Prod.fst)) := by
      rw [← eliminatePW_fst]; exact List.mem_map_of_mem hz
    exact List.flatMap_eq_nil_iff.mp hrows _ hm
  have key := inputs_closePWL hyp _ hrows' (inPair_eliminatePWL hyp k nodes hnd hc hp h hag)
  rw [eliminatePW_fst, eliminatePW_snd] at key
  exact key.2.2 leaf fr y hA hR hC

end PairsL

end SymPlGH.Record.Direct
