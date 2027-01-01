module

public import SymPlGH.Even.Direct.Replay.ReplayOracleCap

/-!
# The invariant through the elimination

Lemmas 14.23 and 14.34. The rotations, fusions and caps of loops of the
instrumented elimination keep states in order (`stateOK_rotKW`, `stateIn_fuseNodesW`, `stateIn_capLoopW`) when the
paired runs at every cap agree or start a strand at its read with a read entry (`CapAgreeE`). They keep the fit of the
oracle whether or not the paired runs agree, from the fits of the nodes and the letters of the runs alone
(`fitOK_fuseNodesW`, `fitOK_capLoopW`, `fitOK_final`).

Through a reading of the members (Lemma 14.24) the hypotheses of the steps are
`StepHypsR`, with those of the fit `FitHypsR`, the agreement at the caps is `CapAgreeEM`, and the invariant along the
elimination is `StateInR` (`stateIn_eliminateWR`, `stateIn_closeNodesWR`, `stateIn_finalR`, `fitOK_finalR`). The
one-datum statements are their instances (`stepHypsR_deco`, `fitHypsR_deco`, `stateIn_iff`, `agreeAllM_deco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Rows

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  {n : ℕ} {S : CouponSignature n}

/-- Iterated rotation rotates the row. -/
theorem rotKW_fst : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeWG S R), (rotKW segs e0 addr k s).1 = s.1.rotate k
  | 0, s => by simp [rotKW]
  | _ + 1, ([], c) => by simp [rotKW]
  | k + 1, (p :: row, c) => by
      rw [rotKW, rotKW_fst k, List.rotate_cons_succ]

/-- A rotated node has no inputs. -/
theorem inLen_rotNode (ws : WordProgram) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R.signature) :
    inLen ws (rotNode e0 addr p row c) = 0 := rfl

variable (rd : ℕ × Bool → List Bool) in
/-- **The paired runs agree at the cap, or the strand starts at its read** (Lemma 14.34): at every pair of
runs of the cap of the first two ports of a state, the two runs agree after the substitution at every value of the
leaves and of the frames in the group `G`, or the entering run of the pair is a read run of its port (`rd`); an
entering run free of frames at its end is a read run. -/
def CapAgreeRG (G : Type) [Group G] (p' : ℕ × Bool) (x : NodeWG S R) : Prop :=
  (x.2.1.headD []).length = ((x.2.1.drop 1).headD []).length ∧
  ∀ i < (x.2.1.headD []).length,
    ((∀ leaf fr : ℕ → G, (capF ent p' x ((x.2.1.headD []).getD i .one)).eval leaf fr =
      (capF ent p' x (((x.2.1.drop 1).headD []).reverse.getD i .one)).eval leaf fr) ∨
      (if (ent (p'.1, !p'.2)).getD i false then (rd (p'.1, !p'.2)).getD i false
        else (rd p').getD (((x.2.1.drop 1).headD []).length - 1 - i) false) = true) ∧
    (frameOf (if (ent (p'.1, !p'.2)).getD i false then (x.2.1.headD []).getD i .one
        else ((x.2.1.drop 1).headD []).reverse.getD i .one) = none →
      (if (ent (p'.1, !p'.2)).getD i false then (rd (p'.1, !p'.2)).getD i false
        else (rd p').getD (((x.2.1.drop 1).headD []).length - 1 - i) false) = true)

variable (rd : ℕ × Bool → List Bool) in
/-- **The paired runs agree at the cap, or the strand starts at its read**, the agreement in the slot permutations
(`CapAgreeRG` at `R.Perms`). -/
abbrev CapAgreeR (p' : ℕ × Bool) (x : NodeW R) : Prop := CapAgreeRG ent rd R.Perms p' x

end Rows

section Lift

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  {Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop}
  {Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop}

/-- The hypotheses of the steps of the invariant. -/
structure StepHyps (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
    (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop) : Prop where
  dual : ∀ g t, ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2
  letters : RunLetters X ws P D segs addr
  top : ∀ leaf c y, Rd leaf c y → topC code c y = c.rootListAt leaf 0
  rdRot : ∀ leaf p row c y, Rd leaf (rotNode e0 addr p row c) y → Rd leaf c (y.take (nVars c))
  crRot : ∀ p row c y j i h, Cr (rotNode e0 addr p row c) y j i h → Cr c (y.take (nVars c)) j i h
  rdCap : ∀ leaf p' row c y, Rd leaf (capNode e0 addr p' row c) y → Rd leaf c (y.take (nVars c))
  crCap : ∀ p' row c y j i h, Cr (capNode e0 addr p' row c) y j i h → Cr c (y.take (nVars c)) j i h
  crSlot : ∀ c y (tE tL : ℕ × ℕ × Bool) (i : ℕ) (gE gL : R.Perms) (uE uL : DecoLetter),
    Cr c y tE i gE → Cr c y tL i gL → (decoWordAt P tE.1 tE.2.2)[tE.2.1]? = some uE →
      (decoWordAt P tL.1 tL.2.2)[tL.2.1]? = some uL → ((D.selOf gE uE).2 : ℕ) = (D.selOf gL uL).2
  rdTensor : ∀ leaf f g y, Rd leaf (.tensor f g) y →
    Rd leaf f (y.take (nVars f)) ∧ Rd (fun i => leaf (i + nVars f)) g (y.drop (nVars f))
  crL : ∀ f g y j i h, i < nVars f → Cr (.tensor f g) y j i h → Cr f (y.take (nVars f)) j i h
  crR : ∀ f g y j i h, Cr (.tensor f g) y j (i + nVars f) h → Cr g (y.drop (nVars f)) j i h
  empty : portWordAt ws (e0, false) = []

variable {code laws X ws letterCup couponOut carries isStrip P D segs e0 addr ent}

variable (P segs ent) (rd : ℕ × Bool → List Bool) in
/-- **The paired runs at a cap agree, or start a strand at its read with a read entry** (Lemma 14.34). -/
def CapAgreeE (p' : ℕ × Bool) (x : NodeW R) : Prop := CapAgreeR ent rd p' x ∧ CapReads P segs ent p' x

variable {R₀ : RecordDatum L}

/-- The caps at the ports of a row stay read when the row is rotated. -/
theorem capsRead_rotKW (k : ℕ) (s : List (ℕ × Bool) × NodeWG R.signature R₀) (h : CapsRead X ws letterCup addr s.1) :
    CapsRead X ws letterCup addr (rotKW segs e0 addr k s).1 := fun q hq =>
  h q (List.mem_rotate.mp (by rwa [rotKW_fst] at hq))

/-- The ports of a fusion are ports of its two nodes. -/
theorem capsRead_fuseNodesW (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeWG R.signature R₀}
    (hx : CapsRead X ws letterCup addr x.1) (hy : CapsRead X ws letterCup addr y.1) :
    CapsRead X ws letterCup addr (fuseNodesW segs e0 addr ent e b x y).1 := fun q hq => by
  simp only [fuseNodesW, rotKW_fst] at hq
  rcases List.mem_append.mp (List.mem_rotate.mp (List.mem_of_mem_drop hq)) with h | h
  · exact hx q (List.mem_rotate.mp h)
  · exact hy q (List.mem_rotate.mp h)

/-- The ports of the cap of a loop are ports of its node. -/
theorem capsRead_capLoopW (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeWG R.signature R₀}
    (hx : CapsRead X ws letterCup addr x.1) :
    CapsRead X ws letterCup addr (capLoopW segs e0 addr ent e b x).1 := fun q hq => by
  simp only [capLoopW, rotKW_fst] at hq
  exact hx q (List.mem_rotate.mp (List.mem_of_mem_drop hq))

/-- **The caps at the ports stay read along a step of the elimination**: its rows keep ports of the rows before. -/
theorem capsRead_elimStepW (nodes : List (List (ℕ × Bool) × NodeWG R.signature R₀))
    (h : ∀ n ∈ nodes, CapsRead X ws letterCup addr n.1) :
    ∀ n ∈ elimStepW segs e0 addr ent nodes, CapsRead X ws letterCup addr n.1 := by
  unfold elimStepW
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · dsimp only
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · dsimp only
      obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact capsRead_capLoopW p.1 p.2 (h x (perm.symm.subset List.mem_cons_self))
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · dsimp only
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact capsRead_fuseNodesW p.1 p.2 (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- The row of a fusion before its cap: the two ends of the ribbon first. -/
theorem fuse_row {e : ℕ} {b : Bool} {rx ry : List (ℕ × Bool)} (hx : (e, b) ∈ rx) (hy : (e, !b) ∈ ry) :
    ((rx.rotate (rx.idxOf (e, b) + 1)) ++ ry.rotate (ry.idxOf (e, !b))).rotate
      ((rx.rotate (rx.idxOf (e, b) + 1)).length - 1) =
      (e, b) :: (e, !b) :: ((ry.drop (ry.idxOf (e, !b) + 1) ++ ry.take (ry.idxOf (e, !b))) ++
        (rx.drop (rx.idxOf (e, b) + 1) ++ rx.take (rx.idxOf (e, b)))) := by
  set Lx := rx.drop (rx.idxOf (e, b) + 1) ++ rx.take (rx.idxOf (e, b))
  have h1 : rx.rotate (rx.idxOf (e, b) + 1) = Lx ++ [(e, b)] := by
    rw [← List.rotate_rotate, rotate_idxOf hx]; simp [Lx]
  rw [h1, rotate_idxOf hy, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.append_assoc,
    List.rotate_append_length_eq]
  simp

variable (P segs e0 addr ent) (rd : ℕ × Bool → List Bool) in
/-- The paired runs at the cap of one step of the elimination agree, or start a strand at its read with a read
entry. -/
def AgreeStep (nodes : List (List (ℕ × Bool) × NodeW R)) : Prop :=
  match fuseSplit nodes with
  | some (p, x, y, _) =>
      CapAgreeE P segs ent rd (p.1, !p.2)
        (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
        ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
          tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2
            (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2)).2
  | none =>
      match capSplit nodes with
      | some (p, x, _) => CapAgreeE P segs ent rd (p.1, !p.2) (rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x).2
      | none => True

variable (P segs e0 addr ent) (rd : ℕ × Bool → List Bool) in
/-- The paired runs at the caps of the first `k` steps of the elimination agree, or start a strand at its read with a
read entry. -/
def AgreeAll : ℕ → List (List (ℕ × Bool) × NodeW R) → Prop
  | 0, _ => True
  | k + 1, nodes => AgreeStep P segs e0 addr ent rd nodes ∧ AgreeAll k (elimStepW segs e0 addr ent nodes)

variable (segs e0 addr ent) (rd : ℕ × Bool → List Bool) in
/-- The paired runs at the cap of one step of the elimination agree in the group `G` (the slot permutations by
default), or start a strand at its read. -/
def AgreeStepR (nodes : List (List (ℕ × Bool) × NodeW R)) (G : Type := R.Perms) [Group G] : Prop :=
  match fuseSplit nodes with
  | some (p, x, y, _) =>
      CapAgreeRG ent rd G (p.1, !p.2)
        (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
        ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
          tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2
            (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2)).2
  | none =>
      match capSplit nodes with
      | some (p, x, _) => CapAgreeRG ent rd G (p.1, !p.2) (rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x).2
      | none => True

variable (segs e0 addr ent) (rd : ℕ × Bool → List Bool) in
/-- The paired runs at the caps of the first `k` steps of the elimination agree in the group `G` (the slot
permutations by default), or start a strand at its read. -/
def AgreeAllR (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R)) (G : Type := R.Perms) [Group G] : Prop :=
  match k with
  | 0 => True
  | k + 1 => AgreeStepR segs e0 addr ent rd nodes G ∧ AgreeAllR k (elimStepW segs e0 addr ent nodes) G

/-- The oracle of a substituted state is the oracle of the state at the frame values the substitution evaluates
as. -/
theorem nodeO_substW {G : Type} [Group G] (f : AccTerm → AccTerm) (g : (ℕ → G) → ℕ → G)
    (hf : ∀ leaf fr c, (f c).eval leaf fr = c.eval leaf (g fr)) {n : ℕ} {S : CouponSignature n} (x : NodeWG S R)
    (leaf fr : ℕ → G) :
    nodeO leaf fr (substW f x) = nodeO leaf (g fr) x := by
  funext k
  simp only [nodeO, substW]
  rw [lookup_map_snd]
  cases x.2.2.1.lookup k with
  | none => rfl
  | some σ =>
      simp only [Option.map_some, Option.getD_some, decoSel_map_map]
      congr 1
      funext c
      exact hf leaf fr c

end Lift

/-! ## The invariant through the elimination, through a reading of the members -/

section LiftReading

variable {R₀ RT : RecordDatum L} {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (laws : RT.Laws) (X : CompressedExpansion RT.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : CExpr RT.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop) (wv : CExpr RT.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  (cl : ℕ × ℕ × Bool → mr.M → mr.Lift)
  (Rd : (ℕ → mr.M) → CExpr RT.signature → List (Fin d) → Prop)
  (Cr : CExpr RT.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **The hypotheses of the fit along the elimination through a reading**: the letters of the runs, the lifts of the
ports, the readers of the read cups and read caps, the readers reading the empty word as empty, and admissibility
passing to the parts of rotations and tensor products; admissibility through the caps is a condition of each cap
(`AdmCapStep`). -/
structure FitHypsR : Prop where
  letters : RunLettersR X ws P mr pl segs addr
  ports : PortLiftsR P mr pl segs
  words : WordLiftsR P mr wv pl addr
  wordsEmpty : ∀ J, wv J (.lit []) = []
  admRot : ∀ p row c leaf fr, Adm (rotNode e0 addr p row c) leaf fr → Adm c leaf fr
  admTensor : ∀ f g leaf fr, Adm (.tensor f g) leaf fr → Adm f leaf fr ∧ Adm g (fun i => leaf (i + nVars f)) fr

/-- **The hypotheses of the steps of the invariant through a reading** (as `StepHyps`): the hypotheses of the fit,
the dual law and the dual step law of the reading, the top label as a label among the members, the readings of the
variables and the carried positions passing to the parts, the read pairs carried at the carried lifts `cl`
(`CarriedPairsR`), and the empty word. -/
structure StepHypsR : Prop extends FitHypsR X ws P mr Adm wv pl segs e0 addr where
  dual : mr.DualLaw
  stepDual : mr.StepDual
  top : ∀ leaf c y, Rd leaf c y → mr.ι (topC code c y) = c.rootListAt leaf 0
  rdRot : ∀ leaf p row c y, Rd leaf (rotNode e0 addr p row c) y → Rd leaf c (y.take (nVars c))
  crRot : ∀ p row c y j i h, Cr (rotNode e0 addr p row c) y j i h → Cr c (y.take (nVars c)) j i h
  rdCap : ∀ leaf p' row c y, Rd leaf (capNode e0 addr p' row c) y → Rd leaf c (y.take (nVars c))
  crCap : ∀ p' row c y j i h, Cr (capNode e0 addr p' row c) y j i h → Cr c (y.take (nVars c)) j i h
  crSlot : CarriedPairsR P mr Cr cl
  rdTensor : ∀ leaf f g y, Rd leaf (.tensor f g) y →
    Rd leaf f (y.take (nVars f)) ∧ Rd (fun i => leaf (i + nVars f)) g (y.drop (nVars f))
  crL : ∀ f g y j i h, i < nVars f → Cr (.tensor f g) y j i h → Cr f (y.take (nVars f)) j i h
  crR : ∀ f g y j i h, Cr (.tensor f g) y j (i + nVars f) h → Cr g (y.drop (nVars f)) j i h
  empty : portWordAt ws (e0, false) = []

variable {code hr laws X ws letterCup couponOut carries isStrip P mr Adm wv pl segs e0 addr ent cl Rd Cr}

/-- Lengths matching the segments give the lengths of the first two member lists. -/
theorem lengths_of_forall₂ {q q' : ℕ × Bool} {row : List (ℕ × Bool)} {mss : List (List AccTerm)}
    (h : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) (q :: q' :: row) mss) :
    (mss.headD []).length = (segs q.1).length ∧ ((mss.drop 1).headD []).length = (segs q'.1).length := by
  obtain ⟨ms0, t, hm0, ht, rfl⟩ := List.forall₂_cons_left_iff.mp h
  obtain ⟨ms1, rest, hm1, -, rfl⟩ := List.forall₂_cons_left_iff.mp ht
  exact ⟨hm0, hm1⟩

/-! ### The fit along the elimination through a reading -/

section FitReading

variable (e0 ent)

end FitReading

end LiftReading

/-! ## The invariant through the elimination at one datum -/

section LiftInstance

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  {Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop}
  {Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop}

variable {code laws X ws letterCup couponOut carries isStrip P D segs e0 addr ent}

section Fit

variable (e0 ent)

end Fit

end LiftInstance

end SymPlGH.Record.Direct
