module

public import SymPlGH.Even.Direct.TerminalOwnerValues
public import SymPlGH.Even.Direct.TerminalShapes

/-!
# The members of the recipe segments at a terminal state

See Section 9.

The values of the ends of an owner recipe are anchored at the target ends of its entering port letters by the frames of
their runs, by the unit at a reset read (the read of a label that no node starts, `resetPlace`), and by the unit at
every other anchor (`anchorValue`). The member of a segment of an owner recipe is the value of the first letter of the
table piece its rank codes (`terminalMem`), computed over the segments of the terminal datum with unit members
(`segsDatum`): the members do not change the segments of the recipe words, so the factors of the steps are those of
the datum (`ownerVal_congr`). So the dual of a segment carries its member (`dual_terminal`), every table carries the
members of its sources (`table_terminal`), and the segments at which an occurrence or a table starts a strand carry the
unit (`occFresh_terminal`, `tableFresh_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The factors depend on the segments of the recipe words only -/

section Congr

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  {segs segs' : ℕ → List (ℕ × Bool × Bool × ℕ)}

/-- The source multipliers depend only on the segments at the addresses. -/
theorem srcMult_congr : ∀ (r : Recipe) (offV k : ℕ), (∀ a ∈ r.addresses, segs (ra a) = segs' (ra a)) →
    srcMult NT ws ra cutsAt segs r offV k = srcMult NT ws ra cutsAt segs' r offV k
  | .coupon _ _ _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .comp f _, offV, k, h => srcMult_congr f offV k fun a ha => h a (List.mem_append_left _ ha)
  | .tensor f g, offV, k, h => by
      simp only [srcMult]
      rw [segSrc_congr ra f fun a ha => h a (List.mem_append_left _ ha),
        srcMult_congr f offV k fun a ha => h a (List.mem_append_left _ ha),
        srcMult_congr g _ _ fun a ha => h a (List.mem_append_right _ ha)]

variable (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The join factors depend only on the segments at the addresses. -/
theorem joinFactor_congr : ∀ (r : Recipe) (offV : ℕ) (e : (ℕ × ℕ) × Bool),
    (∀ a ∈ r.addresses, segs (ra a) = segs' (ra a)) →
    joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e =
      joinFactor NT ws ra cutsAt segs' ws0 listOne tsrc r offV e
  | .coupon _ _ _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .comp f g, offV, e, h => by
      have hf : ∀ a ∈ f.addresses, segs (ra a) = segs' (ra a) := fun a ha => h a (List.mem_append_left _ ha)
      have hg : ∀ a ∈ g.addresses, segs (ra a) = segs' (ra a) := fun a ha => h a (List.mem_append_right _ ha)
      simp only [joinFactor]
      rw [joinFactor_congr f offV e hf, joinFactor_congr g _ e hg, srcMult_congr NT ws ra cutsAt g _ _ hg,
        srcMult_congr NT ws ra cutsAt g _ ((Expr.srcEnds ws0 g).idxOf e) hg]
  | .tensor f g, offV, e, h => by
      have hf : ∀ a ∈ f.addresses, segs (ra a) = segs' (ra a) := fun a ha => h a (List.mem_append_left _ ha)
      have hg : ∀ a ∈ g.addresses, segs (ra a) = segs' (ra a) := fun a ha => h a (List.mem_append_right _ ha)
      simp only [joinFactor]
      rw [joinFactor_congr f offV e hf, joinFactor_congr g _ e hg]

end Congr

section Owner

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {segs segs' : ℕ → List (ℕ × Bool × Bool × ℕ)} {p : MacroState}

/-- **The values of an owner depend on the segments of its recipe words only.** -/
theorem ownerVal_congr (anchorVal : (ℕ × ℕ) × Bool → AccTerm) (v : MacroVertex) {r : Recipe}
    (h : ∀ a ∈ r.addresses, segs (ra a) = segs' (ra a)) :
    ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r =
      ownerVal listOne tsrc rail NT ws ra cutsAt segs' p anchorVal v r := by
  have hfac : ownerFac listOne tsrc NT ws ra cutsAt segs p r = ownerFac listOne tsrc NT ws ra cutsAt segs' p r := by
    funext u e
    unfold ownerFac
    rw [joinFactor_congr NT ws ra cutsAt p.1.1 listOne tsrc r 0 e h]
  unfold ownerVal
  rw [hfac]

end Owner

/-! ## The members -/

section Members

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (NT : NodeTables R.signature)

/-- The terminal segments with unit members: the segments the members of the terminal datum are computed over. -/
def segsDatum (p : MacroState) : RecipeDatum :=
  ⟨terminalSegs listOne tsrc (rkTerminal listOne tsrc p) p, fun _ _ => .one, circleCuts listOne tsrc rail p⟩

/-- **The reset reads of the ports of a node** (for Lemma 9.14), numbered over its ports: the runs holding the
letter of a representative start whose label no node starts (`ReplayDeco.resetFlags`). The labels the nodes start do
not depend on the members, so the segments of the datum with unit members give them. -/
def resetPlace (p : MacroState) (v : MacroVertex) (k : ℕ) : Bool :=
  ((v.2.flatMap ((derivedDeco NT fun _ => segsDatum listOne tsrc rail p).resetFlags NT p))[k]?).getD false

open Classical in
/-- **The anchor value of an end of an owner recipe** (Lemmas 14.34 and 14.35: an entering end reads the frame of its
run): at the target end of an entering port letter, the frame of its run, or the unit at a reset read (the read of a
label that no node starts); the unit at every other end. -/
def anchorValue (p : MacroState) (v : MacroVertex) (r : Recipe) (e : (ℕ × ℕ) × Bool) : AccTerm :=
  if e ∈ Expr.tgtEnds p.1.1 r ∧ Expr.endOut (ownerLab listOne tsrc p v) e = false then
    if resetPlace listOne tsrc rail NT p v ((Expr.tgtEnds p.1.1 r).idxOf e) then .one
    else .frame ((Expr.tgtEnds p.1.1 r).idxOf e)
  else .one

/-- **The member of a segment relative to an owner** (Lemma 14.34): the value of the first letter of the
table piece its rank codes. -/
def terminalMem (p : MacroState) (v : MacroVertex) (s : ℕ × Bool × Bool × ℕ) : AccTerm :=
  match v.1 with
  | .inl _ => .one
  | .inr r => ownerVal listOne tsrc rail NT
      (compressWords (derivedProg fun _ => segsDatum listOne tsrc rail p) wrapperAddr p)
      (derivedRa (fun _ => segsDatum listOne tsrc rail p) p) (derivedCutsAt (fun _ => segsDatum listOne tsrc rail p) p)
      (derivedSegs NT (fun _ => segsDatum listOne tsrc rail p) p) p
      (anchorValue listOne tsrc rail NT p v r) v r (rankPiece p s.2.2.2, false)

/-- **The recipe datum of a terminal state** (Section 12): the terminal segments, ranked by their table pieces,
with the terminal members. -/
def terminalDatum (p : MacroState) : RecipeDatum :=
  ⟨terminalSegs listOne tsrc (rkTerminal listOne tsrc p) p, terminalMem listOne tsrc rail NT p,
    circleCuts listOne tsrc rail p⟩

variable {listOne tsrc rail NT}

/-- The terminal member of an owner is its owner value. -/
theorem terminalMem_owner (p : MacroState) {v : MacroVertex} {r : Recipe} (hr : v.1 = .inr r)
    (s : ℕ × Bool × Bool × ℕ) :
    terminalMem listOne tsrc rail NT p v s =
      ownerVal listOne tsrc rail NT (compressWords (derivedProg fun _ => segsDatum listOne tsrc rail p) wrapperAddr p)
        (derivedRa (fun _ => segsDatum listOne tsrc rail p) p)
        (derivedCutsAt (fun _ => segsDatum listOne tsrc rail p) p)
      (derivedSegs NT (fun _ => segsDatum listOne tsrc rail p) p) p
        (anchorValue listOne tsrc rail NT p v r) v r (rankPiece p s.2.2.2, false) := by
  unfold terminalMem
  rw [hr]

/-- The members of a segment and of its dual are one. -/
theorem terminalMem_dual (p : MacroState) (v : MacroVertex) (s : ℕ × Bool × Bool × ℕ) :
    terminalMem listOne tsrc rail NT p v (s.1, !s.2.1, !s.2.2.1, s.2.2.2) = terminalMem listOne tsrc rail NT p v s :=
  rfl

/-- The members of two segments of one rank are one. -/
theorem terminalMem_rank (p : MacroState) (v : MacroVertex) {s s' : ℕ × Bool × Bool × ℕ} (h : s.2.2.2 = s'.2.2.2) :
    terminalMem listOne tsrc rail NT p v s = terminalMem listOne tsrc rail NT p v s' := by
  unfold terminalMem
  rw [h]

section Facts

variable {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- The segments of the recipe words of an owner in the decorated replay of the terminal datum. -/
theorem segsAt_terminal {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p a) =
      (Expr.posWord p.1.1 a).map fun x => ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
        (letterKey listOne tsrc p v r x).2.2, rkTerminal listOne tsrc p x.1 x.2) :=
  derivedSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
    (circleCuts listOne tsrc rail p) NT hv hr ha

/-- **The member of a segment of a recipe word of an owner is its terminal member.** -/
theorem memOf_terminal {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) {s : ℕ × Bool × Bool × ℕ}
    (hs : s ∈ (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p a)) (v' : MacroVertex) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v' s =
      terminalMem listOne tsrc rail NT p v' s := by
  rw [segsAt_terminal (rail := rail) hF hv hr ha] at hs
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
  exact derivedMem_of_rank NT _ p v' (rkTerminal_mod p x.1 x.2)

/-- **The members do not change the segments of the recipe words.** -/
theorem segs_segsDatum {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) :
    derivedSegs NT (fun _ => segsDatum listOne tsrc rail p) p (derivedRa (fun _ => segsDatum listOne tsrc rail p) p a) =
      (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p a) := by
  rw [segsAt_terminal (rail := rail) hF hv hr ha]
  exact derivedSegs_terminal hF (rkTerminal listOne tsrc p) (fun _ _ => .one) (circleCuts listOne tsrc rail p) NT
    hv hr ha

/-- **The members of the terminal datum are the values of the owner over the segments of the datum.** -/
theorem terminalMem_eq {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    (s : ℕ × Bool × Bool × ℕ) :
    terminalMem listOne tsrc rail NT p v s =
      ownerVal listOne tsrc rail NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) p
        (anchorValue listOne tsrc rail NT p v r) v r (rankPiece p s.2.2.2, false) := by
  rw [terminalMem_owner p hr]
  have h := ownerVal_congr (listOne := listOne) (tsrc := tsrc) (rail := rail) (NT := NT)
    (ws := compressWords (derivedProg fun _ => segsDatum listOne tsrc rail p) wrapperAddr p)
    (ra := derivedRa (fun _ => segsDatum listOne tsrc rail p) p)
    (cutsAt := derivedCutsAt (fun _ => segsDatum listOne tsrc rail p) p)
    (segs := derivedSegs NT (fun _ => segsDatum listOne tsrc rail p) p)
    (segs' := (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) (p := p)
    (anchorValue listOne tsrc rail NT p v r) v (r := r) fun a ha => segs_segsDatum (rail := rail) hF hv hr ha
  exact congrFun h _

omit hF in
/-- **The member of a segment of the residue of the recipe ranks is its terminal member.** -/
theorem memOf_rank (v : MacroVertex) {s : ℕ × Bool × Bool × ℕ} (hs : s.2.2.2 % (ribbonCount p + 1) = ribbonCount p) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s =
      terminalMem listOne tsrc rail NT p v s :=
  derivedMem_of_rank NT _ p v hs

omit hF in
/-- **Two segments of one rank of the residue of the recipe ranks carry one member.** -/
theorem memOf_eq_of_rank (v : MacroVertex) {s s' : ℕ × Bool × Bool × ℕ}
    (hs : s.2.2.2 % (ribbonCount p + 1) = ribbonCount p) (h : s.2.2.2 = s'.2.2.2) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s =
      (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s' := by
  rw [memOf_rank v hs, memOf_rank v (s := s') (h ▸ hs), terminalMem_rank p v h]

/-- The segments of a recipe word of an owner are of the residue of the recipe ranks. -/
theorem rank_of_mem_segsAt {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) {s : ℕ × Bool × Bool × ℕ}
    (hs : s ∈ (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p a)) :
    s.2.2.2 % (ribbonCount p + 1) = ribbonCount p := by
  rw [segsAt_terminal (rail := rail) hF hv hr ha] at hs
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
  exact rkTerminal_mod p x.1 x.2

omit hF in
/-- The segment of a letter of a word, at its place. -/
theorem getD_map_posWord {α : Type} (ws : WordProgram) (w : ℕ) (f : ℕ × ℕ → α) (d : α) {j : ℕ}
    (hj : j < (ws.word w).length) : ((Expr.posWord ws w).map f).getD j d = f (w, j) := by
  simp [List.getD_eq_getElem?_getD, Expr.posWord, hj]

/-- **A strand passing a read cap keeps its member** (`DecoDual`, Lemma 14.34): a segment and its dual carry one
member. -/
theorem dual_terminal : (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).DecoDual rail p := by
  intro v hv r hr
  have key : ∀ e : Recipe, (∀ a ∈ e.addresses, a ∈ r.addresses) →
      CapsDual ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) rail e := by
    intro e
    induction e with
    | coupon => intro _; trivial
    | identity => intro _; trivial
    | cup => intro _; trivial
    | cap w =>
        intro hsub i hi _ _ G _ leaf fr
        set S := (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w) with hS
        have hs : S.getD i (0, false, false, 0) ∈ S := by
          rw [List.getD_eq_getElem _ _ hi]
          exact List.getElem_mem hi
        have hrk := rank_of_mem_segsAt (rail := rail) hF hv hr (hsub w (by simp [Expr.addresses])) hs
        rw [memOf_rank v hrk, memOf_rank v (s := (_, !_, !_, _)) hrk, terminalMem_dual]
    | comp f g ihf ihg =>
        intro hsub
        exact ⟨ihf fun a ha => hsub a (List.mem_append_left _ ha), ihg fun a ha => hsub a (List.mem_append_right _ ha)⟩
    | tensor f g ihf ihg =>
        intro hsub
        exact ⟨ihf fun a ha => hsub a (List.mem_append_left _ ha), ihg fun a ha => hsub a (List.mem_append_right _ ha)⟩
  exact key r fun a ha => ha

/-- **The tables carry the members of their sources** (`DecoTable`, Lemma 14.34): a table joins every continued output
letter to its source, the ranks of the letters a table joins agree, and segments of one rank carry one member. -/
theorem table_terminal (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (hNT : NT.listOne = listOne)
    (htab : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      ∀ j < (p.1.1.word c.2.2).length, tableSrc c.1 ((chainSkeleton p).2 c.2.1) ((chainSkeleton p).2 c.2.2) j =
        tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j)
    (hrange : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      ∀ j < (p.1.1.word c.2.2).length, ∀ i,
        tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j = some i →
          i < (p.1.1.word c.2.1).length + (p.1.1.word c.2.2).length) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).DecoTable R NT tableSrc p := by
  intro v hv r hr
  have hra : ∀ a, (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p a = (chainSkeleton p).2 a :=
    fun a => by
      show (derivedChains p _).2 a = _
      rw [derivedChains_snd]
  have key : ∀ e : Recipe, (∀ c ∈ recipeTriples e, c ∈ recipeTriples r) →
      ReplayDeco.TablesSrc R NT tableSrc ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) e := by
    intro e
    induction e with
    | coupon l s t =>
        intro hsub hl j hj i hsrc G _ leaf fr
        have hc : (l, s, t) ∈ recipeTriples r := hsub _ (by simp [recipeTriples])
        obtain ⟨hs, ht⟩ := recipeTriples_addresses r _ hc
        have hl' : listOne l = true := hNT ▸ hl
        rw [segsAt_terminal (rail := rail) hF hv hr ht] at hj ⊢
        rw [segsAt_terminal (rail := rail) hF hv hr hs]
        simp only [List.length_map, Expr.length_posWord] at hj
        rw [hra, hra, htab v hv r hr _ hc hl' j hj] at hsrc
        have hi := hrange v hv r hr _ hc hl' j hj i hsrc
        have hi' : i < (p.1.1.word s).length + (p.1.1.word t).length := hi
        congr 1
        refine memOf_eq_of_rank v (by rw [getD_map_posWord _ _ _ _ hj]; exact rkTerminal_mod p t j) ?_
        rw [getD_map_posWord _ _ _ _ hj]
        by_cases his : i < (p.1.1.word s).length
        · rw [List.getD_append _ _ _ _ (by simpa [Expr.length_posWord] using his), getD_map_posWord _ _ _ _ his]
          exact rkTerminal_joins hF v hv r hr _ hc (t, j) (s, i) false
            ⟨hl', j, i, hj, hi, hsrc, rfl, by simp [his]⟩
        · rw [List.getD_append_right _ _ _ _ (by simp [Expr.length_posWord]; omega),
            getD_map_posWord _ _ _ _ (by simp only [List.length_map, Expr.length_posWord]; omega)]
          simp only [List.length_map, Expr.length_posWord]
          exact rkTerminal_joins hF v hv r hr _ hc (t, j) (t, i - (p.1.1.word s).length) true
            ⟨hl', j, i, hj, hi, hsrc, rfl, by simp [his]⟩
    | identity => intro _; trivial
    | cup => intro _; trivial
    | cap => intro _; trivial
    | comp f g ihf ihg =>
        intro hsub
        exact ⟨ihf fun c hc => hsub c (List.mem_append_left _ hc), ihg fun c hc => hsub c (List.mem_append_right _ hc)⟩
    | tensor f g ihf ihg =>
        intro hsub
        exact ⟨ihf fun c hc => hsub c (List.mem_append_left _ hc), ihg fun c hc => hsub c (List.mem_append_right _ hc)⟩
  exact key r fun c hc => hc

/-- **The value of the first letter of the table piece of a start of a strand is the unit**: the start is the anchor
of its strand, not at a target end. -/
theorem ownerVal_freeStart {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    (hOnce : r.TablesOnce p.1.1 listOne tsrc) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {x : ℕ × ℕ}
    (hx : x.1 = c.2.2) (hFS : Expr.FreeStart p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r x) (ws : WordProgram)
    (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) :
    AccSame (ownerVal listOne tsrc rail NT ws ra cutsAt segs p (anchorValue listOne tsrc rail NT p v r) v r
      (Expr.pieceRep listOne tsrc p.1.1 r x, false)) .one := by
  have hnc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x := not_ownerCut_of_coupon hF hv hr hc (Or.inr hx)
  obtain ⟨hjp, htgt, -, hout⟩ :=
    Expr.freeStart_props p.1.1 listOne tsrc (ownerLab listOne tsrc p v) (owner_nodup hF hv hr) hFS
  have hcf : Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (x, false) := by
    left
    simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte]
    exact hjp
  intro _ _ leaf fr
  rw [← (ownerVal_piece (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt) (segs := segs) hF hv hr hOnce
      (anchorValue listOne tsrc rail NT p v r) hnc Expr.pieceRep_spec false false) _ leaf fr,
    ownerVal_start hF hv hr hOnce _ hcf ⟨hnc, hout⟩]
  simp [anchorValue, htgt, AccTerm.eval]

/-- **An occurrence starts the strands of its leaving outputs** (`DecoOccFresh`, Lemma 14.34): their members are the
unit. -/
theorem occFresh_terminal (hNT : NT.listOne = listOne)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).DecoOccFresh R NT p := by
  intro v hv r hr c hc hl s hs G _ leaf fr
  have ht := (recipeTriples_addresses r c hc).2
  simp only [ReplayDeco.occStarts, List.mem_filter] at hs
  obtain ⟨hs, hdir⟩ := hs
  rw [memOf_terminal (rail := rail) hF hv hr ht hs v, terminalMem_eq hF hv hr]
  rw [segsAt_terminal (rail := rail) hF hv hr ht] at hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hx1, hx2⟩ := (Expr.mem_posWord p.1.1).mp hx
  have hl' : listOne c.1 = false := by rw [← hNT]; exact hl
  have hdir' : (Expr.labOf (ownerLab listOne tsrc p v) x).2.2 = true := by
    rw [← letterKey_dir p v r x]
    exact hdir
  have hFS : Expr.FreeStart p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r x :=
    ⟨c, hc, hx1, hx1 ▸ hx2, hdir', by simp [Expr.joinPartner, hl']⟩
  rw [rankPiece_rkTerminal hF hv hr (hx1 ▸ ht)]
  exact ownerVal_freeStart hF hv hr (hOnce v hv r hr) hc hx1 hFS _ _ _ _ _ leaf fr

/-- **A table starts the strands of its leaving outputs without a source** (`DecoTableFresh`, Lemma 14.34): their
members are the unit. -/
theorem tableFresh_terminal (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (hNT : NT.listOne = listOne)
    (htab : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      ∀ j < (p.1.1.word c.2.2).length, tableSrc c.1 ((chainSkeleton p).2 c.2.1) ((chainSkeleton p).2 c.2.2) j =
        tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).DecoTableFresh R NT tableSrc p := by
  intro v hv r hr c hc hl j hj G _ leaf fr
  have ht := (recipeTriples_addresses r c hc).2
  have hl' : listOne c.1 = true := by rw [← hNT]; exact hl
  have hra : ∀ a, (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p a = (chainSkeleton p).2 a :=
    fun a => by
      show (derivedChains p _).2 a = _
      rw [derivedChains_snd]
  simp only [ReplayDeco.tableStarts, List.mem_filter, List.mem_range, Bool.and_eq_true, Option.isNone_iff_eq_none]
    at hj
  obtain ⟨hjl, hnone, hdir⟩ := hj
  have hseg := segsAt_terminal (rail := rail) (NT := NT) hF hv hr ht
  rw [hseg, List.length_map, Expr.length_posWord] at hjl
  rw [hra, hra, htab v hv r hr c hc hl' j hjl] at hnone
  have hmem : (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).outSeg p c j ∈
      (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.2) := by
    unfold ReplayDeco.outSeg
    rw [hseg, getD_map_posWord _ _ _ _ hjl]
    exact List.mem_map.mpr ⟨(c.2.2, j), (Expr.mem_posWord p.1.1).mpr ⟨rfl, hjl⟩, rfl⟩
  rw [memOf_terminal (rail := rail) hF hv hr ht hmem v, terminalMem_eq hF hv hr]
  unfold ReplayDeco.outSeg at hdir ⊢
  rw [hseg, getD_map_posWord _ _ _ _ hjl] at hdir ⊢
  have hdir' : (Expr.labOf (ownerLab listOne tsrc p v) (c.2.2, j)).2.2 = true := by
    rw [← letterKey_dir p v r (c.2.2, j)]
    exact hdir
  have hFS : Expr.FreeStart p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r (c.2.2, j) :=
    ⟨c, hc, rfl, hjl, hdir', by simp [Expr.joinPartner, hl', hjl, hnone]⟩
  rw [rankPiece_rkTerminal hF hv hr (x := (c.2.2, j)) ht]
  exact ownerVal_freeStart hF hv hr (hOnce v hv r hr) hc rfl hFS _ _ _ _ _ leaf fr

end Facts

end Members

end SymPlGH.Record.Direct
