module

public import SymPlGH.Even.Direct.TerminalSegs
public import SymPlGH.Even.Direct.Replay.ReplayDecoRanks

/-!
# The ranks of the recipe segments at a terminal state

Lemma 14.35 (a stored segment has an address in the word program, an orientation, a direction and a
rank), Lemmas 14.23 and 14.34 (the tables continue the letters of their sources).

The members of the letters of an owner recipe are constant along the tables, so the segments of the letters of one
table piece (`Expr.TableLinked`: joined through the tables of the recipe) carry one member. The rank of the segment of a
letter names its table piece: it codes the first letter of the piece (`Expr.pieceRep`) above every rank of a ribbon
letter, in the residue the ribbon ranks never take (`rkTerminal`). So the ranks agree on the letters a table joins
(`rkTerminal_joins`), the piece is read back from the rank (`rankPiece_rkTerminal`), and no segment of a recipe word is
a segment of a port (`not_mem_portSegs_of_rank`): its member is the one the datum gives (`derivedMem_of_rank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

namespace Expr

variable (ws : WordProgram)

/-- **Two letters of one table piece** (for Lemma 9.14): joined through the tables of the recipe. -/
def TableLinked (r : SymPlGH.Record.Direct.Expr) : ℕ × ℕ → ℕ × ℕ → Prop :=
  Relation.EqvGen fun x y => ∃ c ∈ recipeTriples r, ∃ φ, (Expr.coupon c.1 c.2.1 c.2.2).Joins ws listOne tsrc x y φ

open Classical in
/-- The first letter of the table piece of a letter. -/
def pieceRep (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : ℕ × ℕ :=
  ((r.addresses.flatMap (posWord ws)).find? fun y => decide (TableLinked listOne tsrc ws r x y)).getD x

variable {listOne tsrc ws}

open Classical in
/-- **The first letter of a table piece is a function of the piece.** -/
theorem pieceRep_congr {r : SymPlGH.Record.Direct.Expr} {x x' : ℕ × ℕ}
    (hx : x ∈ r.addresses.flatMap (posWord ws)) (h : TableLinked listOne tsrc ws r x x') :
    pieceRep listOne tsrc ws r x = pieceRep listOne tsrc ws r x' := by
  have e : (fun y => decide (TableLinked listOne tsrc ws r x y)) =
      fun y => decide (TableLinked listOne tsrc ws r x' y) := by
    funext y
    exact decide_eq_decide.mpr ⟨fun h2 => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h2,
      fun h2 => Relation.EqvGen.trans _ _ _ h h2⟩
  unfold pieceRep
  rw [e]
  cases hf : (r.addresses.flatMap (posWord ws)).find? (fun y => decide (TableLinked listOne tsrc ws r x' y)) with
  | none =>
      have := List.find?_eq_none.mp hf x hx
      simp only [decide_eq_true_eq] at this
      exact absurd (Relation.EqvGen.symm _ _ h) this
  | some y => rfl

open Classical in
/-- **The first letter of a table piece lies in the piece.** -/
theorem pieceRep_spec {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} :
    TableLinked listOne tsrc ws r x (pieceRep listOne tsrc ws r x) := by
  unfold pieceRep
  cases h : (r.addresses.flatMap (posWord ws)).find? (fun y => decide (TableLinked listOne tsrc ws r x y)) with
  | none => exact Relation.EqvGen.refl x
  | some y => simpa using List.find?_some h

end Expr

/-! ## The ranks -/

/-- **The number of the letters of the ribbons of a state**, those of the ribbons in the decorated replay of every
datum. -/
def ribbonCount (p : MacroState) : ℕ :=
  ((p.1.2.1.map Prod.fst).map fun e => ((ribbonProgram p).occs (wrapperAddr p e)).length).sum

/-- **The rank of the letter `i` of the recipe word at `a`** (for Lemma 9.14): the code of the first
letter of its table piece,
of residue `ribbonCount p` above every rank of a ribbon letter. -/
def rkTerminal (p : MacroState) (a i : ℕ) : ℕ :=
  match addrOwner p a with
  | some v =>
      match v.1 with
      | .inr r => (ribbonCount p + 1) * (Nat.pair (Expr.pieceRep listOne tsrc p.1.1 r (a, i)).1
          (Expr.pieceRep listOne tsrc p.1.1 r (a, i)).2 + 1) + ribbonCount p
      | .inl _ => ribbonCount p
  | none => ribbonCount p

/-- The first letter of the table piece a rank codes. -/
def rankPiece (p : MacroState) (k : ℕ) : ℕ × ℕ := Nat.unpair (k / (ribbonCount p + 1) - 1)

variable {listOne tsrc}

/-- The terminal rank is congruent to the ribbon count. -/
theorem rkTerminal_mod (p : MacroState) (a i : ℕ) :
    rkTerminal listOne tsrc p a i % (ribbonCount p + 1) = ribbonCount p := by
  unfold rkTerminal
  split
  · split
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_self _)
    · exact Nat.mod_eq_of_lt (Nat.lt_succ_self _)
  · exact Nat.mod_eq_of_lt (Nat.lt_succ_self _)

/-- There is one ribbon letter per ribbon. -/
theorem length_ribbonLetters (dd : MacroState → RecipeDatum) (p : MacroState) :
    (ribbonLetters dd p).length = ribbonCount p := by
  unfold ribbonLetters ribbonCount
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp [ribbonLen, occs_compressDeco_wrapperAddr]

section Owners

variable {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **The rank of a letter of an owner recipe codes the first letter of its table piece.** -/
theorem rkTerminal_owner {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r)
    {x : ℕ × ℕ} (hx : x.1 ∈ r.addresses) :
    rkTerminal listOne tsrc p x.1 x.2 = (ribbonCount p + 1) * (Nat.pair (Expr.pieceRep listOne tsrc p.1.1 r x).1
      (Expr.pieceRep listOne tsrc p.1.1 r x).2 + 1) + ribbonCount p := by
  simp only [rkTerminal, addrOwner_eq hF.nodup hv hr hx, hr]

/-- **The first letter of a table piece is read back from the rank.** -/
theorem rankPiece_rkTerminal {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr}
    (hr : v.1 = .inr r) {x : ℕ × ℕ} (hx : x.1 ∈ r.addresses) :
    rankPiece p (rkTerminal listOne tsrc p x.1 x.2) = Expr.pieceRep listOne tsrc p.1.1 r x := by
  rw [rkTerminal_owner hF hv hr hx]
  unfold rankPiece
  have h : ((ribbonCount p + 1) * (Nat.pair (Expr.pieceRep listOne tsrc p.1.1 r x).1
      (Expr.pieceRep listOne tsrc p.1.1 r x).2 + 1) + ribbonCount p) / (ribbonCount p + 1) =
      Nat.pair (Expr.pieceRep listOne tsrc p.1.1 r x).1 (Expr.pieceRep listOne tsrc p.1.1 r x).2 + 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_self _), Nat.zero_add]
  rw [h, Nat.add_sub_cancel, Nat.unpair_pair]

/-- **The ranks agree on the letters a table joins** (the hypothesis `hrk` of the segment laws). -/
theorem rkTerminal_joins : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, ∀ x y φ,
    (Expr.coupon c.1 c.2.1 c.2.2).Joins p.1.1 listOne tsrc x y φ →
      rkTerminal listOne tsrc p x.1 x.2 = rkTerminal listOne tsrc p y.1 y.2 := by
  intro v hv r hr c hc x y φ hJ
  have hm := Expr.joins_mem p.1.1 listOne tsrc _ hJ
  have hsub : ∀ z ∈ (Expr.coupon c.1 c.2.1 c.2.2).addresses.flatMap (Expr.posWord p.1.1),
      z ∈ r.addresses.flatMap (Expr.posWord p.1.1) := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := List.mem_flatMap.mp hz
    obtain ⟨h1, h2⟩ := recipeTriples_addresses r c hc
    simp only [Expr.addresses, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact List.mem_flatMap.mpr ⟨_, h1, hza⟩
    · exact List.mem_flatMap.mpr ⟨_, h2, hza⟩
  have haddr : ∀ z ∈ r.addresses.flatMap (Expr.posWord p.1.1), z.1 ∈ r.addresses := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := List.mem_flatMap.mp hz
    rw [((Expr.mem_posWord p.1.1).mp hza).1]
    exact ha
  rw [rkTerminal_owner hF hv hr (haddr x (hsub x hm.1)), rkTerminal_owner hF hv hr (haddr y (hsub y hm.2)),
    Expr.pieceRep_congr (hsub x hm.1) (Relation.EqvGen.rel _ _ ⟨c, hc, φ, hJ⟩)]

end Owners

/-! ## The ranks of the ribbon letters -/

section Ribbons

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum)

/-- **The rank of a ribbon letter leaves its place among the ribbon letters modulo their number plus one.** -/
theorem ribbonRank_mod (p : MacroState) {x : ℕ × ℕ} (hx : x ∈ ribbonLetters dd p) :
    ribbonRank NT dd p x % ((ribbonLetters dd p).length + 1) = (ribbonLetters dd p).idxOf x := by
  unfold ribbonRank
  split
  · exact RelDepth.rank_mod _ _ _ hx
  · rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (List.idxOf_lt_length_of_mem hx))

/-- **A segment of the residue of the recipe ranks is no segment of a port.** -/
theorem not_mem_portSegs_of_rank (p : MacroState) (v : MacroVertex) {s : ℕ × Bool × Bool × ℕ}
    (hs : s.2.2.2 % (ribbonCount p + 1) = ribbonCount p) :
    s ∉ v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) := by
  intro hm
  obtain ⟨q, -, hsq⟩ := List.mem_flatMap.mp hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hsq
  obtain ⟨hrib, hil, -, -, hrank⟩ := portSegs_getElem? NT dd p q hi
  have hmem := runLetter_mem dd p hrib hil
  have h := ribbonRank_mod NT dd p hmem
  rw [← hrank, length_ribbonLetters, hs] at h
  have := List.idxOf_lt_length_of_mem hmem
  rw [length_ribbonLetters] at this
  omega

/-- **The member of a recipe segment relative to a node is the member the datum gives it.** -/
theorem derivedMem_of_rank (p : MacroState) (v : MacroVertex) {s : ℕ × Bool × Bool × ℕ}
    (hs : s.2.2.2 % (ribbonCount p + 1) = ribbonCount p) : derivedMem NT dd p v s = (dd p).mem v s := by
  unfold derivedMem
  simp only [not_mem_portSegs_of_rank NT dd p v hs, ↓reduceIte]

end Ribbons

end SymPlGH.Record.Direct
