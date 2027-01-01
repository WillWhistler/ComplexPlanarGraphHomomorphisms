module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripEnd

/-!
# The subterms read at the target of an expression and its cups and strips (Section 14.10, Lemma 14.47;
Lemma 14.37)

A subterm on the frontier of an expression (`TgtIn`) is reached through the second arms of composites and through
both arms of tensor products, with the right lift it is read at, the numbers of its first leaf, composite and
variable, and the place of its first target letter; it sits at a position (`TgtIn.posAtL`) and at a block of the
target (`TgtIn.tgtAt`). The offsets of the cups of an expression (`cupOffs`) and of its tables of a class
(`stripOffs`) are listed in the order of the leaves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Frontier

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] (ws : WordProgram)
  (outP : CExpr R₀.signature → H)

/-- **A subterm on the frontier of an expression read at `ρ`**: through the second arm of a composite and through
both arms of a tensor product, with its right lift, the numbers of its first leaf, composite and variable, and the
place of its first target letter. -/
inductive TgtIn : CExpr R₀.signature → H → CExpr R₀.signature → ℕ → ℕ → ℕ → H → ℕ → Prop
  | refl {c : CExpr R₀.signature} {ρ : H} : TgtIn c ρ c 0 0 0 ρ 0
  | compR {f g d : CExpr R₀.signature} {ρ : H} {o i vb : ℕ} {ρd : H} {p : ℕ} :
      TgtIn g ρ d o i vb ρd p → TgtIn (.comp f g) ρ d (leafCount f + o) (1 + nComp f + i) (nVars f + vb) ρd p
  | tens_l {f g d : CExpr R₀.signature} {ρ : H} {o i vb : ℕ} {ρd : H} {p : ℕ} :
      TgtIn f (permLift (outP g) ρ) d o i vb ρd p → TgtIn (.tensor f g) ρ d o i vb ρd p
  | tens_r {f g d : CExpr R₀.signature} {ρ : H} {o i vb : ℕ} {ρd : H} {p : ℕ} :
      TgtIn g ρ d o i vb ρd p →
        TgtIn (.tensor f g) ρ d (leafCount f + o) (nComp f + i) (nVars f + vb) ρd ((runTgt ws f 0).length + p)

variable {ws outP}

theorem TgtIn.posAtL {c : CExpr R₀.signature} {ρ : H} {d : CExpr R₀.signature} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws outP c ρ d o i vb ρd p) : PosAtL outP ρ c d o i vb ρd := by
  induction h with
  | refl => exact .refl
  | @compR f g d ρ o i vb ρd p _ ih =>
      have := PosAtL.trans (PosAtL.compR (outP := outP) (.refl (c := CExpr.comp f g) (ρ := ρ))) ih
      simpa [Nat.add_assoc] using this
  | @tens_l f g d ρ o i vb ρd p _ ih =>
      have := PosAtL.trans (PosAtL.tens_l (outP := outP) (.refl (c := CExpr.tensor f g) (ρ := ρ))) ih
      simpa using this
  | @tens_r f g d ρ o i vb ρd p _ ih =>
      have := PosAtL.trans (PosAtL.tens_r (outP := outP) (.refl (c := CExpr.tensor f g) (ρ := ρ))) ih
      simpa using this

theorem TgtIn.tgtAt {c : CExpr R₀.signature} {ρ : H} {d : CExpr R₀.signature} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws outP c ρ d o i vb ρd p) : TgtAt ws c d o p := by
  induction h with
  | refl => exact .refl
  | @compR f g d ρ o i vb ρd p _ ih =>
      have := TgtAt.trans (TgtAt.compR (ws := ws) (.refl (c := CExpr.comp f g))) ih
      simpa using this
  | @tens_l f g d ρ o i vb ρd p _ ih =>
      have := TgtAt.trans (TgtAt.tens_l (ws := ws) (.refl (c := CExpr.tensor f g))) ih
      simpa using this
  | @tens_r f g d ρ o i vb ρd p _ ih =>
      have := TgtAt.trans (TgtAt.tens_r (ws := ws) (.refl (c := CExpr.tensor f g))) ih
      simpa using this

theorem TgtIn.trans {c : CExpr R₀.signature} {ρ : H} {d : CExpr R₀.signature} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws outP c ρ d o i vb ρd p) {e : CExpr R₀.signature} {o' i' vb' : ℕ} {ρe : H} {p' : ℕ}
    (h' : TgtIn ws outP d ρd e o' i' vb' ρe p') : TgtIn ws outP c ρ e (o + o') (i + i') (vb + vb') ρe (p + p') := by
  induction h with
  | refl => simpa using h'
  | @compR f g d ρ o i vb ρd p _ ih =>
      have := TgtIn.compR (f := f) (ih h')
      simpa [Nat.add_assoc] using this
  | tens_l _ ih => exact .tens_l (ih h')
  | @tens_r f g d ρ o i vb ρd p _ ih =>
      have := TgtIn.tens_r (f := f) (ih h')
      simpa [Nat.add_assoc] using this

theorem TgtIn.nVars_le {c : CExpr R₀.signature} {ρ : H} {d : CExpr R₀.signature} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws outP c ρ d o i vb ρd p) : vb + nVars d ≤ nVars c := by
  induction h with
  | refl => simp
  | compR _ ih => rw [EvenProg.nVars_comp]; omega
  | tens_l _ ih => rw [EvenProg.nVars_tensor]; omega
  | tens_r _ ih => rw [EvenProg.nVars_tensor]; omega

end Frontier

section Offsets

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The offsets of the cups of an expression**, its leaves numbered from `o`. -/
def cupOffs (c : CExpr R₀.signature) (o : ℕ) : List ℕ :=
  (leavesFrom c o).filterMap fun e => match e.2 with
    | .cup _ => some e.1
    | _ => none

/-- **The offsets of the tables of an expression with a label of the class `stripL`**, its leaves numbered from `o`. -/
def stripOffs (stripL : ℕ → Bool) (c : CExpr R₀.signature) (o : ℕ) : List ℕ :=
  (leavesFrom c o).filterMap fun e => match e.2 with
    | .table l _ _ => if stripL l then some e.1 else none
    | _ => none

theorem filterMap_shift_leaves (P : CExpr R₀.signature → Bool) (c : CExpr R₀.signature) (o : ℕ) :
    ((leavesFrom c o).filterMap fun e => if P e.2 then some e.1 else none) =
      ((leavesFrom c 0).filterMap fun e => if P e.2 then some e.1 else none).map (· + o) := by
  rw [leavesFrom_offShift c 0 o, List.filterMap_map, List.map_filterMap]
  congr 1
  funext e
  simp only [Function.comp, Nat.sub_zero]
  split <;> simp [Nat.add_comm]

theorem cupOffs_eq (c : CExpr R₀.signature) (o : ℕ) :
    cupOffs c o = (leavesFrom c o).filterMap fun e =>
      if (match e.2 with | .cup _ => true | _ => false) then some e.1 else none := by
  unfold cupOffs
  congr 1
  funext e
  split <;> simp_all

theorem stripOffs_eq (stripL : ℕ → Bool) (c : CExpr R₀.signature) (o : ℕ) :
    stripOffs stripL c o = (leavesFrom c o).filterMap fun e =>
      if (match e.2 with | .table l _ _ => stripL l | _ => false) then some e.1 else none := by
  unfold stripOffs
  congr 1
  funext e
  split <;> simp_all

theorem cupOffs_shift (c : CExpr R₀.signature) (o : ℕ) : cupOffs c o = (cupOffs c 0).map (· + o) := by
  rw [cupOffs_eq, cupOffs_eq]
  exact filterMap_shift_leaves (fun d => match d with | .cup _ => true | _ => false) c o

theorem stripOffs_shift (stripL : ℕ → Bool) (c : CExpr R₀.signature) (o : ℕ) :
    stripOffs stripL c o = (stripOffs stripL c 0).map (· + o) := by
  rw [stripOffs_eq, stripOffs_eq]
  exact filterMap_shift_leaves (fun d => match d with | .table l _ _ => stripL l | _ => false) c o

theorem cupOffs_comp (f g : CExpr R₀.signature) (o : ℕ) :
    cupOffs (.comp f g) o = cupOffs f o ++ cupOffs g (o + leafCount f) := by
  simp [cupOffs, leavesFrom, List.filterMap_append]

theorem cupOffs_tensor (f g : CExpr R₀.signature) (o : ℕ) :
    cupOffs (.tensor f g) o = cupOffs f o ++ cupOffs g (o + leafCount f) := by
  simp [cupOffs, leavesFrom, List.filterMap_append]

theorem stripOffs_comp (stripL : ℕ → Bool) (f g : CExpr R₀.signature) (o : ℕ) :
    stripOffs stripL (.comp f g) o = stripOffs stripL f o ++ stripOffs stripL g (o + leafCount f) := by
  simp [stripOffs, leavesFrom, List.filterMap_append]

theorem stripOffs_tensor (stripL : ℕ → Bool) (f g : CExpr R₀.signature) (o : ℕ) :
    stripOffs stripL (.tensor f g) o = stripOffs stripL f o ++ stripOffs stripL g (o + leafCount f) := by
  simp [stripOffs, leavesFrom, List.filterMap_append]

variable (X : CompressedExpansion R₀.signature) (ws : WordProgram)

theorem length_runTgt_outLettersC : ∀ (c : CExpr R₀.signature) (o : ℕ),
    (runTgt ws c o).length = (outLettersC X ws c).length
  | .comp f g, o => by simp only [runTgt, outLettersC]; exact length_runTgt_outLettersC g _
  | .tensor f g, o => by
      simp only [runTgt, outLettersC, List.length_append, length_runTgt_outLettersC f, length_runTgt_outLettersC g]
  | .occ _, _ | .read _, _ | .select _, _ | .table _ _ _, _ | .identity _, _ | .cup _, _ | .cap _, _ => by
      simp [runTgt, outLettersC, lettersAt, WordNode.dualWord]

end Offsets

section Ranges

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] {ws : WordProgram}
  {outP : CExpr R₀.signature → H}

theorem TgtIn.leaf_le {c : CExpr R₀.signature} {ρ : H} {d : CExpr R₀.signature} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws outP c ρ d o i vb ρd p) : o + leafCount d ≤ leafCount c := by
  induction h with
  | refl => simp
  | compR _ ih => simp only [leafCount]; omega
  | tens_l _ ih => simp only [leafCount]; omega
  | tens_r _ ih => simp only [leafCount]; omega

theorem lt_of_mem_cupOffs {c : CExpr R₀.signature} {x : ℕ} (h : x ∈ cupOffs c 0) : x < leafCount c := by
  unfold cupOffs at h
  obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp h
  have := leavesFrom_fst_bounds c 0 he
  split at hx
  · cases hx; omega
  · cases hx

end Ranges

end SymPlGH.Paper.Section14Record
