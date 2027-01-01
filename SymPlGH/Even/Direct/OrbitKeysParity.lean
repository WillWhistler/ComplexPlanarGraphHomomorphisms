module

public import SymPlGH.Even.Direct.OrbitKeysCut

/-!
# The keys of the letters read along the orbits

Lemma 14.34 (each segment references a ribbon
interval forward or in reversed dual order, or starts a fresh letter; the start of a strand is read at its first port,
or at its first letter) and Lemma 14.34 (joined letters are equal or dual).

A colouring of the ends reversed by every partner, read against the kind of a state, is kept by every step of the
doubled ends that follows a partner and changes at every missing partner (`colour_iterate`): along an orbit it changes
by the parity of the missing partners met (`missParity`). The direction of an end, whether the strand leaves its letter
there, is such a colouring for the partners of a typed recipe cut at any letters (`endOut_cutPartner`), and on a strand
the orientation of a letter against its direction is constant (`orient_dir_linked`). So from the first end of a letter
of the first kind to the first end of another, the orientations differ by the parity of the missing partners met
(`orient_iterate`).

In the extended recipe of an owner, read from the least state of the orbit of a letter, the key of the letter
(`letterKey`) is the key of the least letter of its strand (`srcKey`: the segment of its first port, or the copy of its
first letter) in the orientation flipped by that parity (`letterKey_orbit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct

/-! ## The parity of the missing partners -/

section Parity

variable {α : Type} (P : Bool → α → Option α)

/-- **The parity of the missing partners** met by the first `n` steps of the doubled ends from a state. -/
def missParity (s : α × Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xor (missParity s n) (P ((endStep P)^[n] s).2 ((endStep P)^[n] s).1).isNone

variable {P}

/-- **A colouring of the ends reversed by every partner, read against the kind, changes exactly at the missing
partners.** -/
theorem colour_iterate (c : α → Bool) (hc : ∀ u x y, P u x = some y → c y = !c x) (s : α × Bool) :
    ∀ n, xor (c ((endStep P)^[n] s).1) ((endStep P)^[n] s).2 = xor (xor (c s.1) s.2) (missParity P s n)
  | 0 => by simp [missParity]
  | n + 1 => by
      rw [Function.iterate_succ_apply', missParity, ← Bool.xor_assoc, ← colour_iterate c hc s n]
      generalize (endStep P)^[n] s = t
      cases hP : P t.2 t.1 with
      | none =>
          simp only [endStep, hP, Option.getD_none, Option.isNone_none]
          cases c t.1 <;> cases t.2 <;> rfl
      | some y =>
          simp only [endStep, hP, Option.getD_some, Option.isNone_some, hc _ _ _ hP]
          cases c t.1 <;> cases t.2 <;> rfl

end Parity

/-! ## The orientation along an orbit -/

section Labels

variable {W : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop}
  {R : SymPlGH.Record.Direct.Expr} {lab : ℕ → List LabelSeg}

/-- **The direction of an end is reversed by the partners cut at any letters** of a recipe typed by labels and on
words, with tables continuing their letters. -/
theorem endOut_cutPartner (hL : R.LabelTyped lab W listOne tsrc) (hT : R.Typed W)
    (hC : Expr.TablesContinue W listOne tsrc R) :
    ∀ u e e', Expr.cutPartner W listOne tsrc Cut R u e = some e' → Expr.endOut lab e' = !Expr.endOut lab e
  | false, _, _, h => Expr.joinPartner_out W listOne tsrc lab hL hT hC (by simpa [Expr.cutPartner] using h)
  | true, e, e', h => by
      simp only [Expr.cutPartner, ↓reduceIte] at h
      split_ifs at h
      simp only [Option.some.injEq] at h
      subst h
      unfold Expr.endOut
      cases (Expr.labOf lab e.1).2.2 <;> cases e.2 <;> rfl

/-- **On a strand the orientation of a letter against its direction is constant.** -/
theorem orient_dir_linked (hL : R.LabelTyped lab W listOne tsrc) (hT : R.Typed W)
    (hC : Expr.TablesContinue W listOne tsrc R) {x y : ℕ × ℕ} (h : Expr.Linked W listOne tsrc R x y) :
    xor (Expr.labOf lab x).2.1 (Expr.labOf lab x).2.2 = xor (Expr.labOf lab y).2.1 (Expr.labOf lab y).2.2 := by
  obtain ⟨φ, h1, -⟩ := Expr.labLetter_of_linked W listOne tsrc lab hL hT hC h
  rw [h1]
  cases φ
  · rfl
  · simp only [LabelSeg.flip, LabelSeg.dual, ↓reduceIte]
    cases (Expr.labOf lab y).2.1 <;> cases (Expr.labOf lab y).2.2 <;> rfl

/-- **The orientations along an orbit**: from the first end of a letter, of the first kind, the step reaching the first
end of a letter of its strand, of the first kind, changes the orientation by the parity of the missing partners met. -/
theorem orient_iterate (hL : R.LabelTyped lab W listOne tsrc) (hT : R.Typed W)
    (hC : Expr.TablesContinue W listOne tsrc R) {y x : ℕ × ℕ} {n : ℕ}
    (hn : (endStep (Expr.cutPartner W listOne tsrc Cut R))^[n] ((y, false), false) = ((x, false), false))
    (hl : Expr.Linked W listOne tsrc R y x) :
    (Expr.labOf lab x).2.1 =
      xor (Expr.labOf lab y).2.1 (missParity (Expr.cutPartner W listOne tsrc Cut R) ((y, false), false) n) := by
  have hcol := colour_iterate (P := Expr.cutPartner W listOne tsrc Cut R) (Expr.endOut lab)
    (endOut_cutPartner hL hT hC) ((y, false), false) n
  rw [hn] at hcol
  have ho := orient_dir_linked hL hT hC hl
  simp only [Expr.endOut] at hcol
  revert hcol ho
  generalize (Expr.labOf lab x).2.1 = ox
  generalize (Expr.labOf lab x).2.2 = dx
  generalize (Expr.labOf lab y).2.1 = oy
  generalize (Expr.labOf lab y).2.2 = dy
  generalize missParity (Expr.cutPartner W listOne tsrc Cut R) ((y, false), false) n = q
  decide +revert

end Labels

/-! ## The keys -/

/-- **The key the least letter of a strand gives** (Lemma 14.34): the node and the orientation of the segment of its
first port, or the copy of its first letter in the written recipe words. -/
def srcKey (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) (v : MacroVertex)
    (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : ℕ × Bool :=
  match portIndex listOne tsrc p.1.1 r x with
  | some k => (((portSegsZero p v).getD k (0, false, false, 0)).1, ((portSegsZero p v).getD k (0, false, false, 0)).2.1)
  | none => (chainOccs p (strandRep listOne tsrc p.1.1 r x).1).getD (strandRep listOne tsrc p.1.1 r x).2 (0, false)

section Keys

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop} {p : MacroState}
  {v : MacroVertex} {r : SymPlGH.Record.Direct.Expr}

/-- **The key of a letter of an owner read along its orbit** (Lemma 14.34): in the extended recipe cut at any letters,
`n` steps from the least state of the orbit of a letter reaching its first end of the first kind, the node and the
orientation of the key of the letter are those of the key of the least letter, the orientation flipped by the parity
of the missing partners met. -/
theorem letterKey_orbit (hF : SegFacts listOne tsrc p) (hv : v ∈ p.1.2.2) (hr : v.1 = .inr r)
    (h : AddrsIn p.1.1 r) (hct : r.CircleTyped p.1.1 listOne tsrc) {x : ℕ × ℕ} (hx : x ∈ Expr.positions p.1.1 r)
    {n : ℕ} (hn : (endStep (Expr.cutPartner (extWords p.1.1 r) listOne tsrc Cut (extRecipe p.1.1 r)))^[n]
      ((leastLetter listOne tsrc p.1.1 r x, false), false) = ((x, false), false)) :
    ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1) =
      ((srcKey listOne tsrc p v r x).1, xor (srcKey listOne tsrc p v r x).2
        (missParity (Expr.cutPartner (extWords p.1.1 r) listOne tsrc Cut (extRecipe p.1.1 r))
          ((leastLetter listOne tsrc p.1.1 r x, false), false) n)) := by
  obtain ⟨hL0, -, hT0⟩ := ownerLab_spec hF hv hr
  set lab0 := ownerLab listOne tsrc p v with hlab0
  set q := missParity (Expr.cutPartner (extWords p.1.1 r) listOne tsrc Cut (extRecipe p.1.1 r))
    ((leastLetter listOne tsrc p.1.1 r x, false), false) n with hq
  have hR := circleTyped_extRecipe h hct
  have hLE := labelTyped_extRecipe h hL0
  have hlink := Relation.EqvGen.symm _ _ (linked_leastLetter (listOne := listOne) (tsrc := tsrc) h hx)
  have hor := orient_iterate hLE hR.typed hR.tables hn hlink
  rw [← hq] at hor
  have hxa : x.1 < p.1.1.length := h _ (Expr.addr_of_mem_positions _ hx)
  have hlx : Expr.labOf (extLab p.1.1 r lab0) x = Expr.labOf lab0 x := by
    unfold Expr.labOf
    rw [extLab_of_lt hxa]
  rw [hlx] at hor
  unfold letterKey srcKey
  unfold leastLetter at hor
  cases hp : portIndex listOne tsrc p.1.1 r x with
  | some k =>
      rw [hp] at hor
      simp only [Prod.mk.injEq, true_and]
      rw [hor]
      congr 1
      -- the label of the letter of the cup at a port is the label of the port
      have e0 : extLab p.1.1 r lab0 (tgtAddr p.1.1 r) = r.lblTgt lab0 := by simp [extLab]
      unfold Expr.labOf
      rw [e0, hT0, portLabels_eq_portSegsZero hF.wf hv, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getD_eq_getElem?_getD]
      cases (portSegsZero p v)[k]? <;> rfl
  | none =>
      rw [hp] at hor
      have hya : (strandRep listOne tsrc p.1.1 r x).1 < p.1.1.length :=
        h _ (Expr.addr_of_mem_positions _ (strandRep_spec hx).1)
      have hly : Expr.labOf (extLab p.1.1 r lab0) (strandRep listOne tsrc p.1.1 r x) =
          Expr.labOf lab0 (strandRep listOne tsrc p.1.1 r x) := by
        unfold Expr.labOf
        rw [extLab_of_lt hya]
      rw [hly] at hor
      simp only [Prod.mk.injEq, true_and]
      rw [hor]
      cases q <;> cases (Expr.labOf lab0 (strandRep listOne tsrc p.1.1 r x)).2.1 <;> simp

end Keys

end SymPlGH.Record.Direct.OrbitKeys
