module

public import SymPlGH.Paper.Section14RecordPlusRunsFlow

/-!
# The balance of the letters of a run (Lemma 14.40, (R1))

Every letter that an expression reads at its source or its target is weighed: a weight `wt` of the letters of the
datum, counted when the letter of the expression lies in a set `C` of letters closed under the joins (`slotSum`). For a
weight that changes its sign at the dual letter, every identity, bend and crossing of the expansion reads as much at
its target as at its source, a composite cancels the target of its first arm against the source of its second, and
what is left of the expansion with markers is carried by the ends of the runs (`tagEnds`): a marker of a leg carries the
weight of its letter, with the sign `-` at a source leg, and a selection the weight of the letter that it reads
(`flow_balance`, over the expansion with identities at the legs, which has the words of the datum).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner
open Classical

/-! ## Sums over the letters -/

section Sums

variable {n : ℕ} (C : ℕ × ℕ → Prop) (wt : Fin n → ℤ)

/-- **The weight of the letters of a list in `C`**, each with the letter of the datum at its place in `W`. -/
def slotSum (L : List ((ℕ × ℕ) × Bool)) (W : List (Fin n)) : ℤ :=
  ((L.zip W).map fun p => if C p.1.1 then wt p.2 else 0).sum

/-- **The values of a list of ends in `C`.** -/
def endSum (L : List ((ℕ × ℕ) × ℤ)) : ℤ := (L.map fun p => if C p.1 then p.2 else 0).sum

variable {C wt}

@[simp] theorem slotSum_nil_left (W : List (Fin n)) : slotSum C wt [] W = 0 := by simp [slotSum]
@[simp] theorem slotSum_nil_right (L : List ((ℕ × ℕ) × Bool)) : slotSum C wt L [] = 0 := by simp [slotSum]

theorem slotSum_cons (x : (ℕ × ℕ) × Bool) (L : List ((ℕ × ℕ) × Bool)) (w : Fin n) (W : List (Fin n)) :
    slotSum C wt (x :: L) (w :: W) = (if C x.1 then wt w else 0) + slotSum C wt L W := by
  simp [slotSum]

theorem slotSum_append {L₁ L₂ : List ((ℕ × ℕ) × Bool)} {W₁ W₂ : List (Fin n)} (h : L₁.length = W₁.length) :
    slotSum C wt (L₁ ++ L₂) (W₁ ++ W₂) = slotSum C wt L₁ W₁ + slotSum C wt L₂ W₂ := by
  simp [slotSum, List.zip_append h]

theorem slotSum_reverse : ∀ {L : List ((ℕ × ℕ) × Bool)} {W : List (Fin n)}, L.length = W.length →
    slotSum C wt L.reverse W.reverse = slotSum C wt L W
  | [], W, h => by simp [List.eq_nil_of_length_eq_zero h.symm]
  | x :: L, [], h => by simp at h
  | x :: L, w :: W, h => by
      simp only [List.reverse_cons]
      rw [slotSum_append (by simpa using h), slotSum_reverse (by simpa using h), slotSum_cons]
      simp [slotSum]
      ring

theorem slotSum_congr : ∀ {L L' : List ((ℕ × ℕ) × Bool)} (W : List (Fin n)), L.length = L'.length →
    (∀ k (hk : k < L.length) (hk' : k < L'.length), (C (L[k]).1 ↔ C (L'[k]).1)) →
    slotSum C wt L W = slotSum C wt L' W
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | x :: L, x' :: L', [], _, _ => by simp
  | x :: L, x' :: L', w :: W, h, hc => by
      rw [slotSum_cons, slotSum_cons, slotSum_congr W (by simpa using h)
        (fun k hk hk' => hc (k + 1) (by simpa using hk) (by simpa using hk'))]
      have := hc 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at this
      by_cases hx : C x.1
      · rw [if_pos hx, if_pos (this.mp hx)]
      · rw [if_neg hx, if_neg (fun h' => hx (this.mpr h'))]

theorem slotSum_neg : ∀ (L : List ((ℕ × ℕ) × Bool)) {W W' : List (Fin n)}, W.length = W'.length →
    (∀ k (hk : k < W.length) (hk' : k < W'.length), wt W'[k] = -wt W[k]) →
    slotSum C wt L W' = -slotSum C wt L W
  | [], _, _, _, _ => by simp
  | _ :: _, [], [], _, _ => by simp
  | _ :: _, [], _ :: _, h, _ => by simp at h
  | _ :: _, _ :: _, [], h, _ => by simp at h
  | x :: L, w :: W, w' :: W', h, hc => by
      rw [slotSum_cons, slotSum_cons, slotSum_neg L (by simpa using h)
        (fun k hk hk' => hc (k + 1) (by simpa using hk) (by simpa using hk'))]
      have := hc 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at this
      split_ifs <;> simp [this] <;> ring

@[simp] theorem endSum_nil : endSum C ([] : List ((ℕ × ℕ) × ℤ)) = 0 := rfl

theorem endSum_cons (x : (ℕ × ℕ) × ℤ) (L : List ((ℕ × ℕ) × ℤ)) :
    endSum C (x :: L) = (if C x.1 then x.2 else 0) + endSum C L := by simp [endSum]

theorem endSum_append (L₁ L₂ : List ((ℕ × ℕ) × ℤ)) : endSum C (L₁ ++ L₂) = endSum C L₁ + endSum C L₂ := by
  simp [endSum]

end Sums

/-! ## The words of the expansion with identities at the legs -/

section Typed

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}

theorem typed_comp_inv {f g : CExpr S} {u w : List (Fin n)} (h : CExpr.Typed X ws (.comp f g) u w) :
    ∃ v, CExpr.Typed X ws f u v ∧ CExpr.Typed X ws g v w := by
  obtain ⟨E, ps, h⟩ := h
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u' v e pf v' w' e' pg hf hg
    split_ifs at h with hv
    subst hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, -⟩ := h
    cases h1
    exact ⟨v', ⟨e, pf, hf⟩, ⟨e', pg, hg⟩⟩
  · cases h

theorem typed_tensor_inv {f g : CExpr S} {u v : List (Fin n)} (h : CExpr.Typed X ws (.tensor f g) u v) :
    ∃ u₁ u₂ v₁ v₂, u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ ∧ CExpr.Typed X ws f u₁ v₁ ∧ CExpr.Typed X ws g u₂ v₂ := by
  obtain ⟨E, ps, h⟩ := h
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u₁ v₁ e pf u₂ v₂ e' pg hf hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, -⟩ := h
    cases h1
    exact ⟨u₁, u₂, v₁, v₂, rfl, rfl, ⟨e, pf, hf⟩, ⟨e', pg, hg⟩⟩
  · cases h

theorem typed_identity_inv {p : ℕ × Bool} {u v : List (Fin n)} (h : CExpr.Typed X ws (.identity p) u v) :
    u = portW X ws p ∧ v = portW X ws p := by
  obtain ⟨E, ps, h⟩ := h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, -⟩ := h
  cases h1
  exact ⟨rfl, rfl⟩

theorem typed_cup_inv {p : ℕ × Bool} {u v : List (Fin n)} (h : CExpr.Typed X ws (.cup p) u v) :
    u = [] ∧ v = (portWordAt ws p ++ WordNode.dualWord (portWordAt ws p)).map X.letterOf := by
  obtain ⟨E, ps, h⟩ := h
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, -, h1, -⟩ := h
  cases h1
  exact ⟨rfl, rfl⟩

theorem typed_cap_inv {p : ℕ × Bool} {u v : List (Fin n)} (h : CExpr.Typed X ws (.cap p) u v) :
    u = (WordNode.dualWord (portWordAt ws p) ++ portWordAt ws p).map X.letterOf ∧ v = [] := by
  obtain ⟨E, ps, h⟩ := h
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, -, h1, -⟩ := h
  cases h1
  exact ⟨rfl, rfl⟩

theorem typed_table_inv {l : ℕ} {s t : ℕ × Bool} {u v : List (Fin n)} (h : CExpr.Typed X ws (.table l s t) u v) :
    u = (portWordAt ws s).map X.letterOf ∧ v = (portWordAt ws t).map X.letterOf := by
  obtain ⟨E, ps, h⟩ := h
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, -, h1, -⟩ := h
  cases h1
  exact ⟨rfl, rfl⟩

theorem typed_select_inv {ls : List (Fin n)} {u v : List (Fin n)} (h : CExpr.Typed X ws (.select ls) u v) :
    u = ls ∧ v = ls := by
  obtain ⟨E, ps, h⟩ := h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, -⟩ := h
  cases h1
  exact ⟨rfl, rfl⟩

theorem typed_read_inv {a : Fin n} {u v : List (Fin n)} (h : CExpr.Typed X ws (.read a) u v) :
    u = [a] ∧ v = [a] := by
  obtain ⟨E, ps, h⟩ := h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, -⟩ := h
  cases h1
  exact ⟨rfl, rfl⟩

end Typed

/-! ## Expressions that agree except at the legs -/

section Legs

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n}

theorem legRel_comp_inv {R : CExpr S → CExpr S → Prop} (hR : ∀ f g d, ¬ R (.comp f g) d) {f g c' : CExpr S}
    (h : LegRel R (.comp f g) c') : ∃ f' g', c' = .comp f' g' ∧ LegRel R f f' ∧ LegRel R g g' := by
  cases h with
  | plain h => exact absurd h (by simp [PlainLeaf])
  | leg h => exact absurd h (hR _ _ _)
  | comp hf hg => exact ⟨_, _, rfl, hf, hg⟩

theorem legRel_tensor_inv {R : CExpr S → CExpr S → Prop} (hR : ∀ f g d, ¬ R (.tensor f g) d) {f g c' : CExpr S}
    (h : LegRel R (.tensor f g) c') : ∃ f' g', c' = .tensor f' g' ∧ LegRel R f f' ∧ LegRel R g g' := by
  cases h with
  | plain h => exact absurd h (by simp [PlainLeaf])
  | leg h => exact absurd h (hR _ _ _)
  | tensor hf hg => exact ⟨_, _, rfl, hf, hg⟩

theorem legRel_plain_inv {R : CExpr S → CExpr S → Prop} {c c' : CExpr S} (hR : ∀ d, ¬ R c d)
    (hc : ∀ f g, c ≠ .comp f g) (hc' : ∀ f g, c ≠ .tensor f g) (h : LegRel R c c') : c' = c := by
  cases h with
  | plain _ => rfl
  | leg h => exact absurd h (hR _)
  | comp _ _ => exact absurd rfl (hc _ _)
  | tensor _ _ => exact absurd rfl (hc' _ _)

end Legs

/-! ## The ends of the expansion with markers -/

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (wt : Fin P.R.letters → ℤ)

/-- **The value of a marker**: the weight of the letter of its leg, with the sign `-` at a source leg. -/
def markerVal (l : ℕ) : ℤ :=
  match Record.legWords Cat K r (legOfCode l).1 (legOfCode l).2.1 with
  | some uv => if (legOfCode l).2.2 < uv.1.length then
        -wt (P.X.letterOf ((uv.1 ++ uv.2).getD (legOfCode l).2.2 (0, false)))
      else wt (P.X.letterOf ((uv.1 ++ uv.2).getD (legOfCode l).2.2 (0, false)))
  | none => 0

/-- **The ends at a leaf**, with their values: the letter of a marker, and the letters of a selection with the
weights of the letters that it reads. -/
def endEntries (e : ℕ × CExpr P.R.signature) : List ((ℕ × ℕ) × ℤ) :=
  match e.2 with
  | .table l s t => if s.2 && t.2 && s == t then [((e.1, 0), markerVal Cat K r wt l)] else []
  | .select ls => ls.mapIdx fun k a => ((e.1, k), wt a)
  | _ => []

/-- **The ends of an expression** whose first leaf is `o`, with their values. -/
def tagEnds (c : CExpr P.R.signature) (o : ℕ) : List ((ℕ × ℕ) × ℤ) := (leavesFrom c o).flatMap (endEntries Cat K r wt)

theorem ends_comp (f g : CExpr P.R.signature) (o : ℕ) :
    tagEnds Cat K r wt (.comp f g) o = tagEnds Cat K r wt f o ++ tagEnds Cat K r wt g (o + leafCount f) := by
  simp [tagEnds, leavesFrom]

theorem ends_tensor (f g : CExpr P.R.signature) (o : ℕ) :
    tagEnds Cat K r wt (.tensor f g) o = tagEnds Cat K r wt f o ++ tagEnds Cat K r wt g (o + leafCount f) := by
  simp [tagEnds, leavesFrom]

theorem ends_leaf {c : CExpr P.R.signature} (h : IsLeaf c) (o : ℕ) :
    tagEnds Cat K r wt c o = endEntries Cat K r wt (o, c) := by
  simp [tagEnds, (leavesFrom_leaf h o).1]

/-! ## The program of the expansion: the nodes of the concatenations -/

namespace PlusCatalogue

variable {Cat} (ws : WordProgram)

theorem node_catAddr (q : ℕ) (hq : q < Cat.n1 ws) (b s c : Bool) :
    (Cat.plusProgram ws).getD (Cat.catAddr ws q b s c true) .empty =
      .cat (Cat.portNode ws q b) (Cat.leafAddr ws (Cat.colourLetter s c)) := by
  have h1 := Cat.n1_eq ws
  simp only [List.length_append, List.length_map, List.length_singleton] at h1
  set B := Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map (fun a : Letter => WordNode.letter a.1 a.2) ++
    (List.range (Cat.n1 ws)).map WordNode.dual with hBdef
  set cats := (List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws) with hcats
  have hB : B.length = 2 * Cat.n1 ws := by
    simp only [hBdef, List.length_append, List.length_map, List.length_singleton, List.length_range]; omega
  have hplus : Cat.plusProgram ws = B ++ (cats ++ (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws)) := by
    simp [plusProgram, plusProgram0, hBdef, hcats]
  have hcl : cats.length = 16 * Cat.n1 ws := by
    simp [hcats, List.length_flatMap, Cat.length_catNodes, Nat.mul_comm]
  set rr := 8 * b.toNat + 2 * colourIndex s c + (true : Bool).toNat with hrdef
  have hr : rr < 16 := by
    simp only [hrdef, colourIndex]; cases b <;> cases s <;> cases c <;> decide
  have haddr : Cat.catAddr ws q b s c true = B.length + (16 * q + rr) := by
    simp only [catAddr, hB, hrdef]; omega
  have hj : 16 * q + rr < cats.length := by rw [hcl]; omega
  rw [haddr, hplus, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hj, getElem_flatMap_range (Cat.length_catNodes ws) _ q rr hq hr hj]
  simp only [hrdef, colourIndex]
  cases b <;> cases s <;> cases c <;> rfl

theorem node_transAddr (q : ℕ) (hq : q < Cat.n1 ws) (b : Bool) (a : Letter) (ha : a ∈ Cat.letters) :
    (Cat.plusProgram ws).getD (Cat.transAddr ws q b a true) .empty = .cat (Cat.portNode ws q b) (Cat.leafAddr ws a) := by
  set L := Cat.letters.length with hL
  have hidx : Cat.letters.idxOf a < L := List.idxOf_lt_length_iff.mpr ha
  set trans := (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws) with htrans
  have hlen0 := Cat.length_plusProgram0 ws
  have htl : trans.length = 4 * L * Cat.n1 ws := by
    simp [htrans, List.length_flatMap, Cat.length_transNodes, hL, Nat.mul_comm]
  set rr := 2 * L * b.toNat + 2 * Cat.letters.idxOf a + (!true).toNat with hr
  have hr4 : rr < 4 * L := by
    simp only [hr]; cases b <;> simp <;> omega
  have hj : 4 * L * q + rr < trans.length := by
    rw [htl]
    calc 4 * L * q + rr < 4 * L * q + 4 * L := by omega
      _ = 4 * L * (q + 1) := by ring
      _ ≤ 4 * L * Cat.n1 ws := Nat.mul_le_mul_left _ hq
  have haddr : Cat.transAddr ws q b a true = (Cat.plusProgram0 ws).length + (4 * L * q + rr) := by
    simp only [transAddr, hlen0, hr, hL]; omega
  have hlt : (Cat.plusProgram0 ws).length + (4 * L * q + rr) < (Cat.plusProgram0 ws ++ trans).length := by
    rw [List.length_append]; omega
  rw [haddr, plusProgram_eq0, List.getD_eq_getElem _ _ hlt, List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [getElem_flatMap_range_c (Cat.length_transNodes ws) _ q rr hq hr4 hj]
  have hlenA : ∀ b', (Cat.letters.flatMap fun a' => [(WordNode.cat (Cat.portNode ws q b') (Cat.leafAddr ws a') :
      WordNode ℕ ℕ), WordNode.cat (Cat.leafAddr ws a') (Cat.portNode ws q b')]).length = 2 * L := by
    intro b'; simp [List.length_flatMap, hL]; omega
  have hpair := fun b' => getElem?_flatMap_pair
    (fun a' => (WordNode.cat (Cat.portNode ws q b') (Cat.leafAddr ws a') : WordNode ℕ ℕ))
    (fun a' => (WordNode.cat (Cat.leafAddr ws a') (Cat.portNode ws q b') : WordNode ℕ ℕ)) Cat.letters
    (Cat.letters.idxOf a) 0 (by omega)
  have hq? : (Cat.transNodes ws q)[rr]? = some (WordNode.cat (Cat.portNode ws q b) (Cat.leafAddr ws a)) := by
    simp only [transNodes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases b
    · rw [List.getElem?_append_left (by rw [hlenA]; simp only [hr]; simp; omega)]
      simp only [hr, Bool.toNat_false, Nat.mul_zero, Nat.zero_add, Bool.not_true, Bool.toNat_false, Nat.add_zero]
      have := hpair false
      simp only [Nat.add_zero] at this
      rw [this, List.getElem?_idxOf ha]
      simp
    · rw [List.getElem?_append_right (by rw [hlenA]; simp only [hr]; simp)]
      rw [hlenA]
      have : rr - 2 * L = 2 * Cat.letters.idxOf a := by simp only [hr]; simp
      rw [this]
      have := hpair true
      simp only [Nat.add_zero] at this
      rw [this, List.getElem?_idxOf ha]
      simp
  rw [List.getElem?_eq_getElem (by rw [Cat.length_transNodes]; exact hr4)] at hq?
  exact Option.some.inj hq?

end PlusCatalogue

end SymPlGH.Paper.Section14Record
