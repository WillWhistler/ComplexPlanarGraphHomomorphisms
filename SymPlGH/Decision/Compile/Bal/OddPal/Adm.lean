module

public import SymPlGH.Decision.Compile.Bal.OddPal.Base

/-!
# Legal vertex weights at the drawn graphs of a cyclic datum

Section 44: the conjugate field coupons sit at the corresponding signed residues, and in the effect convention
the conjugate edge and the conjugate fields are taken together. [...] Conjugation reverses every
charge. The available span is unchanged, since a conjugate nonzero
phase is its `(h-1)`st power, with zero retained, and conjugate fields are listed; at a vertex of degree `k` the
coupons have charges summing to `-k`, the residues read modulo the grade modulus `g`. A drawn graph
of a cyclic datum is bipartite: its
edges run from the row shore (`side = false`) to the column shore, and its two terminals lie on the row shore.
The table is the adjoint of the effect of the conjugate data, whose edge ends carry the reversed charge `-1` and
whose terminals carry the charge `0` (`oddSrt`); the legs at every vertex have the shore of the vertex
(`oddSrt_shore`) and their merged charge is minus the degree (`foldS_shore`, `sum_portCharge`). Hence the vertex
condition of `oddDrawn_lit` holds when every inner vertex carries a listed field `f` of its shore whose tag `j`
is its degree modulo `g` and whose conjugate is the field of a listed partner of tag `-j` (the conjugate field
is listed), and the terminals have degree `0` modulo `g` with a listed constant field `1` of tag `0` (`oddAdm`,
`oddDrawn_lit_of_side`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Diagram SymPlGH.Decision.Branch
open scoped Classical

variable {h : ℕ}

/-- The merged charge of legs on one shore is that shore with the sum of the charges. -/
theorem foldS_shore (b : Bool) :
    ∀ ss : List (OddSort h), ss ≠ [] → (∀ s ∈ ss, s.1 = b) →
      foldS opS eS ss = (b, (ss.map Prod.snd).sum)
  | [], hne, _ => absurd rfl hne
  | [s], _, hs => by
    have := hs s (List.mem_singleton_self s)
    ext <;> simp [foldS, this]
  | s :: s' :: ss, _, hs => by
    have ih := foldS_shore b (s' :: ss) (List.cons_ne_nil _ _) fun r hr => hs r (List.mem_cons_of_mem _ hr)
    simp only [foldS] at ih ⊢
    rw [ih]
    simp only [opS, List.map_cons, List.sum_cons, hs s (List.mem_cons_self ..)]

/-- **The negated charge read modulo a divisor of the period**: for `g ∣ h`, the residue of `-n` in `ℤ/h`, as a
natural number, is `-n` modulo `g`. -/
theorem val_neg_add_mod [NeZero h] {g : ℕ} (hgh : g ∣ h) (n : ℕ) : ((-(n : ZMod h)).val + n) % g = 0 := by
  have hpos : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hr : n % h < h := Nat.mod_lt _ hpos
  have hmod : ((-(n : ZMod h)).val + n) % h = 0 := by
    rw [ZMod.neg_val', ZMod.val_natCast, Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod, Nat.sub_add_cancel hr.le,
      Nat.mod_self]
  exact Nat.mod_eq_zero_of_dvd (hgh.trans (Nat.dvd_of_mod_eq_zero hmod))

variable {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0]

/-- The sorts of the ports of a drawn graph of a cyclic datum in the effect convention of the conjugate data
(Section 44; conjugation reverses every charge): edge ends of charge `-1` on the row shore at the source and on
the column shore at the target, terminal legs of charge `0` on the row shore. -/
def oddSrt (h : ℕ) : Port E0 → OddSort h
  | (.inl _, true) => (false, -1)
  | (.inl _, false) => (true, -1)
  | (.inr _, _) => eS

/-- The charge of a port. -/
def portCharge (h : ℕ) : Port E0 → ZMod h
  | (.inl _, _) => 1
  | (.inr _, _) => 0

/-- The charge of the sort of a port is the negated charge of the port. -/
theorem oddSrt_snd (p : Port E0) : (oddSrt (E0 := E0) h p).2 = -portCharge h p := by
  rcases p with ⟨e | i, _ | _⟩ <;> simp [oddSrt, portCharge, eS]

/-- The charges of the ports at a vertex sum to its degree. -/
theorem sum_portCharge (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0) (u : Fin 2 ⊕ V) (w : List (Port E0))
    (hw : w.Nodup) (hp : ∀ p, p ∈ w ↔ portAt Gr p = some u) :
    (w.map (portCharge h)).sum = (Gr.degree u : ZMod h) := by
  have hset : w.toFinset = Finset.univ.filter fun p => portAt Gr p = some u := by
    ext p; simp [hp]
  rw [← List.sum_toFinset _ hw, hset, Finset.sum_filter]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_bool, portAt, portCharge, Option.some.injEq, ite_self, add_zero,
    Finset.sum_add_distrib, Finset.sum_boole, PlanarHom.MultiGraph.degree]
  push_cast
  rw [Finset.sum_const_zero, add_zero]
  congr

variable {Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0} {side : Fin 2 ⊕ V → Bool}

/-- The legs at every vertex have the shore of the vertex. -/
theorem oddSrt_shore (hside : ∀ i, side (.inl i) = false) (hsrc : ∀ e, side (Gr.src e) = false)
    (hdst : ∀ e, side (Gr.dst e) = true) (u : Fin 2 ⊕ V) (w : List (Port E0))
    (hp : ∀ p, p ∈ w ↔ portAt Gr p = some u) : ∀ s ∈ psorts (oddSrt h) w, s.1 = side u := by
  intro s hs
  obtain ⟨p, hpw, rfl⟩ := List.mem_map.mp hs
  have hu := (hp p).mp hpw
  rcases p with ⟨e | i, _ | _⟩ <;> simp only [portAt, Option.some.injEq, reduceCtorEq] at hu <;>
    subst hu <;> simp [oddSrt, eS, hsrc, hdst, hside]

/-- The port list at a vertex of positive degree, or at a terminal, is nonempty. -/
theorem ports_ne_nil (u : Fin 2 ⊕ V) (hdeg : (∃ i, u = .inl i) ∨ 0 < Gr.degree u) (w : List (Port E0))
    (hp : ∀ p, p ∈ w ↔ portAt Gr p = some u) : w ≠ [] := by
  intro hnil
  rcases hdeg with ⟨i, rfl⟩ | hpos
  · have := (hp (.inr i, false)).mpr rfl
    simp [hnil] at this
  · unfold PlanarHom.MultiGraph.degree at hpos
    rcases Nat.add_pos_iff_pos_or_pos.mp hpos with h0 | h0
    · obtain ⟨e, he⟩ := Finset.card_pos.mp h0
      have := (hp (.inl e, true)).mpr (by simpa [portAt] using he)
      simp [hnil] at this
    · obtain ⟨e, he⟩ := Finset.card_pos.mp h0
      have := (hp (.inl e, false)).mpr (by simpa [portAt] using he)
      simp [hnil] at this

variable (cc : CycCode) [NeZero cc.2.2.1]

/-- **The vertex condition of the drawn tables of a cyclic datum** (Section 44). In the effect of the
conjugate data the merged charge at a vertex of degree `k` is `-k` on its shore. At an inner vertex whose weight
is a listed field `f` of tag `j ≡ k`, the conjugate weight `conj f` is the field of a listed partner of tag
`-j` (`hconj`, "conjugate fields are listed"), a legal coupon on `-k`; at a terminal the listed constant `1` of
tag `0` is legal on `-k ≡ 0`. -/
theorem oddAdm (hgh : cc.2.1 ∣ 2 ^ (cc.1 + 1))
    (hside : ∀ i, side (.inl i) = false) (hsrc : ∀ e, side (Gr.src e) = false)
    (hdst : ∀ e, side (Gr.dst e) = true)
    (wt : V → (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ)
    (hwt : ∀ v, 0 < Gr.degree (.inr v) ∧ ∃ p ∈ (if side (.inr v) then cc.2.2.2.2.2.1 else cc.2.2.2.2.1),
      Gr.degree (.inr v) % cc.2.1 = p.1 % cc.2.1 ∧ wt v = repPat cc (repDeg cc) p.2)
    (hmark : ∀ i, Gr.degree (.inl i) % cc.2.1 = 0)
    (hunit : ∃ p ∈ cc.2.2.2.2.1, p.1 % cc.2.1 = 0 ∧ ∀ a, repPatC cc (repDeg cc) p.2 a = 1)
    (hconj : ∀ b : Bool, ∀ p ∈ (if b then cc.2.2.2.2.2.1 else cc.2.2.2.2.1),
      ∃ p' ∈ (if b then cc.2.2.2.2.2.1 else cc.2.2.2.2.1), (p.1 + p'.1) % cc.2.1 = 0 ∧
        repPat cc (repDeg cc) p'.2 = repPatC cc (repDeg cc) p.2) :
    ∀ (u : Fin 2 ⊕ V) (w : List (Port E0)), w.Nodup → (∀ p, p ∈ w ↔ portAt Gr p = some u) →
      (∃ b, ∀ s ∈ psorts (oddSrt (2 ^ (cc.1 + 1))) w, s.1 = b) ∧
        OddLegal cc (foldS opS eS (psorts (oddSrt (2 ^ (cc.1 + 1))) w))
          (markWeight (fun v c => star (wt v c)) u) := by
  intro u w hw hp
  have hsh := oddSrt_shore (h := 2 ^ (cc.1 + 1)) hside hsrc hdst u w hp
  refine ⟨⟨side u, hsh⟩, ?_⟩
  have hne : psorts (oddSrt (2 ^ (cc.1 + 1))) w ≠ [] := by
    have : w ≠ [] := ports_ne_nil u (by
      rcases u with i | v
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (hwt v).1) w hp
    simpa [psorts] using this
  rw [foldS_shore (side u) _ hne hsh]
  have hsum : ((psorts (oddSrt (2 ^ (cc.1 + 1))) w).map Prod.snd).sum =
      -(Gr.degree u : ZMod (2 ^ (cc.1 + 1))) := by
    have hmap : (psorts (oddSrt (2 ^ (cc.1 + 1))) w).map Prod.snd =
        (w.map (portCharge (2 ^ (cc.1 + 1)))).map fun x => -x := by
      simp only [psorts, List.map_map]
      exact List.map_congr_left fun p _ => oddSrt_snd p
    rw [hmap, ← List.sum_neg, sum_portCharge Gr u w hw hp]
  rw [hsum]
  have hX : Nat.ModEq cc.2.1 ((-(Gr.degree u : ZMod (2 ^ (cc.1 + 1)))).val + Gr.degree u) 0 := by
    unfold Nat.ModEq
    rw [Nat.zero_mod]
    exact val_neg_add_mod hgh (Gr.degree u)
  rcases u with i | v
  · obtain ⟨p, hp0, hp1, hp2⟩ := hunit
    refine ⟨p, by simpa [hside i] using hp0, ?_, ?_⟩
    · show (-(Gr.degree (.inl i) : ZMod (2 ^ (cc.1 + 1)))).val % cc.2.1 = p.1 % cc.2.1
      have h0 : Nat.ModEq cc.2.1 0 (0 + Gr.degree (.inl i)) := by
        unfold Nat.ModEq
        rw [Nat.zero_add, Nat.zero_mod, hmark i]
      rw [hp1]
      exact Eq.trans (Nat.ModEq.add_right_cancel' (Gr.degree (.inl i)) (hX.trans h0)) (Nat.zero_mod _)
    · funext a
      have h1 := congrArg star (hp2 a)
      simp only [repPatC, star_star, star_one] at h1
      simp only [markWeight, Sum.elim_inl, h1]
  · obtain ⟨-, p, hp0, hp1, hp2⟩ := hwt v
    obtain ⟨p', hp'0, hp'1, hp'2⟩ := hconj (side (.inr v)) p hp0
    refine ⟨p', hp'0, ?_, ?_⟩
    · show (-(Gr.degree (.inr v) : ZMod (2 ^ (cc.1 + 1)))).val % cc.2.1 = p'.1 % cc.2.1
      have h3 : Nat.ModEq cc.2.1 0 (p.1 + p'.1) := by
        unfold Nat.ModEq
        rw [Nat.zero_mod, hp'1]
      have h4 : Nat.ModEq cc.2.1 (p.1 + p'.1) (p'.1 + Gr.degree (.inr v)) := by
        rw [Nat.add_comm p'.1 (Gr.degree (.inr v))]
        exact Nat.ModEq.add_right p'.1 (Nat.ModEq.symm hp1)
      exact Nat.ModEq.add_right_cancel' (Gr.degree (.inr v)) (hX.trans (h3.trans h4))
    · rw [hp'2]
      funext a
      simp only [markWeight, Sum.elim_inr, hp2, repPatC]

/-- **The drawn tables of a cyclic datum over its literal palette** (Section 44): `oddDrawn_lit` at the port
sorts `oddSrt`, with the vertex condition of `oddAdm`. -/
theorem oddDrawn_lit_of_side {κ Λ : Type} {nL : Λ ⊕ κ → ℕ} {lt : OddSort (2 ^ (cc.1 + 1)) → Λ ⊕ κ}
    (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1))
    (hgh : cc.2.1 ∣ 2 ^ (cc.1 + 1)) (Dr : SymPlGH.OrderedBoundaryDrawing Gr)
    (hside : ∀ i, side (.inl i) = false) (hsrc : ∀ e, side (Gr.src e) = false)
    (hdst : ∀ e, side (Gr.dst e) = true)
    (wt : V → (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ)
    (hwt : ∀ v, 0 < Gr.degree (.inr v) ∧ ∃ p ∈ (if side (.inr v) then cc.2.2.2.2.2.1 else cc.2.2.2.2.1),
      Gr.degree (.inr v) % cc.2.1 = p.1 % cc.2.1 ∧ wt v = repPat cc (repDeg cc) p.2)
    (hmark : ∀ i, Gr.degree (.inl i) % cc.2.1 = 0)
    (hunit : ∃ p ∈ cc.2.2.2.2.1, p.1 % cc.2.1 = 0 ∧ ∀ a, repPatC cc (repDeg cc) p.2 a = 1)
    (hconj : ∀ b : Bool, ∀ p ∈ (if b then cc.2.2.2.2.2.1 else cc.2.2.2.2.1),
      ∃ p' ∈ (if b then cc.2.2.2.2.2.1 else cc.2.2.2.2.1), (p.1 + p'.1) % cc.2.1 = 0 ∧
        repPat cc (repDeg cc) p'.2 = repPatC cc (repDeg cc) p.2) :
    LitF nL (OddBase cc lt) .empty (wT lt [eS, eS]) 0 2
      fun y _ => twoMarkTab Gr (Matrix.of (repEdge cc (repDeg cc))) wt y :=
  oddDrawn_lit cc hlt Gr Dr wt (oddSrt _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (oddAdm cc hgh hside hsrc hdst wt hwt hmark hunit hconj)

end SymPlGH.Decision.Compile.Bal.OddPal
