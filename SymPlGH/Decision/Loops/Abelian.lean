module

public import SymPlGH.Decision.Loops.Commute

/-!
# Arrow words of one kind; loops of arrows commute (Theorem 44.3)

Theorem 44.3: the dual horizontal bisection is `b_(ir)⁻¹`, and its arrow at every source is the arrow of some
`a_(rk)`; likewise every `a_(jl)⁻¹` is pointwise some `b_(lk)`. For two loops at one vertex, writing the first
as an a-word and the second as a b-word, their bisections commute and fix the vertex, so the loops commute.
The inverse of an arrow word is its reversed word of flipped arrows (`revInv`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph} (hc : g.Checks) (hL : 0 < g.hL) (hR : 0 < g.hR)

/-- The arrow with the opposite sign. -/
def SArr.flip (x : SArr g) : SArr g := { x with sign := !x.sign }

/-- Flipping an arrow keeps its first index. -/
@[simp] theorem SArr.c_flip (x : SArr g) : x.flip.c hL hR = x.c hL hR := rfl
/-- Flipping an arrow keeps its second index. -/
@[simp] theorem SArr.d_flip (x : SArr g) : x.flip.d hL hR = x.d hL hR := rfl
/-- Flipping an arrow keeps its kind. -/
@[simp] theorem SArr.isA_flip (x : SArr g) : x.flip.isA = x.isA := rfl

/-- Following the flipped arrow from the end returns to the start. -/
theorem SArr.next_flip (x : SArr g) {p : Fin g.nv} (hp : g.part p = base hL hR) :
    x.flip.next hc hL hR (x.next hc hL hR p) = p := by
  obtain ⟨xa, i, r, s⟩ := x
  cases s
  · simp only [SArr.next, SArr.flip, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    exact σ_σinv hc hL hR _ _ hp
  · simp only [SArr.next, SArr.flip, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    exact σinv_σ hc hL hR _ _ hp

/-- The realized flipped arrow is the inverse of the realized arrow. -/
theorem SArr.ar_flip (x : SArr g) {p : Fin g.nv} (hp : g.part p = base hL hR) :
    x.flip.ar hc hL hR (x.next hc hL hR p) = g.inv (x.ar hc hL hR p) := by
  obtain ⟨xa, i, r, s⟩ := x
  cases s
  · simp only [SArr.ar, SArr.next, SArr.flip, SArr.c, SArr.d, Bool.not_false, ite_true, Bool.false_eq_true,
      ite_false, inv_inv]
  · simp only [SArr.ar, SArr.next, SArr.flip, SArr.c, SArr.d, Bool.not_true, ite_true, Bool.false_eq_true,
      ite_false]
    rw [σinv_σ hc hL hR _ _ hp]

/-- The inverse arrow word: reversed, with flipped arrows. -/
def revInv (U : List (SArr g)) : List (SArr g) := (U.map SArr.flip).reverse

/-- Reversing and flipping an arrow word keeps its length. -/
@[simp] theorem length_revInv (U : List (SArr g)) : (revInv U).length = U.length := by simp [revInv]

/-- Reversing and flipping a word with a head puts the flipped head at the end. -/
theorem revInv_cons (x : SArr g) (U : List (SArr g)) : revInv (x :: U) = revInv U ++ [x.flip] := by
  simp [revInv]

/-- The realization of a one-arrow word is the realized arrow. -/
theorem realizeW_single (x : SArr g) (q : Fin g.nv) : realizeW hc hL hR q [x] = x.ar hc hL hR q := by
  simp [realizeW]

/-- **The realization of the inverse word** is the inverse of the realization, back to the start. -/
theorem realizeW_revInv : ∀ (U : List (SArr g)) {p : Fin g.nv}, g.part p = base hL hR →
    realizeW hc hL hR (endW hc hL hR p U) (revInv U) = g.inv (realizeW hc hL hR p U) ∧
      endW hc hL hR (endW hc hL hR p U) (revInv U) = p
  | [], p, _ => ⟨rfl, rfl⟩
  | x :: U, p, hp => by
    obtain ⟨ih1, ih2⟩ := realizeW_revInv U (part_next hc hL hR x p)
    simp only [endW] at ih1 ih2 ⊢
    rw [revInv_cons, realizeW_append, endW_append, ih1, ih2, realizeW_single, SArr.ar_flip hc hL hR x hp]
    refine ⟨?_, ?_⟩
    · simp only [realizeW, inv_append]
    · show x.flip.next hc hL hR (x.next hc hL hR p) = p
      exact SArr.next_flip hc hL hR x hp

/-- **Inverting an equivalence of arrow words.** -/
theorem WEq.revInv {q : Fin g.nv} {N : ℕ} {U V : List (SArr g)} (hq : g.part q = base hL hR)
    (h : WEq hc hL hR q N U V) : WEq hc hL hR (endW hc hL hR q U) N (revInv U) (revInv V) := by
  have hE := WEq.ends hc hL hR hq h
  have hi := StepLe.inv hc.inv_rel h
  rw [← (realizeW_revInv hc hL hR U hq).1, ← (realizeW_revInv hc hL hR V hq).1, ← hE] at hi
  exact WEq.of_stepLe hc hL hR (part_endW hc hL hR q U hq) hi

/-- `b_(ir)⁻¹` at `q` is an `a_(rk)` (dual horizontal bisection). -/
theorem WEq.dualB_neg (i : Fin g.hL) (r : Fin g.hR) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    ∃ k, WEq hc hL hR q 158 [SArr.mk false i r false] [SArr.mk true k r true] := by
  obtain ⟨p, k, e, hp, h⟩ := StepLe.dual_h hc hL hR i r hq
  have hs := Path.start_unique (Path.inv (path_α hc hL hR (c := (i, (base hL hR).2))
    (d := ((base hL hR).1, r)) hp)) h.path_left (inv_α_ne_nil hc hL hR _ _ _)
  have hp' : p = σinv hc hL hR (i, (base hL hR).2) ((base hL hR).1, r) q := by
    rw [← hs, σinv_σ hc hL hR _ _ hp]
  subst hp'
  refine ⟨k, WEq.of_stepLe hc hL hR (e := e) hq ?_⟩
  rw [realizeW_single, realizeW_single]
  exact h

/-- `a_(jl)⁻¹` at `q` is a `b_(lk)` (dual vertical bisection). -/
theorem WEq.dualA_neg (l : Fin g.hL) (j : Fin g.hR) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    ∃ k, WEq hc hL hR q 158 [SArr.mk true l j false] [SArr.mk false l k true] := by
  obtain ⟨p, k, e, hp, h⟩ := StepLe.dual_v hc hL hR j l hq
  have hs := Path.start_unique (Path.inv (path_α hc hL hR (c := ((base hL hR).1, j))
    (d := (l, (base hL hR).2)) hp)) h.path_left (inv_α_ne_nil hc hL hR _ _ _)
  have hp' : p = σinv hc hL hR ((base hL hR).1, j) (l, (base hL hR).2) q := by
    rw [← hs, σinv_σ hc hL hR _ _ hp]
  subst hp'
  refine ⟨k, WEq.of_stepLe hc hL hR (e := e) hq ?_⟩
  rw [realizeW_single, realizeW_single]
  exact h

/-- A one-arrow equivalence at the end of `x.flip` yields the flipped equivalence at its start. -/
theorem WEq.flip_single {x y : SArr g} {N : ℕ} {q : Fin g.nv} (hq : g.part q = base hL hR)
    (h : WEq hc hL hR (x.flip.next hc hL hR q) N [x] [y]) : WEq hc hL hR q N [x.flip] [y.flip] := by
  have hq' : g.part (x.flip.next hc hL hR q) = base hL hR := part_next hc hL hR _ _
  have h1 := WEq.revInv hc hL hR hq' h
  have e : endW hc hL hR (x.flip.next hc hL hR q) [x] = q := by
    show x.next hc hL hR (x.flip.next hc hL hR q) = q
    have := SArr.next_flip hc hL hR x.flip hq
    simpa [SArr.flip] using this
  rw [e] at h1
  simpa only [LoopGraph.revInv, List.map_cons, List.map_nil, List.reverse_singleton] using h1

/-- **Every arrow is an `a`-arrow at its source**, in at most 158 steps. -/
theorem WEq.toA_single (x : SArr g) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    ∃ y : SArr g, y.isA = true ∧ WEq hc hL hR q 158 [x] [y] := by
  obtain ⟨xa, i, r, s⟩ := x
  cases xa
  · cases s
    · obtain ⟨k, h⟩ := WEq.dualB_neg hc hL hR i r hq
      exact ⟨_, rfl, h⟩
    · obtain ⟨k, h⟩ := WEq.dualB_neg hc hL hR i r (q := (SArr.mk false i r false).flip.next hc hL hR q)
        (part_next hc hL hR _ _)
      exact ⟨_, rfl, WEq.flip_single hc hL hR hq h⟩
  · exact ⟨_, rfl, WEq.mono hc hL hR (WEq.refl hc hL hR _ hq _) (Nat.zero_le _)⟩

/-- **Every arrow is a `b`-arrow at its source**, in at most 158 steps. -/
theorem WEq.toB_single (x : SArr g) {q : Fin g.nv} (hq : g.part q = base hL hR) :
    ∃ y : SArr g, y.isA = false ∧ WEq hc hL hR q 158 [x] [y] := by
  obtain ⟨xa, i, r, s⟩ := x
  cases xa
  · exact ⟨_, rfl, WEq.mono hc hL hR (WEq.refl hc hL hR _ hq _) (Nat.zero_le _)⟩
  · cases s
    · obtain ⟨k, h⟩ := WEq.dualA_neg hc hL hR i r hq
      exact ⟨_, rfl, h⟩
    · obtain ⟨k, h⟩ := WEq.dualA_neg hc hL hR i r (q := (SArr.mk true i r false).flip.next hc hL hR q)
        (part_next hc hL hR _ _)
      exact ⟨_, rfl, WEq.flip_single hc hL hR hq h⟩

/-- Rewriting each arrow of a word by a one-arrow equivalence of a fixed kind. -/
theorem WEq.toKind (P : SArr g → Prop)
    (hP : ∀ (x : SArr g) {q : Fin g.nv}, g.part q = base hL hR → ∃ y, P y ∧ WEq hc hL hR q 158 [x] [y]) :
    ∀ (U : List (SArr g)) {q : Fin g.nv}, g.part q = base hL hR →
      ∃ V : List (SArr g), (∀ y ∈ V, P y) ∧ V.length = U.length ∧ WEq hc hL hR q (158 * U.length) U V
  | [], q, hq => ⟨[], by simp, rfl, WEq.refl hc hL hR _ hq _⟩
  | x :: U, q, hq => by
    obtain ⟨y, hy, h1⟩ := hP x hq
    have hE : y.next hc hL hR q = x.next hc hL hR q := (WEq.ends hc hL hR hq h1).symm
    obtain ⟨V, hV, hl, h2⟩ := WEq.toKind P hP U (part_next hc hL hR y q)
    refine ⟨y :: V, ?_, by simp [hl], ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy
      · exact hV z hz
    · have c1 := WEq.context hc hL hR [] U hq h1
      have c2 := WEq.context hc hL hR [y] [] hq h2
      simp only [List.nil_append, List.singleton_append, List.append_nil] at c1 c2
      have : WEq hc hL hR q (158 + 158 * U.length) (x :: U) (y :: V) := by
        refine WEq.trans hc hL hR hq c1 ?_
        exact c2
      exact WEq.mono hc hL hR this (by simp only [List.length_cons]; omega)

/-- **Moving a `b`-word past an `a`-word**: `V U ≈ U V`, in at most `200 |U| |V|` steps. -/
theorem WEq.pass_all : ∀ (V : List (SArr g)) (U : List (SArr g)) {q : Fin g.nv},
    (∀ y ∈ V, y.isA = false) → (∀ x ∈ U, x.isA = true) → g.part q = base hL hR →
    WEq hc hL hR q (200 * U.length * V.length) (V ++ U) (U ++ V)
  | [], U, q, _, _, hq => by simpa using WEq.refl hc hL hR U hq 0
  | y :: V, U, q, hV, hU, hq => by
    have h1 := WEq.context hc hL hR [y] [] hq
      (WEq.pass_all V U (fun z hz => hV z (by simp [hz])) hU (part_next hc hL hR y q))
    have h2 := WEq.context hc hL hR [] V hq (WEq.pass hc hL hR (hV y (by simp)) U hU hq)
    simp only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] at h1 h2
    have := WEq.trans hc hL hR hq h1 h2
    exact WEq.mono hc hL hR this (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega)

/-- **Loops of arrows commute** (Theorem 44.3): two arrow words realizing loops at `q` commute in at most
`316 (|U| + |V|) + 200 |U| |V|` steps. -/
theorem WEq.loops_comm {U V : List (SArr g)} {q : Fin g.nv} (hq : g.part q = base hL hR)
    (hU : endW hc hL hR q U = q) (hV : endW hc hL hR q V = q) :
    WEq hc hL hR q (316 * (U.length + V.length) + 200 * U.length * V.length) (U ++ V) (V ++ U) := by
  obtain ⟨A, hA, hAl, h1⟩ := WEq.toKind hc hL hR (fun y => y.isA = true)
    (fun x _ hq => WEq.toA_single hc hL hR x hq) U hq
  obtain ⟨B, hB, hBl, h2⟩ := WEq.toKind hc hL hR (fun y => y.isA = false)
    (fun x _ hq => WEq.toB_single hc hL hR x hq) V hq
  have hA' : endW hc hL hR q A = q := (WEq.ends hc hL hR hq h1).symm.trans hU
  have hB' : endW hc hL hR q B = q := (WEq.ends hc hL hR hq h2).symm.trans hV
  -- `U V ≈ A V ≈ A B`
  have c1 := WEq.context hc hL hR [] V hq h1
  have c2 := WEq.context hc hL hR A [] hq (by rw [hA']; exact h2)
  simp only [List.nil_append, List.append_nil] at c1 c2
  -- `A B ≈ B A`
  have c3 := (WEq.pass_all hc hL hR B A hB hA hq)
  have c3' := WEq.symm hc hL hR hq c3
  -- `B A ≈ V A ≈ V U`
  have c4 := WEq.context hc hL hR [] A hq (WEq.symm hc hL hR hq h2)
  have c5 := WEq.context hc hL hR V [] hq (by rw [hV]; exact WEq.symm hc hL hR hq h1)
  simp only [List.nil_append, List.append_nil] at c4 c5
  have := WEq.trans hc hL hR hq (WEq.trans hc hL hR hq (WEq.trans hc hL hR hq
    (WEq.trans hc hL hR hq c1 c2) c3') c4) c5
  refine WEq.mono hc hL hR this ?_
  rw [hAl, hBl]
  have : 200 * U.length * V.length = 200 * (U.length * V.length) := Nat.mul_assoc _ _ _
  rw [this]
  generalize U.length * V.length = t
  omega

end LoopGraph

end SymPlGH.Decision.Loops
