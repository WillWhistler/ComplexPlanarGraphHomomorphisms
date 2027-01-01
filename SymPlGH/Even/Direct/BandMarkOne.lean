module

public import SymPlGH.Even.Direct.BandSurgery

/-!
# One marked coordinate and two crossed coordinates

See Section 14: the positions are computed from the finished diagram, without scanning the expanded
list. With every mark cleared and one coordinate isolated and marked, the marked orbits are
the orbit of that coordinate (`markOne`, `markOne_spec`); with two coordinates isolated and their images exchanged, the
permutation is the old one except that each of the two coordinates goes where the other went (`crossTwo`,
`crossTwo_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

namespace System

variable {S : System Bool}

/-- In a well-formed band system, `locate` sends a coordinate below the size to a source band and an
offset inside it whose start plus offset is the coordinate. -/
theorem locate_spec (hS : S.WF) {x : ℕ} (hx : x < S.size) :
    (S.locate x).1 ∈ S.src ∧ (S.locate x).2 < S.lenOf (S.locate x).1 ∧
      S.srcStart (S.locate x).1 + (S.locate x).2 = x := by
  obtain ⟨i, hi, t, ht, rfl⟩ := exists_src hS hx
  rw [locate_eq hS hi ht]
  exact ⟨hi, ht, rfl⟩

/-- Two permutations agreeing on `[0, M)` and keeping it agree on the iterates. -/
theorem iterate_eq_of_eqOn {f g : ℕ → ℕ} {M : ℕ} (hfg : ∀ y < M, f y = g y) (hg : ∀ y < M, g y < M) :
    ∀ k, ∀ y < M, f^[k] y = g^[k] y ∧ g^[k] y < M
  | 0, y, hy => ⟨rfl, hy⟩
  | k + 1, y, hy => by
      obtain ⟨h1, h2⟩ := iterate_eq_of_eqOn hfg hg k y hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, hfg _ h2]
      exact ⟨rfl, hg _ h2⟩

/-- **The marks cleared.** -/
theorem markAt_clear (x : ℕ) : (S.setMarks (fun _ => true) false).markAt x = false := by
  unfold markAt
  have hband : (S.setMarks (fun _ => true) false).bandAt x = S.bandAt x := by
    unfold bandAt
    rw [lenOf_setMarks]
    rfl
  rw [hband]
  cases S.bandAt x with
  | none => rfl
  | some j =>
      simp only [fnOf_setMarks, ↓reduceIte]
      cases S.fnOf j <;> rfl

variable (S) in
/-- **One coordinate marked alone**: every mark cleared, the coordinate isolated and its band marked. -/
def markOne (c : ℕ) : System Bool :=
  let S0 := S.setMarks (fun _ => true) false
  (S0.isolate c).1.setMarks (fun k => decide (k = (S0.isolate c).2)) true

/-- **A coordinate marked alone**: the system keeps its permutation on `[0, M)`, and the marked coordinates are those on
the orbit of the marked one. -/
theorem markOne_spec (hS : S.WF) {c : ℕ} (hc : c < S.size) :
    (S.markOne c).WF ∧ (S.markOne c).size = S.size ∧ (∀ y < S.size, (S.markOne c).perm y = S.perm y) ∧
      ∀ y < S.size, ((S.markOne c).Marked y ↔ S.SameOrbit y c) := by
  set S0 := S.setMarks (fun _ => true) false with hS0
  obtain ⟨c1, c2, c3, -⟩ := setMarks_spec hS (fun _ => true) false
  rw [← hS0] at c1 c2 c3
  have hc0 : c < S0.size := by rw [c2]; exact hc
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, -⟩ := isolate_spec c1 hc0
  set I := S0.isolate c with hI
  obtain ⟨m1, m2, m3, m4⟩ := setMarks_spec i1 (fun k => decide (k = I.2)) true
  have hdef : S.markOne c = I.1.setMarks (fun k => decide (k = I.2)) true := rfl
  rw [← hdef] at m1 m2 m3 m4
  have hsize : (S.markOne c).size = S.size := by rw [m2, i2, c2]
  have hperm : ∀ y < S.size, (S.markOne c).perm y = S.perm y := by
    intro y hy
    rw [m3, i3 y (by rw [c2]; exact hy), c3]
  refine ⟨m1, hsize, hperm, fun y hy => ?_⟩
  -- the marks: exactly the isolated coordinate
  have hmark : ∀ z < S.size, (S.markOne c).markAt z = true ↔ z = c := by
    intro z hz
    have hz1 : z < I.1.size := by rw [i2, c2]; exact hz
    obtain ⟨j, hj, t, ht, hzj⟩ := exists_src i1 hz1
    rw [m4 z, ← hzj, bandAt_srcStart_add i1 hj ht]
    simp only
    by_cases hjI : j = I.2
    · subst hjI
      have ht0 : t = 0 := by rw [i6] at ht; omega
      subst ht0
      have hlt : I.2 < I.1.bands.length := lt_length_of_pos (i1.pos _ hj)
      have hfn : I.1.fnOf I.2 = some (I.1.bands[I.2].2.2) := by
        unfold fnOf
        rw [List.getElem?_eq_getElem hlt]
        rfl
      simp only [decide_true, ↓reduceIte, hfn, Option.map_some, Option.getD_some, Nat.add_zero, i7]
    · simp only [hjI, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hz0 : I.1.srcStart j + t < S0.size := by rw [hzj, c2]; exact hz
      rw [i4 _ hz0, markAt_clear]
      constructor
      · intro h
        exact absurd h Bool.false_ne_true
      · intro h
        exfalso
        have e : I.1.srcStart j + t = I.1.srcStart I.2 + 0 := by rw [Nat.add_zero, i7, h]
        exact hjI (eq_of_srcStart_add_eq i1 hj i5 ht (by rw [i6]; omega) e).1
  -- the orbits
  have hlt : ∀ y < S.size, S.perm y < S.size := fun y hy => perm_lt_size hS hy
  have hit := iterate_eq_of_eqOn hperm hlt
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨e1, e2⟩ := hit k y hy
    rw [e1] at hk
    exact ⟨k, (hmark _ e2).mp hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨e1, e2⟩ := hit k y hy
    refine ⟨k, ?_⟩
    rw [e1]
    exact (hmark _ e2).mpr hk

variable (S) in
/-- **Two coordinates crossed**: both isolated, their bands exchange their images. -/
def crossTwo (c₁ c₂ : ℕ) : System Bool :=
  ((S.isolate c₁).1.isolate c₂).1.swapImg (S.isolate c₁).2 ((S.isolate c₁).1.isolate c₂).2

/-- **Crossing two coordinates**: each goes where the other went, every other coordinate where it went, and the marks
stay. -/
theorem crossTwo_spec (hS : S.WF) {c₁ c₂ : ℕ} (h₁ : c₁ < S.size) (h₂ : c₂ < S.size) (hne : c₁ ≠ c₂) :
    (S.crossTwo c₁ c₂).WF ∧ (S.crossTwo c₁ c₂).size = S.size ∧
      (S.crossTwo c₁ c₂).perm c₁ = S.perm c₂ ∧ (S.crossTwo c₁ c₂).perm c₂ = S.perm c₁ ∧
      (∀ y < S.size, y ≠ c₁ → y ≠ c₂ → (S.crossTwo c₁ c₂).perm y = S.perm y) ∧
      (∀ y < S.size, (S.crossTwo c₁ c₂).markAt y = S.markAt y) := by
  set I₁ := S.isolate c₁ with hI₁
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := isolate_spec hS h₁
  rw [← hI₁] at a1 a2 a3 a4 a5 a6 a7
  have h₂' : c₂ < I₁.1.size := by rw [a2]; exact h₂
  set I₂ := I₁.1.isolate c₂ with hI₂
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := isolate_spec a1 h₂'
  rw [← hI₂] at b1 b2 b3 b4 b5 b6 b7 b8
  -- the band of `c₁` is kept by the second isolation
  have hloc := locate_spec a1 h₂'
  have hne' : I₁.2 ≠ (I₁.1.locate c₂).1 := by
    intro e
    have ht : (I₁.1.locate c₂).2 < 1 := by
      have := hloc.2.1
      rw [← e, a6] at this
      exact this
    have : c₂ = c₁ := by
      rw [← hloc.2.2, ← e, a7]
      omega
    exact hne this.symm
  obtain ⟨k1, k2, k3, -, -, -⟩ := b8 I₁.2 a5 hne'
  have hc1 : I₂.1.srcStart I₁.2 = c₁ := by rw [k3, a7]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := swapImg_spec b1 k1 b5 (by rw [k2, a6]) b6
  have hdef : S.crossTwo c₁ c₂ = I₂.1.swapImg I₁.2 I₂.2 := rfl
  rw [← hdef, hc1, b7] at s3 s4 s5
  rw [← hdef] at s1 s2 s6
  have hsize : (S.crossTwo c₁ c₂).size = S.size := by rw [s2, b2, a2]
  have hp : ∀ y < S.size, I₂.1.perm y = S.perm y := by
    intro y hy
    rw [b3 y (by rw [a2]; exact hy), a3 y hy]
  refine ⟨s1, hsize, by rw [s3, hp c₂ h₂], by rw [s4, hp c₁ h₁], fun y hy hy1 hy2 => ?_, fun y hy => ?_⟩
  · rw [s5 y (by rw [b2, a2]; exact hy) hy1 hy2, hp y hy]
  · rw [s6 y, b4 y (by rw [a2]; exact hy), a4 y hy]

end System

end SymPlGH.Algorithm.Bands
