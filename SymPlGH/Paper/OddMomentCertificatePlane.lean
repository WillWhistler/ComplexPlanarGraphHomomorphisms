module

public import SymPlGH.Paper.OddMomentCertificateWalk

/-!
# Plane diagrams of given tensors, and the reading of typed legs

A **plane diagram** of a list of given tensors on strings of the colour wire (Section 43.3, the step
"Representatives reach every diagram") is obtained from the number `1`, the given tensors and the cup
of the colour wire by inserting one diagram into a gap of another and by closing two neighbouring
wires with the adjoint of the cup (`Plane`); its value is a vector on a string of the colour wire,
written as a function on lists of colours.

A typed leg is read on colour wires (Section 43.1, Lemma 17.6): an even leg as one colour wire, an odd
leg through `emb : e_c ↦ e_c ⊗ ψ_c` and a reversed leg through the complex conjugate of `emb` with its
two factors exchanged, `e_c ↦ conj ψ_c ⊗ e_c`, for unit vectors `ψ_c` (`read`). Gluing an odd leg to a
reversed one is then the closing of their four wires by two nested cups, since `|ψ_c| = 1`; so the
reading of a typed plane diagram is a plane diagram of the readings of the typed tensors
(`tsweep_read`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Diagram
open scoped BigOperators

variable {Col : Type} [Fintype Col] [DecidableEq Col]

/-- The cup of the colour wire `Σ_c e_c ⊗ e_c`, on two colours. -/
def cupL : List Col → ℂ
  | [a, b] => if a = b then 1 else 0
  | _ => 0

/-- A list of given tensors on strings of the colour wire: a length and a value. -/
abbrev Giv (Col : Type) := List (ℕ × (List Col → ℂ))

/-- **Plane diagrams** of a list of given tensors, with the cup of the colour wire. -/
inductive Plane (giv : Giv Col) : ℕ → (List Col → ℂ) → Prop
  | one : Plane giv 0 fun _ => 1
  | given {n : ℕ} {σ : List Col → ℂ} : (n, σ) ∈ giv → Plane giv n σ
  | cup : Plane giv 2 cupL
  | insert {n m : ℕ} {t s : List Col → ℂ} (i : ℕ) : i ≤ n → Plane giv n t → Plane giv m s →
      Plane giv (n + m) fun l => t (l.take i ++ l.drop (i + m)) * s ((l.drop i).take m)
  | cap {n : ℕ} {v : List Col → ℂ} (i : ℕ) : i ≤ n → Plane giv (n + 2) v →
      Plane giv n fun l => ∑ c, v (l.take i ++ c :: c :: l.drop i)
  | zero (n : ℕ) : Plane giv n fun _ => 0
  | add {n : ℕ} {v w : List Col → ℂ} : Plane giv n v → Plane giv n w → Plane giv n (v + w)
  | smul {n : ℕ} {v : List Col → ℂ} (c : ℂ) : Plane giv n v → Plane giv n (c • v)
  | ext {n : ℕ} {v v' : List Col → ℂ} : Plane giv n v → (∀ l : List Col, l.length = n → v l = v' l) →
      Plane giv n v'

/-! ### The reading of typed legs -/

/-- The number of colour wires of a leg. -/
def ar : Srt → ℕ
  | .A => 1
  | .X => 2
  | .Y => 2

/-- The number of colour wires of a list of legs. -/
def arL (ss : List Srt) : ℕ := (ss.map ar).sum

@[simp] theorem arL_nil : arL [] = 0 := rfl
@[simp] theorem arL_cons (s : Srt) (ss : List Srt) : arL (s :: ss) = ar s + arL ss := by simp [arL]
@[simp] theorem arL_append (ss ss' : List Srt) : arL (ss ++ ss') = arL ss + arL ss' := by simp [arL]

variable (ψ : Col → Col → ℂ)

/-- **The decoding of colour wires** by the legs: the colours of the legs and the factor of the
readings, or `none` if the number of wires does not fit. -/
def rd : List Srt → List Col → Option (List Col × ℂ)
  | [], [] => some ([], 1)
  | .A :: ss, x :: z => (rd ss z).map fun r => (x :: r.1, r.2)
  | .X :: ss, x :: y :: z => (rd ss z).map fun r => (x :: r.1, ψ x y * r.2)
  | .Y :: ss, x :: y :: z => (rd ss z).map fun r => (y :: r.1, star (ψ y x) * r.2)
  | _, _ => none

/-- **The reading of a typed value on colour wires**: `Σ_l t(l) ⊗_i J_{s_i}(e_{l_i})`, with
`J_A e_c = e_c`, `J_X e_c = e_c ⊗ ψ_c` and `J_Y e_c = conj ψ_c ⊗ e_c`. -/
def read (ss : List Srt) (t : List Col → ℂ) (z : List Col) : ℂ :=
  match rd ψ ss z with
  | some r => t r.1 * r.2
  | none => 0

omit [Fintype Col] [DecidableEq Col] in
theorem rd_length : ∀ (ss : List Srt) (z : List Col) (r : List Col × ℂ), rd ψ ss z = some r →
    r.1.length = ss.length ∧ z.length = arL ss
  | [], [], r, h => by simp [rd] at h; subst h; simp
  | .A :: ss, x :: z, r, h => by
    simp only [rd, Option.map_eq_some_iff] at h
    obtain ⟨r', h', rfl⟩ := h
    have := rd_length ss z r' h'
    simp [this.1, this.2, ar]; omega
  | .X :: ss, x :: y :: z, r, h => by
    simp only [rd, Option.map_eq_some_iff] at h
    obtain ⟨r', h', rfl⟩ := h
    have := rd_length ss z r' h'
    simp [this.1, this.2, ar]; omega
  | .Y :: ss, x :: y :: z, r, h => by
    simp only [rd, Option.map_eq_some_iff] at h
    obtain ⟨r', h', rfl⟩ := h
    have := rd_length ss z r' h'
    simp [this.1, this.2, ar]; omega
  | [], _ :: _, r, h => by simp [rd] at h
  | .A :: _, [], r, h => by simp [rd] at h
  | .X :: _, [], r, h => by simp [rd] at h
  | .X :: _, [_], r, h => by simp [rd] at h
  | .Y :: _, [], r, h => by simp [rd] at h
  | .Y :: _, [_], r, h => by simp [rd] at h

omit [Fintype Col] [DecidableEq Col] in
/-- The decoding of a juxtaposition of legs on a juxtaposition of wires. -/
theorem rd_append : ∀ (ss ss' : List Srt) (z z' : List Col), z.length = arL ss →
    rd ψ (ss ++ ss') (z ++ z') = (rd ψ ss z).bind fun r => (rd ψ ss' z').map fun r' => (r.1 ++ r'.1, r.2 * r'.2)
  | [], ss', [], z', _ => by
    simp only [List.nil_append, rd, Option.bind_some, List.nil_append, one_mul]
    cases rd ψ ss' z' <;> rfl
  | .A :: ss, ss', x :: z, z', h => by
    simp only [arL_cons, ar, List.length_cons] at h
    simp only [List.cons_append, rd, rd_append ss ss' z z' (by omega)]
    cases rd ψ ss z <;> simp [Function.comp_def]
  | .X :: ss, ss', x :: y :: z, z', h => by
    simp only [arL_cons, ar, List.length_cons] at h
    simp only [List.cons_append, rd, rd_append ss ss' z z' (by omega)]
    cases rd ψ ss z <;> simp [Function.comp_def, mul_assoc]
  | .Y :: ss, ss', x :: y :: z, z', h => by
    simp only [arL_cons, ar, List.length_cons] at h
    simp only [List.cons_append, rd, rd_append ss ss' z z' (by omega)]
    cases rd ψ ss z <;> simp [Function.comp_def, mul_assoc]
  | [], _, _ :: _, _, h => by simp [arL] at h
  | .A :: _, _, [], _, h => by simp only [arL_cons, ar, List.length_nil] at h; omega
  | .X :: _, _, [], _, h => by simp only [arL_cons, ar, List.length_nil] at h; omega
  | .X :: _, _, [_], _, h => by simp only [arL_cons, ar, List.length_cons, List.length_nil] at h; omega
  | .Y :: _, _, [], _, h => by simp only [arL_cons, ar, List.length_nil] at h; omega
  | .Y :: _, _, [_], _, h => by simp only [arL_cons, ar, List.length_cons, List.length_nil] at h; omega

omit [Fintype Col] [DecidableEq Col] in
theorem rd_none_of_length {ss : List Srt} {z : List Col} (h : z.length ≠ arL ss) : rd ψ ss z = none := by
  rcases e : rd ψ ss z with _ | r
  · rfl
  · exact absurd (rd_length ψ ss z r e).2 h

/-- Every list of wires of the right length is a juxtaposition of three of given lengths. -/
theorem split3 {α : Type} (z : List α) (a b c : ℕ) (h : z.length = a + b + c) :
    ∃ z₁ z₂ z₃, z = z₁ ++ z₂ ++ z₃ ∧ z₁.length = a ∧ z₂.length = b ∧ z₃.length = c :=
  ⟨z.take a, (z.drop a).take b, (z.drop a).drop b, by simp, by simp; omega, by simp; omega, by simp; omega⟩

omit [Fintype Col] [DecidableEq Col] in
theorem read_some {ss : List Srt} {t : List Col → ℂ} {z : List Col} {r : List Col × ℂ} (h : rd ψ ss z = some r) :
    read ψ ss t z = t r.1 * r.2 := by
  simp [read, h]

omit [Fintype Col] [DecidableEq Col] in
theorem read_none {ss : List Srt} {t : List Col → ℂ} {z : List Col} (h : rd ψ ss z = none) :
    read ψ ss t z = 0 := by
  simp [read, h]

/-- The insertion of one value into a gap of another, on colour wires. -/
def cins (v w : List Col → ℂ) (p m : ℕ) (z : List Col) : ℂ := v (z.take p ++ z.drop (p + m)) * w ((z.drop p).take m)

omit [Fintype Col] [DecidableEq Col] in
/-- **The reading of an insertion** is the insertion of the readings. -/
theorem read_insert (S ss' R : List Srt) (t s : List Col → ℂ) (z : List Col)
    (hz : z.length = arL (S ++ ss' ++ R)) :
    read ψ (S ++ ss' ++ R) (fun l => t (l.take S.length ++ l.drop (S.length + ss'.length)) *
        s ((l.drop S.length).take ss'.length)) z =
      cins (read ψ (S ++ R) t) (read ψ ss' s) (arL S) (arL ss') z := by
  obtain ⟨z₁, z₂, z₃, rfl, h₁, h₂, h₃⟩ := split3 z (arL S) (arL ss') (arL R) (by simpa [Nat.add_assoc] using hz)
  have ea : (z₁ ++ z₂ ++ z₃).take (arL S) ++ (z₁ ++ z₂ ++ z₃).drop (arL S + arL ss') = z₁ ++ z₃ := by
    rw [← h₁, ← h₂]; simp
  have eb : ((z₁ ++ z₂ ++ z₃).drop (arL S)).take (arL ss') = z₂ := by
    rw [← h₁, ← h₂]; simp
  unfold cins
  rw [ea, eb]
  have r1 := rd_append ψ (S ++ ss') R (z₁ ++ z₂) z₃ (by simp [h₁, h₂])
  rw [rd_append ψ S ss' z₁ z₂ h₁] at r1
  have r2 := rd_append ψ S R z₁ z₃ h₁
  simp only [List.append_assoc] at r1 ⊢
  rcases e1 : rd ψ S z₁ with _ | r₁
  · rw [e1] at r1 r2; simp at r1 r2; rw [read_none ψ r1, read_none ψ r2, zero_mul]
  rcases e2 : rd ψ ss' z₂ with _ | r₂
  · rw [e1, e2] at r1; simp at r1; rw [read_none ψ r1, read_none ψ e2, mul_zero]
  rcases e3 : rd ψ R z₃ with _ | r₃
  · rw [e1, e2, e3] at r1; rw [e1, e3] at r2; simp at r1 r2
    rw [read_none ψ r1, read_none ψ r2, zero_mul]
  rw [e1, e2, e3] at r1; rw [e1, e3] at r2
  simp at r1 r2
  rw [read_some ψ r1, read_some ψ r2, read_some ψ e2]
  have l₁ := (rd_length ψ S z₁ r₁ e1).1
  have l₂ := (rd_length ψ ss' z₂ r₂ e2).1
  simp only
  rw [← l₁, ← l₂]
  simp only [List.take_left', List.drop_left', drop_len_add]
  ring

/-- **Closing the wires of a leg and its dual** at the position `p`: one cup for even legs, two
nested cups for an odd and a reversed leg. -/
def capRead : Srt → (List Col → ℂ) → ℕ → List Col → ℂ
  | .A, F, p, z => ∑ c, F (z.take p ++ c :: c :: z.drop p)
  | _, F, p, z => ∑ x, ∑ y, F (z.take p ++ x :: y :: y :: x :: z.drop p)

omit [DecidableEq Col] in
/-- **The reading of a gluing** of a leg and its dual is the closing of their wires. -/
theorem read_cap (hψ : ∀ c, ∑ x, ψ c x * star (ψ c x) = 1) (S R : List Srt) (s : Srt)
    (v : List Col → ℂ) (z : List Col) (hz : z.length = arL (S ++ R)) :
    read ψ (S ++ R) (fun l => ∑ c, v (l.take S.length ++ c :: c :: l.drop S.length)) z =
      capRead s (read ψ (S ++ s :: s.dl :: R) v) (arL S) z := by
  obtain ⟨z₁, z₃, rfl, h₁⟩ : ∃ z₁ z₃, z = z₁ ++ z₃ ∧ z₁.length = arL S :=
    ⟨z.take (arL S), z.drop (arL S), (List.take_append_drop _ _).symm, by simp at hz ⊢; omega⟩
  have hl := rd_append ψ S R z₁ z₃ h₁
  have hf : ∀ W : List Col, rd ψ (S ++ s :: s.dl :: R) (z₁ ++ (W ++ z₃)) =
      (rd ψ S z₁).bind fun r => (rd ψ (s :: s.dl :: R) (W ++ z₃)).map fun r' => (r.1 ++ r'.1, r.2 * r'.2) :=
    fun W => rd_append ψ S (s :: s.dl :: R) z₁ (W ++ z₃) h₁
  rcases e1 : rd ψ S z₁ with _ | r₁
  · rw [e1] at hl hf
    simp only [Option.bind_none] at hl hf
    rw [read_none ψ hl]
    cases s
    · simp only [capRead, ← h₁, List.take_left', List.drop_left']
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      have := hf [c, c]
      simp only [List.cons_append, List.nil_append, Srt.dl_A] at this
      exact read_none ψ this
    all_goals
      simp only [capRead, ← h₁, List.take_left', List.drop_left']
      refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_).symm
      have := hf [x, y, y, x]
      simp only [List.cons_append, List.nil_append, Srt.dl_X, Srt.dl_Y] at this
      exact read_none ψ this
  rcases e3 : rd ψ R z₃ with _ | r₃
  · rw [e1, e3] at hl
    rw [e1] at hf
    simp only [Option.bind_some, Option.map_none] at hl hf
    rw [read_none ψ hl]
    cases s
    · simp only [capRead, ← h₁, List.take_left', List.drop_left']
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      have := hf [c, c]
      simp only [List.cons_append, List.nil_append, Srt.dl_A, rd, e3, Option.map_none] at this
      exact read_none ψ this
    all_goals
      simp only [capRead, ← h₁, List.take_left', List.drop_left']
      refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_).symm
      have := hf [x, y, y, x]
      simp only [List.cons_append, List.nil_append, Srt.dl_X, Srt.dl_Y, rd, e3, Option.map_none] at this
      exact read_none ψ this
  rw [e1, e3] at hl
  rw [e1] at hf
  simp only [Option.bind_some, Option.map_some] at hl hf
  rw [read_some ψ hl]
  have l₁ := (rd_length ψ S z₁ r₁ e1).1
  simp only [← l₁, List.take_left', List.drop_left']
  cases s
  · simp only [capRead, ← h₁, List.take_left', List.drop_left', Srt.dl_A]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := hf [c, c]
    simp only [List.cons_append, List.nil_append, Srt.dl_A, rd, e3, Option.map_some] at this
    rw [read_some ψ this]
  · simp only [capRead, ← h₁, List.take_left', List.drop_left', Srt.dl_X]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : ∀ y, read ψ (S ++ Srt.X :: Srt.Y :: R) v (z₁ ++ x :: y :: y :: x :: z₃) =
        v (r₁.1 ++ x :: x :: r₃.1) * (r₁.2 * r₃.2) * (ψ x y * star (ψ x y)) := fun y => by
      have := hf [x, y, y, x]
      simp only [List.cons_append, List.nil_append, Srt.dl_X, Srt.dl_Y, rd, e3, Option.map_some] at this
      rw [read_some ψ this]; ring
    simp only [hx, ← Finset.mul_sum, hψ, mul_one]
  · simp only [capRead, ← h₁, List.take_left', List.drop_left', Srt.dl_Y]
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy : ∀ x, read ψ (S ++ Srt.Y :: Srt.X :: R) v (z₁ ++ x :: y :: y :: x :: z₃) =
        v (r₁.1 ++ y :: y :: r₃.1) * (r₁.2 * r₃.2) * (ψ y x * star (ψ y x)) := fun x => by
      have := hf [x, y, y, x]
      simp only [List.cons_append, List.nil_append, Srt.dl_X, Srt.dl_Y, rd, e3, Option.map_some] at this
      rw [read_some ψ this]; ring
    simp only [hy, ← Finset.mul_sum, hψ, mul_one]

/-- **The readings of a list of typed tensors**, a list of given tensors on strings of the colour
wire. -/
def readG (TG : TGiv Col) : Giv Col := TG.map fun e => (arL e.1, read ψ e.1 e.2)

omit [Fintype Col] [DecidableEq Col] in
theorem arL_take_drop (ss : List Srt) (i : ℕ) : arL ss = arL (ss.take i) + arL (ss.drop i) := by
  conv_lhs => rw [← List.take_append_drop i ss]
  rw [arL_append]

/-- **The reading of a typed plane diagram is a plane diagram** of the readings of the typed
tensors. -/
theorem tsweep_read (hψ : ∀ c, ∑ x, ψ c x * star (ψ c x) = 1) {TG : TGiv Col} {ss : List Srt}
    {t : List Col → ℂ} (h : TSweep TG ss t) : Plane (readG ψ TG) (arL ss) (read ψ ss t) := by
  induction h with
  | one => exact Plane.one.ext fun z hz => by rw [List.length_eq_zero_iff.1 hz]; simp [read, rd]
  | given hσ => exact Plane.given (List.mem_map.2 ⟨_, hσ, rfl⟩)
  | @insert ss ss' t s i hi _ _ ih₁ ih₂ =>
    have hS : (ss.take i).length = i := by simp; omega
    have hsplit := arL_take_drop ss i
    have key := Plane.insert (arL (ss.take i)) (by omega) ih₁ ih₂
    have hn : arL ss + arL ss' = arL (ss.take i ++ ss' ++ ss.drop i) := by simp only [arL_append]; omega
    rw [hn] at key
    refine key.ext fun z hz => ?_
    have e := read_insert ψ (ss.take i) ss' (ss.drop i) t s z hz
    rw [hS, List.take_append_drop] at e
    exact e.symm
  | @cap ss v i s hi _ ih =>
    have hS : (ss.take i).length = i := by simp; omega
    have hsplit := arL_take_drop ss i
    have hp : arL (ss.take i) ≤ arL ss := by omega
    have e : ∀ z : List Col, z.length = arL ss →
        read ψ ss (fun l => ∑ c, v (l.take i ++ c :: c :: l.drop i)) z =
          capRead s (read ψ (ss.take i ++ s :: s.dl :: ss.drop i) v) (arL (ss.take i)) z := by
      intro z hz
      have e := read_cap ψ hψ (ss.take i) (ss.drop i) s v z (by rw [List.take_append_drop]; exact hz)
      rw [hS, List.take_append_drop] at e
      exact e
    by_cases hA : s = .A
    · subst hA
      have hn : arL (ss.take i ++ Srt.A :: Srt.A.dl :: ss.drop i) = arL ss + 2 := by
        simp only [arL_append, arL_cons, Srt.dl_A, ar]; omega
      rw [hn] at ih
      exact (Plane.cap (arL (ss.take i)) hp ih).ext fun z hz => (e z hz).symm
    · have h2 : ar s = 2 ∧ ar s.dl = 2 := by cases s <;> simp_all [ar]
      have hcr : ∀ (F : List Col → ℂ) (p : ℕ) (z : List Col),
          capRead s F p z = ∑ x, ∑ y, F (z.take p ++ x :: y :: y :: x :: z.drop p) := by
        intro F p z; cases s <;> simp_all [capRead]
      have hn : arL (ss.take i ++ s :: s.dl :: ss.drop i) = arL ss + 2 + 2 := by
        simp only [arL_append, arL_cons, h2.1, h2.2]; omega
      rw [hn] at ih
      have c1 := Plane.cap (arL (ss.take i) + 1) (by omega) ih
      have c2 := Plane.cap (arL (ss.take i)) (by omega) c1
      refine c2.ext fun z hz => ?_
      rw [e z hz, hcr]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hz' : (z.take (arL (ss.take i))).length = arL (ss.take i) := by simp; omega
      congr 1
      rw [show arL (ss.take i) + 1 = (z.take (arL (ss.take i))).length + 1 by rw [hz'], take_app_cons,
        drop_app_cons]
      simp
  | zero ss =>
    exact (Plane.zero _).ext fun z _ => by rcases e : rd ψ ss z with _ | r <;> simp [read, e]
  | @add ss v w _ _ ih₁ ih₂ =>
    exact (Plane.add ih₁ ih₂).ext fun z _ => by
      rcases e : rd ψ ss z with _ | r <;> simp [read, e, add_mul]
  | @smul ss v c _ ih =>
    exact (Plane.smul c ih).ext fun z _ => by
      rcases e : rd ψ ss z with _ | r <;> simp [read, e, mul_assoc]
  | @ext ss v v' _ hvv' ih =>
    refine ih.ext fun z _ => ?_
    unfold read
    rcases e : rd ψ ss z with _ | r
    · rfl
    · simp only
      rw [hvv' r.1 (rd_length ψ ss z r e).1]

end SymPlGH.Paper.OddMomentCertificate
