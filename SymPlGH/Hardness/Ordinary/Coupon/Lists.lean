module

public import SymPlGH.Hardness.Ordinary.Coupon.Graded

/-!
# Approximable graded tensors read on lists of class labels

See Lemma 38.1. The graded calculus of `Coupon.Graded` read
on lists: a tensor `g` on lists of class labels with exponents `ex j` at the
position `j` lies in `GList P L n ex` when its restriction to the lists of
length `n` is approximable graded. The plane operations act at any
position:

* `GList.juxt`: products on consecutive arcs;
* `GList.contract`: two adjacent positions summed into one inner vertex,
  with the moment of their joint exponent;
* `GList.rotate`, `GList.rotateN`: rotation of the word;
* `GList.reverse`: reflection of the word;
* `GList.merge`: two adjacent positions identified (the exponents add);
* `GList.loop`: a loop at one position (exponent plus two).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- Approximable graded tensors on lists of class labels, with the exponent
`ex j` at the position `j`. -/
def GList (P : Presentation q) (L : OrdLift P) (n : ℕ) (ex : ℕ → ℕ) :
    Set (List (Fin L.order) → ℂ) :=
  {g | (fun x : Fin n → Fin L.order => g (List.ofFn x)) ∈ gradedApprox P L n (fun j => ex j)}

namespace GList

/-- A list tensor agreeing with a graded list tensor on lists of length `n` is a graded list
    tensor. -/
theorem congr {n : ℕ} {ex : ℕ → ℕ} {g g' : List (Fin L.order) → ℂ} (h : g ∈ GList P L n ex)
    (e : ∀ l : List (Fin L.order), l.length = n → g l = g' l) : g' ∈ GList P L n ex :=
  gradedApprox.congr h fun x => e _ (by simp)

/-- Graded list tensors depend on the exponents only modulo the period. -/
theorem congr_exp {n : ℕ} {ex ex' : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L n ex)
    (e : ∀ j < n, ex j % L.period = ex' j % L.period) : g ∈ GList P L n ex' :=
  gradedApprox.mod (fun j => e j j.isLt) h

/-- A graded list tensor of length `n` is one of any equal length. -/
theorem cast {n n' : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L n ex)
    (e : n = n') : g ∈ GList P L n' ex := e ▸ h

/-- A scalar multiple of a graded list tensor is a graded list tensor. -/
theorem smul {n : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L n ex) (d : ℂ) :
    (fun l => d * g l) ∈ GList P L n ex :=
  gradedApprox.smul h d

/-- The zero list tensor is a graded list tensor. -/
theorem zero {n : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L n ex) :
    (fun _ => (0 : ℂ)) ∈ GList P L n ex :=
  congr (smul h 0) fun l _ => by ring

/-- A list tensor whose function form is graded actual is a graded list tensor. -/
theorem of_actual {n : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ}
    (h : (fun x : Fin n → Fin L.order => g (List.ofFn x)) ∈ gradedActual P L n (fun j => ex j)) :
    g ∈ GList P L n ex :=
  gradedActual.scaled h

/-- The list of a tuple of length `m + n` is the concatenation of the lists of its two parts. -/
theorem ofFn_append {m n : ℕ} (x : Fin (m + n) → Fin L.order) :
    List.ofFn x = List.ofFn (x ∘ Fin.castAdd n) ++ List.ofFn (x ∘ Fin.natAdd m) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := x)]
  rw [List.ofFn_fin_append]
  rfl

/-- Products on consecutive arcs. -/
theorem juxt {m n : ℕ} {ex ex' : ℕ → ℕ} {g g' : List (Fin L.order) → ℂ} (h : g ∈ GList P L m ex)
    (h' : g' ∈ GList P L n ex') :
    (fun l => g (l.take m) * g' (l.drop m)) ∈
      GList P L (m + n) (fun j => if j < m then ex j else ex' (j - m)) := by
  have hj := gradedApprox.juxt h h'
  have hexp : Fin.append (fun j : Fin m => ex j) (fun j : Fin n => ex' j) =
      fun j : Fin (m + n) => if (j : ℕ) < m then ex j else ex' (j - m) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [Fin.append_left, i.isLt]
    · simp [Fin.append_right]
  rw [hexp] at hj
  refine gradedApprox.congr hj fun x => ?_
  simp only [ofFn_append x, List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn)]

/-- The cap of the first two positions. -/
theorem cap {k : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L (2 + k) ex) :
    (fun l => ∑ z, classMoment L (ex 0 + ex 1) z * g (z :: z :: l)) ∈
      GList P L k (fun j => ex (j + 2)) := by
  have hc := gradedApprox.cap h
  have h0 : ((0 : Fin (2 + k)) : ℕ) = 0 := by simp
  have h1 : ((1 : Fin (2 + k)) : ℕ) = 1 := by
    simp [Nat.mod_eq_of_lt (show 1 < 2 + k by omega)]
  simp only [h0, h1] at hc
  have hexp : (fun j : Fin k => (fun j : Fin (2 + k) => ex j) (Fin.natAdd 2 j)) =
      fun j : Fin k => ex (j + 2) := by
    funext j; simp [Nat.add_comm]
  rw [hexp] at hc
  refine gradedApprox.congr hc fun x => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [List.ofFn_fin_append]
  simp

/-- Rotation of the word by one place. -/
theorem rotate {n : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L n ex) :
    (fun l => g (l.rotate 1)) ∈ GList P L n (fun j => ex ((j + n - 1) % n)) := by
  rcases n with _ | _ | a
  · exact congr h fun l hl => by rw [List.length_eq_zero_iff.mp hl]; rfl
  · refine congr_exp (congr h fun l hl => ?_) fun j hj => ?_
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
      simp
    · have : j = 0 := by omega
      subst this; simp
  · have hr := gradedApprox.rotate (e := fun j : Fin (a + 2) => ex j) h
    have hexp : ((fun j : Fin (a + 2) => ex j) ∘ (finRotate (a + 2)).symm) =
        fun j : Fin (a + 2) => ex ((j + (a + 2) - 1) % (a + 2)) := by
      funext j
      simp only [Function.comp_apply]
      congr 1
      have h1 : finRotate (a + 2) ((finRotate (a + 2)).symm j) = j := by simp
      set i := (finRotate (a + 2)).symm j
      rw [← h1, finRotate_apply, Fin.val_add, Fin.val_one]
      have hi := i.isLt
      rcases Nat.lt_or_ge (i.val + 1) (a + 2) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
        rw [show i.val + 1 + (a + 2) - 1 = i.val + (a + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hi]
      · have : i.val = a + 1 := by omega
        rw [this, show a + 1 + 1 = a + 2 by omega, Nat.mod_self]
        simp only [Nat.zero_add]
        rw [show a + 2 - 1 = a + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hexp] at hr
    refine gradedApprox.congr hr fun x => ?_
    congr 1
    apply List.ext_getElem (by simp)
    intro k h1 h2
    rw [List.getElem_rotate]
    simp only [List.getElem_ofFn, Function.comp_apply, List.length_ofFn]
    congr 1
    ext
    rw [finRotate_apply, Fin.val_add]
    simp only [Fin.val_one]

/-- Rotation by `j` places. -/
theorem rotateN {n : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L n ex) :
    ∀ j : ℕ, (fun l => g (l.rotate j)) ∈ GList P L n (fun i => ex ((i + j * (n - 1)) % n))
  | 0 => congr_exp (congr h fun l _ => by simp) fun i hi => by simp [Nat.mod_eq_of_lt hi]
  | j + 1 => by
    have := rotate (rotateN h j)
    refine congr_exp (congr this fun l _ => ?_) fun i hi => ?_
    · simp only [List.rotate_rotate]
      rw [Nat.add_comm]
    · congr 1
      rcases n with _ | n
      · omega
      · simp only [Nat.add_sub_cancel]
        rw [Nat.mod_add_mod]
        congr 2
        rw [Nat.add_one_mul]
        omega

/-- Reflection of the word. -/
theorem reverse {n : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L n ex) :
    (fun l => g l.reverse) ∈ GList P L n (fun j => ex (n - 1 - j)) := by
  have hr := gradedApprox.reflect h
  have hexp : ((fun j : Fin n => ex j) ∘ Fin.rev) = fun j : Fin n => ex (n - 1 - j) := by
    funext j; simp [Fin.val_rev]; congr 1; omega
  rw [hexp] at hr
  refine gradedApprox.congr hr fun x => ?_
  simp only [Function.comp_def]
  rw [Residual.PlaneCalculus.ofFn_rev]

/-- Rotation by `j ≤ n` places, with the exponents in closed form. -/
theorem rotateBy {n : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L n ex)
    {j : ℕ} (hj : j ≤ n) :
    (fun l => g (l.rotate j)) ∈ GList P L n (fun i => ex ((i + n - j) % n)) := by
  refine congr_exp (rotateN h j) fun i hi => ?_
  congr 2
  rcases j with _ | j
  · simp [Nat.mod_eq_of_lt hi]
  · have e : i + (j + 1) * (n - 1) = (i + n - (j + 1)) + j * n := by
      rcases n with _ | n
      · omega
      · simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]
        generalize j * n = jn
        omega
    rw [e, Nat.add_mul_mod_self_right]

/-- `(i + n - j) mod n` is `i - j` when `j ≤ i` and `i + n - j` otherwise. -/
theorem mod_shift {n j i : ℕ} (hj : j ≤ n) (hi : i < n) :
    (i + n - j) % n = if j ≤ i then i - j else i + n - j := by
  split_ifs with h
  · rw [show i + n - j = (i - j) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Adjacent contraction at any position, with the moment of the joint
exponent. -/
theorem contract {m k : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ}
    (h : g ∈ GList P L (m + 2 + k) ex) :
    (fun l => ∑ z, classMoment L (ex m + ex (m + 1)) z * g (l.take m ++ z :: z :: l.drop m)) ∈
      GList P L (m + k) (fun j => if j < m then ex j else ex (j + 2)) := by
  have h1 := cast (rotateBy h (j := k + 2) (by omega)) (show m + 2 + k = 2 + (k + m) by omega)
  have h2 := cast (rotateBy (cap h1) (j := m) (by omega)) (show k + m = m + k by omega)
  have hm0 : (0 + (m + 2 + k) - (k + 2)) % (m + 2 + k) = m := by
    rw [show 0 + (m + 2 + k) - (k + 2) = m by omega, Nat.mod_eq_of_lt (by omega)]
  have hm1 : (1 + (m + 2 + k) - (k + 2)) % (m + 2 + k) = m + 1 := by
    rw [show 1 + (m + 2 + k) - (k + 2) = m + 1 by omega, Nat.mod_eq_of_lt (by omega)]
  simp only [hm0, hm1] at h2
  refine congr_exp (congr h2 fun l hl => ?_) fun j hj => ?_
  · refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    have hm : m ≤ l.length := by omega
    rw [List.rotate_eq_drop_append_take hm]
    have e : z :: z :: (l.drop m ++ l.take m) = (z :: z :: l.drop m) ++ l.take m := rfl
    rw [e]
    have hlen : (z :: z :: l.drop m).length = k + 2 := by simp; omega
    rw [← hlen, List.rotate_append_length_eq]
  · have ha : (j + (k + m) - m) % (k + m) = if j < m then j + k else j - m := by
      rw [mod_shift (by omega) (by omega)]
      split_ifs <;> omega
    congr 1
    rw [ha]
    split_ifs with h3
    · congr 1
      rw [show j + k + 2 + (m + 2 + k) - (k + 2) = j + (m + 2 + k) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · congr 1
      rw [show j - m + 2 + (m + 2 + k) - (k + 2) = j + 2 by omega]
      exact Nat.mod_eq_of_lt (by omega)

/-- The list of the gathered pins of `x` is the list of `x` followed by the last entry of `x`
    again. -/
theorem ofFn_copyGather {a : ℕ} (x : Fin (a + 1) → Fin L.order) :
    List.ofFn (copyGatherPins (b := 1) x) = List.ofFn x ++ [x (Fin.last a)] := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn]
  rcases Nat.lt_or_ge i (a + 1) with hi | hi
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
    rcases Nat.lt_or_ge i a with hia | hia
    · have : (⟨i, h1⟩ : Fin (a + (1 + 1))) = Fin.castAdd (1 + 1) ⟨i, hia⟩ := rfl
      rw [this, copyGatherPins, Fin.append_left]
      rfl
    · have hia' : i = a := by omega
      subst hia'
      have : (⟨i, h1⟩ : Fin (i + (1 + 1))) = Fin.natAdd i (0 : Fin (1 + 1)) := Fin.ext (by simp)
      rw [this, copyGatherPins, Fin.append_right]
      rfl
  · have hia' : i = a + 1 := by omega
    subst hia'
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
    have : (⟨a + 1, h1⟩ : Fin (a + (1 + 1))) = Fin.natAdd a (1 : Fin (1 + 1)) := Fin.ext (by simp)
    rw [this, copyGatherPins, Fin.append_right]

/-- The last two positions identified. -/
theorem mergeLast {a : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L (a + 2) ex) :
    (fun l => g (l ++ l.drop a)) ∈
      GList P L (a + 1) (fun j => if j < a then ex j else ex a + ex (a + 1)) := by
  have hm := gradedApprox.merge (a := a) (b := 1) (T := fun x => g (List.ofFn x)) h
  have hexp : mergeExp (fun j : Fin (a + (1 + 1)) => ex j) =
      fun j : Fin (a + 1) => if (j : ℕ) < a then ex j else ex a + ex (a + 1) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
      rw [this, mergeExp, Fin.append_right]
      simp [Fin.sum_univ_two]
    · have : Fin.castSucc i = Fin.castAdd 1 i := rfl
      rw [this, mergeExp, Fin.append_left]
      simp [i.isLt]
  rw [hexp] at hm
  refine gradedApprox.congr hm fun x => ?_
  have hd : (List.ofFn x).drop a = [x (Fin.last a)] := by
    rw [List.ofFn_succ', List.concat_eq_append, List.drop_append, List.length_ofFn,
      List.drop_eq_nil_of_le (by simp), Nat.sub_self, List.drop_zero, List.nil_append]
  simp only [ofFn_copyGather, hd]

/-- Rotating `u ++ v` by the length of `u` gives `v ++ u`. -/
theorem rotate_len_append {α : Type} (u v : List α) : (u ++ v).rotate u.length = v ++ u := by
  rw [List.rotate_append_length_eq]

/-- For `l = A0 ++ [a] ++ [b] ++ Bt` with `|A0| = m` and `|Bt| = k`, the word `w` obtained from `l`
    by the insertion rotations has its first `m + 1 + k` entries, rotated by `k`, equal to `A0 ++
    [a] ++ Bt`, and its remaining entries equal to `[a, b]`. -/
theorem insert_list_eq {m k : ℕ} (A0 Bt : List (Fin L.order)) (a b : Fin L.order) (hA : A0.length = m)
    (hB : Bt.length = k) :
    let l := A0 ++ [a] ++ [b] ++ Bt
    let w := (l.rotate (m + 1) ++ (l.rotate (m + 1)).drop (m + 1 + k)).rotate 1
    (w.take (m + 1 + k)).rotate k = A0 ++ [a] ++ Bt ∧ w.drop (m + 1 + k) = [a, b] := by
  intro l w
  have h1 : l.rotate (m + 1) = [b] ++ Bt ++ A0 ++ [a] := by
    have : (A0 ++ [a]).length = m + 1 := by simp [hA]
    simp only [l]
    rw [show A0 ++ [a] ++ [b] ++ Bt = (A0 ++ [a]) ++ ([b] ++ Bt) by simp, ← this, rotate_len_append]
    simp
  have h2 : (l.rotate (m + 1)).drop (m + 1 + k) = [a] := by
    rw [h1]
    have : ([b] ++ Bt ++ A0).length = m + 1 + k := by simp [hA, hB]; omega
    rw [← this, List.drop_left]
  have h3 : w = Bt ++ A0 ++ [a] ++ [a] ++ [b] := by
    simp only [w]
    rw [h2, h1]
    have : ([b] : List (Fin L.order)).length = 1 := rfl
    rw [show [b] ++ Bt ++ A0 ++ [a] ++ [a] = [b] ++ (Bt ++ A0 ++ [a] ++ [a]) by simp, ← this,
      rotate_len_append]
  rw [h3]
  have hl : (Bt ++ A0 ++ [a]).length = m + 1 + k := by simp [hA, hB]; omega
  constructor
  · rw [show Bt ++ A0 ++ [a] ++ [a] ++ [b] = (Bt ++ A0 ++ [a]) ++ [a, b] by simp, ← hl, List.take_left,
      show Bt ++ A0 ++ [a] = Bt ++ (A0 ++ [a]) by simp, ← hB, rotate_len_append]
  · rw [show Bt ++ A0 ++ [a] ++ [a] ++ [b] = (Bt ++ A0 ++ [a]) ++ [a, b] by simp, ← hl, List.drop_left]

/-- **A binary attached after the position `m`**: its first mark is
identified with the mark at `m` and its second mark becomes the position
`m + 1`. -/
theorem insertAfter {m k : ℕ} {ex exB : ℕ → ℕ} {g B : List (Fin L.order) → ℂ}
    (h : g ∈ GList P L (m + 1 + k) ex) (hB : B ∈ GList P L 2 exB) :
    ∃ g' ∈ GList P L (m + 2 + k) (fun j => if j < m then ex j else if j = m then ex m + exB 0
        else if j = m + 1 then exB 1 else ex (j - 1)),
      ∀ A0 Bt a b, A0.length = m → Bt.length = k →
        g' (A0 ++ [a] ++ [b] ++ Bt) = g (A0 ++ [a] ++ Bt) * B [a, b] := by
  have s1 := rotateBy h (j := k) (by omega)
  have s2 := juxt s1 hB
  have s3 := rotateBy s2 (j := 1) (by omega)
  have s4 := mergeLast (a := m + 1 + k) s3
  have s5 := cast (rotateBy s4 (j := m + 1) (by omega)) (show m + 1 + k + 1 = m + 2 + k by omega)
  refine ⟨_, congr_exp s5 fun j hj => ?_, fun A0 Bt a b hA hB' => ?_⟩
  · congr 1
    set n := m + 1 + k with hn
    have md : ∀ x y : ℕ, x < y → x % y = x := fun x y h => Nat.mod_eq_of_lt h
    have mdr : ∀ x y : ℕ, x < y → (x + y) % y = x := fun x y h => by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h]
    by_cases c1 : j < m
    · rw [show j + (n + 1) - (m + 1) = j + k + 1 by omega, md _ _ (by omega)]
      simp only [show j + k + 1 < n by omega, ↓reduceIte, c1]
      rw [show j + k + 1 + (n + 2) - 1 = (j + k) + (n + 2) by omega, mdr _ _ (by omega)]
      simp only [show j + k < n by omega, ↓reduceIte]
      rw [show j + k + n - k = j + n by omega, mdr _ _ (by omega)]
    · by_cases c2 : j = m
      · subst c2
        rw [show j + (n + 1) - (j + 1) = n by omega, md _ _ (by omega)]
        simp only [lt_irrefl, ↓reduceIte]
        rw [show n + (n + 2) - 1 = (n - 1) + (n + 2) by omega, mdr _ _ (by omega),
          show n + 1 + (n + 2) - 1 = n + (n + 2) by omega, mdr _ _ (by omega)]
        simp only [show n - 1 < n by omega, ↓reduceIte, lt_irrefl, Nat.sub_self]
        rw [show n - 1 + n - k = j + n by omega, mdr _ _ (by omega)]
      · by_cases c3 : j = m + 1
        · subst c3
          rw [show m + 1 + (n + 1) - (m + 1) = 0 + (n + 1) by omega, mdr _ _ (by omega)]
          simp only [show (0 : ℕ) < n by omega, ↓reduceIte, c1, c2]
          rw [show 0 + (n + 2) - 1 = n + 1 by omega, md _ _ (by omega)]
          simp only [show ¬ (n + 1 < n) by omega, ↓reduceIte, show n + 1 - n = 1 by omega]
        · rw [show j + (n + 1) - (m + 1) = (j - m - 1) + (n + 1) by omega, mdr _ _ (by omega)]
          simp only [show j - m - 1 < n by omega, ↓reduceIte, c1, c2, c3]
          rw [show j - m - 1 + (n + 2) - 1 = (j - m - 2) + (n + 2) by omega, mdr _ _ (by omega)]
          simp only [show j - m - 2 < n by omega, ↓reduceIte]
          rw [show j - m - 2 + n - k = j - 1 by omega, md _ _ (by omega)]
  · obtain ⟨e1, e2⟩ := insert_list_eq A0 Bt a b hA hB'
    rw [e1, e2]

/-- **A binary attached before the position `m`**: its first mark is
identified with the mark at `m` and its second mark becomes the new
position `m`. -/
theorem insertBefore {m k : ℕ} {ex exB : ℕ → ℕ} {g B : List (Fin L.order) → ℂ}
    (h : g ∈ GList P L (m + 1 + k) ex) (hB : B ∈ GList P L 2 exB) :
    ∃ g' ∈ GList P L (m + 2 + k) (fun j => if j < m then ex j else if j = m then exB 1
        else if j = m + 1 then ex m + exB 0 else ex (j - 1)),
      ∀ A0 Bt a b, A0.length = m → Bt.length = k →
        g' (A0 ++ [b] ++ [a] ++ Bt) = g (A0 ++ [a] ++ Bt) * B [a, b] := by
  have r1 := cast (reverse h) (show m + 1 + k = k + 1 + m by omega)
  obtain ⟨g2, hg2, hv2⟩ := insertAfter (m := k) (k := m) r1 hB
  have r3 := cast (reverse hg2) (show k + 2 + m = m + 2 + k by omega)
  refine ⟨_, congr_exp r3 fun j hj => ?_, fun A0 Bt a b hA hB' => ?_⟩
  · congr 1
    split_ifs <;> first | omega | (congr 1; omega) | (congr 2; omega)
  · have e1 : (A0 ++ [b] ++ [a] ++ Bt).reverse = Bt.reverse ++ [a] ++ [b] ++ A0.reverse := by simp
    rw [e1, hv2 Bt.reverse A0.reverse a b (by simp [hB']) (by simp [hA])]
    congr 1
    simp

end GList

end SymPlGH.Hardness.Ordinary.Coupon
