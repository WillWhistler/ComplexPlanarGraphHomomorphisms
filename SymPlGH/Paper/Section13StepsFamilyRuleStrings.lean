module

public import SymPlGH.Paper.Section13StepsFamilyRule
public import SymPlGH.Paper.Section13StepsFamilyRuleRule
public import SymPlGH.Paper.Section13StepsFamilyRuleFused

@[expose] public section

attribute [local simp] Function.swap

/-!
# Several label wires: strings of several wires as strings of one label set (Lemma 13.17)

The label wires `L_s` of a family are placed in the label set `Pt = Σ s, X s`, the kind of a label
being its first component. A label string of the kinds `u` is then a string of `Pt` of length
`|u|` (`strPts`), and the strings of the kinds `u` span the sector of the strings of `Pt` whose
labels have the kinds `u`; `strEmb u` is the isometric embedding of the space of the strings of the
kinds `u` into the space of the strings of `Pt` of length `|u|`.

A formal diagram of the wires (`WireDiagram`) is carried to a formal diagram of the label set `Pt`
with the kind map `Sigma.fst` (`toK`): the copying tensor and the vector `1_s` of the wire `L_s`
become `cp` and `1_s`, the exchange of the kinds `s, t` becomes the generator `s`. The embedding
intertwines the values (`toK_eval`): `(toK f).eval s ∘ strEmb u = strEmb v ∘ f.eval P` whenever `s`
restricted to the kinds `s, t` is `P s t` for all kinds. Hence `tr(f^* g)` in either sense is the
value of one closed formal diagram of `Pt`, the legs closed by cups of the kinds `u`
(`trace_toK`), and is the same for the passages and for the exchanges (`famTrace_eq`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyRule

open Equiv SymPlGH.Paper.Coordinates SymPlGH.Evaluation.Frames
open scoped Matrix

-- The product of matrices is the matrix product, ahead of the product of `CStarMatrix`, which is
-- also a default instance; products whose type is not yet known are then elaborated as matrix products.
attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Embed

variable {σ : Type} [DecidableEq σ] {X : σ → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- The label at the place `i` of a label string. -/
def strGet : ∀ (u : List σ), KindStr X u → ∀ i, i < u.length → Σ s, X s
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | s :: _, x, 0, _ => ⟨s, x.1⟩
  | _ :: u, x, i + 1, h => strGet u x.2 i (Nat.lt_of_succ_lt_succ h)

theorem strGet_congr (u : List σ) (x : KindStr X u) {i j : ℕ} (hij : i = j) (h : i < u.length)
    (h' : j < u.length) : strGet u x i h = strGet u x j h' := by
  subst hij; rfl

theorem strGet_fst : ∀ (u : List σ) (x : KindStr X u) (i : ℕ) (h : i < u.length),
    (strGet u x i h).1 = u.get ⟨i, h⟩
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: u, x, i + 1, h => strGet_fst u x.2 i (Nat.lt_of_succ_lt_succ h)

/-- **A label string as a string of `Pt`.** -/
def strPts (u : List σ) (x : KindStr X u) : Fin u.length → Σ s, X s := fun i => strGet u x i.1 i.2

theorem strPts_fst (u : List σ) (x : KindStr X u) (i : Fin u.length) : (strPts u x i).1 = u.get i :=
  strGet_fst u x i.1 i.2

theorem strPts_injective : ∀ u : List σ, Function.Injective (strPts (X := X) u)
  | [] => fun x y _ => Subsingleton.elim (α := Unit) x y
  | s :: u => by
    intro x y h
    have h0 := congrFun h ⟨0, Nat.succ_pos _⟩
    have ht : strPts u x.2 = strPts u y.2 :=
      funext fun i => congrFun h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    have h1 : x.1 = y.1 := eq_of_heq (Sigma.mk.inj_iff.mp h0).2
    exact Prod.ext h1 (strPts_injective u ht)

theorem strPts_surj : ∀ (u : List σ) (y : Fin u.length → Σ s, X s), (∀ i, (y i).1 = u.get i) →
    ∃ x, strPts u x = y
  | [], y, _ => ⟨(() : Unit), funext fun i => i.elim0⟩
  | s :: u, y, h => by
    obtain ⟨x, hx⟩ := strPts_surj u (fun i => y i.succ) (fun i => h i.succ)
    have h0 : (y 0).1 = s := h 0
    obtain ⟨a, ha⟩ : ∃ a : X s, y 0 = ⟨s, a⟩ := by
      rcases hy : y 0 with ⟨s', a⟩
      rw [hy] at h0
      subst h0
      exact ⟨a, rfl⟩
    refine ⟨((a, x) : X s × KindStr X u), funext fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ha.symm
    · exact congrFun hx i

/-- The strings of the kinds `u` are the strings of `Pt` whose labels have the kinds `u`. -/
theorem sum_strPts [Fintype σ] (u : List σ) (f : (Fin u.length → Σ s, X s) → ℂ) :
    ∑ x : KindStr X u, f (strPts u x) = ∑ y, if (∀ i, (y i).1 = u.get i) then f y else 0 := by
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun y : Fin u.length → Σ s, X s => ∀ i, (y i).1 = u.get i) =
      Finset.univ.map ⟨strPts u, strPts_injective u⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact strPts_surj u y h
    · rintro ⟨x, rfl⟩ i; exact strPts_fst u x i
  rw [e, Finset.sum_map]
  rfl

theorem strGet_append : ∀ (u u' : List σ) (x : KindStr X (u ++ u')) (i : ℕ) (h : i < (u ++ u').length),
    strGet (u ++ u') x i h = if h' : i < u.length then strGet u (strAppend X u u' x).1 i h'
      else strGet u' (strAppend X u u' x).2 (i - u.length)
        (by rw [List.length_append] at h; omega)
  | [], u', x, i, h => by
    rw [dif_neg (show ¬ i < ([] : List σ).length from Nat.not_lt_zero i)]
    exact strGet_congr u' x (Nat.sub_zero i).symm _ _
  | s :: u, u', x, 0, h => by
    rw [dif_pos (show 0 < (s :: u).length from Nat.succ_pos _)]
    rfl
  | s :: u, u', x, i + 1, h => by
    have ih := strGet_append u u' x.2 i (Nat.lt_of_succ_lt_succ h)
    change strGet (u ++ u') x.2 i _ = _
    rw [ih]
    by_cases hi : i < u.length
    · rw [dif_pos hi, dif_pos (show i + 1 < (s :: u).length from Nat.succ_lt_succ hi)]
      rfl
    · rw [dif_neg hi, dif_neg (show ¬ i + 1 < (s :: u).length from
        fun h' => hi (Nat.lt_of_succ_lt_succ h'))]
      exact strGet_congr u' _ (by simp) _ _

theorem strPts_append_left (u u' : List σ) (x : KindStr X (u ++ u')) :
    (fun i : Fin u.length => strPts (u ++ u') x (finCongr (List.length_append).symm
      (Fin.castAdd u'.length i))) = strPts u (strAppend X u u' x).1 := by
  funext i
  simp only [strPts, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
  rw [strGet_append, dif_pos i.2]

theorem strPts_append_right (u u' : List σ) (x : KindStr X (u ++ u')) :
    (fun i : Fin u'.length => strPts (u ++ u') x (finCongr (List.length_append).symm
      (Fin.natAdd u.length i))) = strPts u' (strAppend X u u' x).2 := by
  funext i
  simp only [strPts, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
  rw [strGet_append, dif_neg (by omega)]
  exact strGet_congr u' _ (by omega) _ _

theorem eq_strPts_append_iff (u u' : List σ) (x : KindStr X (u ++ u'))
    (y : Fin (u ++ u').length → Σ s, X s) :
    y = strPts (u ++ u') x ↔
      ((fun i : Fin u.length => y (finCongr (List.length_append).symm (Fin.castAdd u'.length i))) =
          strPts u (strAppend X u u' x).1 ∧
        (fun i : Fin u'.length => y (finCongr (List.length_append).symm (Fin.natAdd u.length i))) =
          strPts u' (strAppend X u u' x).2) := by
  constructor
  · rintro rfl
    exact ⟨strPts_append_left u u' x, strPts_append_right u u' x⟩
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hj : j.1 < u.length
    · have e : j = finCongr (List.length_append).symm (Fin.castAdd u'.length ⟨j.1, hj⟩) :=
        Fin.ext rfl
      rw [e]
      have := congrFun h1 ⟨j.1, hj⟩
      rw [this, ← strPts_append_left u u' x]
    · have hj' : j.1 - u.length < u'.length := by
        have := j.2
        have hl : (u ++ u').length = u.length + u'.length := List.length_append
        omega
      have e : j = finCongr (List.length_append).symm (Fin.natAdd u.length ⟨j.1 - u.length, hj'⟩) :=
        Fin.ext (by simp; omega)
      rw [e]
      have := congrFun h2 ⟨j.1 - u.length, hj'⟩
      rw [this, ← strPts_append_right u u' x]

variable [Fintype σ]

/-- **The embedding** of the space of the strings of the kinds `u` into the space of the strings of
`Pt` of length `|u|`. -/
def strEmb (u : List σ) : Matrix (Fin u.length → Σ s, X s) (KindStr X u) ℂ :=
  Matrix.of fun y x => if y = strPts u x then 1 else 0

theorem mul_strEmb_apply {α : Type} (u : List σ) (M : Matrix α (Fin u.length → Σ s, X s) ℂ) (y : α)
    (x : KindStr X u) : (M * strEmb (X := X) u) y x = M y (strPts u x) := by
  rw [Matrix.mul_apply]
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem strEmb_mul_apply {β : Type} (u : List σ) (A : Matrix (KindStr X u) β ℂ)
    (y : Fin u.length → Σ s, X s) (b : β) :
    (strEmb (X := X) u * A) y b = ∑ z, (if y = strPts u z then 1 else 0) * A z b := by
  rw [Matrix.mul_apply]
  rfl

theorem strEmb_adj_mul (u : List σ) :
    ((strEmb (X := X) u)ᴴ * strEmb (X := X) u : Matrix (KindStr X u) (KindStr X u) ℂ) = 1 := by
  ext x x'
  rw [mul_strEmb_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  simp only [strEmb, Matrix.of_apply, (strPts_injective u).eq_iff]
  by_cases h : x = x'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

/-- The trace of a compressed map is a sum over the sector of the kinds `u`. -/
theorem trace_strEmb (u : List σ) (N : Matrix (Fin u.length → Σ s, X s) (Fin u.length → Σ s, X s) ℂ) :
    Matrix.trace ((strEmb (X := X) u)ᴴ * N * strEmb (X := X) u : Matrix (KindStr X u) (KindStr X u) ℂ) =
      ∑ y, if (∀ i, (y i).1 = u.get i) then N y y else 0 := by
  rw [← sum_strPts u (fun y => N y y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [mul_strEmb_apply]
  simp only [Matrix.conjTranspose_apply, strEmb, Matrix.of_apply]
  rw [Finset.sum_eq_single (strPts u x)]
  · simp
  · intro y _ hy; rw [if_neg hy, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end Embed

section Generators

variable {σ : Type} [DecidableEq σ] [Fintype σ] {X : σ → Type} [∀ s, Fintype (X s)]
  [∀ s, DecidableEq (X s)]

theorem sigma_eq_mk : ∀ (p : Σ s, X s) {s : σ}, p.1 = s → ∃ a : X s, p = ⟨s, a⟩
  | ⟨_, a⟩, _, rfl => ⟨a, rfl⟩

theorem kinds_of_eq_strPts {u : List σ} {y : Fin u.length → Σ s, X s} {z : KindStr X u}
    (h : y = strPts u z) (i : Fin u.length) : (y i).1 = u.get i := by
  rw [h]; exact strPts_fst u z i

/-- The string of one label. -/
def str1 {s : σ} (a : X s) : KindStr X [s] := (a, ())

/-- The string of two labels. -/
def str2 {s t : σ} (a : X s) (b : X t) : KindStr X [s, t] := (a, b, ())

theorem str1_eta {s : σ} (z : KindStr X [s]) : z = str1 z.1 := rfl

theorem str2_eta {s t : σ} (z : KindStr X [s, t]) : z = str2 z.1 z.2.1 := rfl

/-- The empty string. -/
def str0 : KindStr X [] := ()

theorem str0_eq (z : KindStr X []) : z = str0 := rfl

theorem eq_strPts_one {s : σ} (y : Fin 1 → Σ s, X s) (a : X s) :
    y = strPts [s] (str1 a) ↔ y 0 = ⟨s, a⟩ :=
  ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩

theorem eq_strPts_two {s t : σ} (y : Fin 2 → Σ s, X s) (a : X s) (b : X t) :
    y = strPts [s, t] (str2 a b) ↔ y 0 = ⟨s, a⟩ ∧ y 1 = ⟨t, b⟩ :=
  ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => funext fun i => by
    fin_cases i
    exacts [h.1, h.2]⟩

theorem sigma_mk_eq_iff {s : σ} (a b : X s) : (⟨s, a⟩ : Σ s, X s) = ⟨s, b⟩ ↔ a = b :=
  ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2, fun h => h ▸ rfl⟩

theorem cp_strEmb (s : σ) :
    (cpM (Σ s, X s) * strEmb (X := X) [s] : Matrix _ (KindStr X [s]) ℂ) = strEmb [s, s] * scp X s := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (str2 x.1 x.1)]
  · show (if y 0 = ⟨s, x.1⟩ ∧ y 1 = ⟨s, x.1⟩ then (1 : ℂ) else 0) =
      (if y = strPts [s, s] (str2 x.1 x.1) then 1 else 0) * (if x.1 = x.1 ∧ x.1 = x.1 then 1 else 0)
    rw [if_pos (show x.1 = x.1 ∧ x.1 = x.1 from ⟨rfl, rfl⟩), mul_one]
    exact if_congr (eq_strPts_two y x.1 x.1).symm rfl rfl
  · intro z _ hz
    rw [str2_eta z] at hz ⊢
    show (if y = strPts [s, s] (str2 z.1 z.2.1) then (1 : ℂ) else 0) *
      (if z.1 = x.1 ∧ z.2.1 = x.1 then 1 else 0) = 0
    by_cases h : z.1 = x.1 ∧ z.2.1 = x.1
    · rw [h.1, h.2] at hz; exact absurd rfl hz
    · rw [if_neg h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cpAdj_strEmb (s : σ) :
    ((cpM (Σ s, X s))ᴴ * strEmb (X := X) [s, s] : Matrix _ (KindStr X [s, s]) ℂ) =
      strEmb [s] * (scp X s)ᴴ := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (str1 x.1)]
  · show star (if (⟨s, x.1⟩ : Σ s, X s) = y 0 ∧ (⟨s, x.2.1⟩ : Σ s, X s) = y 0 then (1 : ℂ) else 0) =
      (if y = strPts [s] (str1 x.1) then 1 else 0) * star (if x.1 = x.1 ∧ x.2.1 = x.1 then 1 else 0)
    have key : ((⟨s, x.1⟩ : Σ s, X s) = y 0 ∧ (⟨s, x.2.1⟩ : Σ s, X s) = y 0) ↔
        (y 0 = ⟨s, x.1⟩ ∧ x.2.1 = x.1) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1.symm, (sigma_mk_eq_iff _ _).mp (h2.trans h1.symm)⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
        exact ⟨rfl, rfl⟩
    rw [if_congr key rfl rfl, if_congr (eq_strPts_one y x.1) rfl rfl]
    by_cases h0 : y 0 = ⟨s, x.1⟩ <;> by_cases h1 : x.2.1 = x.1 <;> simp [h0, h1]
  · intro z _ hz
    rw [str1_eta z] at hz ⊢
    show (if y = strPts [s] (str1 z.1) then (1 : ℂ) else 0) *
      star (if x.1 = z.1 ∧ x.2.1 = z.1 then 1 else 0) = 0
    by_cases h : x.1 = z.1 ∧ x.2.1 = z.1
    · rw [← h.1] at hz; exact absurd rfl hz
    · rw [if_neg h, star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ones_strEmb (s : σ) :
    (onesK (Sigma.fst : (Σ s, X s) → σ) s * strEmb (X := X) [] : Matrix _ (KindStr X []) ℂ) =
      strEmb [s] * sones X s := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  show (if (y 0).1 = s then (1 : ℂ) else 0) = ∑ z : KindStr X [s], (if y = strPts [s] z then 1 else 0) * 1
  by_cases h : (y 0).1 = s
  · obtain ⟨a, ha⟩ := sigma_eq_mk (y 0) h
    rw [if_pos h, Finset.sum_eq_single (str1 a)]
    · rw [if_congr (eq_strPts_one y a) rfl rfl, if_pos ha, mul_one]
    · intro z _ hz
      rw [str1_eta z] at hz ⊢
      rw [if_congr (eq_strPts_one y z.1) rfl rfl, ha, if_neg, zero_mul]
      intro h'
      exact hz (by rw [(sigma_mk_eq_iff _ _).mp h'])
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    split_ifs with hy
    · exact (h (kinds_of_eq_strPts (u := [s]) hy 0)).elim
    · rw [zero_mul]

theorem onesAdj_strEmb (s : σ) :
    ((onesK (Sigma.fst : (Σ s, X s) → σ) s)ᴴ * strEmb (X := X) [s] : Matrix _ (KindStr X [s]) ℂ) =
      strEmb [] * (sones X s)ᴴ := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (str0 : KindStr X [])]
  · show star (if s = s then (1 : ℂ) else 0) =
      (if y = strPts [] (str0 : KindStr X []) then 1 else 0) * star (1 : ℂ)
    rw [if_pos rfl, if_pos (funext fun i => i.elim0), one_mul]
  · intro z _ hz; exact absurd (str0_eq z) hz
  · intro h; exact absurd (Finset.mem_univ _) h

theorem basis_strEmb (s : σ) (a : X s) :
    (basisM (Σ s, X s) ⟨s, a⟩ * strEmb (X := X) [] : Matrix _ (KindStr X []) ℂ) =
      strEmb [s] * sbasis X s a := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (str1 a)]
  · show (if y 0 = ⟨s, a⟩ then (1 : ℂ) else 0) =
      (if y = strPts [s] (str1 a) then 1 else 0) * (if a = a then 1 else 0)
    rw [if_pos (show a = a from rfl), mul_one]
    exact if_congr (eq_strPts_one y a).symm rfl rfl
  · intro z _ hz
    rw [str1_eta z] at hz ⊢
    show (if y = strPts [s] (str1 z.1) then (1 : ℂ) else 0) * (if z.1 = a then 1 else 0) = 0
    by_cases h : z.1 = a
    · rw [h] at hz; exact absurd rfl hz
    · rw [if_neg h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem basisAdj_strEmb (s : σ) (a : X s) :
    ((basisM (Σ s, X s) ⟨s, a⟩)ᴴ * strEmb (X := X) [s] : Matrix _ (KindStr X [s]) ℂ) =
      strEmb [] * (sbasis X s a)ᴴ := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (str0 : KindStr X [])]
  · show star (if (⟨s, x.1⟩ : Σ s, X s) = ⟨s, a⟩ then (1 : ℂ) else 0) =
      (if y = strPts [] (str0 : KindStr X []) then 1 else 0) * star (if x.1 = a then 1 else 0)
    rw [if_pos (show y = strPts [] (str0 : KindStr X []) from funext fun i => i.elim0), one_mul,
      if_congr (sigma_mk_eq_iff x.1 a) rfl rfl]
  · intro z _ hz; exact absurd (str0_eq z) hz
  · intro h; exact absurd (Finset.mem_univ _) h

theorem exch_strEmb (s t : σ) :
    (exchM (Σ s, X s) * strEmb (X := X) [s, t] : Matrix _ (KindStr X [s, t]) ℂ) =
      strEmb [t, s] * spass X s t (sexch X s t) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (str2 x.2.1 x.1)]
  · show (if y 0 = ⟨t, x.2.1⟩ ∧ y 1 = ⟨s, x.1⟩ then (1 : ℂ) else 0) =
      (if y = strPts [t, s] (str2 x.2.1 x.1) then 1 else 0) *
        (if x.2.1 = x.2.1 ∧ x.1 = x.1 then 1 else 0)
    rw [if_pos (show x.2.1 = x.2.1 ∧ x.1 = x.1 from ⟨rfl, rfl⟩), mul_one]
    exact if_congr (eq_strPts_two y x.2.1 x.1).symm rfl rfl
  · intro z _ hz
    rw [str2_eta z] at hz ⊢
    show (if y = strPts [t, s] (str2 z.1 z.2.1) then (1 : ℂ) else 0) *
      (if z.1 = x.2.1 ∧ z.2.1 = x.1 then 1 else 0) = 0
    by_cases h : z.1 = x.2.1 ∧ z.2.1 = x.1
    · rw [h.1, h.2] at hz; exact absurd rfl hz
    · rw [if_neg h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end Generators

section Fused

variable {σ : Type} [DecidableEq σ] [Fintype σ] (F : CodeFamily σ)

theorem fR_strEmb (s t : σ) :
    (F.fR * strEmb (X := F.X) [s, t] : Matrix _ (KindStr F.X [s, t]) ℂ) =
      strEmb [t, s] * spass F.X s t (F.cross s t) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [CodeFamily.fR_apply]
  show F.fusedCross (y 0, y 1) (⟨s, x.1⟩, ⟨t, x.2.1⟩) = ∑ z : KindStr F.X [t, s],
    (if y = strPts [t, s] z then 1 else 0) * F.cross s t (z.1, z.2.1) (x.1, x.2.1)
  by_cases hk : (y 0).1 = t ∧ (y 1).1 = s
  · obtain ⟨b, hb⟩ := sigma_eq_mk (y 0) hk.1
    obtain ⟨a, ha⟩ := sigma_eq_mk (y 1) hk.2
    rw [Finset.sum_eq_single (str2 b a)]
    · rw [if_congr (eq_strPts_two y b a) rfl rfl, if_pos ⟨hb, ha⟩, one_mul, hb, ha,
        CodeFamily.fusedCross_mk]
      rfl
    · intro z _ hz
      rw [str2_eta z] at hz ⊢
      rw [if_congr (eq_strPts_two y z.1 z.2.1) rfl rfl, hb, ha, if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      exact hz (by rw [(sigma_mk_eq_iff _ _).mp h1, (sigma_mk_eq_iff _ _).mp h2])
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [F.fusedCross_eq_zero _ _ (by
      by_contra hc
      push_neg at hc
      exact hk ⟨hc.2.symm, hc.1.symm⟩)]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    split_ifs with hy
    · exact (hk ⟨kinds_of_eq_strPts (u := [t, s]) hy 0, kinds_of_eq_strPts (u := [t, s]) hy 1⟩).elim
    · rw [zero_mul]

end Fused

section Close

variable {I : Type} [Fintype I] [DecidableEq I] {σ : Type} [DecidableEq σ] [Fintype σ] {κ : I → σ}
  {S : Set I}

/-- Transport of a formal diagram along equations between numbers of places. -/
def DiagramK.castD {j j' k k' : ℕ} (h : j = j') (h' : k = k') (D : DiagramK κ S j k) :
    DiagramK κ S j' k' :=
  match j', k', h, h' with
  | _, _, rfl, rfl => D

theorem DiagramK.eval_castD (s : Mat I 2 2) {j j' k k' : ℕ} (h : j = j') (h' : k = k')
    (D : DiagramK κ S j k) : (D.castD h h').eval s = castOp h' h (D.eval s) := by
  subst h h'; rfl

/-- **Closing the legs by cups of given kinds** gives the sum of the diagonal entries on the strings of
those kinds. -/
theorem DiagramK.eval_closeK_kinds {s : Mat I 2 2} :
    ∀ (n : ℕ) (ks : Fin n → σ) (t : DiagramK κ S n n),
      (t.closeK n ks).eval s =
        (∑ y : Fin n → I, if (∀ i, κ (y i) = ks i) then t.eval s y y else 0) • (1 : Mat I 0 0)
  | 0, ks, t => by
    rw [DiagramK.closeK]
    conv_lhs => rw [mat_zero_eq (t.eval s)]
    congr 1
  | n + 1, ks, t => by
    rw [DiagramK.closeK, DiagramK.eval_closeK_kinds n, DiagramK.eval_ptrK]
    congr 1
    simp only [ptraceK, Matrix.of_apply]
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => I)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsn : ∀ c, (Fin.snocEquiv (fun _ : Fin (n + 1) => I)) (c, y) = Fin.snoc y c :=
      fun c => rfl
    simp only [hsn]
    have key : ∀ c, (∀ i, κ (Fin.snoc (α := fun _ => I) y c i) = ks i) ↔
        ((∀ i : Fin n, κ (y i) = ks i.castSucc) ∧ κ c = ks (Fin.last n)) := by
      intro c
      rw [Fin.forall_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [key]
    by_cases h : ∀ i : Fin n, κ (y i) = ks i.castSucc
    · simp [h]
    · simp [h]

end Close

section Translate

variable {σ : Type} [DecidableEq σ] [Fintype σ] {X : σ → Type} [∀ s, Fintype (X s)]
  [∀ s, DecidableEq (X s)] (S : ∀ s, Set (X s))

/-- A generator of the diagrams of the wires as a generator of the label set `Pt`. -/
def genToK : {u v : List σ} → FamGen X S u v →
    GenK (Sigma.fst : (Σ s, X s) → σ) {p : Σ s, X s | p.2 ∈ S p.1} u.length v.length
  | _, _, .cp _ => .cp
  | _, _, .cpAdj _ => .cpAdj
  | _, _, .ones s => .ones s
  | _, _, .onesAdj s => .onesAdj s
  | _, _, .swap _ _ => .swap
  | _, _, .basis s a ha => .basis ⟨s, a⟩ ha
  | _, _, .basisAdj s a ha => .basisAdj ⟨s, a⟩ ha

/-- **A formal diagram of the wires as a formal diagram of the label set `Pt`.** -/
def toK : {u v : List σ} → WireDiagram X S u v →
    DiagramK (Sigma.fst : (Σ s, X s) → σ) {p : Σ s, X s | p.2 ∈ S p.1} u.length v.length
  | _, _, .id u => .id u.length
  | _, _, .gen g => .gen (genToK S g)
  | _, _, .comp f g => .comp (toK f) (toK g)
  | _, _, .tensor f g =>
    (DiagramK.tensor (toK f) (toK g)).castD List.length_append.symm List.length_append.symm

variable {S}

theorem tensor_strEmb {u v u' v' : List σ} {A : Mat (Σ s, X s) v.length u.length}
    {B : Mat (Σ s, X s) v'.length u'.length} {a : SMat X v u} {b : SMat X v' u'}
    (hA : (A * strEmb (X := X) u : Matrix _ (KindStr X u) ℂ) = strEmb v * a)
    (hB : (B * strEmb (X := X) u' : Matrix _ (KindStr X u') ℂ) = strEmb v' * b) :
    (castOp List.length_append.symm List.length_append.symm (juxt A B) * strEmb (X := X) (u ++ u') :
      Matrix _ (KindStr X (u ++ u')) ℂ) = strEmb (v ++ v') * sjuxt a b := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [castOp, Op.map_apply, juxt_apply]
  simp only [Function.comp_apply]
  rw [strPts_append_left, strPts_append_right]
  have eA := congrFun (congrFun hA
    (fun i => y (finCongr List.length_append.symm (Fin.castAdd v'.length i))))
    (strAppend X u u' x).1
  have eB := congrFun (congrFun hB
    (fun i => y (finCongr List.length_append.symm (Fin.natAdd v.length i))))
    (strAppend X u u' x).2
  rw [Matrix.mul_apply, Matrix.mul_apply] at eA eB
  simp only [strEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at eA eB
  rw [eA, eB, Finset.sum_mul_sum]
  rw [← (strAppend X v v').symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  rw [if_congr (eq_strPts_append_iff v v' _ y) rfl rfl]
  simp only [sjuxt, Matrix.of_apply, Equiv.apply_symm_apply]
  simp only [finCongr_apply]
  by_cases h1 : (fun i => y (Fin.cast List.length_append.symm (Fin.castAdd v'.length i))) =
      strPts v z <;>
  by_cases h2 : (fun i => y (Fin.cast List.length_append.symm (Fin.natAdd v.length i))) =
      strPts v' z' <;>
  simp [h1, h2]

/-- **The embedding intertwines the two values** of a formal diagram, if `s` restricted to the kinds
`a, b` is `P a b` for all kinds. -/
theorem toK_eval {s : Mat (Σ s, X s) 2 2} {P : ∀ a b, Matrix (X b × X a) (X a × X b) ℂ}
    (hsw : ∀ a b, (s * strEmb (X := X) [a, b] : Matrix _ (KindStr X [a, b]) ℂ) =
      strEmb [b, a] * spass X a b (P a b)) :
    ∀ {u v : List σ} (t : WireDiagram X S u v),
      ((toK S t).eval s * strEmb (X := X) u : Matrix _ (KindStr X u) ℂ) = strEmb v * t.eval P
  | _, _, .id u => by
    simp only [toK, DiagramK.eval, WireDiagram.eval, Matrix.one_mul, Matrix.mul_one]
  | _, _, .gen g => by
    cases g with
    | cp a => exact cp_strEmb a
    | cpAdj a => exact cpAdj_strEmb a
    | ones a => exact ones_strEmb a
    | onesAdj a => exact onesAdj_strEmb a
    | swap a b => exact hsw a b
    | basis a c _ => exact basis_strEmb a c
    | basisAdj a c _ => exact basisAdj_strEmb a c
  | _, _, .comp f g => by
    simp only [toK, DiagramK.eval, WireDiagram.eval]
    rw [Matrix.mul_assoc, toK_eval hsw f, ← Matrix.mul_assoc, toK_eval hsw g, Matrix.mul_assoc]
  | _, _, .tensor f g => by
    simp only [toK, DiagramK.eval_castD, DiagramK.eval, WireDiagram.eval]
    exact tensor_strEmb (toK_eval hsw f) (toK_eval hsw g)

/-- **`tr(f^* g)` is the value of a closed formal diagram** of `Pt`, the legs closed by cups of the
kinds of the inputs. -/
theorem trace_toK {s : Mat (Σ s, X s) 2 2} (hs : sᴴ = s) {P : ∀ a b, Matrix (X b × X a) (X a × X b) ℂ}
    (hsw : ∀ a b, (s * strEmb (X := X) [a, b] : Matrix _ (KindStr X [a, b]) ℂ) =
      strEmb [b, a] * spass X a b (P a b))
    {u v : List σ} (t t' : WireDiagram X S u v) :
    ((t.eval P)ᴴ * t'.eval P).trace • (1 : Mat (Σ s, X s) 0 0) =
      ((DiagramK.comp (toK S t') (toK S t).adj).closeK u.length (fun i => u.get i)).eval s := by
  rw [DiagramK.eval_closeK_kinds, DiagramK.eval, DiagramK.eval_adj hs]
  congr 1
  rw [← trace_strEmb]
  congr 1
  have h1 := toK_eval hsw t
  have h2 := toK_eval hsw t'
  calc (t.eval P)ᴴ * t'.eval P = (t.eval P)ᴴ * ((strEmb v)ᴴ * strEmb (X := X) v) * t'.eval P := by
        rw [strEmb_adj_mul, Matrix.mul_one]
    _ = (strEmb (X := X) v * t.eval P)ᴴ * (strEmb (X := X) v * t'.eval P) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = ((toK S t).eval s * strEmb (X := X) u)ᴴ * ((toK S t').eval s * strEmb (X := X) u) := by
        rw [h1, h2]
    _ = (strEmb (X := X) u)ᴴ * (((toK S t).eval s)ᴴ * (toK S t').eval s) * strEmb u := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem eval_indep_of_isEmpty [IsEmpty σ] (P P' : ∀ a b, Matrix (X b × X a) (X a × X b) ℂ) :
    ∀ {u v : List σ} (t : WireDiagram X S u v), t.eval P = t.eval P'
  | _, _, .id _ => rfl
  | _, _, .gen g => by
    cases g with
    | cp a => exact (IsEmpty.false a).elim
    | cpAdj a => exact (IsEmpty.false a).elim
    | ones a => exact (IsEmpty.false a).elim
    | onesAdj a => exact (IsEmpty.false a).elim
    | swap a _ => exact (IsEmpty.false a).elim
    | basis a _ _ => exact (IsEmpty.false a).elim
    | basisAdj a _ _ => exact (IsEmpty.false a).elim
  | _, _, .comp f g => by
    simp only [WireDiagram.eval, eval_indep_of_isEmpty P P' f, eval_indep_of_isEmpty P P' g]
  | _, _, .tensor f g => by
    simp only [WireDiagram.eval, eval_indep_of_isEmpty P P' f, eval_indep_of_isEmpty P P' g]

end Translate

/-- **The trace form is the same for the passages and for the exchanges**, the basis vectors of the
labels in `S` being transparent. -/
theorem famTrace_eq {σ : Type} [DecidableEq σ] [Fintype σ] (F : CodeFamily σ) (S : ∀ s, Set (F.X s))
    (htr : ∀ s, ∀ a ∈ S s, ∀ t (y : F.X s × F.X t) (x : F.X t),
      F.cross t s y (x, a) = if y = (a, x) then 1 else 0)
    {u v : List σ} (t t' : WireDiagram F.X S u v) :
    ((t.eval F.cross)ᴴ * t'.eval F.cross).trace =
      ((t.eval (sexch F.X))ᴴ * t'.eval (sexch F.X)).trace := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · rw [eval_indep_of_isEmpty F.cross (sexch F.X) t, eval_indep_of_isEmpty F.cross (sexch F.X) t']
  · have h1 := trace_toK F.fR_adjoint (fR_strEmb F) t t'
    have h2 := trace_toK (isSymmetryK_exchM (Sigma.fst : F.Pt → σ) {p : F.Pt | p.2 ∈ S p.1}).selfAdjoint
      (fun a b => exch_strEmb (X := F.X) a b) t t'
    rw [DiagramK.eval_closed _ (fR_isSymmetryK F S htr)
      (isSymmetryK_exchM (Sigma.fst : F.Pt → σ) {p : F.Pt | p.2 ∈ S p.1}), ← h2] at h1
    have := congrFun (congrFun h1 (fun i => i.elim0)) (fun i => i.elim0)
    simpa using this

end SymPlGH.Paper.StepsFamilyRule
