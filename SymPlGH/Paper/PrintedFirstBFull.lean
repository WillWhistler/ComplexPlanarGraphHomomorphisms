module

public import SymPlGH.Paper.PrintedFirstB

/-!
# Lemmas 14.6 and 14.7 in their printed forms

* `lemma_14_6_full`: Lemma 14.6 (the corner law) for two readouts, with `C` a complex Hadamard matrix and nothing else
  about the wire types.
* `lemma_14_7_full`: Lemma 14.7 for a wire system, where in (a) a factor of a stretch is a hanging readout or, for a
  stretch between two corners of the left side, a free corner `ψ ↦ Q(ψ)` of a right vertex on the right colour wire
  (`IsFreeCornerR`), and likewise with the sides exchanged (`IsFreeCornerL`).

A free corner of the right side is a factor on one letter `c` of dimension `n` (the right colour wire), with the
entries `T(y, [a]) = [y = a]`, so that its factor at the basis vector `e_a` is `Q_a`; the left colour passes the letter
by the passage of `C`: the block `P_{zx}` has the entry `(a', a)` of the bare corner law,
`P_x Q_a = Σ_{z,a'} (P_{zx})_{a'a} Q_{a'} P_z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

open SymPlGH.Decision.Even.Open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Paper.Readouts SymPlGH.Paper.WireSystemLaws
open scoped BigOperators

section Full

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}

/-- **Lemma 14.6 (the corner law)**, in the printed form: for a complex Hadamard matrix `C` (of any order), a
readout `k` of the left side on a string `Z` and a readout `l` of the right side on a string `Z'`, the corner `P_x`
passes `P(k(ζ))` and `Q(l(ζ))` with the blocks `P_{zx}[Z]`, and with the sides exchanged the corner `Q_y` passes
`Q(l(ζ))` and `P(k(ζ))` with the blocks `P'_{ŷy}[Z]`. -/
theorem lemma_14_6_full (hH : Kt.H.IsHadamard) {Z Z' : Word} {k l : ℕ → List ℕ → ℂ}
    (hk : IsReadout Kt false Z k) (hl : IsReadout Kt true Z' l) :
    CornerLawP Kt.q Kt.dim (Kt.pass false) Z (fun ζ => jLeaf Kt.H false (fun x => k x ζ)) ∧
    CornerLawP Kt.q Kt.dim (Kt.pass false) Z' (fun ζ => jLeaf Kt.H true (fun y => l y ζ)) ∧
    CornerLawQ Kt.q Kt.H Kt.dim (Kt.pass true) Z' (fun ζ => jLeaf Kt.H true (fun y => l y ζ)) ∧
    CornerLawQ Kt.q Kt.H Kt.dim (Kt.pass true) Z (fun ζ => jLeaf Kt.H false (fun x => k x ζ)) := by
  rcases Nat.eq_zero_or_pos Kt.q with h0 | hpos
  · refine ⟨fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega),
      fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega)⟩
  · have hn : (Kt.q : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hkopp : OppSquareL Kt.q Kt.H Kt.dim (Kt.pass true) Z k := by simpa using hk.2
    have hlopp : OppSquareR Kt.q Kt.H Kt.dim (Kt.pass false) Z' l := by simpa using hl.2
    exact ⟨cornerLawP_own Kt.H hk.1, cornerLawP_opp Kt.H hH hn hlopp,
      cornerLawQ_own hH hn hl.1, cornerLawQ_opp hH hn hkopp⟩

/-- **Lemma 14.6 (the corner law).** The printed statement: `lemma_14_6_full`. -/
alias lemma_14_6_printed := lemma_14_6_full

/-- **A free corner of a right vertex** as a factor of a stretch between two corners of the left side: a factor of
the right side on one letter `c` of dimension `n` (the right colour wire `𝕍'`), reading `T(y, [a]) = [y = a]` (the
factor `ψ ↦ Q(ψ)`), where the left colour passes `c` by the passage of `C`, `P_{zx}[𝕍'] = P_{zx}`. -/
def IsFreeCornerR (Kt : OpenKit) (F : Fringe) : Prop :=
  F.s = true ∧ ∃ c : Letter, F.w = [c] ∧ Kt.dim c.1 = Kt.q ∧
    (∀ z x a' a, z < Kt.q → x < Kt.q → a' < Kt.q → a < Kt.q →
      Kt.pass false c z x a' a = star (crossingEntry Kt.H x a a' z)) ∧
    ∀ y a, y < Kt.q → a < Kt.q → F.T y [a] = if y = a then 1 else 0

/-- **A free corner of a left vertex** as a factor of a stretch between two corners of the right side: a factor of
the left side on one letter `c` of dimension `n` (the left colour wire `𝕍`), reading `T(x, [a]) = [x = a]` (the
factor `ψ ↦ P(ψ)`), where the right colour passes `c` by the passage of `C`, `P'_{ŷy}[𝕍] = P'_{ŷy}`. -/
def IsFreeCornerL (Kt : OpenKit) (F : Fringe) : Prop :=
  F.s = false ∧ ∃ c : Letter, F.w = [c] ∧ Kt.dim c.1 = Kt.q ∧
    (∀ yh y a' a, yh < Kt.q → y < Kt.q → a' < Kt.q → a < Kt.q →
      Kt.pass true c yh y a' a = crossingEntry Kt.H a' yh y a) ∧
    ∀ x a, x < Kt.q → a < Kt.q → F.T x [a] = if x = a then 1 else 0

/-- The block of a word of one letter. -/
theorem wordBlock_oneLetter (n : ℕ) (h : Blocks ℂ) (c : Letter) (j i a' a : ℕ) (hj : j < n) :
    wordBlock n h [c] j i [a'] [a] = h c j i a' a := by
  simp only [wordBlock]
  rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => by
    have : ¬ j = k.val := fun e => hk (Fin.ext e.symm)
    simp [this]) (by simp)]
  simp

/-- A sum over the assignments of one letter of dimension `n` against the indicator of `c < n`. -/
theorem sumOver_single_indicator (dim : ℕ → ℕ) (cw : Letter) (n : ℕ) (hd : dim cw.1 = n) {T : List ℕ → ℂ}
    {c : ℕ} (hc : c < n) (hT : ∀ i, i < n → T [i] = if c = i then 1 else 0) (g : List ℕ → ℂ) :
    sumOver dim [cw] (fun y' => T y' * g y') = g [c] := by
  show ∑ i : Fin (dim cw.1), sumOver dim [] (fun l => T (i.val :: l) * g (i.val :: l)) = g [c]
  simp only [sumOver]
  rw [Finset.sum_eq_single ⟨c, by omega⟩ (fun i _ hi => by
    have hne : ¬ c = i.val := fun e => hi (Fin.ext e.symm)
    rw [hT i.val (by omega), ite_eq_right hne, zero_mul]) (by simp)]
  rw [hT c hc, ite_eq_left rfl, one_mul]

/-- A free corner of the right side satisfies the opposite square of the left passage. -/
theorem oppSquareR_of_freeCorner {F : Fringe} (hF : IsFreeCornerR Kt F) :
    OppSquareR Kt.q Kt.H Kt.dim (Kt.pass false) F.w F.T := by
  obtain ⟨-, cw, hw, hd, hpass, hT⟩ := hF
  rw [hw]
  intro x f c hx hf hc y hy
  obtain ⟨a, rfl, ha⟩ : ∃ a, y = [a] ∧ a < Kt.dim cw.1 := by
    match y, hy with
    | [a], .cons ha .nil => exact ⟨a, rfl, ha⟩
  rw [hd] at ha
  rw [sumOver_single_indicator Kt.dim cw Kt.q hd hc (fun i hi => hT c i hc hi),
    wordBlock_oneLetter Kt.q _ cw f x c a hf, hpass f x c a hf hx hc ha]
  rw [Finset.sum_eq_single ⟨a, ha⟩ (fun z _ hz => by
    have : ¬ z.val = a := fun e => hz (Fin.ext e)
    rw [hT z.val a z.isLt ha, ite_eq_right this, mul_zero]) (by simp)]
  rw [hT a a ha ha, ite_eq_left rfl, mul_one]

/-- A free corner of the left side satisfies the opposite square of the right passage. -/
theorem oppSquareL_of_freeCorner {F : Fringe} (hF : IsFreeCornerL Kt F) :
    OppSquareL Kt.q Kt.H Kt.dim (Kt.pass true) F.w F.T := by
  obtain ⟨-, cw, hw, hd, hpass, hT⟩ := hF
  rw [hw]
  intro y f c hy hf hc z hz
  obtain ⟨a, rfl, ha⟩ : ∃ a, z = [a] ∧ a < Kt.dim cw.1 := by
    match z, hz with
    | [a], .cons ha .nil => exact ⟨a, rfl, ha⟩
  rw [hd] at ha
  rw [sumOver_single_indicator Kt.dim cw Kt.q hd hf (fun i hi => hT f i hf hi),
    wordBlock_oneLetter Kt.q _ cw c y f a hc, hpass c y f a hc hy hf ha]
  rw [Finset.sum_eq_single ⟨a, ha⟩ (fun x _ hx => by
    have : ¬ x.val = a := fun e => hx (Fin.ext e)
    rw [hT x.val a x.isLt ha, ite_eq_right this, mul_zero]) (by simp)]
  rw [hT a a ha ha, ite_eq_left rfl, mul_one]

/-- Readouts and free corners of the right side pass the corner of the left side. -/
theorem leavesPassP_of_readouts_freeCorners (Fs : List Fringe)
    (hFs : ∀ F ∈ Fs, IsReadout Kt F.s F.w F.T ∨ IsFreeCornerR Kt F) :
    LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) Fs := by
  intro F hF
  rcases hFs F hF with hr | hc
  · exact (leavesPass_of_readouts [F] (fun G hG => by rw [List.mem_singleton.mp hG]; exact hr)).1 F
      List.mem_cons_self
  · rw [hc.1]
    simp only [ite_true]
    exact oppSquareR_of_freeCorner hc

/-- Readouts and free corners of the left side pass the corner of the right side. -/
theorem leavesPassQ_of_readouts_freeCorners (Fs : List Fringe)
    (hFs : ∀ F ∈ Fs, IsReadout Kt F.s F.w F.T ∨ IsFreeCornerL Kt F) :
    LeavesPassQ (H := Kt.H) Kt.dim (Kt.pass true) Fs := by
  intro F hF
  rcases hFs F hF with hr | hc
  · exact (leavesPass_of_readouts [F] (fun G hG => by rw [List.mem_singleton.mp hG]; exact hr)).2 F
      List.mem_cons_self
  · rw [hc.1]
    simp only [Bool.false_eq_true, ite_false]
    exact oppSquareL_of_freeCorner hc

/-- **Lemma 14.7 (the corner law, the vertex rule and the readout, for a wire system)**, in the printed form. Fix a
wire system (a kit with its laws). (a) The corner law for a stretch: a stretch `F` with string `Y` without corner of
the left side, each factor a hanging readout or a free corner `Q(ψ)` of a right vertex on the right colour wire,
satisfies, for all left colours `x, z`, `P_x F(η) = Σ_z F(P_{zx}[Y] η) P_z` and
`P_x F(η) P_z = F(P_{zx}[Y] η) P_z`; and the same with the sides exchanged, for a stretch without corner of the right
side whose factors are hanging readouts or free corners `P(ψ)` of left vertices. (b) The vertex rule: for a string `Y`,
a colour `x` and colours `z₁, …, z_d` of one side, `P_{z_d x}[Y] ⋯ P_{z₁ x}[Y]` is `P_{z₁ x}[Y]` when the colours are
equal and zero otherwise, and `Σ_z P_{zx}[Y] = I`. (c) A readout that is passed: for a readout `k` on `Z` and a
string `X`, `k^X` is a readout of the same side on `X^∨ Z X`; and the product of two readouts of one side on `Z` and
`Z'` is a readout on `Z Z'`. -/
theorem lemma_14_7_full (laws : KitLaws Kt letters decs) :
    -- (a)
    (∀ (Fs : List Fringe), (∀ F ∈ Fs, IsReadout Kt F.s F.w F.T ∨ IsFreeCornerR Kt F) →
      ∀ (x z : Fin Kt.q) (η : List ℕ), Valid Kt.dim (fringeWord Fs) η →
        Pc x * fringeProd Kt.H Fs η =
          ∑ j : Fin Kt.q, sumOver Kt.dim (fringeWord Fs)
            (fun η' => wordBlock Kt.q (Kt.pass false) (fringeWord Fs) j.val x.val η' η •
              (fringeProd Kt.H Fs η' * Pc j)) ∧
        Pc x * fringeProd Kt.H Fs η * Pc z =
          sumOver Kt.dim (fringeWord Fs)
            (fun η' => wordBlock Kt.q (Kt.pass false) (fringeWord Fs) z.val x.val η' η •
              (fringeProd Kt.H Fs η' * Pc z))) ∧
    (∀ (Fs : List Fringe), (∀ F ∈ Fs, IsReadout Kt F.s F.w F.T ∨ IsFreeCornerL Kt F) →
      ∀ (y c : Fin Kt.q) (η : List ℕ), Valid Kt.dim (fringeWord Fs) η →
        Qc Kt.H y * fringeProd Kt.H Fs η =
          ∑ j : Fin Kt.q, sumOver Kt.dim (fringeWord Fs)
            (fun η' => wordBlock Kt.q (Kt.pass true) (fringeWord Fs) j.val y.val η' η •
              (fringeProd Kt.H Fs η' * Qc Kt.H j)) ∧
        Qc Kt.H y * fringeProd Kt.H Fs η * Qc Kt.H c =
          sumOver Kt.dim (fringeWord Fs)
            (fun η' => wordBlock Kt.q (Kt.pass true) (fringeWord Fs) c.val y.val η' η •
              (fringeProd Kt.H Fs η' * Qc Kt.H c))) ∧
    -- (b)
    (∀ (s : Bool) (Y : Word), MagicBlocks.OnWord letters Y → ∀ x : ℕ, x < Kt.q →
      (∀ (zs : List ℕ) (z : ℕ) (a b : List ℕ), Valid Kt.dim Y a → Valid Kt.dim Y b →
        blockProd Kt.dim Kt.q (Kt.pass s) Y x z zs a b =
          if ∀ w ∈ zs, w = z then wordBlock Kt.q (Kt.pass s) Y z x a b else 0) ∧
      (∀ (a b : List ℕ), Valid Kt.dim Y a → Valid Kt.dim Y b →
        ∑ z : Fin Kt.q, wordBlock Kt.q (Kt.pass s) Y z.val x a b = if a = b then 1 else 0)) ∧
    -- (c)
    (∀ (s : Bool) {X Z : Word}, MagicBlocks.OnWord letters X → ∀ {T : ℕ → List ℕ → ℂ},
      IsReadout Kt s Z T →
        IsReadout Kt s (WordNode.dualWord X ++ (Z ++ X)) (stripVal Kt.q (Kt.pass s) X Z.length T)) ∧
    (∀ (s : Bool) {Z Z' : Word} {T T' : ℕ → List ℕ → ℂ}, IsReadout Kt s Z T → IsReadout Kt s Z' T' →
      IsReadout Kt s (Z ++ Z') (fun p y => T p (y.take Z.length) * T' p (y.drop Z.length))) := by
  obtain ⟨-, b, c₁, c₂⟩ := lemma_14_7_printed_core laws
  refine ⟨fun Fs hFs => ?_, fun Fs hFs => ?_, b, c₁, c₂⟩
  · exact (cornerLaw_stretch laws.hadamard laws.q_ne (dim := Kt.dim) (hL := Kt.pass false)
      (hR := Kt.pass true) Fs).1 (leavesPassP_of_readouts_freeCorners Fs hFs)
  · exact (cornerLaw_stretch laws.hadamard laws.q_ne (dim := Kt.dim) (hL := Kt.pass false)
      (hR := Kt.pass true) Fs).2 (leavesPassQ_of_readouts_freeCorners Fs hFs)

/-- **Lemma 14.7 (the corner law, the vertex rule and the readout, for a wire system).** The printed statement: `lemma_14_7_full`. -/
alias lemma_14_7_printed := lemma_14_7_full

end Full

end SymPlGH.Paper.PrintedFirstB
