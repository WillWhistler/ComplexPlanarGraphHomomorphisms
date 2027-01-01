module

public import SymPlGH.Paper.PlainLengths.Mem

/-!
# The lengths of Theorem 44.4 in plain wires

The lengths of Step 4 of the proof of Theorem 44.4 as an instance of the plain chain:

* `paperLengthsP`: grade wires of at most `l_grw` parts, at most `l_ord` grade wires on a side of a step, objects of
  the steps and of the carried wires of chain length at most `l_rel - 1`, so presented by plain strings of at most
  `l_rel` wires, reduced grade words of at most `l_gw = inStrLen` letters;
* `memPaper`: the membership length, the largest of the entries of the table of lengths that do not grow with the
  listed maps (`2 l_rel + 2 l_cj^{l_ord}`, `2 (1 + r(2 l_ord)) l_rel l_cj^{2 l_ord}`, the range of a carried wire
  `2 l_rel + l_cj^{l_gw}`) and the conjugates `l_cj · t` of the generators;
* `paperLengthsP_valid`, `paperLengthsP_memValid`: the lengths suffice;
* `memPaper_le_fixLen`: at the chain length `a = 2q + 2` of the plain wires, `memPaper ≤ max l_fix (l_cj t)`, and
  conversely the two terms of `l_fix` without the answers are within `memPaper`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

open SymPlGH.Algorithm

/-- **The membership length of Theorem 44.4**, with `l_cj = 2 l_grw + a + 1` for plain wires of chain length at
most `a`. -/
def memPaper (k c a t : ℕ) : ℕ :=
  max (max (2 * relLenClosed k c + 2 * (2 * gradeWireLen k c + a + 1) ^ ordLen k c)
      (2 * (1 + redB (2 * ordLen k c)) * relLenClosed k c * (2 * gradeWireLen k c + a + 1) ^ (2 * ordLen k c)))
    (max (2 * relLenClosed k c + (2 * gradeWireLen k c + a + 1) ^ inStrLen k c)
      ((2 * gradeWireLen k c + a + 1) * t))

/-- **The lengths of Step 4 of the proof of Theorem 44.4 in plain wires.** -/
def paperLengthsP : PlainLengths :=
  { wire := gradeWireLen, side := ordLen, relCL := fun k c => relLenClosed k c - 1, word := inStrLen,
    carCL := fun k c => relLenClosed k c - 1, mem := memPaper }

theorem cutBound_rule_le_relLen_sub {k c nder lgw L : ℕ} (hL : L ≤ 2 * ordLen k c * gradeWireLen k c)
    (hder : LoopGraph.Nbound k c L ≤ nder) : cutBound k c L ≤ relLen k c nder lgw - 1 := by
  unfold cutBound relLen
  have h1 : 2 * ordLen k c * gradeWireLen k c ≤ max (2 * ordLen k c) lgw * gradeWireLen k c :=
    Nat.mul_le_mul_right _ (le_max_left _ _)
  have h2 := Nat.mul_le_mul_right (c + 2 * k) hder
  omega

theorem cutBound_input_le_relLen_sub {k c nder lgw L : ℕ} (hL : L ≤ 2 * k + 1 + lgw * gradeWireLen k c)
    (hder : LoopGraph.Nbound k c L ≤ nder) : cutBound k c L ≤ relLen k c nder lgw - 1 := by
  unfold cutBound relLen
  have h1 : lgw * gradeWireLen k c ≤ max (2 * ordLen k c) lgw * gradeWireLen k c :=
    Nat.mul_le_mul_right _ (le_max_right _ _)
  have h2 := Nat.mul_le_mul_right (c + 2 * k) hder
  omega

theorem paperLengthsP_valid : paperLengthsP.Valid where
  wire_le {_ _} hℓ := paperLengths_valid.wire_le hℓ
  two_le_side k ℓ := two_le_ordLen k ℓ
  facBound_le_side {_ _} hℓ := facBound_le_ordLen hℓ
  relCL_le {_ _} _ := cutBound_rule_le_relLen_sub le_rfl (Nbound_le_derLen_rule le_rfl)
  word_le {_ _} _ := le_rfl
  carCL_le {_ _} _ := cutBound_input_le_relLen_sub le_rfl (Nbound_le_derLen_input le_rfl)
  wire_primrec := gradeWireLen_primrec
  side_primrec := ordLen_primrec
  relCL_primrec := Primrec.nat_sub.comp relLenClosed_primrec (Primrec.const 1)
  word_primrec := inStrLen_primrec' Primrec.fst Primrec.snd
  carCL_primrec := Primrec.nat_sub.comp relLenClosed_primrec (Primrec.const 1)

theorem paperLengthsP_wrapLenP (k c a : ℕ) :
    wrapLenP paperLengthsP.toOddLengths k c a = 2 * gradeWireLen k c + a + 1 := rfl

theorem paperLengthsP_rel (k c : ℕ) :
    max (paperLengthsP.relCL k c + 1) (paperLengthsP.carCL k c + 1) = relLenClosed k c := by
  have := two_le_relLen k c (derLen k c (inStrLen k c)) (inStrLen k c)
  show max (relLenClosed k c - 1 + 1) (relLenClosed k c - 1 + 1) = _
  unfold relLenClosed at *
  rw [max_self]
  omega

theorem memD0P_le_memPaper (k c a t : ℕ) :
    memD0P (2 * gradeWireLen k c + a + 1) (relLenClosed k c) (ordLen k c) (inStrLen k c) t ≤ memPaper k c a t := by
  unfold memD0P memPaper
  set C := 2 * gradeWireLen k c + a + 1
  set R := relLenClosed k c
  set O := ordLen k c
  have hR : 2 ≤ R := two_le_relLen k c _ _
  have hO : 2 ≤ O := two_le_ordLen k c
  have hC : 1 ≤ C := by omega
  have p1 : C ^ 2 ≤ C ^ O := Nat.pow_le_pow_right hC hO
  have p2 : 3 * C + 1 ≤ 2 * R + 2 * C ^ 2 := by
    rw [sq]
    rcases Nat.lt_or_ge C 3 with h | h
    · interval_cases C <;> omega
    · nlinarith
  have hX : 1 ≤ C ^ (2 * O) := Nat.one_le_pow _ _ hC
  have p3 : 2 * (1 + redB (2 * O) * (C ^ (2 * O) * R)) + C ^ (2 * O) ≤
      2 * (1 + redB (2 * O)) * R * C ^ (2 * O) := by
    have e : 2 * (1 + redB (2 * O)) * R * C ^ (2 * O) =
        2 * (R * C ^ (2 * O)) + 2 * (redB (2 * O) * (C ^ (2 * O) * R)) := by ring
    have : 4 * C ^ (2 * O) ≤ 2 * (R * C ^ (2 * O)) := by nlinarith
    omega
  refine max_le ?_ (max_le ((le_max_right _ _).trans (le_max_right _ _)) (max_le
    ((le_max_left _ _).trans (le_max_left _ _)) (max_le (p3.trans ((le_max_right _ _).trans (le_max_left _ _)))
      ((le_max_left _ _).trans (le_max_right _ _)))))
  exact le_trans (by omega) ((le_max_left _ _).trans (le_max_left _ _))

theorem memPaper_primrec : Primrec fun p : ℕ × ℕ × ℕ × ℕ => memPaper p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hk : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hc : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have ha : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hR := relLenClosed_primrec.comp (Primrec.pair hk hc)
  have hO := ordLen_primrec.comp (Primrec.pair hk hc)
  have hS := inStrLen_primrec' hk hc
  have hC := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (gradeWireLen_primrec.comp (Primrec.pair hk hc))) ha) (Primrec.const 1)
  have h2O := Primrec.nat_mul.comp (Primrec.const 2) hO
  unfold memPaper
  exact Primrec.nat_max.comp (Primrec.nat_max.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hR)
        (Primrec.nat_mul.comp (Primrec.const 2) (primrec₂_natPow.comp hC hO)))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.const 1) (redB_primrec' h2O))) hR) (primrec₂_natPow.comp hC h2O)))
    (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hR)
        (primrec₂_natPow.comp hC hS)) (Primrec.nat_mul.comp hC ht))

theorem paperLengthsP_memValid : paperLengthsP.MemValid where
  le_mem {k c a t} _ := by
    show memD0P (wrapLenP paperLengthsP.toOddLengths k c a)
      (max (paperLengthsP.relCL k c + 1) (paperLengthsP.carCL k c + 1)) (ordLen k c) (inStrLen k c) t ≤ _
    rw [paperLengthsP_wrapLenP, paperLengthsP_rel]
    exact memD0P_le_memPaper k c a t
  mem_mono {k c a t t'} h := by
    show memPaper k c a t ≤ memPaper k c a t'
    unfold memPaper
    exact max_le_max le_rfl (max_le_max le_rfl (Nat.mul_le_mul_left _ h))
  mem_primrec := memPaper_primrec

/-- **The membership length within `l_fix`**: at plain wires of chain length `2q + 2`, `memPaper` is at most the
larger of `l_fix` and `l_cj t`, at every `l_pre`. -/
theorem memPaper_le_fixLen (k c q p t : ℕ) :
    memPaper k c (2 * q + 2) t ≤ max (fixLenClosed k c q p) (conjLen k c q * t) := by
  have hcj : 2 * gradeWireLen k c + (2 * q + 2) + 1 = conjLen k c q := by unfold conjLen; omega
  obtain ⟨-, h2, h3, h4, -⟩ := membership_le_fixLen k c q p (derLen k c (inStrLen k c)) (inStrLen k c)
  unfold memPaper
  rw [hcj]
  have hR := two_le_relLen k c (derLen k c (inStrLen k c)) (inStrLen k c)
  have e : 2 * (1 + redB (2 * ordLen k c)) * relLenClosed k c * conjLen k c q ^ (2 * ordLen k c) ≤
      fixLenClosed k c q p := by
    unfold fixLenClosed fixLen relLenClosed
    exact (le_max_left _ _).trans (le_max_right _ _)
  exact max_le (max_le (h2.trans (le_max_left _ _)) (e.trans (le_max_left _ _)))
    (max_le (h4.trans (le_max_left _ _)) (le_max_right _ _))

end SymPlGH.Decision.Loops.Cut
