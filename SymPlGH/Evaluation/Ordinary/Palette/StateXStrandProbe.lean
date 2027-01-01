module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXSource
public import SymPlGH.Evaluation.Ordinary.ProbeOddPlace

/-!
# The range half of Lemma 17.7 on the vacuum of the strand

Lemma 17.20 (the blocks of `c := c_X` on `N` are `M_(ij) = ω_(ij) p_(ij)`, by Lemma 17.7 and rank one), in the
form used by the source relations of Lemma 17.20: on the range of the vacuum atom `P_0`, `p_(yx) M_(yx) =
M_(yx)`.

* The blocks `p_(yx)` of the four-cycle form a strand family on the range of any projection commuting with them
  (`strandProbe`). The blocks of the crossing of the strand past `X` in class coordinates are its odd passage presented
  by the chart of `X` (`crossClassX_odd`), and the blocks past `X̄` are their adjoints (`crossClassX_false_eq`).
* The range half follows from the final projection form of Lemma 17.7 (`range_half_of_range`).
* The vacuum of the strand embeds in the aggregate probe by `a ↦ a ⊗ η` (`strandEmb`). The embedding carries the
  blocks of the strand to those of the pair (`probeBlock_mul_strandEmb`, `odd_mul_emb`) and the vacuum atom to the
  pinching (`pinch_mul_strandEmb`), so Lemma 17.7 on the aggregate probe (`probe_odd_range`) restricts to the vacuum
  (`hblock_vacuum`; on `X̄`, `hblock_vacuum_false`; for a map whose host matrix is the vacuum atom itself,
  `hblock_vacuum_atom`, `hblock_vacuum_false_atom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open scoped BigOperators Matrix Kronecker ComplexOrder

section Host

variable {n : ℕ} (D : TriangleData n)

/-- Each block of the four-cycle is self-adjoint. -/
theorem fourBlock_conjTranspose (y x : Fin n) : (fourBlock D y x)ᴴ = fourBlock D y x := by
  ext e a
  simp only [conjTranspose_apply, fourBlock, fourCycle, star_div₀, star_mul', star_star, star_natCast]
  ring

/-- The four-cycle vectors are orthogonal, each of squared norm `n`. -/
theorem fourVec_inner (y z x : Fin n) :
    ∑ b, star (fourVec D y z b) * fourVec D y x b = if z = x then (n : ℂ) else 0 := by
  have key : ∀ b, star (fourVec D y z b) * fourVec D y x b = D.H b z * star (D.H b x) := fun b => by
    simp only [fourVec, star_mul', star_star]
    have hu := D.entry_unit y b
    linear_combination (D.H b z * star (D.H b x)) * hu
  rw [Finset.sum_congr rfl fun b _ => key b, H_cols]

/-- The blocks of the four-cycle in a fixed row are orthogonal idempotents. -/
theorem fourBlock_mul (y z x : Fin n) :
    fourBlock D y z * fourBlock D y x = if z = x then fourBlock D y x else 0 := by
  have hn := D.n_ne_zero
  ext e a
  simp only [Matrix.mul_apply, fourBlock_apply]
  have e1 : ∀ b, fourVec D y z e * star (fourVec D y z b) / n * (fourVec D y x b * star (fourVec D y x a) / n) =
      (fourVec D y z e * star (fourVec D y x a) / ((n : ℂ) * n)) * (star (fourVec D y z b) * fourVec D y x b) :=
    fun b => by field_simp
  rw [Finset.sum_congr rfl fun b _ => e1 b, ← Finset.mul_sum, fourVec_inner]
  split_ifs with h
  · subst h
    simp only [fourBlock_apply]
    field_simp
  · simp

/-- The blocks of the four-cycle in each row sum to the identity. -/
theorem fourBlock_row_sum (y : Fin n) : ∑ x, fourBlock D y x = 1 := by
  have hn := D.n_ne_zero
  ext e a
  simp only [Matrix.sum_apply, fourBlock, fourCycle, Matrix.one_apply]
  have e1 : ∀ x, D.H y e * D.H a x * star (D.H y a) * star (D.H e x) / n =
      (D.H y e * star (D.H y a) / n) * (D.H a x * star (D.H e x)) := fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => e1 x, ← Finset.mul_sum, H_rows']
  split_ifs with h1 h2 h2
  · subst h1
    rw [D.entry_unit]
    field_simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The four-cycle blocks in a column are orthogonal and sum to the identity. -/
theorem fourBlock_col_unit (x x' : Fin n) :
    ∑ y, fourBlock D y x' * fourBlock D y x = if x = x' then 1 else 0 := by
  ext e a
  have h := congrFun (congrFun (fourCycle_unitary D) (e, x')) (a, x)
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  have e1 : ∀ y b, fourBlock D y x' e b * fourBlock D y x b a =
      star (fourCycle D (y, b) (e, x')) * fourCycle D (y, b) (a, x) := fun y b => by
    rw [← fourBlock_conjTranspose D y x']
    rfl
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => e1 y b, h]
  by_cases hx : x = x'
  · subst hx
    by_cases he : e = a <;> simp [he, Matrix.one_apply]
  · simp [Ne.symm hx, hx]

/-- The four-cycle blocks send the all-ones vector to itself on the diagonal and to zero off it. -/
theorem fourBlock_mulVec_one (y x : Fin n) :
    fourBlock D y x *ᵥ (fun _ => (1 : ℂ)) = if x = y then (fun _ => (1 : ℂ)) else (0 : Fin n → ℂ) := by
  have hn := D.n_ne_zero
  funext e
  simp only [mulVec, dotProduct, fourBlock_apply, mul_one]
  have e1 : ∀ a, fourVec D y x e * star (fourVec D y x a) / n =
      (fourVec D y x e / n) * star (fourVec D y x a) := fun a => by ring
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← Finset.mul_sum]
  have hs : ∑ a, star (fourVec D y x a) = if y = x then (n : ℂ) else 0 := by
    simp only [fourVec, star_mul', star_star]
    rw [← H_rows D y x]
    exact Finset.sum_congr rfl fun a _ => by rw [D.symmetric a x]
  rw [hs]
  by_cases h : x = y
  · subst h
    simp only [ite_true, fourVec]
    rw [D.symmetric e x, D.entry_unit]
    field_simp
  · simp [h, Ne.symm h]

/-- Entrywise formula for the sandwich `(Jᴴ ⊗ₖ 1) * C * (1 ⊗ₖ J)`. -/
theorem sandwich_apply (J : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (C : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ) (y e' e x : Fin n) :
    ((Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)) (y, e') (e, x) =
      ∑ p, ∑ q, star (J p y) * J q x * C (p, e') (e, q) := by
  have h1 : ∀ q, ((Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C) (y, e') (e, q) =
      ∑ p, star (J p y) * C (p, e') (e, q) := fun q => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single e']
    · simp [kroneckerMap_apply, conjTranspose_apply]
    · intro b _ hb
      simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ e') h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single e]
  · simp only [h1, kroneckerMap_apply, one_apply_eq, one_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [kroneckerMap_apply, Matrix.one_apply, hb]
  · intro h
    exact absurd (Finset.mem_univ e) h


/-- **The odd passage of the mirrored chart is the adjoint**: if `J'(p, C) = conj J(p.swap, C)`, then
`N'_(yx) = N_(yx)*`, the blocks of the strand family being self-adjoint. -/
theorem odd_swap_conj {ι : Type} [Fintype ι] [DecidableEq ι] (S : StrandFamily ι n)
    (J J' : Matrix (Fin n × Fin n) (Fin n) ℂ) (h : ∀ p C, J' p C = star (J p.swap C)) (y x : Fin n) :
    S.odd J' y x = (S.odd J y x)ᴴ := by
  unfold StrandFamily.odd
  simp only [conjTranspose_sum, conjTranspose_smul, S.pwb_herm, star_mul', star_star, h]
  rw [← (Equiv.prodComm (Fin n) (Fin n)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (Equiv.prodComm (Fin n) (Fin n)).sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_swap, StrandFamily.pwb, Prod.fst_swap, Prod.snd_swap]

/-- The dual odd embedding is the conjugate of the odd embedding at the swapped pair. -/
theorem oddDualIso_swap (φ : Fin n → ℂ) (p : Fin n × Fin n) (C : Fin n) :
    oddDualIso D φ p C = star (oddIso D φ p.swap C) := by
  simp only [oddDualIso, oddIso, Prod.fst_swap, Prod.snd_swap]
  split_ifs <;> simp

/-- **The range half of Lemma 17.7 from the final projection**: if `N N* = M` on the range of the probe, then `M N = N`
there. -/
theorem range_half_of_range {ι : Type} [Fintype ι] [DecidableEq ι] (S : StrandFamily ι n)
    (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (y x : Fin n)
    (h : S.odd J y x * (S.odd J y x)ᴴ * S.P = S.M y x * S.P) :
    S.M y x * S.odd J y x * S.P = S.odd J y x * S.P := by
  have hNP : S.odd J y x * S.P = S.P * S.odd J y x := S.odd_P J y x
  have hNPH : S.P * (S.odd J y x)ᴴ = (S.odd J y x)ᴴ * S.P := by
    have e := congrArg Matrix.conjTranspose hNP
    rw [conjTranspose_mul, conjTranspose_mul, S.P_herm] at e
    exact e
  have hXX : (S.odd J y x * S.P) * (S.odd J y x * S.P)ᴴ = S.M y x * S.P := by
    rw [conjTranspose_mul, S.P_herm]
    calc S.odd J y x * S.P * (S.P * (S.odd J y x)ᴴ)
        = S.odd J y x * (S.P * S.P) * (S.odd J y x)ᴴ := by simp only [Matrix.mul_assoc]
      _ = S.odd J y x * (S.P * (S.odd J y x)ᴴ) := by rw [S.P_idem, Matrix.mul_assoc]
      _ = S.odd J y x * (S.odd J y x)ᴴ * S.P := by rw [hNPH, Matrix.mul_assoc]
      _ = S.M y x * S.P := h
  have hY : ((1 - S.M y x) * (S.odd J y x * S.P)) * ((1 - S.M y x) * (S.odd J y x * S.P))ᴴ = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (S.odd J y x * S.P), hXX, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, S.M_idem, sub_self, Matrix.zero_mul, Matrix.zero_mul]
  have h0 := Matrix.self_mul_conjTranspose_eq_zero.mp hY
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
  rw [Matrix.mul_assoc]
  exact h0.symm

/-! ## The strand embedded in the aggregate probe -/

/-- **The strand in the pair**, `a ↦ a ⊗ η`: the first leg carries the strand, the second the vector of ones. -/
def strandEmb (n : ℕ) : Matrix (Fin n × Fin n) (Fin n) ℂ := fun p b => if p.1 = b then 1 else 0

/-- The Gram matrix of the strand embedding is `n` times the identity. -/
theorem strandEmb_gram : (strandEmb n)ᴴ * strandEmb n = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext b b'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have e : ∀ x y : Fin n, (strandEmb n)ᴴ b (x, y) * strandEmb n (x, y) b' =
      if x = b then (if b = b' then (1 : ℂ) else 0) else 0 := fun x y => by
    simp only [conjTranspose_apply, strandEmb]
    split_ifs <;> simp_all
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

/-- **The passage of the pair over the strand carries the embedded strand**: the second leg `η` passes the strand
literally (`p_yx η = [y = x] η`), so `M_y(x)^pair ε = ε p_yx`. -/
theorem probeBlock_mul_strandEmb (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (y x : Fin n) :
    probeBlock D PK y x * strandEmb n = strandEmb n * fourBlock D y x := by
  ext ⟨p₁, p₂⟩ b
  have hrow : ∀ y'', ∑ m₂, fourCycle D (y'', p₂) (m₂, x) = if x = y'' then 1 else 0 := fun y'' => by
    have := congrFun (fourBlock_mulVec_one D y'' x) p₂
    simp only [mulVec, dotProduct, mul_one] at this
    rw [show (∑ m₂, fourCycle D (y'', p₂) (m₂, x)) = ∑ m₂, fourBlock D y'' x p₂ m₂ from rfl, this]
    split_ifs <;> rfl
  have lhs : ∀ m₁ m₂ : Fin n, probeBlock D PK y x (p₁, p₂) (m₁, m₂) * strandEmb n (m₁, m₂) b =
      if m₁ = b then ∑ y'', fourCycle D (y, p₁) (b, y'') * fourCycle D (y'', p₂) (m₂, x) else 0 := fun m₁ m₂ => by
    simp only [probeBlock, pairCross_apply, strandEmb]
    split_ifs with h
    · subst h
      rw [mul_one]
    · rw [mul_zero]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [lhs, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single p₁ (fun m _ hm => by simp [strandEmb, Ne.symm hm])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [strandEmb, fourBlock]

/-- **The pinching onto the code atoms fixes the embedded vacuum**: `E_D(ε b) = ε (P_0 b)`, the vector of ones lying in
the vacuum atom. -/
theorem pinch_mul_strandEmb (C : CodeAtoms (Fin n)) :
    pinchChannel C * strandEmb n = strandEmb n * C.P C.vac := by
  ext ⟨p₁, p₂⟩ b
  have hcol : ∀ a, ∑ m₂, C.P a m₂ p₂ = if a = C.vac then 1 else 0 := fun a => by
    have := congrFun (atom_mulVec_one C a) p₂
    simp only [mulVec, dotProduct, mul_one] at this
    have e : ∑ m₂, C.P a m₂ p₂ = star (∑ m₂, C.P a p₂ m₂) := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun m₂ _ => (atom_conj C a p₂ m₂).symm
    rw [e, this]
    split_ifs <;> simp
  have lhs : ∀ m₁ m₂ : Fin n, pinchChannel C (p₁, p₂) (m₁, m₂) * strandEmb n (m₁, m₂) b =
      if m₁ = b then ∑ a, C.P a p₁ b * C.P a m₂ p₂ else 0 := fun m₁ m₂ => by
    rw [pinch_entry']
    simp only [strandEmb]
    split_ifs with h
    · subst h
      rw [mul_one]
    · rw [mul_zero]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [lhs, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single p₁ (fun m _ hm => by simp [strandEmb, Ne.symm hm])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [strandEmb]

/-- **An embedding of probes carrying the strand blocks carries the odd blocks.** -/
theorem odd_mul_emb {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (S : StrandFamily ι n)
    (S' : StrandFamily κ n) (E : Matrix ι κ ℂ) (hE : ∀ y x, S.M y x * E = E * S'.M y x)
    (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (y x : Fin n) : S.odd J y x * E = E * S'.odd J y x := by
  unfold StrandFamily.odd StrandFamily.pwb
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc, hE, Matrix.mul_assoc]

/-- **The passage of a probe over the strand**: the blocks of the four-cycle on the range of a projection `Pr` commuting
with them. -/
def strandProbe (Pr : Matrix (Fin n) (Fin n) ℂ) (hidem : Pr * Pr = Pr) (hherm : Prᴴ = Pr)
    (hcomm : ∀ y x, fourBlock D y x * Pr = Pr * fourBlock D y x) : StrandFamily (Fin n) n where
  P := Pr
  M := fourBlock D
  P_idem := hidem
  P_herm := hherm
  M_idem y x := by rw [fourBlock_mul]; simp
  M_herm := fourBlock_conjTranspose D
  M_P := hcomm
  row_orth y x z hxz := by rw [fourBlock_mul]; simp [Ne.symm hxz]
  row_sum := fourBlock_row_sum D
  col_unit := fourBlock_col_unit D

end Host

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- The entries of the crossing of the strand past an odd letter. -/
theorem crossMatAX_apply (o : Bool) (p₁ p₂ e' e q₁ q₂ : Fin L.order) :
    crossMatAX P words o ((p₁, p₂), e') (e, (q₁, q₂)) =
      ∑ e₁, fourBlock P.tri p₁ q₁ e₁ e * fourBlock P.tri p₂ q₂ e' e₁ := by
  cases o <;> rfl

/-- **The crossing of the strand past an odd strand in class coordinates is the odd passage presented by its chart**:
its blocks are `N_(yx) = Σ_(p,q) conj j(p, y) j(q, x) p_(p₂)(q₂) p_(p₁)(q₁)`. -/
theorem crossClassX_odd (S : StrandFamily (Fin L.order) L.order) (hM : S.M = fourBlock P.tri) (o : Bool)
    (y x : Fin L.order) : oddPassBlock (crossClassX P words o) y x = S.odd (oddChartOf P o) y x := by
  ext e' e
  unfold oddPassBlock crossClassX
  rw [sandwich_apply]
  simp only [StrandFamily.odd, StrandFamily.pwb, hM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  rw [crossMatAX_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- **The blocks of the crossing past the dual are the adjoints of the blocks of the crossing past `X`.** -/
theorem crossClassX_false_eq (y x : Fin L.order) :
    oddPassBlock (crossClassX P words false) y x = (oddPassBlock (crossClassX P words true) y x)ᴴ := by
  let S := strandProbe P.tri 1 (Matrix.mul_one 1) conjTranspose_one
    (fun y x => by rw [Matrix.mul_one, Matrix.one_mul])
  rw [crossClassX_odd P words S rfl, crossClassX_odd P words S rfl]
  exact odd_swap_conj S _ _ (oddDualIso_swap P.tri P.φ₀) y x

variable {words}

/-- **The same on the dual**: the blocks of the crossing past `X̄` are the adjoints of those past `X`
(`crossClassX_false_eq`), so the identity needed on `X̄`, `P_yx M̄_yx* Q = M̄_yx* Q`, is the one on `X`. -/
theorem hblock_false_of_true (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even)))
    (h : ∀ y x, fourBlock P.tri y x * oddPassBlock (crossClassX P words true) y x * hostA P words Q₀ =
      oddPassBlock (crossClassX P words true) y x * hostA P words Q₀) (y x : Fin L.order) :
    fourBlock P.tri y x * (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀ =
      (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀ := by
  rw [crossClassX_false_eq, conjTranspose_conjTranspose]
  exact h y x

/-- **The range half of Lemma 17.7 on the vacuum of the strand** (Lemma 17.20): on the range of the vacuum atom `P_0`,
`p_yx M_yx = M_yx`. The vacuum
of the strand embeds in the aggregate probe by `a ↦ a ⊗ η` (`strandEmb`), which carries the passages of the strand to
those of the pair (`probeBlock_mul_strandEmb`, `odd_mul_emb`) and lands in the range of the pinching
(`pinch_mul_strandEmb`); Lemma 17.7 on the aggregate probe (`probe_odd_range`, with its finite type
`oddRangeRays_lift`) restricts to the vacuum. -/
theorem hblock_vacuum (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) {c : ℂ} (hQ : hostA P words Q₀ = c • P.atoms.P P.atoms.vac)
    (y x : Fin L.order) :
    fourBlock P.tri y x * oddPassBlock (crossClassX P words true) y x * hostA P words Q₀ =
      oddPassBlock (crossClassX P words true) y x * hostA P words Q₀ := by
  let S := probeStrands L P.hdiag P.scale P.frt
  let Ss := strandProbe P.tri 1 (Matrix.mul_one 1) conjTranspose_one (fun y x => by rw [Matrix.mul_one, Matrix.one_mul])
  have hJ : probeRefChart L P.hdiag P.r₀ = oddChartOf P true := rfl
  have hagg := probe_odd_range L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
    (oddRangeRays_lift L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀) y x
  rw [hJ] at hagg
  have hrange := range_half_of_range S (oddChartOf P true) y x hagg
  have hM : ∀ y x, S.M y x * strandEmb L.order = strandEmb L.order * Ss.M y x := fun y x =>
    probeBlock_mul_strandEmb P.tri _ y x
  have hN := odd_mul_emb S Ss (strandEmb L.order) hM (oddChartOf P true) y x
  have hP : S.P * strandEmb L.order = strandEmb L.order * P.atoms.P P.atoms.vac :=
    pinch_mul_strandEmb P.atoms
  have key : strandEmb L.order * (fourBlock P.tri y x * Ss.odd (oddChartOf P true) y x * P.atoms.P P.atoms.vac) =
      strandEmb L.order * (Ss.odd (oddChartOf P true) y x * P.atoms.P P.atoms.vac) := by
    calc strandEmb L.order * (fourBlock P.tri y x * Ss.odd (oddChartOf P true) y x * P.atoms.P P.atoms.vac)
        = S.M y x * (S.odd (oddChartOf P true) y x * (strandEmb L.order * P.atoms.P P.atoms.vac)) := by
          rw [← Matrix.mul_assoc (strandEmb L.order), ← Matrix.mul_assoc (strandEmb L.order)]
          change strandEmb L.order * Ss.M y x * _ * _ = _
          rw [← hM, Matrix.mul_assoc (S.M y x), ← hN]
          simp only [Matrix.mul_assoc]
      _ = S.M y x * S.odd (oddChartOf P true) y x * S.P * strandEmb L.order := by
          rw [← hP]
          simp only [Matrix.mul_assoc]
      _ = S.odd (oddChartOf P true) y x * S.P * strandEmb L.order := by rw [hrange]
      _ = strandEmb L.order * (Ss.odd (oddChartOf P true) y x * P.atoms.P P.atoms.vac) := by
          rw [Matrix.mul_assoc, hP, ← Matrix.mul_assoc, hN, Matrix.mul_assoc]
  have hcan : fourBlock P.tri y x * Ss.odd (oddChartOf P true) y x * P.atoms.P P.atoms.vac =
      Ss.odd (oddChartOf P true) y x * P.atoms.P P.atoms.vac := by
    have h := congrArg (fun X => (strandEmb L.order)ᴴ * X) key
    simp only [← Matrix.mul_assoc (strandEmb L.order)ᴴ, strandEmb_gram, Matrix.smul_mul, Matrix.one_mul] at h
    have hn : ((L.order : ℕ) : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    exact smul_right_injective _ hn h
  rw [crossClassX_odd P words Ss rfl, hQ, Matrix.mul_smul, Matrix.mul_smul, hcan]

/-- **The same on the dual**, through the adjoint blocks (`crossClassX_false_eq`). -/
theorem hblock_vacuum_false (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) {c : ℂ} (hQ : hostA P words Q₀ = c • P.atoms.P P.atoms.vac)
    (y x : Fin L.order) :
    fourBlock P.tri y x * (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀ =
      (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀ :=
  hblock_false_of_true P Q₀ (hblock_vacuum P Q₀ hQ) y x

/-- **The range half of Lemma 17.7 on the vacuum, for a map whose host matrix is the vacuum atom.** -/
theorem hblock_vacuum_atom (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac)
    (y x : Fin L.order) :
    fourBlock P.tri y x * oddPassBlock (crossClassX P words true) y x * hostA P words Q₀ =
      oddPassBlock (crossClassX P words true) y x * hostA P words Q₀ :=
  hblock_vacuum P Q₀ (c := 1) (by rw [hQ, one_smul]) y x

/-- **The same on the dual, for a map whose host matrix is the vacuum atom.** -/
theorem hblock_vacuum_false_atom (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac)
    (y x : Fin L.order) :
    fourBlock P.tri y x * (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀ =
      (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀ :=
  hblock_vacuum_false P Q₀ (c := 1) (by rw [hQ, one_smul]) y x

end SymPlGH.Evaluation.Ordinary.Palette
