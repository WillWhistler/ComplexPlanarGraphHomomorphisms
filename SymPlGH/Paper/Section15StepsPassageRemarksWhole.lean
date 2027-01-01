module

public import SymPlGH.Paper.Section15StepsStrings
public import SymPlGH.Paper.Section15StepsOneSideDuals

/-!
# Lemma 15.32 ((7a) four remarks on passages), every part as printed

* `cap_of_transparent`: a real vector transparent for a passage with Hermitian entries gives a cap that commutes
  with the passage: `v^* c(a, b) = [a = b] v^*`;
* `successive_entries_hermitian`, `mate_entries_hermitian`: the entries of a passage followed by another, and of the mate, are
  Hermitian when those of the passages are;
* `mate_realisable`: **Lemma 15.32(ii)** for the fine classes of a side: a realisable passage `c` of the fine wire
  through a wire `𝒳` induces the passage `c̄` through the dual wire, its mate, which is realisable with `c`; the two
  cups of `𝒳` and their adjoint caps commute with the passages; a map bent by a cup commutes with the passages; and a
  vector transparent for `c` has a conjugate transparent for `c̄`;
* `lemma_15_32`: **Lemma 15.32**, the remarks (i)–(iv) together.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open SymPlGH.Paper.StepsDualYB (IsPassage mate mateCup blocks_of_isPassage mate_isPassage passageBlock_mate)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Caps

variable {D Y Z : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The cap of a transparent real vector commutes with the passage**: if the entries of `P` are Hermitian and the
real vector `v` is transparent for `P`, then `v^* P(a, b) = [a = b] v^*`. -/
theorem cap_of_transparent {P : Matrix (Y × D) (D × Y) ℂ}
    (hh : ∀ a b, (passageBlock P a b)ᴴ = passageBlock P a b) {v : Y → ℂ} (hv : Transparent P v)
    (hr : star v = v) (a b : D) :
    v ᵥ* passageBlock P a b = if a = b then v else 0 := by
  have h1 : v ᵥ* passageBlock P a b = star (passageBlock P a b *ᵥ v) := by
    rw [Matrix.star_mulVec, hh, hr]
  rw [h1, hv a b]
  split_ifs
  · exact hr
  · simp

/-- The entries of a passage followed by another are Hermitian when those of the two passages are. -/
theorem successive_entries_hermitian {A : Matrix (Y × D) (D × Y) ℂ} {B : Matrix (Z × D) (D × Z) ℂ}
    (hA : ∀ a b, (passageBlock A a b)ᴴ = passageBlock A a b)
    (hB : ∀ a b, (passageBlock B a b)ᴴ = passageBlock B a b) (a b : D) :
    (passageBlock (successiveCarrierPassage A B) a b)ᴴ = passageBlock (successiveCarrierPassage A B) a b := by
  rw [passageBlock_successiveCarrierPassage, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_kronecker, hA, hB]

/-- The entries of the mate are Hermitian when those of the passage are. -/
theorem mate_entries_hermitian {c : Matrix (Y × D) (D × Y) ℂ} (hc : CheckerboardBlockProjections c) (a b : D) :
    (passageBlock (mate c) a b)ᴴ = passageBlock (mate c) a b := by
  rw [SymPlGH.Paper.StepsDualYB.passageBlock_mate]
  ext x y
  have h := congrFun (congrFun (hc.hermitian b a).eq x) y
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply] at h ⊢
  rw [h]

/-- The cup `∑ₓ eₓ ⊗ eₓ` is a real vector. -/
theorem mateCup_real : star (fun p : Y × Y => mateCup p ()) = fun p => mateCup p () := by
  funext p
  simp only [Pi.star_apply, mateCup, Matrix.of_apply]
  split_ifs <;> simp

/-- **The two cups and their caps commute with the passages** (Lemma 15.32(ii)): for a passage `c` with a magic array
of entries, the cups of `𝒳̄ ⊗ 𝒳` and of `𝒳 ⊗ 𝒳̄` are transparent for `c̄` followed by `c`, and for `c` followed by
`c̄`, and their adjoints, the caps, satisfy `r^* P(a, b) = [a = b] r^*` for these passages. -/
theorem cups_caps_mate {c : Matrix (Y × D) (D × Y) ℂ} (hc : CheckerboardBlockProjections c) :
    Transparent (successiveCarrierPassage (mate c) c) (fun p => mateCup p ()) ∧
    Transparent (successiveCarrierPassage c (mate c)) (fun p => mateCup p ()) ∧
    (∀ a b, (fun p : Y × Y => mateCup p ()) ᵥ* passageBlock (successiveCarrierPassage (mate c) c) a b =
      if a = b then fun p => mateCup p () else 0) ∧
    (∀ a b, (fun p : Y × Y => mateCup p ()) ᵥ* passageBlock (successiveCarrierPassage c (mate c)) a b =
      if a = b then fun p => mateCup p () else 0) := by
  have hch : ∀ a b, (passageBlock c a b)ᴴ = passageBlock c a b := fun a b => (hc.hermitian a b).eq
  have hm := mate_entries_hermitian hc
  have t1 := cup_transparent_mate_left hc
  have t2 := cup_transparent_mate_right hc
  exact ⟨t1, t2, cap_of_transparent (successive_entries_hermitian hm hch) t1 mateCup_real,
    cap_of_transparent (successive_entries_hermitian hch hm) t2 mateCup_real⟩

end Caps

section Fine

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {Sx Tx : Finset (Fin q)} {X : SupportFinePalette Hc Sx Tx}
  {CR : MaskedHadamardClassNumbering Hc Sx} {CL : MaskedHadamardClassNumbering Hcᵀ Tx} (d : FineCodeData X CR CL)

/-- **Lemma 15.32(ii)**, for the fine classes of a side `b`: let `𝒳` be a wire (a word `w` with currents `p`, an
isometric chart `K` and a realisable identity) and `c` a realisable passage of the fine wire `D` of the side through
`𝒳` (unitary, natural for the product, carrying `𝟙` across). Then its mate `c̄` is a passage of `D` through the dual
wire `𝒳̄` (the reversed word with the opposite currents and the dual chart), realisable together with `c`; the two
cups of `𝒳` and their adjoint caps commute with the passages; a map `f` that commutes with the passages, bent by a
cup, commutes with them; and a vector transparent for `c` has a conjugate transparent for `c̄`. -/
theorem mate_realisable (b : Bool) {k : ℕ} {w : Fin k → Bool} {p : Fin k → X.palette.PortCurrent}
    {T₀ : Type} [Fintype T₀] [DecidableEq T₀] {K : Matrix (Fin k → Fin q ⊕ Fin q) T₀ ℂ}
    {c : Matrix (T₀ × fineWire d b) (fineWire d b × T₀) ℂ} (hc : IsPassage c)
    (hcm : c ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) w)
      (Fin.append w (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 p) (Fin.append p 0)
      (orderedProductChart (d.F.chart b) K) (orderedProductChart K (d.F.chart b))) :
    IsPassage (mate c) ∧
    c ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) w)
      (Fin.append w (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 p) (Fin.append p 0)
      (orderedProductChart (d.F.chart b) K) (orderedProductChart K (d.F.chart b)) ∧
    mate c ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (w ∘ Fin.rev))
      (Fin.append (w ∘ Fin.rev) (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 (fun i => -p i.rev)) (Fin.append (fun i => -p i.rev) 0)
      (orderedProductChart (d.F.chart b) (reverseDualProbeChart K))
      (orderedProductChart (reverseDualProbeChart K) (d.F.chart b)) ∧
    Transparent (successiveCarrierPassage (mate c) c) (fun p => mateCup p ()) ∧
    Transparent (successiveCarrierPassage c (mate c)) (fun p => mateCup p ()) ∧
    (∀ a a', (fun p : T₀ × T₀ => mateCup p ()) ᵥ* passageBlock (successiveCarrierPassage (mate c) c) a a' =
      if a = a' then fun p => mateCup p () else 0) ∧
    (∀ a a', (fun p : T₀ × T₀ => mateCup p ()) ᵥ* passageBlock (successiveCarrierPassage c (mate c)) a a' =
      if a = a' then fun p => mateCup p () else 0) ∧
    (∀ {X' : Type} [Fintype X'] [DecidableEq X'] (c' : Matrix (X' × fineWire d b) (fineWire d b × X') ℂ)
      (f : Matrix X' T₀ ℂ), CommutesPass c c' f →
      Transparent (successiveCarrierPassage c' (mate c)) ((f ⊗ₖ (1 : Matrix T₀ T₀ ℂ)) *ᵥ fun p => mateCup p ())) ∧
    ∀ v : T₀ → ℂ, Transparent c v → Transparent (mate c) (star v) := by
  have hb := blocks_of_isPassage hc
  have real : (d.F.chart b).map star = d.F.chart b := by ext x j; exact d.real b x j
  have hmm := X.palette.currentCodeMapBank_oppositeProbe real hcm
  rw [← FinePassedWire.mate_eq_opposite hb] at hmm
  obtain ⟨t1, t2, k1, k2⟩ := cups_caps_mate hb
  exact ⟨mate_isPassage hc, hcm, hmm, t1, t2, k1, k2, fun c' f hf => bent_transparent hb hf,
    fun v hv => hv.star_mate⟩

end Fine

/-- **Lemma 15.32** ((7a) four remarks on passages), (i)–(iv) as printed: (i) composites, tensor products and
adjoints of maps that commute with the passages commute with them, and so do the range projections
(`CommutesPass.passComp`, `passKron`, `passAdjoint`, `passRangeProj`); (ii) the mate, realisable with the passage,
the cups and caps, bending and conjugate transparent vectors (`mate_realisable`, `cups_caps_mate`,
`bent_transparent`, `Transparent.star_mate`); (iii) the product of two bimodule wires over `𝒩` is passed by the
restriction of the passage (`balancedProj_comm`); (iv) the passage of `D` through `𝒩 ⊗ 𝒳`, with magic entries,
commutes with both actions of `𝒩` and with the projection of the string `𝒳^p` (`listPass_magic`,
`listPass_comm_of_blocks`, `listPass_returnProj`). -/
theorem lemma_15_32 :
    type_of% @CommutesPass.passComp ∧ type_of% @CommutesPass.passKron ∧ type_of% @CommutesPass.passAdjoint ∧
    type_of% @CommutesPass.passRangeProj ∧
    type_of% @mate_realisable ∧ type_of% @cups_caps_mate ∧ type_of% @bent_transparent ∧
    type_of% @Transparent.star_mate ∧
    type_of% @balancedProj_comm ∧
    type_of% @listPass_magic ∧ type_of% @listPass_comm_of_blocks ∧ type_of% @listPass_returnProj :=
  ⟨@CommutesPass.passComp, @CommutesPass.passKron, @CommutesPass.passAdjoint, @CommutesPass.passRangeProj,
    @mate_realisable, @cups_caps_mate, @bent_transparent, @Transparent.star_mate, @balancedProj_comm,
    @listPass_magic, @listPass_comm_of_blocks, @listPass_returnProj⟩

end SymPlGH.Paper.Section15Steps
