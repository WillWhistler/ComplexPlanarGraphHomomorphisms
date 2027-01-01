module

public import SymPlGH.Paper.Section15StepsLiftsLocalNeutralAll
public import SymPlGH.Paper.Section15StepsReaderCurrents

/-!
# Lemma 15.31 at a wire whose boundary carries currents

A wire of the fine palette is read on a boundary whose terminals carry currents; the realisability of its identity,
of the passages of the fine classes through it, of their mates and of its vectors is read at these currents. This
file states Lemma 15.31 for such wires (`lemma_15_31_printedC`); at the currents `0` it is `lemma_15_31_printed`
(`FineSidesWire.toC`, `lemma_15_31_printed_of_currents`).

* `FineSidesWireC d B`: a wire with currents that the fine classes of the sides `B` pass, as Lemma 15.31 requires;
* `FineSidesWireC.fineNeutral_oneSideC`, `FineSidesWireC.fineNeutral_bothSidesC`: the two clauses of Lemma 15.31;
* `lemma_15_31_printedC`: **Lemma 15.31** at every wire with currents.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Swap

variable {Tw D : Type} [Fintype Tw] [DecidableEq Tw] [Fintype D] [DecidableEq D]

/-- The passage of a wire `D` through `T` that exchanges the two factors. -/
def swapPassC (Tw D : Type) [DecidableEq Tw] [DecidableEq D] : Matrix (Tw × D) (D × Tw) ℂ :=
  Matrix.of fun p r => if p.2 = r.1 ∧ p.1 = r.2 then 1 else 0

theorem passageBlock_swapPassC (a a' : D) :
    passageBlock (swapPassC Tw D) a a' = if a = a' then 1 else 0 := by
  ext y z
  by_cases h : a = a' <;> by_cases h' : y = z <;> simp [passageBlock, swapPassC, h, h', Matrix.one_apply]

theorem swapPassC_isPassage : SymPlGH.Paper.StepsDualYB.IsPassage (swapPassC Tw D) := by
  refine (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries _).2 ⟨fun a x => ?_, fun a x => ?_, fun a => ?_,
    fun x => ?_⟩
  · rw [passageBlock_swapPassC]
    split_ifs
    · exact Matrix.isHermitian_one
    · exact Matrix.isHermitian_zero
  · rw [passageBlock_swapPassC]
    split_ifs
    · exact IsIdempotentElem.one
    · exact IsIdempotentElem.zero
  · simp only [passageBlock_swapPassC, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp only [passageBlock_swapPassC, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem swapPassC_transparent (t : Tw → ℂ) : Transparent (swapPassC Tw D) t := by
  intro a a'
  rw [passageBlock_swapPassC]
  split_ifs <;> simp

end Swap

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}

section Wire

variable (d : FineCodeData X CR CL)

/-- **A wire with currents that the fine classes of the sides `B` pass** (Lemma 15.31): a wire `T` read on a
boundary with currents (a word with currents, an isometric chart and a realisable identity), passages of the fine
classes of both sides through `T` and through the dual wire, and, at each side of `B`, the properties that Lemma 15.31
requires: the passage is realisable, unitary, carries `𝟙` across and respects the product `μ`, and its realisable mate
passes the cup of `T` with it. At a side outside `B` the passages are arbitrary. -/
structure FineSidesWireC (B : Bool → Prop) where
  len : ℕ
  word : Fin len → Bool
  cur : Fin len → X.palette.PortCurrent
  Tw : Type
  [fin : Fintype Tw]
  [dec : DecidableEq Tw]
  chart : Matrix (Fin len → (Fin q ⊕ Fin q)) Tw ℂ
  iso : chartᴴ * chart = 1
  wire : (1 : Matrix Tw Tw ℂ) ∈ X.palette.currentCodeMapBank word word cur cur chart chart
  pass : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ
  pass_actual : ∀ b, B b → pass b ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) word) (Fin.append word (fun _ : Fin 1 => d.F.shore b))
    (Fin.append 0 cur) (Fin.append cur 0)
    (orderedProductChart (d.F.chart b) chart) (orderedProductChart chart (d.F.chart b))
  pass_unitary : ∀ b, B b → (pass b)ᴴ * pass b = 1 ∧ pass b * (pass b)ᴴ = 1
  pass_unit : ∀ b, B b → ∀ t : Tw → ℂ, pass b *ᵥ (fun r => t r.2) = fun p => t p.1
  pass_mul : ∀ b, B b → MatrixPassNatural (successiveCablePassage (pass b) (pass b)) (pass b) (fineMul d b)
  mate : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ
  mate_actual : ∀ b, B b → mate b ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) (word ∘ Fin.rev))
    (Fin.append (word ∘ Fin.rev) (fun _ : Fin 1 => d.F.shore b))
    (Fin.append 0 (fun i => -cur i.rev)) (Fin.append (fun i => -cur i.rev) 0)
    (orderedProductChart (d.F.chart b) (reverseDualProbeChart chart))
    (orderedProductChart (reverseDualProbeChart chart) (d.F.chart b))
  mate_cup : ∀ b, B b → ∀ x : fineWire d b → ℂ,
    successiveCarrierPassage (pass b) (mate b) *ᵥ
        (fun r => x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) =
      fun p => (if p.1.1 = p.1.2 then 1 else 0) * x p.2

attribute [instance] FineSidesWireC.fin FineSidesWireC.dec

/-- **A wire with currents that the fine classes of the side `b` pass** (Lemma 15.31, first sentence). -/
abbrev FineSideWireC (b : Bool) := FineSidesWireC d fun b' => b' = b

/-- **A wire with currents that the fine classes of both sides pass.** -/
abbrev FinePassedWireC := FineSidesWireC d fun _ => True

end Wire

variable {d : FineCodeData X CR CL}

namespace FineSidesWireC

variable {B : Bool → Prop} (W : FineSidesWireC d B) (b : Bool)

/-- The rows of the array of the passage sum to `1`: the passage carries `𝟙` across. -/
theorem pass_rowSumC (hb : B b) (a : fineWire d b) : ∑ x, passageBlock (W.pass b) a x = 1 := by
  ext u t
  have h := congrFun (W.pass_unit b hb (fun t' => if t' = t then 1 else 0)) (u, a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Matrix.sum_apply, Matrix.one_apply]
  simpa [passageBlock] using h

/-- **The passage of the fine classes through `T` is a passage** in the sense of Section 13. -/
theorem pass_isPassageC (hb : B b) : SymPlGH.Paper.StepsDualYB.IsPassage (W.pass b) :=
  ⟨(W.pass_unitary b hb).1, (W.pass_unitary b hb).2, W.pass_mul b hb, W.pass_rowSumC b hb⟩

/-- **The passage through the dual wire is the mate** of the passage, by the cup of `T`. -/
theorem mate_eqC (hb : B b) : W.mate b = SymPlGH.Paper.StepsDualYB.mate (W.pass b) := by
  refine mate_of_cup (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (W.pass_isPassageC b hb)) ?_
  intro a a'
  ext u1 u2
  have h := congrFun (W.mate_cup b hb (fun y => if y = a' then 1 else 0)) ((u1, u2), a)
  simp only [successiveCarrierPassage, successiveCablePassage, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, passageBlock, Matrix.mul_apply] at h
  simp only [star_sum, star_mul', star_star, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, passageBlock]
  have e : (if a = a' then (1 : Matrix W.Tw W.Tw ℂ) else 0) u1 u2 =
      if a = a' then (if u1 = u2 then 1 else 0) else 0 := by
    by_cases h1 : a = a' <;> by_cases h2 : u1 = u2 <;> simp [h1, h2, Matrix.one_apply]
  rw [e, ← h, Finset.sum_comm]

/-- **The passages of the side `b`, completed by the exchange at the other side**: a family of passages of the two
sides through `T` that agrees with `W` at `b`. -/
def sideFamilyC : ∀ b' : Bool, Matrix (W.Tw × fineWire d b') (fineWire d b' × W.Tw) ℂ :=
  fun b' => if b' = b then W.pass b' else swapPassC W.Tw (fineWire d b')

theorem sideFamilyC_self : W.sideFamilyC b b = W.pass b := by simp [sideFamilyC]

theorem sideFamilyC_isPassage (hb : B b) (b' : Bool) :
    SymPlGH.Paper.StepsDualYB.IsPassage (W.sideFamilyC b b') := by
  unfold sideFamilyC
  split_ifs with h
  · subst h; exact W.pass_isPassageC b' hb
  · exact swapPassC_isPassage

theorem sideFamilyC_transparent {t₀ : W.Tw → ℂ} (ht : Transparent (W.pass b) t₀) (b' : Bool) :
    Transparent (W.sideFamilyC b b') t₀ := by
  unfold sideFamilyC
  split_ifs with h
  · subst h; exact ht
  · exact swapPassC_transparent t₀

end FineSidesWireC

/-- The passage of a string depends only on the passages of the sides of its letters. -/
theorem stringPass_congr_sides {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c c' : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) :
    ∀ L : List FineLetter, (∀ l ∈ L, c l.1 = c' l.1) → stringPass d c L = stringPass d c' L
  | [], _ => rfl
  | l :: L, h => by
      show successiveCablePassage (letterPass d c l) (stringPass d c L) =
        successiveCablePassage (letterPass d c' l) (stringPass d c' L)
      have hl : letterPass d c l = letterPass d c' l := by
        unfold letterPass; rw [h l List.mem_cons_self]
      rw [hl, stringPass_congr_sides c c' L fun l' h' => h l' (List.mem_cons_of_mem _ h')]

/-- **The passage of a string of letters of the sides `B` through a wire with currents is realisable** when the
passages of the sides `B` are. -/
theorem stringPass_mem_bank_sides {Tw : Type} [Fintype Tw] [DecidableEq Tw] {len : ℕ} (word : Fin len → Bool)
    (cur : Fin len → X.palette.PortCurrent) (H : Matrix (Fin len → Fin q ⊕ Fin q) Tw ℂ)
    (u : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) {B : Bool → Prop}
    (hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a')
    (iso : Hᴴ * H = 1) (wire : (1 : Matrix Tw Tw ℂ) ∈ X.palette.currentCodeMapBank word word cur cur H H)
    (hletter : ∀ b : Bool, B b → u b ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) word)
      (Fin.append word (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 cur) (Fin.append cur 0)
      (orderedProductChart (d.F.chart b) H) (orderedProductChart H (d.F.chart b))) :
    ∀ L : List FineLetter, (∀ l ∈ L, B l.1) → stringPass d u L ∈ X.palette.currentCodeMapBank
      (Fin.append (stringWord d L) word) (Fin.append word (stringWord d L)) (Fin.append 0 cur) (Fin.append cur 0)
      (orderedProductChart (stringChart d L) H) (orderedProductChart H (stringChart d L))
  | [], _ => stringPass_nil_mem_bank d X.palette word cur H u wire
  | l :: L, hL => by
    have left := hletter l.1 (hL l List.mem_cons_self)
    have right := stringPass_mem_bank_sides word cur H u hh iso wire hletter L
      fun l' h' => hL l' (List.mem_cons_of_mem _ h')
    have h := X.palette.currentCodeMapBank_orderedCable (d.F.isometry l.1) (stringChart_isometry d L) iso
      (u l.1) (stringPass d u L) (d.F.wire l.1)
      (stringWire_one_mem_bank d X.palette u (fun b => d.F.wire b) (emptyWire_mem d) L) left right
    simp only [append_zero_zero] at h
    show successiveCablePassage (letterPass d u l) (stringPass d u L) ∈ _
    rw [letterPass_eq_of_herm d u hh]
    exact h

namespace FineSidesWireC

variable {B : Bool → Prop} (W : FineSidesWireC d B)

/-- **(15.keeps) at a wire with currents**: for a string of letters of the sides `B`, with passages that are passages
in the sense of Section 13 at every side, a nonzero transparent vector gives (15.keeps). -/
theorem keeps_of_family (c : ∀ b : Bool, Matrix (W.Tw × fineWire d b) (fineWire d b × W.Tw) ℂ)
    (hc : ∀ b, SymPlGH.Paper.StepsDualYB.IsPassage (c b))
    (hcr : ∀ b, B b → c b ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) W.word) (Fin.append W.word (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 W.cur) (Fin.append W.cur 0)
      (orderedProductChart (d.F.chart b) W.chart) (orderedProductChart W.chart (d.F.chart b)))
    (L : List FineLetter) (hL : ∀ l ∈ L, B l.1) (Pz : GradeZeroString d L) {t₀ : W.Tw → ℂ} (ht₀ : t₀ ≠ 0)
    (ht : ∀ b, Transparent (c b) t₀) : KeepsPart Pz.P (stringPass d c L) := by
  have hh : ∀ b a a', (passageBlock (c b) a a')ᴴ = passageBlock (c b) a a' := fun b =>
    (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (hc b)).hermitian
  have hU := stringPass_unitary_of d c hh (fun b => ⟨(hc b).1, (hc b).2.1⟩) L
  have hrow := stringPass_rowSum_of d c hh (fun b => (hc b).2.2.2) L
  have hmem := stringPass_mem_bank_sides W.word W.cur W.chart c hh W.iso W.wire hcr L hL
  have Ad : BankAdjointData X.palette := ⟨X.mirror, X.edge, X.left, X.right, X.conj, X.keep⟩
  exact keeps_of_transparent_bank d X.palette W.word W.cur W.chart Ad W.iso W.wire L (X.finite _)
    (stringPass d c L) hU hrow ht₀ (stringPass_transparent_of d c hh ht L) hmem Pz.herm Pz.idem Pz.actual
    (by rw [Pz.eq]; exact gradeZeroProj_ones d L)

/-- **Lemma 15.31 for the strings of one side, at a wire with currents**: for a side `b ∈ B`, if `T` has a nonzero
vector transparent for the passage of the side `b` and `v` is a realisable nonzero vector of `T`, then for every string
of fine classes of that side and their duals, (15.keeps) and (15.neutral) hold for its part of grade zero. -/
theorem fineNeutral_oneSideC (v : W.Tw → ℂ)
    (real : (Matrix.of fun t (_ : Unit) => v t) ∈
      X.palette.currentCodeMapBank Fin.elim0 W.word Fin.elim0 W.cur emptyPacketChart W.chart)
    (hv : v ≠ 0) (b : Bool) (hb : B b) (ht : ∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass b) t₀)
    (L : List FineLetter) (hL : ∀ l ∈ L, l.1 = b) (Pz : GradeZeroString d L) :
    KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v := by
  obtain ⟨t₀, ht₀, htr⟩ := ht
  set c := W.sideFamilyC b with hcdef
  have pc : ∀ b', SymPlGH.Paper.StepsDualYB.IsPassage (c b') := W.sideFamilyC_isPassage b hb
  have hcL : stringPass d c L = stringPass d W.pass L :=
    stringPass_congr_sides c W.pass L fun l hl => by rw [hL l hl]; exact W.sideFamilyC_self b
  rw [← hcL]
  obtain ⟨δ, rfl⟩ := exists_duals_of_side b L hL
  have hLB : ∀ l ∈ sideString b δ, (fun b' => b' = b) l.1 := fun l hl => hL l hl
  -- (15.keeps)
  have hk : KeepsPart Pz.P (stringPass d c (sideString b δ)) := by
    have hcr : ∀ b', b' = b → c b' ∈ X.palette.currentCodeMapBank
        (Fin.append (fun _ : Fin 1 => d.F.shore b') W.word) (Fin.append W.word (fun _ : Fin 1 => d.F.shore b'))
        (Fin.append 0 W.cur) (Fin.append W.cur 0)
        (orderedProductChart (d.F.chart b') W.chart) (orderedProductChart W.chart (d.F.chart b')) := by
      intro b' hb'
      rw [hb', hcdef, W.sideFamilyC_self]
      exact W.pass_actual b hb
    let W' : FineSidesWireC d fun b' => b' = b :=
      { W with
        pass_actual := fun b' hb' => by rw [hb']; exact W.pass_actual b hb
        pass_unitary := fun b' hb' => by rw [hb']; exact W.pass_unitary b hb
        pass_unit := fun b' hb' => by rw [hb']; exact W.pass_unit b hb
        pass_mul := fun b' hb' => by rw [hb']; exact W.pass_mul b hb
        mate_actual := fun b' hb' => by rw [hb']; exact W.mate_actual b hb
        mate_cup := fun b' hb' => by rw [hb']; exact W.mate_cup b hb }
    exact W'.keeps_of_family c pc hcr (sideString b δ) hLB Pz ht₀ (W.sideFamilyC_transparent b htr)
  -- (15.reader) at `T ⊗ T̄`
  have hpass : c b ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) W.word) (Fin.append W.word (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 W.cur) (Fin.append W.cur 0)
      (orderedProductChart (d.F.chart b) W.chart) (orderedProductChart W.chart (d.F.chart b)) := by
    rw [hcdef, W.sideFamilyC_self]; exact W.pass_actual b hb
  have hmate : SymPlGH.Paper.StepsDualYB.mate (c b) ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (W.word ∘ Fin.rev))
      (Fin.append (W.word ∘ Fin.rev) (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 (fun i => -W.cur i.rev)) (Fin.append (fun i => -W.cur i.rev) 0)
      (orderedProductChart (d.F.chart b) (reverseDualProbeChart W.chart))
      (orderedProductChart (reverseDualProbeChart W.chart) (d.F.chart b)) := by
    rw [hcdef, W.sideFamilyC_self, ← W.mate_eqC b hb]; exact W.mate_actual b hb
  obtain ⟨Z, hZ0, hread⟩ := bend_readerC c pc b W.word W.cur W.chart W.iso W.wire hpass hmate hv real
  have hread' : ∀ x : fineWire d b → ℂ, bendPass c b *ᵥ (fun r => x r.1 * Z (fineZero d b) r.2) =
      fun p => ∑ γ, Z γ p.1 * (fineLabel d b γ *ᵥ x) p.2 := by
    intro x; rw [hZ0]; exact hread x
  have hPV0 := passesVectorOn_of_reader c pc hread' δ
  have hn := norm_sq_ne_zeroG hv
  have hkey : ∀ s, Z (fineZero d b) s = (∑ t, star (v t) * v t)⁻¹ * bentVec (lineRankOne v) s := by
    intro s
    rw [hZ0]
    simp [lineProjG, bentVec, lineRankOne, Matrix.mul_apply, vcolG, Matrix.conjTranspose_apply]
  have hpv : PassesVectorOn Pz.P (objectPassPair (stringPass d c (sideString b δ))
      (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) (sideString b δ)))
      (bentVec (lineRankOne v)) Pz.P := by
    rw [Pz.eq]
    intro w x' x
    have h := hPV0 w x' x
    simp only [hkey] at h
    apply mul_left_cancel₀ (inv_ne_zero hn)
    calc (∑ t, star (v t) * v t)⁻¹ * ∑ x₀, (∑ s, objectPassPair (stringPass d c (sideString b δ))
            (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) (sideString b δ)) (w, x') (x₀, s) *
              bentVec (lineRankOne v) s) * gradeZeroProj d (sideString b δ) x₀ x
        = ∑ x₀, (∑ s, objectPassPair (stringPass d c (sideString b δ))
            (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) (sideString b δ)) (w, x') (x₀, s) *
              ((∑ t, star (v t) * v t)⁻¹ * bentVec (lineRankOne v) s)) * gradeZeroProj d (sideString b δ) x₀ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₀ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := h
      _ = _ := by ring
  have hh : ∀ b' a a', (passageBlock (c b') a a')ᴴ = passageBlock (c b') a a' := fun b' =>
    (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (pc b')).hermitian
  have hU := stringPass_unitary_of d c hh (fun b' => ⟨(pc b').1, (pc b').2.1⟩) (sideString b δ)
  exact ⟨hk, neutral_of_passesBent _ _ hU.1 (passesVector_wireCup_of_cupRel (string_cupRel_of c pc _)) Pz.herm
    Pz.idem hk hv hpv⟩

end FineSidesWireC

/-- **Lemma 15.31 for strings with letters of both sides, at a wire with currents**: if a nonzero vector of `T` is
transparent for the passages of both sides, the two passages satisfy the Yang–Baxter relation with the passage of
Step 1, and `v` is a realisable nonzero vector of `T`, then for every string of fine classes of both sides and their
duals, (15.keeps) and (15.neutral) hold for its part of grade zero. -/
theorem FineSidesWireC.fineNeutral_bothSidesC (W : FinePassedWireC d) (v : W.Tw → ℂ)
    (real : (Matrix.of fun t (_ : Unit) => v t) ∈
      X.palette.currentCodeMapBank Fin.elim0 W.word Fin.elim0 W.cur emptyPacketChart W.chart)
    (hv : v ≠ 0) (yb : ∀ i j : Bool, i ≠ j → ProbeHalfBraid (finePass d i j) (W.pass i) (W.pass j))
    (ht : ∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass false) t₀ ∧ Transparent (W.pass true) t₀)
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v := by
  obtain ⟨t₀, h0, hf, htr⟩ := ht
  have hside : ∀ b : Bool, Transparent (W.pass b) t₀ := fun b => by cases b; exacts [hf, htr]
  have pc : ∀ b, SymPlGH.Paper.StepsDualYB.IsPassage (W.pass b) := fun b => W.pass_isPassageC b trivial
  refine ⟨W.keeps_of_family W.pass pc (fun b _ => W.pass_actual b trivial) L (fun _ _ => trivial) Pz h0 hside, ?_⟩
  rw [Pz.eq]
  exact neutral_of_sides W.pass (fun b => (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (pc b)).hermitian)
    (yb false true (by decide)) v
    (fun b L' hL' => (W.fineNeutral_oneSideC v real hv b trivial ⟨t₀, h0, hside b⟩ L' hL'
      (GradeZeroString.ofActual d L' (gradeZeroProj_actual d L'))).2) L

/-- **Lemma 15.31 (Step 6), the printed statement, at every wire with currents**: (one side) for a wire that the fine
classes of a side `b` pass as Lemma 15.31 requires, with a nonzero transparent vector, and a realisable nonzero vector
`v` of it, every string of fine classes of that side and their duals satisfies (15.keeps) and (15.neutral) on its part
of grade zero; (both sides) the same holds for every string when the wire is passed by the fine classes of both sides,
a nonzero vector is transparent for both passages and the two passages satisfy the Yang–Baxter relation with the
passage of Step 1. -/
theorem lemma_15_31_printedC :
    (∀ (b : Bool) (W : FineSideWireC d b) (v : W.Tw → ℂ),
      (Matrix.of fun t (_ : Unit) => v t) ∈
        X.palette.currentCodeMapBank Fin.elim0 W.word Fin.elim0 W.cur emptyPacketChart W.chart →
      v ≠ 0 → (∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass b) t₀) →
      ∀ (L : List FineLetter), (∀ l ∈ L, l.1 = b) → ∀ Pz : GradeZeroString d L,
        KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v) ∧
    (∀ (W : FinePassedWireC d) (v : W.Tw → ℂ),
      (Matrix.of fun t (_ : Unit) => v t) ∈
        X.palette.currentCodeMapBank Fin.elim0 W.word Fin.elim0 W.cur emptyPacketChart W.chart →
      v ≠ 0 → (∀ i j : Bool, i ≠ j → ProbeHalfBraid (finePass d i j) (W.pass i) (W.pass j)) →
      (∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass false) t₀ ∧ Transparent (W.pass true) t₀) →
      ∀ (L : List FineLetter) (Pz : GradeZeroString d L),
        KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v) :=
  ⟨fun b W v real hv ht L hL Pz => W.fineNeutral_oneSideC v real hv b rfl ht L hL Pz,
    fun W v real hv yb ht L Pz => FineSidesWireC.fineNeutral_bothSidesC W v real hv yb ht L Pz⟩

/-- **A wire that the fine classes pass is a wire with the currents `0`.** -/
def FineSidesWire.toC {B : Bool → Prop} (W : FineSidesWire d B) : FineSidesWireC d B where
  len := W.len
  word := W.word
  cur := 0
  Tw := W.Tw
  chart := W.chart
  iso := W.iso
  wire := W.wire
  pass := W.pass
  pass_actual b hb := by rw [append_zero_zero, append_zero_zero]; exact W.pass_actual b hb
  pass_unitary := W.pass_unitary
  pass_unit := W.pass_unit
  pass_mul := W.pass_mul
  mate := W.mate
  mate_actual b hb := by rw [neg_rev_zero, append_zero_zero, append_zero_zero]; exact W.mate_actual b hb
  mate_cup := W.mate_cup

theorem elim0_currents_eq_zero : (Fin.elim0 : Fin 0 → X.palette.PortCurrent) = 0 := funext fun i => i.elim0

/-- **Lemma 15.31 at the currents `0` is `lemma_15_31_printed`**: the printed statement for the wires that the fine
classes pass, read off `lemma_15_31_printedC` through `FineSidesWire.toC`. -/
theorem lemma_15_31_printed_of_currents :
    (∀ (b : Bool) (W : FineSideWire d b) (v : W.Tw → ℂ),
      (Matrix.of fun t (_ : Unit) => v t) ∈
        X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart →
      v ≠ 0 → (∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass b) t₀) →
      ∀ (L : List FineLetter), (∀ l ∈ L, l.1 = b) → ∀ Pz : GradeZeroString d L,
        KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v) ∧
    (∀ (W : FinePassedWire d) (v : W.Tw → ℂ),
      (Matrix.of fun t (_ : Unit) => v t) ∈
        X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart →
      v ≠ 0 → (∀ i j : Bool, i ≠ j → ProbeHalfBraid (finePass d i j) (W.pass i) (W.pass j)) →
      (∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass false) t₀ ∧ Transparent (W.pass true) t₀) →
      ∀ (L : List FineLetter) (Pz : GradeZeroString d L),
        KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v) :=
  ⟨fun b W v real hv ht L hL Pz => lemma_15_31_printedC.1 b W.toC v (by rw [elim0_currents_eq_zero]; exact real) hv ht L hL Pz,
    fun W v real hv yb ht L Pz =>
      lemma_15_31_printedC.2 W.toSides.toC v (by rw [elim0_currents_eq_zero]; exact real) hv yb ht L Pz⟩

end SymPlGH.Paper.Section15Steps
