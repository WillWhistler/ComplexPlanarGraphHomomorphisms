module

public import SymPlGH.Paper.Section15GradeZeroProjection

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.30 for every string: the part of grade zero is an orthogonal projection

For a string `X` of fine classes of both sides and their duals, the projection of the side `b` reads the labels of
the side `b` at the letters of that side, their legs carried across all the earlier letters, and holds the labels of
the letters of the other side at `0`. It is the contraction of the tables `ϑ` along the word of the labels of the
side read on the string (`sideZeroProj_eq_labelExpOn`). With the numbering adjoined at a component, the numbered
parts of the side are carried across a letter of the other side and multiplied by the parts of a letter of the side,
so they are cut parts at the component (`numPartsOn_cutParts`); the parts of the two sides commute there
(`numPartsOn_comm`). So the projections of the two sides are commuting orthogonal projections and `P_X` is an
orthogonal projection.

* `readWordOn`, `sideWordOn`: the word of the labels of the side `b` read on a string.
* `sideZeroProj_eq_labelExpOn`: the projection of the side as the contraction of the tables.
* `gradeZeroProj_herm`, `gradeZeroProj_idem`: **Lemma 15.30**, `P_X` is an orthogonal projection.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.Paper.StepsFamilyNumbering
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Words

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The word of the labels of the side `b` read on the string `Lf`**, at the letters of the side among `L`, which
begin at the place `off` of `Lf`. -/
def readWordOn (Lf : List FineLetter) (b : Bool) : List FineLetter → ℕ →
    List (Bool × (Fin (fineCount d b) → Matrix (stringWire d Lf) (stringWire d Lf) ℂ))
  | [], _ => []
  | l :: L, off => if l.1 = b then (l.2, placeRead d Lf off b) :: readWordOn Lf b L (off + 1)
      else readWordOn Lf b L (off + 1)

/-- The word of the labels of the side `b` read on a string. -/
abbrev sideWordOn (b : Bool) (L : List FineLetter) := readWordOn d L b L 0

/-- The labels of the side `b` read on the string `Lf` at the letters of the side among `L`. -/
def readsOn (Lf : List FineLetter) (b : Bool) : (L : List FineLetter) → ℕ → stringLabels d L →
    List (Matrix (stringWire d Lf) (stringWire d Lf) ℂ)
  | [], _, _ => []
  | l :: L, off, x => if l.1 = b then placeRead d Lf off l.1 x.1 :: readsOn Lf b L (off + 1) x.2
      else readsOn Lf b L (off + 1) x.2

/-- The labels of the other side held at `0`. -/
def otherZero (b : Bool) (L : List FineLetter) (x : stringLabels d L) : ℂ :=
  (((labelList₀ d L x).filter fun p => p.1 ≠ b).map
    fun p : Σ b' : Bool, Fin (fineCount d b') => if p.2 = fineZero d p.1 then (1 : ℂ) else 0).prod

theorem labelList_readsOn (Lf : List FineLetter) (b : Bool) : ∀ (L : List FineLetter) (off : ℕ)
    (x : stringLabels d L),
    ((labelList d L x).filter fun p => p.2.1 = b).map (fun p => placeRead d Lf (off + p.1) p.2.1 p.2.2) =
      readsOn d Lf b L off x
  | [], _, _ => rfl
  | l :: L, off, x => by
    show ((((0, ⟨l.1, x.1⟩) : ℕ × Σ b : Bool, Fin (fineCount d b)) ::
        ((labelList d L x.2).map fun p => (p.1 + 1, p.2))).filter fun p => p.2.1 = b).map
          (fun p => placeRead d Lf (off + p.1) p.2.1 p.2.2) = readsOn d Lf b (l :: L) off x
    have hrest : (((labelList d L x.2).map fun p => (p.1 + 1, p.2)).filter fun p => p.2.1 = b).map
        (fun p => placeRead d Lf (off + p.1) p.2.1 p.2.2) = readsOn d Lf b L (off + 1) x.2 := by
      rw [← labelList_readsOn Lf b L (off + 1) x.2, List.filter_map]
      have hf : List.filter ((fun p : ℕ × Σ b' : Bool, Fin (fineCount d b') => decide (p.2.fst = b)) ∘
          fun p => (p.1 + 1, p.2)) (labelList d L x.2) =
          List.filter (fun p => decide (p.2.fst = b)) (labelList d L x.2) := rfl
      rw [hf, List.map_map]
      refine List.map_congr_left (fun p _ => ?_)
      simp only [Function.comp_apply]
      congr 1
      omega
    by_cases hb : l.1 = b
    · rw [List.filter_cons_of_pos (by simpa using hb), List.map_cons, hrest]
      simp only [readsOn, hb, ↓reduceIte, Nat.add_zero]
    · rw [List.filter_cons_of_neg (by simpa using hb), hrest]
      simp only [readsOn, hb, ↓reduceIte]

theorem labelsRead_eq_readsOn (b : Bool) (L : List FineLetter) (x : stringLabels d L) :
    labelsRead d b L x = (readsOn d L b L 0 x).reverse.prod := by
  unfold labelsRead
  rw [← labelList_readsOn d L b L 0 x]
  simp only [Nat.zero_add]

theorem otherZero_cons (b : Bool) (l : FineLetter) (L : List FineLetter) (x : stringLabels d (l :: L)) :
    otherZero d b (l :: L) x =
      (if l.1 = b then 1 else if x.1 = fineZero d l.1 then 1 else 0) * otherZero d b L x.2 := by
  unfold otherZero
  show ((((⟨l.1, x.1⟩ : Σ b' : Bool, Fin (fineCount d b')) :: labelList₀ d L x.2).filter fun p => p.1 ≠ b).map
    fun p : Σ b' : Bool, Fin (fineCount d b') => if p.2 = fineZero d p.1 then (1 : ℂ) else 0).prod = _
  by_cases hb : l.1 = b
  · rw [List.filter_cons_of_neg (by simpa using hb)]
    simp [hb]
  · rw [List.filter_cons_of_pos (by simpa using hb)]
    simp [hb]

theorem term_cons (Lf : List FineLetter) (b : Bool) (l : FineLetter) (L : List FineLetter) (off : ℕ)
    (ρ : ∀ b' : Bool, Fin (fineCount d b') → ℂ) (M : Matrix (stringWire d Lf) (stringWire d Lf) ℂ)
    (x : stringLabels d (l :: L)) :
    otherZero d b (l :: L) x • (runTable d (l :: L) x ρ b (fineZero d b) •
        ((readsOn d Lf b (l :: L) off x).reverse.prod * M)) =
      (if l.1 = b then (1 : ℂ) else if x.1 = fineZero d l.1 then 1 else 0) •
        (otherZero d b L x.2 • (runTable d L x.2 (Function.update ρ l.1 (runStep d l x.1 (ρ l.1))) b (fineZero d b) •
          ((readsOn d Lf b L (off + 1) x.2).reverse.prod *
            (if l.1 = b then placeRead d Lf off l.1 x.1 * M else M)))) := by
  rw [otherZero_cons, mul_smul]
  congr 2
  by_cases hb : l.1 = b
  · simp only [readsOn, hb, ↓reduceIte, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.mul_assoc]
    rfl
  · simp only [readsOn, hb, ↓reduceIte]
    rfl

/-- **The sums over the labels of a suffix**: holding the labels of the other side at `0`, the contraction of the
running tables with the labels of the side read on the string is the contraction of the tables along the word. -/
theorem sum_readsOn (Lf : List FineLetter) (b : Bool) : ∀ (L : List FineLetter) (off : ℕ)
    (ρ : ∀ b' : Bool, Fin (fineCount d b') → ℂ) (M : Matrix (stringWire d Lf) (stringWire d Lf) ℂ),
    ∑ x : stringLabels d L, otherZero d b L x • (runTable d L x ρ b (fineZero d b) •
        ((readsOn d Lf b L off x).reverse.prod * M)) =
      labelExp (fun a b' e => gradeTable d b a b' e) (fineZero d b) (readWordOn d Lf b L off) (ρ b) M
  | [], _, ρ, M => by
    show ∑ _x : Unit, (1 : ℂ) • (ρ b (fineZero d b) • ((1 : Matrix _ _ ℂ) * M)) = _
    simp [readWordOn, labelExp]
  | l :: L, off, ρ, M => by
    rw [Finset.sum_congr rfl fun x _ => term_cons d Lf b l L off ρ M x]
    rcases l with ⟨b', du⟩
    show ∑ x : Fin (fineCount d b') × stringLabels d L, _ = _
    rw [Fintype.sum_prod_type]
    by_cases hb : b' = b
    · subst hb
      simp only [readWordOn, ↓reduceIte, labelExp, one_smul, Function.update_self]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [sum_readsOn Lf b' L (off + 1), Function.update_self]
      rfl
    · have hr : readWordOn d Lf b ((b', du) :: L) off = readWordOn d Lf b L (off + 1) := by
        simp [readWordOn, hb]
      rw [hr, Finset.sum_eq_single (fineZero d b')]
      · simp only [hb, ↓reduceIte, one_smul]
        rw [sum_readsOn Lf b L (off + 1), Function.update_of_ne (Ne.symm hb)]
      · intro x0 _ hx0
        refine Finset.sum_eq_zero fun x' _ => ?_
        simp [hb, hx0]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **The projection of the side `b`** of every string is the contraction of the tables along the word of the
labels of the side read on the string. -/
theorem sideZeroProj_eq_labelExpOn (b : Bool) (L : List FineLetter) :
    sideZeroProj d b L =
      labelExp (fun a b' e => gradeTable d b a b' e) (fineZero d b) (sideWordOn d b L)
        (fun z => if z = fineZero d b then 1 else 0) 1 := by
  rw [← sum_readsOn d L b L 0 (fun b' z => if z = fineZero d b' then 1 else 0) 1]
  unfold sideZeroProj
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [labelsRead_eq_readsOn, Matrix.mul_one, smul_smul, mul_comm]
  rfl

end Words

section Transfer

variable {K Z T : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
  {ι : Type} [DecidableEq ι]

/-- **Cut parts carried across a letter** are cut parts at the carried projection. -/
theorem CutParts.carry {Pn : Matrix (Z × K) (K × Z) ℂ} (hco : Pn * Pnᴴ = 1) {E₀ : Matrix (K × T) (K × T) ℂ}
    {E' : Matrix (K × (Z × T)) (K × (Z × T)) ℂ} {N : ι → Matrix (K × T) (K × T) ℂ} (hN : CutParts E₀ N)
    (hCE : carryAcross Pn E₀ = E') : CutParts E' (fun γ => carryAcross Pn (N γ)) := by
  subst hCE
  refine ⟨fun g => ?_, fun g g' => ?_, fun g => ?_⟩
  · rw [← carryAcross_mul hco, ← carryAcross_mul hco, hN.comm]
  · rw [← carryAcross_mul hco, ← carryAcross_mul hco, hN.orth]
    split_ifs
    · rw [carryAcross_mul hco]
    · exact carryAcross_zero
  · rw [← carryAcross_mul hco, carryAcross_conjTranspose, hN.herm]

end Transfer

section Cut

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

/-- **The numbered parts of total grade `γ` of the side `b`** of a string, the later letters on the left. -/
def numPartsOn (L : List FineLetter) (γ : CutNum c b) :
    Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ :=
  gradeSumM (cutΓ c b) (sideWordOn d b L) (fun g => if g = 0 then 1 else 0) γ

/-- **The numbered part of total grade zero, compressed to the component, is `1 ⊗ P`** for the projection of the
side. -/
theorem numPartsOn_compress (L : List FineLetter) :
    compressY c.V (numPartsOn c b L 0) =
      (1 : Matrix (Fin c.r) (Fin c.r) ℂ) ⊗ₖ sideZeroProj d b L := by
  unfold numPartsOn
  rw [compressY_gradeSumM c.V c.hV.iso (cutΓ c b) (fun γ x => cutΓ_comm c b γ x) _ _ (fun g => by
    split_ifs
    · rw [Matrix.mul_one, Matrix.one_mul]
    · rw [Matrix.mul_zero, Matrix.zero_mul]) 0]
  have hu : MagicUnitary (fun γ (x : Fin (fineCount d b)) => cutU c b γ x) := cutU_magic c b
  have e := hu.gradeSumM_acc (fun a b' e => gradeTable d b a b' e) (fun α β e => cutU_fuse c b α β e)
    (z₀ := fineZero d b) (cutU_zero c b) (sideWordOn d b L) (fun z => if z = fineZero d b then 1 else 0) 1
  rw [sideZeroProj_eq_labelExpOn, ← e]
  congr 1
  funext g
  have hacc : MagicUnitary.acc (fun γ (x : Fin (fineCount d b)) => cutU c b γ x)
      (fun z => if z = fineZero d b then 1 else 0) g = cutU c b g (d.root b) := by
    unfold MagicUnitary.acc
    simp only [ite_smul, one_smul, zero_smul]
    exact (Finset.sum_eq_single (fineZero d b) (fun x _ hx => if_neg hx)
      (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
  rw [hacc, cutU_col_root]
  split_ifs
  · rw [compressY_one c.V c.hV.iso, Matrix.one_kronecker_one]
  · rw [compressY_zero, Matrix.zero_kronecker]

/-- The passage of the list wire through a letter. -/
abbrev letterPnOn (l : FineLetter) : Matrix (fineWire d l.1 × Fin c.k) (Fin c.k × fineWire d l.1) ℂ :=
  d.codeFamily.compPass (fineLetterCarrier d l) c.sort c.R.ι

theorem letterPnOn_unitary (l : FineLetter) : (letterPnOn c l)ᴴ * letterPnOn c l = 1 ∧
    letterPnOn c l * (letterPnOn c l)ᴴ = 1 :=
  c.R.compPass_unitary' (fineLetterCarrier d l)

/-- The numbered label of a later letter is the numbered label of the tail carried across the first letter. -/
theorem carry_numLetterOn (l : FineLetter) (L : List FineLetter) (kk : ℕ) (h : CutNum c b) :
    carryAcross (letterPnOn c l) (numLetter (cutΓ c b) (placeRead d L kk b) h) =
      numLetter (cutΓ c b) (placeRead d (l :: L) (kk + 1) b) h := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  have e := numRead_succ d c.R c.full l L kk b h k₁ k₂ z z' u u'
  refine Eq.trans ?_ e.symm
  unfold numLetter
  rw [carryAcross_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [carryAcross_kron_apply]
  rfl

theorem readWordOn_carry (l : FineLetter) (L : List FineLetter) : ∀ (L' : List FineLetter) (kk : ℕ),
    List.Forall₂ (fun (w : Bool × (Fin (fineCount d b) → Matrix (stringWire d L) (stringWire d L) ℂ))
      (w' : Bool × (Fin (fineCount d b) → Matrix (fineWire d l.1 × stringWire d L)
        (fineWire d l.1 × stringWire d L) ℂ)) =>
      w.1 = w'.1 ∧ ∀ h, carryAcross (letterPnOn c l) (numLetter (cutΓ c b) w.2 h) = numLetter (cutΓ c b) w'.2 h)
      (readWordOn d L b L' kk) (readWordOn d (l :: L) b L' (kk + 1))
  | [], _ => List.Forall₂.nil
  | l' :: L', kk => by
    unfold readWordOn
    split_ifs
    · exact List.Forall₂.cons ⟨rfl, fun h => carry_numLetterOn c b l L kk h⟩ (readWordOn_carry l L L' (kk + 1))
    · exact readWordOn_carry l L L' (kk + 1)

theorem numLetter_place_zeroOn (du : Bool) (L : List FineLetter) (h : CutNum c b) :
    (numLetter (cutΓ c b) (placeRead d ((b, du) :: L) 0 b) h :
        Matrix (Fin c.k × (fineWire d b × stringWire d L)) (Fin c.k × (fineWire d b × stringWire d L)) ℂ) =
      liftTail (letterTheta c b du h) := by
  show ∑ x, cutΓ c b h x ⊗ₖ (letterRead d (b, du) b x ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) =
    liftY (∑ x, cutΓ c b h x ⊗ₖ letterRead d (b, du) b x) (1 : Matrix (stringWire d L) (stringWire d L) ℂ)
  rw [← liftY_sum]
  exact Finset.sum_congr rfl fun x _ => (liftTail_kron _ _).symm

/-- **The numbered parts of a string beginning with a letter of the side.** -/
theorem numPartsOn_cons_side (du : Bool) (L : List FineLetter) (γ : CutNum c b) :
    numPartsOn c b ((b, du) :: L) γ = ∑ h, carryAcross (letterPn c b du)
      (numPartsOn c b L (if du then γ + h else γ - h)) * liftTail (letterTheta c b du h) := by
  have hu := letterPnOn_unitary c (b, du)
  have hw : sideWordOn d b ((b, du) :: L) =
      (du, placeRead d ((b, du) :: L) 0 b) :: readWordOn d ((b, du) :: L) b L 1 := by
    simp [sideWordOn, readWordOn]
  have e := gradeSumM_cons_carry (cutΓ c b) (carryAcross (letterPnOn c (b, du))) (carryAcross_mul hu.2)
    carryAcross_add carryAcross_zero (carryAcross_one hu.1) _ _ (readWordOn_carry c b (b, du) L L 0)
    (fun h => (numLetter (cutΓ c b) (placeRead d ((b, du) :: L) 0 b) h :
        Matrix (Fin c.k × (fineWire d b × stringWire d L)) (Fin c.k × (fineWire d b × stringWire d L)) ℂ)) du γ
  unfold numPartsOn
  rw [hw]
  refine e.trans (Finset.sum_congr rfl fun h _ => ?_)
  exact congrArg (fun M => carryAcross (letterPn c b du) (gradeSumM (cutΓ c b) (sideWordOn d b L)
    (fun g => if g = 0 then 1 else 0) (if du then γ + h else γ - h)) * M) (numLetter_place_zeroOn c b du L h)

/-- **The numbered parts of a string beginning with a letter of the other side**: those of the tail, carried across
the letter. -/
theorem numPartsOn_cons_other (l : FineLetter) (hl : l.1 ≠ b) (L : List FineLetter) (γ : CutNum c b) :
    numPartsOn c b (l :: L) γ = carryAcross (letterPnOn c l) (numPartsOn c b L γ) := by
  have hu := letterPnOn_unitary c l
  have hw : sideWordOn d b (l :: L) = readWordOn d (l :: L) b L 1 := by
    simp [sideWordOn, readWordOn, hl]
  unfold numPartsOn
  rw [hw, ← gradeSumM_hom (cutΓ c b) (carryAcross (letterPnOn c l)) (carryAcross_mul hu.2) carryAcross_add
    carryAcross_zero _ _ (readWordOn_carry c b l L L 0)]
  congr 1
  funext g
  split_ifs
  · exact (carryAcross_one hu.1).symm
  · exact carryAcross_zero.symm

/-- The letter carries the projection of the component beside the tail to the projection beside the letter. -/
theorem carry_cutPkOn (l : FineLetter) (L : List FineLetter) :
    carryAcross (letterPnOn c l) (cutPk c L) = cutPk c (l :: L) := by
  rw [cutPk, carryAcross_kron, (letterShiftAt_all c l.1 l.2).passV]
  show liftTail (cutP₁ c l.1) = _
  rw [cutP₁, liftTail_kron, Matrix.one_kronecker_one]
  rfl

/-- The carried parts of the tail commute with the parts of a letter of the side on the component. -/
theorem carry_numPartsOn_comm (du : Bool) (L : List FineLetter) (g h : CutNum c b) :
    (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × stringWire d L))
        (Fin c.k × (fineWire d b × stringWire d L)) ℂ) *
      (carryAcross (letterPn c b du) (numPartsOn c b L g) * liftTail (letterTheta c b du h)) =
    liftTail (cutP₁ c b) * (liftTail (letterTheta c b du h) * carryAcross (letterPn c b du) (numPartsOn c b L g)) := by
  have H := letterShiftAt_all c b du
  have hu := letterPn_unitary c b du
  have hDV : ∀ (g : CutNum c b) (x : Fin (fineCount d b)),
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
        ((letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b g x) * letterPn c b du) =
      ((letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b g x) * letterPn c b du) *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) := fun g x =>
    conj_comm_of_pass _ _ _ hu.2 H.passV (cutGamma_comm c b g x)
  refine RightBlocksOn.carry_comm ?_
  refine RightBlocksOn.gradeSumM (cutΓ c b) hu.2 _ ?_ _ ?_ g
  · intro l _ h'
    unfold numLetter
    exact RightBlocksOn.sum _ fun x _ => RightBlocksOn.kron _ (H.comm h h' x) (hDV h' x)
  · intro g'
    split_ifs
    · exact RightBlocksOn.one hu.1
    · exact RightBlocksOn.zero

/-- **The numbered parts of the side `b` of every string are cut parts** at the projection of the component. -/
theorem numPartsOn_cutParts : ∀ L : List FineLetter, CutParts (cutPk c L) (numPartsOn c b L)
  | [] => by
    have e : ∀ γ, numPartsOn c b [] γ = if γ = 0 then 1 else 0 := fun γ => rfl
    refine ⟨fun γ => ?_, fun γ γ' => ?_, fun γ => ?_⟩
    · rw [e]; split_ifs <;> simp
    · simp only [e]
      by_cases h1 : γ = 0 <;> by_cases h2 : γ' = 0
      · subst h1; subst h2; simp
      · subst h1; simp [h2, Ne.symm h2]
      · subst h2; simp [h1]
      · simp [h1, h2]
    · rw [e]; split_ifs
      · rw [Matrix.mul_one, cutPk_herm]
      · simp
  | (b', du) :: L => by
    by_cases hb : b' = b
    · rw [hb]
      have key := cutParts_cons (letterPn_unitary c b du).2 (cutP₁_idem c b) (numPartsOn_cutParts L)
        (cutParts_letterTheta c b du) (carry_cutPkOn c (b, du) L |>.trans (by
          rw [cutPk, cutP₁, liftTail_kron, Matrix.one_kronecker_one]; rfl))
        (carry_numPartsOn_comm c b du L)
        (fun γ h => if du then γ + h else γ - h) (fun γ γ' h => by cases du <;> simp)
      have e2 : numPartsOn c b ((b, du) :: L) = fun γ => ∑ h, carryAcross (letterPn c b du)
          (numPartsOn c b L (if du then γ + h else γ - h)) * liftTail (letterTheta c b du h) :=
        funext (numPartsOn_cons_side c b du L)
      have e1 : cutPk c ((b, du) :: L) = liftTail (cutP₁ c b) := by
        rw [cutPk, cutP₁, liftTail_kron, Matrix.one_kronecker_one]
        rfl
      rw [e2, e1]
      exact key
    · have e2 : numPartsOn c b ((b', du) :: L) = fun γ => carryAcross (letterPnOn c (b', du)) (numPartsOn c b L γ) :=
        funext (numPartsOn_cons_other c b (b', du) hb L)
      rw [e2]
      exact CutParts.carry (letterPnOn_unitary c (b', du)).2 (numPartsOn_cutParts L) (carry_cutPkOn c (b', du) L)

end Cut

section CommAbstract

variable {K Z T : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
  {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]

/-- **The parts of the two sides commute after a letter**: if the parts `Ns` of one side commute with the parts `No`
of the other side on `E₀`, and the carried parts `No` commute with the parts `Θ` of a letter of the first side on
`E₁ ⊗ 1`, then the parts of the first side of the longer word commute with the carried parts of the other. -/
theorem comm_cons {Pn : Matrix (Z × K) (K × Z) ℂ} (hco : Pn * Pnᴴ = 1) {E₀ : Matrix (K × T) (K × T) ℂ}
    {E₁ : Matrix (K × Z) (K × Z) ℂ} (hE₁ : E₁ * E₁ = E₁) (hCE : carryAcross Pn E₀ = liftTail E₁)
    {Ns : ι₁ → Matrix (K × T) (K × T) ℂ} {No : ι₂ → Matrix (K × T) (K × T) ℂ} {Θ : ι₁ → Matrix (K × Z) (K × Z) ℂ}
    (hNs : ∀ g, E₀ * Ns g = Ns g * E₀) (hNo : ∀ g, E₀ * No g = No g * E₀)
    (ih : ∀ g g', E₀ * (Ns g * No g') = E₀ * (No g' * Ns g))
    (cross : ∀ g' h, (liftTail E₁ : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) * (carryAcross Pn (No g') * liftTail (Θ h)) =
      liftTail E₁ * (liftTail (Θ h) * carryAcross Pn (No g')))
    (σ : ι₁ → ι₁ → ι₁) (γ : ι₁) (γ' : ι₂) :
    (liftTail E₁ : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) *
        ((∑ h, carryAcross Pn (Ns (σ γ h)) * liftTail (Θ h)) * carryAcross Pn (No γ')) =
      liftTail E₁ * (carryAcross Pn (No γ') * ∑ h, carryAcross Pn (Ns (σ γ h)) * liftTail (Θ h)) := by
  set E' : Matrix (K × (Z × T)) (K × (Z × T)) ℂ := liftTail E₁ with hE'
  have EC : ∀ X, E' * carryAcross Pn X = carryAcross Pn (E₀ * X) := fun X => by
    rw [← hCE, carryAcross_mul hco]
  have CE : ∀ X, carryAcross Pn X * E' = carryAcross Pn (X * E₀) := fun X => by
    rw [← hCE, carryAcross_mul hco]
  have absorb : ∀ (X : Matrix (K × T) (K × T) ℂ), E₀ * X = X * E₀ →
      ∀ M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ, E' * (carryAcross Pn X * M) = carryAcross Pn X * (E' * M) := by
    intro X hX M
    rw [← Matrix.mul_assoc, EC, hX, ← CE, Matrix.mul_assoc]
  have cross' : ∀ g' h (M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ),
      E' * (liftTail (Θ h) * (carryAcross Pn (No g') * M)) = E' * (carryAcross Pn (No g') * (liftTail (Θ h) * M)) := by
    intro g' h M
    have := congrArg (· * M) (cross g' h)
    simp only [Matrix.mul_assoc] at this
    exact this.symm
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hNN : ∀ a b, E₀ * (Ns a * No b) = Ns a * No b * E₀ := fun a b => by
    rw [← Matrix.mul_assoc, hNs, Matrix.mul_assoc, hNo, Matrix.mul_assoc]
  have hNN' : ∀ a b, E₀ * (No b * Ns a) = No b * Ns a * E₀ := fun a b => by
    rw [← Matrix.mul_assoc, hNo, Matrix.mul_assoc, hNs, Matrix.mul_assoc]
  calc E' * (carryAcross Pn (Ns (σ γ h)) * liftTail (Θ h) * carryAcross Pn (No γ'))
      = carryAcross Pn (Ns (σ γ h)) * (E' * (carryAcross Pn (No γ') * (liftTail (Θ h) * 1))) := by
        rw [Matrix.mul_assoc, absorb _ (hNs _), ← cross', Matrix.mul_one]
    _ = E' * carryAcross Pn (Ns (σ γ h) * No γ') * liftTail (Θ h) := by
        rw [← absorb _ (hNs _), Matrix.mul_one, carryAcross_mul hco]; simp only [Matrix.mul_assoc]
    _ = E' * carryAcross Pn (No γ' * Ns (σ γ h)) * liftTail (Θ h) := by rw [EC, EC, ih]
    _ = _ := by rw [carryAcross_mul hco]; simp only [Matrix.mul_assoc]

end CommAbstract

section CommCut

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- **A number of any side carried across a letter**: `P^* (1 ⊗ Γ(δ,y)) P = Σ_a Γ(δ,a) ⊗ B_{y a}`. -/
theorem conj_cutΓOn (l : FineLetter) (o : Bool) (δ : CutNum c o) (y : Fin (fineCount d o)) :
    (letterPnOn c l)ᴴ * ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ cutΓ c o δ y) * letterPnOn c l =
      ∑ a, cutΓ c o δ a ⊗ₖ passageBlock (labelCross d l o) y a := by
  have pm : CheckerboardBlockProjections ((famPass c.R c.full (fineLetterCarrier d l)).listWirePass o) :=
    (fineLetterCarrier d l).magic o
  have h := conj_rimg (famPass c.R c.full (fineLetterCarrier d l)) rfl o pm δ y
  have hp : (famPass c.R c.full (fineLetterCarrier d l)).listWirePass o = labelCross d l o := by
    change (fineLetterCarrier d l).pass o = _
    exact fineLetterCarrier_pass d l o
  rw [hp] at h
  exact h

/-- A number of any side carried across a letter of the side `s` is a right action. -/
theorem D_ractOn (s o : Bool) (δ : CutNum c o) (y : Fin (fineCount d o)) :
    (letterPn c s false)ᴴ * ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o δ y) * letterPn c s false =
      rightActM (d.codeFamily.compMulOf c.sort c.R.ι) (d.codeFamily.compPass (d.strandCarrier s) c.sort c.R.ι)ᴴ
        (slotIdem c.R o δ y) := by
  rw [conj_cutΓOn c (s, false) o]
  refine Eq.trans ?_ (rightActM_slotIdem c.R c.full (d.strandCarrier s) o δ y).symm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(((d.strandCarrier s).magic o).hermitian y a).eq]
  rfl

theorem theta_comm_DOn (s o : Bool) (h : CutNum c s) (δ : CutNum c o) (y : Fin (fineCount d o)) :
    cutTheta c s h * ((letterPn c s false)ᴴ * ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o δ y) *
      letterPn c s false) =
    ((letterPn c s false)ᴴ * ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o δ y) * letterPn c s false) *
      cutTheta c s h := by
  rw [D_ractOn]
  exact actionReader_right_comm _ _ (openedActionReader_right c.R (d.strandReader s) h) _

/-- **The parts of a letter commute with the carried numbers of any side** on the component. -/
theorem letterTheta_comm_carried (s du o : Bool) (h : CutNum c s) (δ : CutNum c o) (y : Fin (fineCount d o)) :
    cutP₁ c s * (letterTheta c s du h *
      ((letterPn c s du)ᴴ * ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o δ y) * letterPn c s du)) =
    cutP₁ c s * (((letterPn c s du)ᴴ * ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o δ y) *
      letterPn c s du) * letterTheta c s du h) := by
  have hu := letterPn_unitary c s false
  have hD : cutP₁ c s * ((letterPn c s false)ᴴ * ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o δ y) *
      letterPn c s false) = ((letterPn c s false)ᴴ * ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ
        cutΓ c o δ y) * letterPn c s false) * cutP₁ c s :=
    conj_comm_of_pass _ _ _ hu.2 (passV_false c s) (cutGamma_comm c o δ y)
  cases du
  · rw [letterTheta_false, theta_comm_DOn]
  · rw [letterPn_dual]
    have hT : cutP₁ c s * letterTheta c s true h = cutP₁ c s * cutTheta c s (-h) := letterTheta_true c s h
    have hc := theta_comm_DOn c s o (-h) δ y
    calc cutP₁ c s * (letterTheta c s true h * ((letterPn c s false)ᴴ *
          ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o δ y) * letterPn c s false))
        = cutP₁ c s * cutTheta c s (-h) * ((letterPn c s false)ᴴ *
          ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o δ y) * letterPn c s false) := by
          rw [← Matrix.mul_assoc, hT]
      _ = ((letterPn c s false)ᴴ * ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o δ y) *
            letterPn c s false) * (cutP₁ c s * cutTheta c s (-h)) := by
          rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hD, Matrix.mul_assoc]
      _ = _ := by rw [← hT, ← Matrix.mul_assoc, ← hD, Matrix.mul_assoc]

/-- The carried parts of any side commute with the parts of a letter of the side `s` on the component. -/
theorem carry_numPartsOn_comm_other (s du o : Bool) (L : List FineLetter) (g : CutNum c o) (h : CutNum c s) :
    (liftTail (cutP₁ c s) : Matrix (Fin c.k × (fineWire d s × stringWire d L))
        (Fin c.k × (fineWire d s × stringWire d L)) ℂ) *
      (carryAcross (letterPn c s du) (numPartsOn c o L g) * liftTail (letterTheta c s du h)) =
    liftTail (cutP₁ c s) * (liftTail (letterTheta c s du h) * carryAcross (letterPn c s du) (numPartsOn c o L g)) := by
  have H := letterShiftAt_all c s du
  have hu := letterPn_unitary c s du
  have hDV : ∀ (g : CutNum c o) (x : Fin (fineCount d o)),
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d s) (fineWire d s) ℂ)) *
        ((letterPn c s du)ᴴ * ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o g x) * letterPn c s du) =
      ((letterPn c s du)ᴴ * ((1 : Matrix (fineWire d s) (fineWire d s) ℂ) ⊗ₖ cutΓ c o g x) * letterPn c s du) *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d s) (fineWire d s) ℂ)) := fun g x =>
    conj_comm_of_pass _ _ _ hu.2 H.passV (cutGamma_comm c o g x)
  refine RightBlocksOn.carry_comm ?_
  refine RightBlocksOn.gradeSumM (cutΓ c o) hu.2 _ ?_ _ ?_ g
  · intro l _ h'
    unfold numLetter
    exact RightBlocksOn.sum _ fun x _ => RightBlocksOn.kron _ (letterTheta_comm_carried c s du o h h' x) (hDV h' x)
  · intro g'
    split_ifs
    · exact RightBlocksOn.one hu.1
    · exact RightBlocksOn.zero

/-- **The numbered parts of the two sides commute** on the component, for every string. -/
theorem numPartsOn_comm : ∀ (L : List FineLetter) (g : CutNum c false) (g' : CutNum c true),
    cutPk c L * (numPartsOn c false L g * numPartsOn c true L g') =
      cutPk c L * (numPartsOn c true L g' * numPartsOn c false L g)
  | [], g, g' => by
    show cutPk c [] * ((if g = 0 then 1 else 0) * (if g' = 0 then 1 else 0)) =
      cutPk c [] * ((if g' = 0 then 1 else 0) * (if g = 0 then 1 else 0))
    split_ifs <;> simp
  | (b', du) :: L, g, g' => by
    have e1 : cutPk c ((b', du) :: L) = liftTail (cutP₁ c b') := by
      rw [cutPk, cutP₁, liftTail_kron, Matrix.one_kronecker_one]
      rfl
    have hCE : carryAcross (letterPn c b' du) (cutPk c L) = liftTail (cutP₁ c b') := by
      rw [cutPk, carryAcross_kron, (letterShiftAt_all c b' du).passV]
    have hf := (numPartsOn_cutParts c false L).comm
    have ht := (numPartsOn_cutParts c true L).comm
    have hP : ∀ b'' : Bool, letterPnOn c (b'', du) = letterPn c b'' du := fun _ => rfl
    cases b'
    · rw [numPartsOn_cons_side c false du L, numPartsOn_cons_other c true (false, du) (by simp) L, e1, hP]
      exact comm_cons (Ns := numPartsOn c false L) (No := numPartsOn c true L) (Θ := letterTheta c false du)
        (letterPn_unitary c false du).2 (cutP₁_idem c false) hCE hf ht
        (fun a b => numPartsOn_comm L a b)
        (fun g' h => carry_numPartsOn_comm_other c false du true L g' h) (fun γ h => if du then γ + h else γ - h) g g'
    · rw [numPartsOn_cons_side c true du L, numPartsOn_cons_other c false (true, du) (by simp) L, e1, hP]
      exact (comm_cons (Ns := numPartsOn c true L) (No := numPartsOn c false L) (Θ := letterTheta c true du)
        (letterPn_unitary c true du).2 (cutP₁_idem c true) hCE ht hf
        (fun a b => (numPartsOn_comm L b a).symm)
        (fun g h => carry_numPartsOn_comm_other c true du false L g h) (fun γ h => if du then γ + h else γ - h)
        g' g).symm

end CommCut

section Projection

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The projection of each side is Hermitian**, for every string. -/
theorem sideZeroProj_herm (b : Bool) (L : List FineLetter) : (sideZeroProj d b L)ᴴ = sideZeroProj d b L := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hN := numPartsOn_cutParts c b L
  have hc := numPartsOn_compress c b L
  refine kron_one_cancel (cut_r_pos c) ?_
  rw [← Matrix.conjTranspose_one, ← Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← hc,
    compressY_conjTranspose, ← compressY_cut_right c.V c.hV.iso, ← cutPk, ← cutPk_herm c,
    ← Matrix.conjTranspose_mul, hN.herm, compressY_cut_left c.V c.hV.iso]

/-- **The projection of each side is idempotent**, for every string. -/
theorem sideZeroProj_idem (b : Bool) (L : List FineLetter) :
    sideZeroProj d b L * sideZeroProj d b L = sideZeroProj d b L := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hN := numPartsOn_cutParts c b L
  have hc := numPartsOn_compress c b L
  refine kron_one_cancel (cut_r_pos c) ?_
  rw [← Matrix.mul_one (1 : Matrix (Fin c.r) (Fin c.r) ℂ), Matrix.mul_kronecker_mul, Matrix.mul_one, ← hc,
    ← compressY_mul c.V c.hV.iso _ _ (hN.comm 0), ← compressY_cut_left c.V c.hV.iso, ← cutPk, hN.orth]
  simp only [↓reduceIte]
  rw [compressY_cut_left c.V c.hV.iso]

/-- **The projections of the two sides commute**, for every string. -/
theorem sideZeroProj_comm (L : List FineLetter) :
    sideZeroProj d false L * sideZeroProj d true L = sideZeroProj d true L * sideZeroProj d false L := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hf := numPartsOn_cutParts c false L
  have ht := numPartsOn_cutParts c true L
  refine kron_one_cancel (cut_r_pos c) ?_
  rw [← Matrix.mul_one (1 : Matrix (Fin c.r) (Fin c.r) ℂ), Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
    ← numPartsOn_compress c false L, ← numPartsOn_compress c true L,
    ← compressY_mul c.V c.hV.iso _ _ (ht.comm 0), ← compressY_mul c.V c.hV.iso _ _ (hf.comm 0),
    ← compressY_cut_left c.V c.hV.iso (numPartsOn c false L 0 * _), ← cutPk, numPartsOn_comm,
    cutPk, compressY_cut_left c.V c.hV.iso]

/-- **Lemma 15.30: `P_X` is Hermitian**, for every string of fine classes of both sides and their duals. -/
theorem gradeZeroProj_herm (L : List FineLetter) : (gradeZeroProj d L)ᴴ = gradeZeroProj d L := by
  unfold gradeZeroProj
  rw [Matrix.conjTranspose_mul, sideZeroProj_herm, sideZeroProj_herm, sideZeroProj_comm]

/-- **Lemma 15.30: `P_X` is idempotent**, for every string of fine classes of both sides and their duals. -/
theorem gradeZeroProj_idem (L : List FineLetter) : gradeZeroProj d L * gradeZeroProj d L = gradeZeroProj d L := by
  unfold gradeZeroProj
  calc sideZeroProj d false L * sideZeroProj d true L * (sideZeroProj d false L * sideZeroProj d true L)
      = sideZeroProj d false L * (sideZeroProj d true L * sideZeroProj d false L) * sideZeroProj d true L := by
        simp only [Matrix.mul_assoc]
    _ = sideZeroProj d false L * sideZeroProj d false L * (sideZeroProj d true L * sideZeroProj d true L) := by
        rw [← sideZeroProj_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [sideZeroProj_idem, sideZeroProj_idem]

/-- **The part of grade zero of a string** (Lemma 15.30), from the realisability of `P_X`. -/
def GradeZeroString.ofActual (L : List FineLetter)
    (h : gradeZeroProj d L ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L)
      (stringChart d L)) : GradeZeroString d L where
  P := gradeZeroProj d L
  eq := rfl
  herm := gradeZeroProj_herm d L
  idem := gradeZeroProj_idem d L
  actual := h

end Projection


end SymPlGH.Paper.Section15Steps
