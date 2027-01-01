module

public import SymPlGH.Decision.Even.Exist.ComplBend
public import SymPlGH.Decision.Even.Exist.ActualCoupons
public import SymPlGH.Decision.Even.Exist.CouponNF
public import SymPlGH.Decision.Even.Open.DiskBend

/-!
# The normal forms of the generators of the completions

Section 42 (the expansion is bent to a state on `Y = Z_i X Z_k^∨`. This state is required to equal
`∑_ν J_ν(ω_{B_ν} ⊗ ω_{A_ν})`, and both naturality equations and the allowedness of each `J_ν` are checked), with
Lemma 14.20. A native state on a word of old letters based at the source one is a combination of
actual states Lemma 14.20,
and each actual state is a nonzero multiple of the contraction of its completed coupon with the flagged vacua of two
currents (`completedCoupon_of_actual`); so the state is a finite sum of at most `dim U` contractions of completed
coupons (`exists_completedExpansionB`, CompletedBasis). Read in the certificate, one contraction is the term `expTerm`:
the coupon at the assignment of the word followed by the two vacuum indices, times the conjugate canonical vacua of the
two currents (`expTerm_eq`). A term of a coupon of the certificate holding the coupon bent onto the dual letters of the
two currents is natural for both strands (`expNat_term`), and its contraction with the vacuum columns of the two
currents is the term (`expDec_term`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.TwoSorted SymPlGH.Record.Direct
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open scoped Matrix BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C}

/-! ### Chains of whole letters -/

/-- A chain from `src` followed by a chain from one is a chain from `src`. -/
theorem pathChain_append' (lp : ℕ → ℕ × ℕ) : ∀ (u v : Word) (src : ℕ), PathChain lp src u → PathChain lp 1 v →
    PathChain lp src (u ++ v)
  | [], _, _, h, hv => by
    simp only [PathChain] at h
    subst h
    exact hv
  | _ :: u, v, _, ⟨h1, h2⟩, hv => ⟨h1, pathChain_append' lp u v _ h2 hv⟩

/-- **The expansion of a word of listed whole letters is based at the source one.** -/
theorem expandW_chain {wl : ℕ → Word} {s : Shape} {lay : EvenLayout} {R : EvenRoles} {A : ℕ → FM}
    (W : WholeFill E wl s lay R A) : ∀ X : Word, (∀ a ∈ X, a.1 < R.letters.length) →
      PathChain E.letterPath 1 (expandW wl X)
  | [], _ => rfl
  | a :: X, h => pathChain_append' _ _ _ _ (wholeWord_chain W a (h a List.mem_cons_self))
      (expandW_chain W X fun b hb => h b (List.mem_cons_of_mem _ hb))

/-! ### One term in the certificate -/

/-- **The term of a completed coupon in the certificate**: the coupon at the assignment `o` followed by the indices of
the dual letters of the two currents, times the conjugate canonical vacua of the currents, summed over the row-major
index of the pair of vacuum indices `(B, A)`. -/
def expTerm (E : EvenTableLetters D DL DR C) (a : DL.Label) (b : DR.Label) (J : List ℕ → E.K.K) (κ : ℂ)
    (o : List ℕ) : ℂ :=
  ∑ c ∈ Finset.range (E.dim (E.bankN true b) * E.dim (E.bankN false a)),
    κ * E.K.complexEmbedding (J (o ++ [c % E.dim (E.bankN false a), c / E.dim (E.bankN false a)])) *
      (star (canonVac E true b (c / E.dim (E.bankN false a))) * star (canonVac E false a (c % E.dim (E.bankN false a))))

/-- **A contraction with the flagged vacua is a term** (Section 14): the flagged vacuum of a current is the conjugate
canonical vacuum times the conjugate scale. -/
theorem expTerm_eq (a : DL.Label) (b : DR.Label) (J : List ℕ → E.K.K) (κ : ℂ) (o : List ℕ) :
    κ * ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a)),
      ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b)),
        E.K.complexEmbedding (J (o ++ [x.val, y.val])) * E.K.complexEmbedding (E.vacStateL a [x.val]) *
          E.K.complexEmbedding (E.vacStateR b [y.val]) =
      expTerm E a b J (κ * star (bankVacScale (DL := DL) (DR := DR) false a) *
        star (bankVacScale (DL := DL) (DR := DR) true b)) o := by
  have hL : ∀ x : Fin (E.dim (E.bankN false a)), E.K.complexEmbedding (E.vacStateL a [x.val]) =
      star (bankVacScale (DL := DL) (DR := DR) false a) * star (canonVac E false a x.val) :=
    fun x => bankVacState_read E false a x
  have hR : ∀ y : Fin (E.dim (E.bankN true b)), E.K.complexEmbedding (E.vacStateR b [y.val]) =
      star (bankVacScale (DL := DL) (DR := DR) true b) * star (canonVac E true b y.val) :=
    fun y => bankVacState_read E true b y
  unfold expTerm
  simp only [Finset.mul_sum]
  conv_rhs => rw [sum_range_mul', Finset.sum_comm]
  simp only [Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨h1, h2⟩ := div_mod_two (u := y.val) x.isLt
  rw [h1, h2, hL x, hR y]
  ring

variable {wl : ℕ → Word} {s : Shape} {lay : EvenLayout} {R : EvenRoles} {A : ℕ → FM}
  {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ}

/-- The word of a term with two vacuum columns. -/
theorem termWord_two (t : NFTerm) (b₁ b₂ : Letter × ℕ) (h₁ : t.2.1 = some b₁) (h₂ : t.2.2 = some b₂) :
    termWord t = [b₁.1, b₂.1] := by
  simp [termWord, vacWord, h₁, h₂]

/-- Unflattening an index for two dimensions gives its quotient and remainder by the second. -/
theorem unflat_two (d₁ d₂ c : ℕ) : unflat [d₁, d₂] c = [c / d₂, c % d₂] := by
  simp [unflat]

/-- The expanded word of a term whose vacua are bank vacua is the listed vacuum word. -/
theorem expandW_termWord (V : VacFill E vacOf wl s lay R A) {t : NFTerm} {a : DL.Label} {b : DR.Label}
    (hB : t.2.1 = some (vacOf true b)) (hA : t.2.2 = some (vacOf false a)) :
    expandW wl (termWord t) = WordNode.dualWord [(E.bankN false a, false), (E.bankN true b, false)] := by
  obtain ⟨hBo, -, hBw⟩ := V.letter true b
  obtain ⟨hAo, -, hAw⟩ := V.letter false a
  rw [termWord_two t _ _ hB hA, show [(vacOf true b).1, (vacOf false a).1] = [(vacOf true b).1] ++ [(vacOf false a).1]
    from rfl, expandW_append, expandW_one' hBw, expandW_one' hAw, hBo, hAo]
  rfl

/-- Every letter of the word of a term whose vacua are bank vacua is a role letter. -/
theorem termWord_letters (V : VacFill E vacOf wl s lay R A) {t : NFTerm} {a : DL.Label} {b : DR.Label}
    (hB : t.2.1 = some (vacOf true b)) (hA : t.2.2 = some (vacOf false a)) :
    ∀ x ∈ termWord t, x.1 < R.letters.length := by
  intro x hx
  rw [termWord_two t _ _ hB hA] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (V.letter true b).2.1
  · exact (V.letter false a).2.1

/-- **The contraction of a term of a coupon of the certificate with the vacuum columns is the term** (Section 42). -/
theorem expDec_term (W : WholeFill E wl s lay R A) (V : VacFill E vacOf wl s lay R A) {P : Word} {t : NFTerm}
    {a : DL.Label} {b : DR.Label} {J : List ℕ → E.K.K} {κ : ℂ}
    (hB : t.2.1 = some (vacOf true b)) (hA : t.2.2 = some (vacOf false a))
    (hJ : ∀ i < wdim R P, ∀ c < wdim R (termWord t), (evenAug s lay).mat A t.1 i c = κ * E.K.complexEmbedding
      (J (expandI E.dim wl P (unflat (dimsOf R.dim P) i) ++
        (expandI E.dim wl (termWord t) (unflat (dimsOf R.dim (termWord t)) c)).reverse)))
    {i : ℕ} (hi : i < wdim R P) :
    ∑ c ∈ Finset.range (vacDim R.dim t.2.1 * vacDim R.dim t.2.2),
      (evenAug s lay).mat A t.1 i c * fkron (vacDim R.dim t.2.1) 1 (vacDim R.dim t.2.2) 1
        (vacM ((evenAug s lay).mat A) t.2.1) (vacM ((evenAug s lay).mat A) t.2.2) c 0 =
      expTerm E a b J κ (expandI E.dim wl P (unflat (dimsOf R.dim P) i)) := by
  obtain ⟨hBo, hBx, hBw⟩ := V.letter true b
  obtain ⟨hAo, hAx, hAw⟩ := V.letter false a
  have dB : R.dim (vacOf true b).1.1 = E.dim (E.bankN true b) := (W.dim _ hBx).trans (wholeDim_one hBw)
  have dA : R.dim (vacOf false a).1.1 = E.dim (E.bankN false a) := (W.dim _ hAx).trans (wholeDim_one hAw)
  have htw := termWord_two t _ _ hB hA
  have hvB : vacDim R.dim t.2.1 = E.dim (E.bankN true b) := by rw [hB]; exact dB
  have hvA : vacDim R.dim t.2.2 = E.dim (E.bankN false a) := by rw [hA]; exact dA
  rw [hvB, hvA]
  unfold expTerm
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := Finset.mem_range.1 hc
  have hdA : 0 < E.dim (E.bankN false a) := by
    rcases Nat.eq_zero_or_pos (E.dim (E.bankN false a)) with h | h
    · rw [h, mul_zero] at hc'; omega
    · exact h
  have hcB : c / E.dim (E.bankN false a) < E.dim (E.bankN true b) := by
    rw [Nat.div_lt_iff_lt_mul hdA]; exact hc'
  have hcA : c % E.dim (E.bankN false a) < E.dim (E.bankN false a) := Nat.mod_lt _ hdA
  have hct : c < wdim R (termWord t) := by
    rw [wdim, htw]
    simp only [dimsOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, dB, dA]
    exact hc'
  rw [hJ i hi c hct]
  have hexp : expandI E.dim wl (termWord t) (unflat (dimsOf R.dim (termWord t)) c) =
      [c / E.dim (E.bankN false a), c % E.dim (E.bankN false a)] := by
    rw [htw]
    simp only [dimsOf, List.map_cons, List.map_nil, dB, dA, unflat_two]
    rw [show [(vacOf true b).1, (vacOf false a).1] = [(vacOf true b).1] ++ [(vacOf false a).1] from rfl,
      show [c / E.dim (E.bankN false a), c % E.dim (E.bankN false a)] =
        [c / E.dim (E.bankN false a)] ++ [c % E.dim (E.bankN false a)] from rfl,
      expandI_append _ _ _ _ rfl, expandI_one' hBw, expandI_one' hAw]
  rw [hexp]
  have hK : fkron (E.dim (E.bankN true b)) 1 (E.dim (E.bankN false a)) 1 (vacM ((evenAug s lay).mat A) t.2.1)
      (vacM ((evenAug s lay).mat A) t.2.2) c 0 =
      star (canonVac E true b (c / E.dim (E.bankN false a))) * star (canonVac E false a (c % E.dim (E.bankN false a))) := by
    simp only [fkron]
    rw [ite_eq_left ⟨hc', by norm_num⟩, Nat.zero_div, Nat.zero_mod, hB, hA]
    simp only [vacM, Option.elim]
    rw [V.col true b _ (by rw [dB]; exact hcB), V.col false a _ (by rw [dA]; exact hcA)]
  rw [hK]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

/-- **The map of a term of a coupon of the certificate is natural for both strands** (Section 42 and
Lemma 14.20): it is the
completed coupon, natural for both strands, bent onto the dual letters of the two currents. -/
theorem expNat_term (W : WholeFill E wl s lay R A) (V : VacFill E vacOf wl s lay R A) {P : Word} {t : NFTerm}
    {a : DL.Label} {b : DR.Label} {J : List ℕ → E.K.K} {κ : ℂ} (hP : ∀ x ∈ P, x.1 < R.letters.length)
    (hB : t.2.1 = some (vacOf true b)) (hA : t.2.2 = some (vacOf false a))
    (hnat : ∀ sh, IsNaturalState E.dim q (E.pass sh) (expandW wl P ++ [(E.bankN false a, false), (E.bankN true b, false)]) J)
    (hJ : ∀ i < wdim R P, ∀ c < wdim R (termWord t), (evenAug s lay).mat A t.1 i c = κ * E.K.complexEmbedding
      (J (expandI E.dim wl P (unflat (dimsOf R.dim P) i) ++
        (expandI E.dim wl (termWord t) (unflat (dimsOf R.dim (termWord t)) c)).reverse)))
    (sh : Bool) :
    IsNaturalMap R.dim lay.P (passR s lay A R sh) (termWord t) P
      (fun y x => (evenAug s lay).mat A t.1 (flatOf (dimsOf R.dim P) y) (flatOf (dimsOf R.dim (termWord t)) x)) := by
  have hX := termWord_letters V hB hA
  have hexpW := expandW_termWord V hB hA
  have key : ∀ x ∈ WordNode.dualWord (WordNode.dualWord [(E.bankN false a, false), (E.bankN true b, false)]) ++
      WordNode.dualWord [(E.bankN false a, false), (E.bankN true b, false)], x.1 ∈ E.oldLetters := by
    intro x hx
    have hx' : x ∈ [(E.bankN false a, false), (E.bankN true b, false), (E.bankN true b, true),
        (E.bankN false a, true)] := by
      rw [dualWord_dualWord] at hx
      simpa [WordNode.dualWord] using hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl <;> exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩
  have hold : MagicBlocks.OnWord E.oldLetters (WordNode.dualWord (WordNode.dualWord
      [(E.bankN false a, false), (E.bankN true b, false)])) := fun x hx => key x (List.mem_append_left _ hx)
  have hmate : ∀ x ∈ WordNode.dualWord (WordNode.dualWord [(E.bankN false a, false), (E.bankN true b, false)]) ++
      WordNode.dualWord [(E.bankN false a, false), (E.bankN true b, false)], ∀ j i u v,
      tableBlocksC E sh (x.1, !x.2) j i u v = tableBlocksC E sh x i j v u :=
    fun x hx j i u v => mate_C E sh x (key x hx) j i u v
  have n0 := IsNaturalState.map E.K.complexEmbedding (hnat sh)
  have n1 : IsNaturalMap E.dim q (tableBlocksC E sh) []
      (expandW wl P ++ WordNode.dualWord (WordNode.dualWord [(E.bankN false a, false), (E.bankN true b, false)]))
      (fun y _ => E.K.complexEmbedding (J y)) := by
    rw [dualWord_dualWord]
    exact isNaturalMap_ofState n0
  have n2 := Open.isNaturalMap_bendTail (magicBlocks_C E sh) [] (expandW wl P)
    (WordNode.dualWord [(E.bankN false a, false), (E.bankN true b, false)]) hold hmate _ n1
  have n3 := IsNaturalMap.smul κ n2
  rw [List.nil_append, ← hexpW] at n3
  refine certNat_of_table E wl W sh hX hP n3 fun y x vy vx => ?_
  have hy := flat_lt_of_valid vy
  have hx := flat_lt_of_valid vx
  rw [hJ _ hy _ hx, unflat_flatOf (valid_forall₂ vy), unflat_flatOf (valid_forall₂ vx)]
  simp

end SymPlGH.Decision.Even.Exist
