module

public import SymPlGH.Even.Direct.Even.EvenRouteBankTransfer
public import SymPlGH.Even.Direct.Even.EvenRouteFullFiniteType
public import SymPlGH.Even.Record.ExchangeFamily
public import SymPlGH.Even.Direct.CodeLetterPassage
public import SymPlGH.Even.Direct.Even.EvenRouteNames
public import SymPlGH.Core.FinAppendZero

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code placements of the even datum on the local palette with extended coefficients

Lemma 14.24 (the code family `D_R, Q_L, Q_R` with its COPY, units and crossings, and the passages of the codes through
every letter), Theorem 14.1 (Section 14: every generator is realised at a boundary fixing shores and charges by
retaining the range projections), Theorem 13.16.

A family of codes placed on the residue palette by placed exchanges of supported probes
(`ExchangeFamily`: the word and isometric chart of each code, its placed COPY and identity, a placed
exchange for every ordered pair) gives placements of the codes on the local palette of a cyclic
presentation with extended coefficients (`ExchangeFamily.localPlacement`): the identity of a placed chart
is a bank member, so the chart vanishes off the typed colourings (`PortPlacement.chart_typed_of_wire`).
On these placements:

* the crossing of every two codes is a bank member (`ExchangeFamily.localCross_mem`);
* the COPY product `μ = Δᴴ` of every code is a bank member, through the mirror
  (`ExchangeFamily.localMul_mem`);
* the unit of every code is a bank member when it is placed on the residue palette
  (`ExchangeFamily.localUnit_mem`);
* the passage of a code through a letter is a bank member when a placed crossing of the code over the
  letter reads it (`codePass_of_codeLetterRead`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Even.Record
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

namespace PortPlacement

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **A chart whose identity is placed vanishes off the typed colourings**: the placed identity reads
`J Jᴴ`, whose diagonal at an untyped colouring is the squared norm of the row of `J` there, and a marked
operator vanishes off the typed colourings. -/
theorem chart_typed_of_wire {n : ℕ} {shore : Fin n → Bool} {current : Fin n → R.PortCurrent}
    {chart : Matrix (Fin n → Fin q ⊕ Fin q) I ℂ}
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank shore shore current current chart chart) :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shore j) → ∀ x, chart z x = 0 := by
  intro z hz x
  obtain ⟨G, s, live, read⟩ := wire
  have h0 : G.table z z = 0 := table_eq_zero_of_untyped R G z z (fun h => hz h.1)
  have h1 := congrFun (congrFun read z) z
  rw [Matrix.map_apply, h0, map_zero, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul] at h1
  have hs : P.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr live
  have hsum : (chart * chartᴴ) z z = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hs
    · exact h
  rw [Matrix.mul_apply] at hsum
  have hn : ∑ y, Complex.normSq (chart z y) = 0 := by
    have e : ∀ y, chart z y * chartᴴ y z = (Complex.normSq (chart z y) : ℂ) := fun y => by
      rw [Matrix.conjTranspose_apply, ← Complex.mul_conj]
      rfl
    simp only [e] at hsum
    exact_mod_cast hsum
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (chart z y))).mp hn x
    (Finset.mem_univ x)
  exact Complex.normSq_eq_zero.mp this

/-- **A placement from a placed isometric chart** (Theorem 14.1): the ports, the currents, the isometric chart
and the placed identity; the chart vanishes off the typed colourings by `chart_typed_of_wire`. -/
def ofWire (n : ℕ) (shore : Fin n → Bool) (current : Fin n → R.PortCurrent)
    (chart : Matrix (Fin n → Fin q ⊕ Fin q) I ℂ) (iso : chartᴴ * chart = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank shore shore current current chart chart) :
    PortPlacement R I where
  n := n
  shore := shore
  current := current
  chart := chart
  typed := chart_typed_of_wire wire
  iso := iso
  wire := wire

variable (L : PortPlacement R I)

/-- A member whose output is a placement is a member at its word. -/
theorem mem_word_out {a : ℕ} {X : Type} [Fintype X] {u : Fin a → Bool} {p : Fin a → R.PortCurrent}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) X ℂ} {T : Matrix I X ℂ}
    (h : T ∈ R.currentCodeMapBank u L.shore p L.current A L.chart) :
    T ∈ R.currentCodeMapBank u (shores L.word) p (currents L.word) A L.wordChart := by
  have k := R.currentCodeMapBank_recastCuts (A' := A) (B' := L.wordChart) h rfl L.len_word rfl
    L.shores_word.symm rfl L.currents_word.symm (Equiv.refl _) (Equiv.refl _) (by ext; rfl) rfl
  simpa using k

/-- A member whose input is the pair of two placements is a member at their words. -/
theorem mem_pair_in {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) {b : ℕ} {Y : Type}
    [Fintype Y] {v : Fin b → Bool} {p : Fin b → R.PortCurrent} {B : Matrix (Fin b → Fin q ⊕ Fin q) Y ℂ}
    {T : Matrix Y (I × J) ℂ}
    (h : T ∈ R.currentCodeMapBank (Fin.append L.shore M.shore) v (Fin.append L.current M.current) p
      (orderedProductChart L.chart M.chart) B) :
    T ∈ R.currentCodeMapBank (Fin.append (shores L.word) (shores M.word)) v
      (Fin.append (currents L.word) (currents M.word)) p (orderedProductChart L.wordChart M.wordChart) B := by
  have hLM : len L.word + len M.word = L.n + M.n := by rw [L.len_word, M.len_word]
  have k := R.currentCodeMapBank_recastCuts (u' := Fin.append (shores L.word) (shores M.word))
    (v' := v) (p' := Fin.append (currents L.word) (currents M.word)) (q' := p) h hLM rfl
    (by rw [L.shores_word, M.shores_word, append_comp_cast₂ L.len_word M.len_word _ _ hLM]) rfl
    (by rw [L.currents_word, M.currents_word, append_comp_cast₂ L.len_word M.len_word _ _ hLM]) rfl
    (Equiv.refl _) (Equiv.refl _) (A' := orderedProductChart L.wordChart M.wordChart) (B' := B)
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, w⟩, rfl⟩ := (Fin.appendEquiv (len L.word) (len M.word)).surjective z
      change orderedProductChart L.chart M.chart (Fin.append u w ∘ Fin.cast hLM.symm) (x, y) =
        orderedProductChart L.wordChart M.wordChart (Fin.append u w) (x, y)
      rw [← append_comp_cast₂ L.len_word.symm M.len_word.symm u w hLM.symm,
        orderedProductChart_apply_append, orderedProductChart_apply_append]
      rfl)
    rfl
  simpa using k

end PortPlacement

section Transfer

variable {E : ExactFieldPresentation} (period : ℕ) (lift : P.field.K →+* E.K)
  (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)

/-- The local palette of `R` at the period, with coefficients extended along `lift`. -/
abbrev localExt (R : ResiduePalette P) (period : ℕ) (lift : P.field.K →+* E.K) :=
  (R.phaseLoosened period).coefficientExtend lift

include keep in
/-- **A member of the residue palette with vanishing currents is a member of the local palette with
extended coefficients.** -/
theorem currentCodeMapBank_toLocal {a b : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    {u : Fin a → Bool} {v : Fin b → Bool} {J : Matrix (Fin a → Fin q ⊕ Fin q) X ℂ}
    {K : Matrix (Fin b → Fin q ⊕ Fin q) Y ℂ} {T : Matrix Y X ℂ}
    (h : T ∈ R.currentCodeMapBank u v 0 0 J K) :
    T ∈ (localExt R period lift).currentCodeMapBank u v 0 0 J K := by
  have k := ResiduePalette.currentCodeMapBank_coefficientExtend lift keep
    (R.currentCodeMapBank_phaseLoosened period h)
  have e : ∀ n, (R.loosenCurrent period ∘ (0 : Fin n → R.PortCurrent)) = 0 :=
    fun n => funext fun _ => R.loosenCurrent_zero period
  rw [e a, e b] at k
  exact k

end Transfer

/-- Appending two zero current families gives zero. -/
theorem append_zero_currents {S : Type} [AddMonoid S] (n m : ℕ) :
    Fin.append (0 : Fin n → S) (0 : Fin m → S) = 0 :=
  SymPlGH.finAppend_zero_zero n m

namespace ExchangeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : ExchangeFamily R σ)
  {E : ExactFieldPresentation} (period : ℕ) (lift : P.field.K →+* E.K)
  (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)

include keep in
/-- **The placement of a code on the local palette with extended coefficients** (for Lemma 14.32):
its word with vanishing currents, its isometric chart, its placed identity. -/
def localPlacement (s : σ) : PortPlacement (localExt R period lift) (F.X s) :=
  PortPlacement.ofWire (F.len s) (F.word s) 0 (F.chart s) (F.isometry s)
    (currentCodeMapBank_toLocal period lift keep (F.wire s))

include keep in
/-- **The crossing of every two codes is a bank member** at their placements Theorem 13.16 and Lemma 14.24. -/
theorem localCross_mem (s t : σ) :
    (F.exchange s t).exchange ∈ (localExt R period lift).currentCodeMapBank
      (Fin.append (shores (localPlacement F period lift keep s).word) (shores (localPlacement F period lift keep t).word))
      (Fin.append (shores (localPlacement F period lift keep t).word) (shores (localPlacement F period lift keep s).word))
      (Fin.append (currents (localPlacement F period lift keep s).word)
        (currents (localPlacement F period lift keep t).word))
      (Fin.append (currents (localPlacement F period lift keep t).word)
        (currents (localPlacement F period lift keep s).word))
      (orderedProductChart (localPlacement F period lift keep s).wordChart
        (localPlacement F period lift keep t).wordChart)
      (orderedProductChart (localPlacement F period lift keep t).wordChart
        (localPlacement F period lift keep s).wordChart) := by
  refine PortPlacement.mem_tensorWord _ _ ?_
  change _ ∈ (localExt R period lift).currentCodeMapBank (Fin.append (F.word s) (F.word t))
    (Fin.append (F.word t) (F.word s)) (Fin.append 0 0) (Fin.append 0 0)
    (orderedProductChart (F.chart s) (F.chart t)) (orderedProductChart (F.chart t) (F.chart s))
  rw [append_zero_currents, append_zero_currents]
  exact currentCodeMapBank_toLocal period lift keep
    ⟨(F.exchange s t).placement, (F.exchange s t).scale, (F.exchange s t).scaleLive, (F.exchange s t).read⟩

/-- The COPY product is the adjoint of the coordinate copy. -/
theorem copyProduct_eq_conjTranspose (X : Type) [Fintype X] [DecidableEq X] :
    copyProduct X = (coordinateCopy (C := X))ᴴ := by
  ext z ⟨x, y⟩
  simp only [copyProduct, Matrix.conjTranspose_apply, coordinateCopy, Prod.mk.injEq]
  split_ifs <;> simp

include keep in
/-- **The COPY product of every code is a bank member** at its placement (Lemma 14.24: `μ = Δ*`), from the
placed coordinate copy through the mirror of the palette. -/
theorem localMul_mem (M : MarkedMirrorPlacement R)
    (edge : ∀ i j, P.field.complexEmbedding (P.block i j ^ (M.period - 1)) =
      star (P.field.complexEmbedding (P.block i j)))
    (left : ∀ m i, P.field.complexEmbedding (P.leftFields.get (M.leftLabel m) i) =
      star (P.field.complexEmbedding (P.leftFields.get m i)))
    (right : ∀ m j, P.field.complexEmbedding (P.rightFields.get (M.rightLabel m) j) =
      star (P.field.complexEmbedding (P.rightFields.get m j)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, P.field.complexEmbedding (conj z) =
      star (P.field.complexEmbedding z)) (s : σ) :
    copyProduct (F.X s) ∈ (localExt R period lift).currentCodeMapBank
      (Fin.append (shores (localPlacement F period lift keep s).word) (shores (localPlacement F period lift keep s).word))
      (shores (localPlacement F period lift keep s).word)
      (Fin.append (currents (localPlacement F period lift keep s).word)
        (currents (localPlacement F period lift keep s).word))
      (currents (localPlacement F period lift keep s).word)
      (orderedProductChart (localPlacement F period lift keep s).wordChart
        (localPlacement F period lift keep s).wordChart)
      (localPlacement F period lift keep s).wordChart := by
  have adj := R.currentCodeMapBank_adjoint M edge left right conj compatible (F.copy s)
  rw [append_zero_currents] at adj
  rw [copyProduct_eq_conjTranspose]
  refine PortPlacement.mem_word_out _ (PortPlacement.mem_pair_in _ _ ?_)
  change _ ∈ (localExt R period lift).currentCodeMapBank (Fin.append (F.word s) (F.word s)) (F.word s)
    (Fin.append 0 0) 0 (orderedProductChart (F.chart s) (F.chart s)) (F.chart s)
  rw [append_zero_currents]
  exact currentCodeMapBank_toLocal period lift keep adj

include keep in
/-- **The unit of every code is a bank member** at its placement (for Lemma 14.32), when it is placed on the
residue palette. -/
theorem localUnit_mem (s : σ)
    (unit : unitColumn (F.X s) ∈ R.currentCodeMapBank (fun i : Fin 0 => i.elim0) (F.word s) 0 0
      (emptyChart q) (F.chart s)) :
    unitColumn (F.X s) ∈ (localExt R period lift).currentCodeMapBank
      (shores (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift)))) (shores (localPlacement F period lift keep s).word)
      (currents (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))))
      (currents (localPlacement F period lift keep s).word) (emptyChart q)
      (localPlacement F period lift keep s).wordChart := by
  have e1 : shores (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))) = fun i : Fin 0 => i.elim0 :=
    funext fun i => i.elim0
  have e2 : currents (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))) = 0 := funext fun i => i.elim0
  rw [e1, e2]
  exact PortPlacement.mem_word_out _ (currentCodeMapBank_toLocal period lift keep unit)

end ExchangeFamily

/-- **The passage of a code through a letter is a bank member** (Lemma 14.24) when a placed
crossing of the code over the letter, on the charts of the two placements, reads it. -/
theorem codePass_of_codeLetterRead {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (L : PortPlacement R I) (X : PortPlacement R D)
    (W : CodeLetterRead R P.field.complexEmbedding L.shore L.current L.chart X.shore X.current X.chart)
    {pass : Matrix (I × D) (D × I) ℂ} (hpass : W.operator = pass) :
    pass ∈ R.currentCodeMapBank (Fin.append X.shore L.shore) (Fin.append L.shore X.shore)
      (Fin.append X.current L.current) (Fin.append L.current X.current)
      (orderedProductChart X.chart L.chart) (orderedProductChart L.chart X.chart) := by
  subst hpass
  exact ⟨W.placed, W.scale, W.scale.ne_zero, W.read⟩


namespace EvenDatumCore

open SymPlGH.TwoSorted.FramedCyclicPresentation (localPalette)
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}

end EvenDatumCore

end SymPlGH.Record.Direct
