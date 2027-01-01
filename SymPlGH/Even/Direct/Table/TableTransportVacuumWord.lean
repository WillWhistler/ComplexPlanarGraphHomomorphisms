module

public import SymPlGH.Even.Direct.Table.TableTransportVacuum

/-!
# The vacuum on the transport label of the replay table

Lemma 14.13 (`β(x ⊗ ω_M) = ω_N ⊗ x` through a word), Lemma 14.13 (the fold).
If the letter transports through the letters of a set `L` carry a family of vectors `vac M` of the currents of a
bank `S` to those of the transported currents with scale one, so does the transport through every word on `L`
(`transportFold_vacuum_on`); for vectors `vac' M = σ_M vac M` rescaled by units the transport label carries `vac' M`
to `(σ_M / σ_N) vac' N` (`transportLabelEntry_vacuum_scaled`: the scales telescope along the word). On the table
of an even datum, with `vac` the row sums of the coordinates of a bank current and `vac'` its flagged vacuum, this is
the vacuum clause of the transport label for every word of old letters (`EvenTableLetters.transportVacuum_strand`).

* `TransportLabel.transportFold_vacuum_on`, `TransportLabel.transportLabelEntry_vacuum_scaled`.
* `EvenTableLetters.strandVac`, `EvenTableLetters.strandScale`, `EvenTableLetters.transportVacuum_strand`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped BigOperators

namespace TransportLabel

variable {K : Type} [Field K] [StarRing K] (dim : ℕ → ℕ) (tr : Letter → ℕ → ℕ)
  (β : Letter → ℕ → ℕ → ℕ → ℕ → ℕ → K) (vac : ℕ → List ℕ → K)

/-- **The vacuum through a word on a set of letters** (Section 14). -/
theorem transportFold_vacuum_on (L S : Set ℕ) (closed : ∀ y M, M ∈ S → tr y M ∈ S)
    (step : ∀ y : Letter, y.1 ∈ L → ∀ M ∈ S, ∀ n b' b, n < dim (tr y M) → b' < dim y.1 → b < dim y.1 →
      ∑ a : Fin (dim M), β y M n b' b a.val * star (vac M [a.val]) =
        (if b' = b then 1 else 0) * star (vac (tr y M) [n])) :
    ∀ (X : Word), (∀ a ∈ X, a.1 ∈ L) → ∀ (M : ℕ), M ∈ S → ∀ x x' : List ℕ, Valid dim X x → Valid dim X x' →
      ∀ n, n < dim (trW tr X M) →
      ∑ a : Fin (dim M), transportFold dim tr β X M (n :: x') (x ++ [a.val]) * star (vac M [a.val]) =
        (if x' = x then 1 else 0) * star (vac (trW tr X M) [n])
  | [], _, M, _, x, x', vx, vx', n, hn => by
      cases vx; cases vx'
      simp only [List.nil_append, transportFold_nil, trW, ite_true, one_mul]
      rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro c _ hc
        have : ¬ n = c.val := fun e => hc (Fin.ext e.symm)
        simp [this]
      · simp
  | y :: X, hX, M, hM, x, x', vx, vx', n, hn => by
      obtain ⟨b, x, rfl⟩ : ∃ b r, x = b :: r := by
        cases vx with
        | cons _ _ => exact ⟨_, _, rfl⟩
      obtain ⟨b', x', rfl⟩ : ∃ b r, x' = b :: r := by
        cases vx' with
        | cons _ _ => exact ⟨_, _, rfl⟩
      obtain ⟨hb, vx⟩ := List.forall₂_cons.mp vx
      obtain ⟨hb', vx'⟩ := List.forall₂_cons.mp vx'
      have hy : y.1 ∈ L := hX y List.mem_cons_self
      have ih := transportFold_vacuum_on L S closed step X (fun a ha => hX a (List.mem_cons_of_mem _ ha)) M hM
        x x' vx vx'
      simp only [List.cons_append, transportFold_cons, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        _ = ∑ m : Fin (dim (trW tr X M)), β y (trW tr X M) n b' b m.val *
              ((if x' = x then 1 else 0) * star (vac (trW tr X M) [m.val])) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← ih m.val m.isLt, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        _ = (if x' = x then 1 else 0) * ∑ m : Fin (dim (trW tr X M)), β y (trW tr X M) n b' b m.val *
              star (vac (trW tr X M) [m.val]) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
        _ = _ := by
          rw [step y hy _ (trW_mem tr S closed X M hM) n b' b hn hb' hb]
          simp only [trW, List.cons.injEq]
          by_cases e1 : b' = b <;> by_cases e2 : x' = x <;> simp [e1, e2]

/-- **The vacuum on the transport label with rescaled vacua** (Lemma 14.13, the field `transportVacuum`): the scale
of the word is `σ_M / σ_N`, `N` the transported current. -/
theorem transportLabelEntry_vacuum_scaled (L S : Set ℕ) (closed : ∀ y M, M ∈ S → tr y M ∈ S)
    (step : ∀ y : Letter, y.1 ∈ L → ∀ M ∈ S, ∀ n b' b, n < dim (tr y M) → b' < dim y.1 → b < dim y.1 →
      ∑ a : Fin (dim M), β y M n b' b a.val * star (vac M [a.val]) =
        (if b' = b then 1 else 0) * star (vac (tr y M) [n]))
    (vac' : ℕ → List ℕ → K) (σ : ℕ → Kˣ) (hσ : ∀ M ∈ S, ∀ a, a < dim M → vac' M [a] = σ M * vac M [a])
    (X : Word) (hX : ∀ a ∈ X, a.1 ∈ L) (M : ℕ) (hM : M ∈ S) (x x' : List ℕ) (vx : Valid dim X x)
    (vx' : Valid dim X x') (n : ℕ) (hn : n < dim (trW tr X M)) :
    ∑ a : Fin (dim M), transportLabelEntry dim tr β (transportWord X M (trW tr X M)) (x ++ [a.val] ++ x'.reverse ++ [n]) *
        vac' M [a.val] =
      ((σ M : K) * ((σ (trW tr X M))⁻¹ : Kˣ)) * (if x' = x then 1 else 0) * vac' (trW tr X M) [n] := by
  have hN := trW_mem tr S closed X M hM
  have e := congrArg star (transportFold_vacuum_on dim tr β vac L S closed step X hX M hM x x' vx vx' n hn)
  simp only [star_sum, star_mul', star_star] at e
  simp only [transportLabelEntry_apply dim tr β X M x x' _ n (valid_length vx)]
  calc
    _ = (σ M : K) * ∑ a : Fin (dim M), star (transportFold dim tr β X M (n :: x') (x ++ [a.val])) * vac M [a.val] := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hσ M hM a.val a.isLt]; ring
    _ = (σ M : K) * ((if x' = x then 1 else 0) * vac (trW tr X M) [n]) := by
      rw [e]
      by_cases e2 : x' = x <;> simp [e2]
    _ = _ := by
      rw [hσ _ hN n hn]
      simp only [Units.val_inv_eq_inv_val]
      have := (σ (trW tr X M)).ne_zero
      field_simp

end TransportLabel

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The flagged vacuum of the bank current with letter `x` (zero on the other letters). -/
def strandVac (s : Bool) (x : ℕ) (l : List ℕ) : E.K.K :=
  if h : ∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = x then
    E.strandVacuum s h.choose l else 0

/-- The unit relating the flagged vacuum of a bank current to the row sums of its coordinates (one on the other
letters). -/
def strandScale (s : Bool) (x : ℕ) : E.K.Kˣ :=
  if h : ∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = x then
    (E.strandVacuum_row s h.choose).choose else 1

/-- The strand vacuum of a strand bank letter at an index `a` in range is the strand scale times
    the strand row at `a`. -/
theorem strandVac_row (s : Bool) (x : ℕ)
    (hx : x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (a : ℕ) (ha : a < E.dim x) :
    E.strandVac s x [a] = E.strandScale s x * E.strandRow s x a := by
  have h : ∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = x := hx
  simp only [strandVac, strandScale, h, dite_true]
  have spec := (E.strandVacuum_row s h.choose).choose_spec a (by rw [h.choose_spec]; exact ha)
  exact spec.trans (congrArg (fun z => ((E.strandVacuum_row s h.choose).choose : E.K.K) * E.strandRow s z a)
    h.choose_spec)

/-- **The vacuum clause of the transport label of the table** (for Lemma 14.13): for every word `X` of old letters and
every current `M` of the bank of the shore `s`, the transport label carries the flagged vacuum of `M` to the unit
`σ_M / σ_N` times the flagged vacuum of the transported current `N`. -/
theorem transportVacuum_strand (s : Bool) (X : Word) (hX : ∀ a ∈ X, a.1 ∈ E.oldLetters) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (x x' : List ℕ) (vx : Valid E.dim X x) (vx' : Valid E.dim X x') (n : ℕ) (hn : n < E.dim (trW E.letterTr X M)) :
    ∑ a : Fin (E.dim M), TransportLabel.transportLabelEntry E.dim E.letterTr E.letterBeta
        (transportWord X M (trW E.letterTr X M)) (x ++ [a.val] ++ x'.reverse ++ [n]) * E.strandVac s M [a.val] =
      ((E.strandScale s M : E.K.K) * ((E.strandScale s (trW E.letterTr X M))⁻¹ : E.K.Kˣ)) *
        (if x' = x then 1 else 0) * E.strandVac s (trW E.letterTr X M) [n] := by
  refine TransportLabel.transportLabelEntry_vacuum_scaled E.dim E.letterTr E.letterBeta
    (fun x l => E.strandRow s x (l.headD 0)) {x | x ∈ E.oldLetters}
    (strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (fun y M hM => E.letterTr_mem s y M hM) ?_ (E.strandVac s) (E.strandScale s)
    (fun M hM a ha => E.strandVac_row s M hM a ha) X hX M hM x x' vx vx' n hn
  intro y hy M hM n b' b hn hb' hb
  rw [E.letterTr_of_mem s y M hM] at hn ⊢
  rw [E.letterBeta_of_mem s y M hM]
  exact E.shore_rowVacuum s y hy M hM n b' b hn hb' hb

end EvenTableLetters

end SymPlGH.Record.Direct
