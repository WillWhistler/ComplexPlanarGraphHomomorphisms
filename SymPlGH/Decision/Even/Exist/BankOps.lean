module

public import SymPlGH.Decision.Even.Exist.BankCurrents
public import SymPlGH.Even.Direct.Table.TableStrandLawsClosed
public import SymPlGH.Even.Direct.Table.TableTransportVacuumWord
public import SymPlGH.Even.Direct.TransportNatural

/-!
# The products and the transports of the oriented currents of the banks

Section 14, with Theorem 42.1 (for each bank pair on one shore both physical naturality squares of the product
`R` and `R^* ω_12 = ω_1 ⊗ ω_2` are checked; for each letter and current both squares of the unitary transport
and the identity `β_(X,M)(x ⊗ ω_M) = ω_N ⊗ x` are checked).

An oriented current `(x, o)` of the bank of the shore `s` passes to its representative `repN s x o` by the natural
unitary `phiN`, which carries its vacuum to the canonical vacuum of the representative (`BankCurrents`). So:

* the product of two oriented currents (`prodN`) is the exact product of their representatives (`labelProd`) after
  `phiN ⊗ phiN`: natural for both strands as a composite of natural maps, it carries the product of the vacua to the
  canonical vacuum of the product, and its adjoint carries that back (`prodN_natural`, `prodN_vac`, `prodN_adjVac`);
* the transport of an oriented current through a word `X` of the table (`transN`) is the fold of the letter
  transports of the representative after `1_X ⊗ phiN`: natural for both strands when `X` is chained at the source one
  (`transN_natural`), an isometry (`transN_iso`, from `transportFold_isometry` with the letter isometries
  `letterTransport_isometry`), and it carries `x ⊗ ω` to `ω_N ⊗ x` exactly (`transN_vac`): the letter transports
  carry the conjugate row sums of the coordinates to those of the transported current (`shore_rowVacuum`), and the
  canonical vacua are these conjugate row sums times one scale for the whole shore (`cvacN_row`). The transported
  current is a current of the same bank, of the same dimension (`transOutN_mem`, `dim_transOutN`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.NativeOwner
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C}

/-! ### Products -/

section Products

variable (E)

/-- The exact product of the currents with the letters `z₁, z₂` of the bank of the shore `s` (zero on the other
letters). -/
def lprodN (s : Bool) (z₁ z₂ : ℕ) (y w : List ℕ) : ℂ :=
  if h : (∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = z₁) ∧
      (∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = z₂) then
    labelProd E s h.1.choose h.2.choose y w else 0

/-- The letter of the product of the currents with the letters `z₁, z₂`. -/
def lprodOutN (s : Bool) (z₁ z₂ : ℕ) : ℕ :=
  if h : (∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = z₁) ∧
      (∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = z₂) then
    E.bankN s (E.tableProd s h.1.choose h.2.choose) else 0

/-- The numbered label product of two bank letters is the label product of the tables. -/
theorem lprodN_bank (s : Bool) (M₁ M₂ : TableBank DL DR s) :
    lprodN E s (E.bankN s M₁) (E.bankN s M₂) = labelProd E s M₁ M₂ := by
  have h : (∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = E.bankN s M₁) ∧
      (∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = E.bankN s M₂) := ⟨⟨M₁, rfl⟩, ⟨M₂, rfl⟩⟩
  funext y w
  unfold lprodN
  rw [dite_eq_left h, EvenTableLetters.bankLetter_injective s h.1.choose_spec,
    EvenTableLetters.bankLetter_injective s h.2.choose_spec]

/-- The numbered output of the label product of two bank letters is the bank letter of the table
    product. -/
theorem lprodOutN_bank (s : Bool) (M₁ M₂ : TableBank DL DR s) :
    lprodOutN E s (E.bankN s M₁) (E.bankN s M₂) = E.bankN s (E.tableProd s M₁ M₂) := by
  have h : (∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = E.bankN s M₁) ∧
      (∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = E.bankN s M₂) := ⟨⟨M₁, rfl⟩, ⟨M₂, rfl⟩⟩
  unfold lprodOutN
  rw [dite_eq_left h, EvenTableLetters.bankLetter_injective s h.1.choose_spec,
    EvenTableLetters.bankLetter_injective s h.2.choose_spec]

variable {E}

/-- **The product of two oriented currents** (Section 14): the exact product of the representatives after the natural
unitaries of the two currents. -/
def prodN (BD : BankDuals E) (s : Bool) (x₁ : ℕ) (o₁ : Bool) (x₂ : ℕ) (o₂ : Bool) (y w : List ℕ) : ℂ :=
  sumOver E.dim [(repN BD s x₁ o₁, false), (repN BD s x₂ o₂, false)] (fun m =>
    lprodN E s (repN BD s x₁ o₁) (repN BD s x₂ o₂) y m *
      (phiL BD s x₁ o₁ (m.take [(repN BD s x₁ o₁, false)].length) (w.take [(x₁, o₁)].length) *
        phiL BD s x₂ o₂ (m.drop [(repN BD s x₁ o₁, false)].length) (w.drop [(x₁, o₁)].length)))

/-- The letter of the product of two oriented currents. -/
def prodOutN (BD : BankDuals E) (s : Bool) (x₁ : ℕ) (o₁ : Bool) (x₂ : ℕ) (o₂ : Bool) : ℕ :=
  lprodOutN E s (repN BD s x₁ o₁) (repN BD s x₂ o₂)

/-- The product output of two strand bank letters is a bank letter. -/
theorem prodOutN_mem (BD : BankDuals E) (s : Bool) (x₁ : ℕ) (o₁ : Bool) (x₂ : ℕ) (o₂ : Bool)
    (h₁ : x₁ ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (h₂ : x₂ ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    prodOutN BD s x₁ o₁ x₂ o₂ ∈
      EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s := by
  obtain ⟨M₁, e₁⟩ := repN_mem BD s x₁ h₁ o₁
  obtain ⟨M₂, e₂⟩ := repN_mem BD s x₂ h₂ o₂
  simp only [prodOutN, ← e₁, ← e₂]
  rw [lprodOutN_bank]
  exact ⟨_, rfl⟩

/-- **The product of two oriented currents is natural for both strands** (Section 14). -/
theorem prodN_natural (BD : BankDuals E) (s t : Bool) (x₁ : ℕ) (o₁ : Bool) (x₂ : ℕ) (o₂ : Bool)
    (h₁ : x₁ ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (h₂ : x₂ ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    IsNaturalMap E.dim q (tableBlocksC E t) [(x₁, o₁), (x₂, o₂)] [(prodOutN BD s x₁ o₁ x₂ o₂, false)]
      (prodN BD s x₁ o₁ x₂ o₂) := by
  have nf := isNaturalMap_tensor (phiL_natural BD s t x₁ h₁ o₁) (phiL_natural BD s t x₂ h₂ o₂)
  obtain ⟨M₁, e₁⟩ := repN_mem BD s x₁ h₁ o₁
  obtain ⟨M₂, e₂⟩ := repN_mem BD s x₂ h₂ o₂
  have ng : IsNaturalMap E.dim q (tableBlocksC E t) [(repN BD s x₁ o₁, false), (repN BD s x₂ o₂, false)]
      [(prodOutN BD s x₁ o₁ x₂ o₂, false)] (lprodN E s (repN BD s x₁ o₁) (repN BD s x₂ o₂)) := by
    simp only [prodOutN, ← e₁, ← e₂, lprodN_bank, lprodOutN_bank]
    exact labelProd_natural E s t M₁ M₂
  exact isNaturalMap_comp nf ng

/-- The sum over the coordinates of a two-letter word is the double sum over the two letters. -/
theorem sum_two_letters {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) (a b : Letter) (f : List ℕ → M) :
    sumOver dim [a, b] f = ∑ i : Fin (dim a.1), ∑ j : Fin (dim b.1), f [i.val, j.val] := rfl

/-- The product of two oriented bank currents is the sum of the label product weighted by the two
    coordinate changes. -/
theorem prodN_apply (BD : BankDuals E) (s : Bool) (x₁ : ℕ) (o₁ : Bool) (x₂ : ℕ) (o₂ : Bool) (c a₁ a₂ : ℕ) :
    prodN BD s x₁ o₁ x₂ o₂ [c] [a₁, a₂] =
      ∑ m₁ : Fin (E.dim (repN BD s x₁ o₁)), ∑ m₂ : Fin (E.dim (repN BD s x₂ o₂)),
        lprodN E s (repN BD s x₁ o₁) (repN BD s x₂ o₂) [c] [m₁.val, m₂.val] *
          (phiN BD s x₁ o₁ m₁.val a₁ * phiN BD s x₂ o₂ m₂.val a₂) := by
  simp only [prodN, sum_two_letters, List.length_singleton]
  rfl

/-- Two double sums against a product of two factors. -/
theorem sum_four_regroup {A₁ A₂ B₁ B₂ : Type} [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
    (Lf : B₁ → B₂ → ℂ) (P₁ : B₁ → A₁ → ℂ) (P₂ : B₂ → A₂ → ℂ) (v₁ : A₁ → ℂ) (v₂ : A₂ → ℂ) :
    ∑ a₁ : A₁, ∑ a₂ : A₂, (∑ m₁ : B₁, ∑ m₂ : B₂, Lf m₁ m₂ * (P₁ m₁ a₁ * P₂ m₂ a₂)) * (v₁ a₁ * v₂ a₂) =
      ∑ m₁ : B₁, ∑ m₂ : B₂, Lf m₁ m₂ * ((∑ a₁ : A₁, P₁ m₁ a₁ * v₁ a₁) * ∑ a₂ : A₂, P₂ m₂ a₂ * v₂ a₂) := by
  calc _ = ∑ a₁ : A₁, ∑ a₂ : A₂, ∑ m₁ : B₁, ∑ m₂ : B₂, Lf m₁ m₂ * (P₁ m₁ a₁ * P₂ m₂ a₂) * (v₁ a₁ * v₂ a₂) := by
        simp only [Finset.sum_mul]
    _ = ∑ m₁ : B₁, ∑ m₂ : B₂, ∑ a₁ : A₁, ∑ a₂ : A₂, Lf m₁ m₂ * (P₁ m₁ a₁ * P₂ m₂ a₂) * (v₁ a₁ * v₂ a₂) :=
        TransportLabel.sum_comm_22 _
    _ = _ := by
        refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a₂ _ => by ring

/-- One sum against a double sum of products. -/
theorem sum_three_regroup {Cc B₁ B₂ : Type} [Fintype Cc] [Fintype B₁] [Fintype B₂] (Lf : Cc → B₁ → B₂ → ℂ)
    (Q : B₁ → B₂ → ℂ) (w : Cc → ℂ) :
    ∑ c : Cc, (∑ m₁ : B₁, ∑ m₂ : B₂, Lf c m₁ m₂ * Q m₁ m₂) * w c =
      ∑ m₁ : B₁, ∑ m₂ : B₂, Q m₁ m₂ * ∑ c : Cc, Lf c m₁ m₂ * w c := by
  calc _ = ∑ c : Cc, ∑ m₁ : B₁, ∑ m₂ : B₂, Lf c m₁ m₂ * Q m₁ m₂ * w c := by simp only [Finset.sum_mul]
    _ = ∑ m₁ : B₁, ∑ m₂ : B₂, ∑ c : Cc, Lf c m₁ m₂ * Q m₁ m₂ * w c := TransportLabel.sum_comm_12 _
    _ = _ := Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring

/-- **The product of two oriented currents carries the product of their vacua to the canonical vacuum of the
product** (Lemma 14.20: `R_12(ω_1 ⊗ ω_2) = ω_12`). -/
theorem prodN_vac (BD : BankDuals E) (s : Bool) (x₁ : ℕ) (o₁ : Bool) (x₂ : ℕ) (o₂ : Bool)
    (h₁ : x₁ ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (h₂ : x₂ ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (c : ℕ) (hc : c < E.dim (prodOutN BD s x₁ o₁ x₂ o₂)) :
    ∑ a₁ : Fin (E.dim x₁), ∑ a₂ : Fin (E.dim x₂),
      prodN BD s x₁ o₁ x₂ o₂ [c] [a₁.val, a₂.val] * (vacN E s x₁ o₁ a₁.val * vacN E s x₂ o₂ a₂.val) =
        cvacN E s (prodOutN BD s x₁ o₁ x₂ o₂) c := by
  simp only [prodN_apply]
  refine (sum_four_regroup (A₁ := Fin (E.dim x₁)) (A₂ := Fin (E.dim x₂)) (B₁ := Fin (E.dim (repN BD s x₁ o₁)))
    (B₂ := Fin (E.dim (repN BD s x₂ o₂)))
    (fun m₁ m₂ => lprodN E s (repN BD s x₁ o₁) (repN BD s x₂ o₂) [c] [m₁.val, m₂.val])
    (fun m₁ a₁ => phiN BD s x₁ o₁ m₁.val a₁.val) (fun m₂ a₂ => phiN BD s x₂ o₂ m₂.val a₂.val)
    (fun a₁ => vacN E s x₁ o₁ a₁.val) (fun a₂ => vacN E s x₂ o₂ a₂.val)).trans ?_
  have hd₁ := dim_repN BD s x₁ h₁ o₁
  have hd₂ := dim_repN BD s x₂ h₂ o₂
  have hv₁ : ∀ m₁ : Fin (E.dim (repN BD s x₁ o₁)), ∑ a₁ : Fin (E.dim x₁),
      phiN BD s x₁ o₁ m₁.val a₁.val * vacN E s x₁ o₁ a₁.val = cvacN E s (repN BD s x₁ o₁) m₁.val :=
    fun m₁ => phiN_vac BD s x₁ h₁ o₁ m₁.val (hd₁ ▸ m₁.isLt)
  have hv₂ : ∀ m₂ : Fin (E.dim (repN BD s x₂ o₂)), ∑ a₂ : Fin (E.dim x₂),
      phiN BD s x₂ o₂ m₂.val a₂.val * vacN E s x₂ o₂ a₂.val = cvacN E s (repN BD s x₂ o₂) m₂.val :=
    fun m₂ => phiN_vac BD s x₂ h₂ o₂ m₂.val (hd₂ ▸ m₂.isLt)
  simp only [hv₁, hv₂]
  obtain ⟨M₁, e₁⟩ := repN_mem BD s x₁ h₁ o₁
  obtain ⟨M₂, e₂⟩ := repN_mem BD s x₂ h₂ o₂
  simp only [prodOutN] at hc ⊢
  generalize repN BD s x₁ o₁ = r₁ at e₁ hc ⊢
  generalize repN BD s x₂ o₂ = r₂ at e₂ hc ⊢
  subst e₁ e₂
  rw [lprodOutN_bank] at hc ⊢
  simp only [lprodN_bank, cvacN_bank]
  exact labelProd_vac E s M₁ M₂ ⟨c, hc⟩

/-- **The adjoint of the product carries the canonical vacuum of the product to the product of the vacua**
(Lemma 14.20: `R_12^* ω_12 = ω_1 ⊗ ω_2`). -/
theorem prodN_adjVac (BD : BankDuals E) (s : Bool) (x₁ : ℕ) (o₁ : Bool) (x₂ : ℕ) (o₂ : Bool)
    (h₁ : x₁ ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (h₂ : x₂ ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (a₁ a₂ : ℕ) (ha₁ : a₁ < E.dim x₁) (ha₂ : a₂ < E.dim x₂) :
    ∑ c : Fin (E.dim (prodOutN BD s x₁ o₁ x₂ o₂)),
      star (prodN BD s x₁ o₁ x₂ o₂ [c.val] [a₁, a₂]) * cvacN E s (prodOutN BD s x₁ o₁ x₂ o₂) c.val =
        vacN E s x₁ o₁ a₁ * vacN E s x₂ o₂ a₂ := by
  simp only [prodN_apply, star_sum, star_mul']
  refine (sum_three_regroup (Cc := Fin (E.dim (prodOutN BD s x₁ o₁ x₂ o₂))) (B₁ := Fin (E.dim (repN BD s x₁ o₁)))
    (B₂ := Fin (E.dim (repN BD s x₂ o₂)))
    (fun c m₁ m₂ => star (lprodN E s (repN BD s x₁ o₁) (repN BD s x₂ o₂) [c.val] [m₁.val, m₂.val]))
    (fun m₁ m₂ => star (phiN BD s x₁ o₁ m₁.val a₁) * star (phiN BD s x₂ o₂ m₂.val a₂))
    (fun c => cvacN E s (prodOutN BD s x₁ o₁ x₂ o₂) c.val)).trans ?_
  have inner : ∀ u₁ u₂ : ℕ, u₁ < E.dim (repN BD s x₁ o₁) → u₂ < E.dim (repN BD s x₂ o₂) →
      ∑ c : Fin (E.dim (prodOutN BD s x₁ o₁ x₂ o₂)),
        star (lprodN E s (repN BD s x₁ o₁) (repN BD s x₂ o₂) [c.val] [u₁, u₂]) *
          cvacN E s (prodOutN BD s x₁ o₁ x₂ o₂) c.val =
        cvacN E s (repN BD s x₁ o₁) u₁ * cvacN E s (repN BD s x₂ o₂) u₂ := by
    intro u₁ u₂ hu₁ hu₂
    obtain ⟨M₁, e₁⟩ := repN_mem BD s x₁ h₁ o₁
    obtain ⟨M₂, e₂⟩ := repN_mem BD s x₂ h₂ o₂
    delta prodOutN
    generalize repN BD s x₁ o₁ = r₁ at e₁ hu₁ ⊢
    generalize repN BD s x₂ o₂ = r₂ at e₂ hu₂ ⊢
    subst e₁ e₂
    rw [lprodOutN_bank]
    simp only [lprodN_bank, cvacN_bank]
    exact labelProd_adjVac E s M₁ M₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  have inner' : ∀ (m₁ : Fin (E.dim (repN BD s x₁ o₁))) (m₂ : Fin (E.dim (repN BD s x₂ o₂))),
      ∑ c : Fin (E.dim (prodOutN BD s x₁ o₁ x₂ o₂)),
        star (lprodN E s (repN BD s x₁ o₁) (repN BD s x₂ o₂) [c.val] [m₁.val, m₂.val]) *
          cvacN E s (prodOutN BD s x₁ o₁ x₂ o₂) c.val =
        cvacN E s (repN BD s x₁ o₁) m₁.val * cvacN E s (repN BD s x₂ o₂) m₂.val :=
    fun m₁ m₂ => inner m₁.val m₂.val m₁.isLt m₂.isLt
  simp only [inner']
  rw [← phiN_adjVac BD s x₁ h₁ o₁ a₁ ha₁, ← phiN_adjVac BD s x₂ h₂ o₂ a₂ ha₂, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => by ring

end Products

/-! ### Transports -/

section Transports

variable (E)

/-- The transport of the current with the letter `x` through the word `X` of the table, read in `ℂ`. -/
def foldN (X : Word) (x : ℕ) (y w : List ℕ) : ℂ :=
  E.K.complexEmbedding (TransportLabel.transportFold E.dim E.letterTr E.letterBeta X x y w)

variable {E}

/-- **The transport of an oriented current through a word** (Section 14): the fold of the letter transports of
the representative after `1_X ⊗ phiN`. -/
def transN (BD : BankDuals E) (X : Word) (s : Bool) (x : ℕ) (o : Bool) (y w : List ℕ) : ℂ :=
  sumOver E.dim (X ++ [(repN BD s x o, false)]) (fun m => foldN E X (repN BD s x o) y m *
    ((if m.take X.length = w.take X.length then 1 else 0) *
      phiL BD s x o (m.drop X.length) (w.drop X.length)))

/-- The letter of the transported current. -/
def transOutN (BD : BankDuals E) (X : Word) (s : Bool) (x : ℕ) (o : Bool) : ℕ := trW E.letterTr X (repN BD s x o)

/-- The transfer output of a strand bank letter is a bank letter. -/
theorem transOutN_mem (BD : BankDuals E) (X : Word) (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) :
    transOutN BD X s x o ∈
      EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s :=
  TransportLabel.trW_mem E.letterTr _ (fun y M hM => E.letterTr_mem s y M hM) X _ (repN_mem BD s x hx o)

/-- The transfer output of a strand bank letter has the dimension of that letter. -/
theorem dim_transOutN (BD : BankDuals E) (X : Word) (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) : E.dim (transOutN BD X s x o) = E.dim x :=
  dim_strandBank E s _ _ (transOutN_mem BD X s x hx o) hx

/-- Every strand bank letter is an old letter. -/
theorem strandBank_old (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    x ∈ E.oldLetters := by
  obtain ⟨M, rfl⟩ := hx
  exact E.bankKey_mem s M

/-- **The transport of an oriented current through a word chained at the source one is natural for both strands**
(Section 14). -/
theorem transN_natural (BD : BankDuals E) (t : Bool) (X : Word) (hX : ∀ a ∈ X, a.1 ∈ E.oldLetters)
    (chain : PathChain E.letterPath 1 X) (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) :
    IsNaturalMap E.dim q (tableBlocksC E t) (X ++ [(x, o)]) ((transOutN BD X s x o, false) :: X)
      (transN BD X s x o) := by
  have laws := E.strandLaws_closed
  have hr := repN_mem BD s x hx o
  have hrO : repN BD s x o ∈ {z | z ∈ E.oldLetters} := strandBank_old s _ hr
  have hN : trW E.letterTr X (repN BD s x o) ∈ {z | z ∈ E.oldLetters} :=
    TransportLabel.trW_mem E.letterTr _ laws.2.2.1 X _ hrO
  have fn := TransportLabel.foldNatural E.dim E.letterTr E.letterBeta q (E.pass t) (E.strandBlocks t) E.letterPath
    {z | z ∈ E.oldLetters} (laws.1 t) laws.2.2.1 X 1 (repN BD s x o) hX hrO chain
  have nat := TransportLabel.isNaturalMap_transportFold E.dim E.letterTr E.letterBeta q (E.pass t) (E.strandBlocks t)
    {z | z ∈ E.oldLetters} (laws.2.1 t) X (repN BD s x o) hrO hN fn
  have ng : IsNaturalMap E.dim q (tableBlocksC E t) (X ++ [(repN BD s x o, false)])
      ((transOutN BD X s x o, false) :: X) (foldN E X (repN BD s x o)) :=
    IsNaturalMap.map E.K.complexEmbedding nat
  have nf := isNaturalMap_tensor (isNaturalMap_identity (dim := E.dim) (n := q) (h := tableBlocksC E t) X)
    (phiL_natural BD s t x hx o)
  exact isNaturalMap_comp nf ng

/-- **The transport read on an assignment**: `transN y (z ++ [a]) = Σ_b fold y (z ++ [b]) phiN b a`. -/
theorem transN_apply (BD : BankDuals E) (X : Word) (s : Bool) (x : ℕ) (o : Bool) (y z : List ℕ)
    (vz : Valid E.dim X z) (a : ℕ) :
    transN BD X s x o y (z ++ [a]) =
      ∑ b : Fin (E.dim (repN BD s x o)), foldN E X (repN BD s x o) y (z ++ [b.val]) * phiN BD s x o b.val a := by
  have hz := valid_length vz
  simp only [transN]
  rw [sumOver_append_word]
  have e : ∀ u, Valid E.dim X u → sumOver E.dim [(repN BD s x o, false)] (fun v =>
      foldN E X (repN BD s x o) y (u ++ v) *
        ((if (u ++ v).take X.length = (z ++ [a]).take X.length then 1 else 0) *
          phiL BD s x o ((u ++ v).drop X.length) ((z ++ [a]).drop X.length))) =
      (if z = u then 1 else 0) *
        ∑ b : Fin (E.dim (repN BD s x o)), foldN E X (repN BD s x o) y (u ++ [b.val]) * phiN BD s x o b.val a := by
    intro u vu
    have hu := valid_length vu
    simp only [sumOver, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have t1 : (u ++ [b.val]).take X.length = u := by rw [← hu]; simp
    have t2 : (z ++ [a]).take X.length = z := by rw [← hz]; simp
    have d1 : (u ++ [b.val]).drop X.length = [b.val] := by rw [← hu]; simp
    have d2 : (z ++ [a]).drop X.length = [a] := by rw [← hz]; simp
    rw [t1, t2, d1, d2]
    simp only [phiL, List.headD_cons]
    by_cases h : z = u
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [sumOver_congr E.dim X e]
  exact MagicBlocks.sumOver_delta E.dim X z vz _

/-- **The transport of a current through a word is an isometry** (Section 14), on the representative. -/
theorem foldN_iso (X : Word) (hX : ∀ a ∈ X, a.1 ∈ E.oldLetters) (s : Bool) (r : ℕ)
    (hr : r ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (z z' : List ℕ) (vz : Valid E.dim X z) (vz' : Valid E.dim X z') (b b' : ℕ) (hb : b < E.dim r)
    (hb' : b' < E.dim r) :
    ∑ n : Fin (E.dim (trW E.letterTr X r)), sumOver E.dim X (fun o =>
        star (foldN E X r (n.val :: o) (z' ++ [b'])) * foldN E X r (n.val :: o) (z ++ [b])) =
      if z' = z ∧ b' = b then 1 else 0 := by
  let S := EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s
  have iso : ∀ y : Letter, y.1 ∈ {z | z ∈ E.oldLetters} → ∀ M ∈ S, ∀ c c' a a', c < E.dim y.1 → c' < E.dim y.1 →
      a < E.dim M → a' < E.dim M →
      ∑ n : Fin (E.dim (E.letterTr y M)), ∑ j : Fin (E.dim y.1),
        star (E.letterBeta y M n.val j.val c' a') * E.letterBeta y M n.val j.val c a =
        if c' = c ∧ a' = a then 1 else 0 := by
    intro y hy M hM c c' a a' hc hc' ha ha'
    rw [E.letterTr_of_mem s y M hM, E.letterBeta_of_mem s y M hM]
    exact letterTransport_isometry (fun j i a b => (E.magic s).selfAdjoint y hy j i a b)
      (fun j k i hj hk hi a b ha hb => E.pass_colOrth s y hy j i k a b hj hi hk ha hb)
      (fun j hj a b ha hb => (E.magic s).row y hy j hj a b ha hb) (E.strandCoord s M)
      (E.strandCoord s (E.shoreTr s y M))
      (fun a a' ha ha' => E.strandCoord_orthonormal s M hM a' a ha' ha) (E.shore_range s y hy M hM).1 hc hc' ha ha'
  have e := congrArg E.K.complexEmbedding (transportFold_isometry E.dim E.letterTr E.letterBeta S
    {z | z ∈ E.oldLetters} (fun y M hM => E.letterTr_mem s y M hM) iso X r hX hr z z' vz vz' b b' hb hb')
  rw [map_sum] at e
  simp only [map_sumOver, map_mul, E.star_emb] at e
  simp only [foldN]
  rw [e]
  split_ifs <;> simp

/-- **The transport of an oriented current through a word is an isometry** (Section 14). -/
theorem transN_iso (BD : BankDuals E) (X : Word) (hX : ∀ a ∈ X, a.1 ∈ E.oldLetters) (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) (z z' : List ℕ) (vz : Valid E.dim X z) (vz' : Valid E.dim X z') (a a' : ℕ) (ha : a < E.dim x)
    (ha' : a' < E.dim x) :
    ∑ n : Fin (E.dim (transOutN BD X s x o)), sumOver E.dim X (fun y =>
        star (transN BD X s x o (n.val :: y) (z' ++ [a'])) * transN BD X s x o (n.val :: y) (z ++ [a])) =
      if z' = z ∧ a' = a then 1 else 0 := by
  have hr := repN_mem BD s x hx o
  have hd := dim_repN BD s x hx o
  simp only [transN_apply BD X s x o _ z vz, transN_apply BD X s x o _ z' vz']
  -- regroup: the sums over the representative outside
  have e : ∀ (n : Fin (E.dim (transOutN BD X s x o))) (y : List ℕ),
      star (∑ b : Fin (E.dim (repN BD s x o)), foldN E X (repN BD s x o) (n.val :: y) (z' ++ [b.val]) *
          phiN BD s x o b.val a') *
        ∑ b : Fin (E.dim (repN BD s x o)), foldN E X (repN BD s x o) (n.val :: y) (z ++ [b.val]) *
          phiN BD s x o b.val a =
      ∑ b' : Fin (E.dim (repN BD s x o)), ∑ b : Fin (E.dim (repN BD s x o)),
        (star (phiN BD s x o b'.val a') * phiN BD s x o b.val a) *
          (star (foldN E X (repN BD s x o) (n.val :: y) (z' ++ [b'.val])) *
            foldN E X (repN BD s x o) (n.val :: y) (z ++ [b.val])) := by
    intro n y
    rw [star_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => by rw [star_mul']; ring
  simp only [e, sumOver_finsetSum, sumOver_mul_left]
  rw [TransportLabel.sum_comm_12]
  have e2 : ∀ b' : Fin (E.dim (repN BD s x o)),
      ∑ b : Fin (E.dim (repN BD s x o)), ∑ n : Fin (E.dim (transOutN BD X s x o)),
        star (phiN BD s x o b'.val a') * phiN BD s x o b.val a *
          sumOver E.dim X (fun y => star (foldN E X (repN BD s x o) (n.val :: y) (z' ++ [b'.val])) *
            foldN E X (repN BD s x o) (n.val :: y) (z ++ [b.val])) =
      ∑ b : Fin (E.dim (repN BD s x o)), star (phiN BD s x o b'.val a') * phiN BD s x o b.val a *
        (if z' = z ∧ b'.val = b.val then 1 else 0) := by
    intro b'
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    exact foldN_iso X hX s _ hr z z' vz vz' b.val b'.val b.isLt b'.isLt
  simp only [e2]
  by_cases hzz : z' = z
  · simp only [hzz, true_and, mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [phiN_iso BD s x hx o a a' ha ha']
  · simp [hzz]

/-- **The transport of a current through a word carries its canonical vacuum to the canonical vacuum of the
transported current** (Section 14). -/
theorem foldN_vac (X : Word) (hX : ∀ a ∈ X, a.1 ∈ E.oldLetters) (s : Bool) (r : ℕ)
    (hr : r ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (z z' : List ℕ) (vz : Valid E.dim X z) (vz' : Valid E.dim X z') (n : ℕ) (hn : n < E.dim (trW E.letterTr X r)) :
    ∑ b : Fin (E.dim r), foldN E X r (n :: z') (z ++ [b.val]) * cvacN E s r b.val =
      (if z' = z then 1 else 0) * cvacN E s (trW E.letterTr X r) n := by
  let S := EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s
  have hN : trW E.letterTr X r ∈ S := TransportLabel.trW_mem E.letterTr _ (fun y M hM => E.letterTr_mem s y M hM) X r hr
  have v := TransportLabel.transportFold_vacuum_on E.dim E.letterTr E.letterBeta (fun x l => E.strandRow s x (l.headD 0))
    {z | z ∈ E.oldLetters} S (fun y M hM => E.letterTr_mem s y M hM) (by
      intro y hy M hM n b' b hn hb' hb
      rw [E.letterTr_of_mem s y M hM] at hn ⊢
      rw [E.letterBeta_of_mem s y M hM]
      exact E.shore_rowVacuum s y hy M hM n b' b hn hb' hb) X hX r hr z z' vz vz' n hn
  have e := congrArg (fun w => star (shoreLen (L := L) (T := T) (DL := DL) (DR := DR) s) * E.K.complexEmbedding w) v
  simp only [map_sum, map_mul, E.star_emb, Finset.mul_sum, List.headD_cons] at e
  rw [cvacN_row E s _ hN n hn]
  have rhs : star (shoreLen (L := L) (T := T) (DL := DL) (DR := DR) s) *
      (E.K.complexEmbedding (if z' = z then 1 else 0) *
        star (E.K.complexEmbedding (E.strandRow s (trW E.letterTr X r) n))) =
      (if z' = z then 1 else 0) * (star (shoreLen (L := L) (T := T) (DL := DL) (DR := DR) s) *
        star (E.K.complexEmbedding (E.strandRow s (trW E.letterTr X r) n))) := by
    split_ifs <;> simp
  rw [← rhs, ← e]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cvacN_row E s r hr b.val b.isLt, foldN]
  ring

/-- **The transport of an oriented current carries `x ⊗ ω` to `ω_N ⊗ x`** (Lemma 14.20 and Theorem 42.1, test 4). -/
theorem transN_vac (BD : BankDuals E) (X : Word) (hX : ∀ a ∈ X, a.1 ∈ E.oldLetters) (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) (z z' : List ℕ) (vz : Valid E.dim X z) (vz' : Valid E.dim X z') (n : ℕ)
    (hn : n < E.dim (transOutN BD X s x o)) :
    ∑ a : Fin (E.dim x), transN BD X s x o (n :: z') (z ++ [a.val]) * vacN E s x o a.val =
      (if z' = z then 1 else 0) * cvacN E s (transOutN BD X s x o) n := by
  have hr := repN_mem BD s x hx o
  have hd := dim_repN BD s x hx o
  simp only [transN_apply BD X s x o _ z vz, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ b : Fin (E.dim (repN BD s x o)), ∑ a : Fin (E.dim x),
      foldN E X (repN BD s x o) (n :: z') (z ++ [b.val]) * phiN BD s x o b.val a.val * vacN E s x o a.val =
      foldN E X (repN BD s x o) (n :: z') (z ++ [b.val]) * cvacN E s (repN BD s x o) b.val := by
    intro b
    rw [← phiN_vac BD s x hx o b.val (hd ▸ b.isLt), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [e]
  exact foldN_vac X hX s _ hr z z' vz vz' n hn

end Transports

end SymPlGH.Decision.Even.Exist
