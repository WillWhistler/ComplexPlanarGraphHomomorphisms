module

public import SymPlGH.Decision.Even.Exist.NativeE
public import SymPlGH.Decision.Even.Exist.BankOps
public import SymPlGH.Even.Direct.Table.TableTransportActual

/-!
# The bank maps of an even certificate are native

Section 42 (the bank `𝓑_s` contains `Q` and is closed under duality, products and the transports), with
Section 14 (the vacua, the inverse currents, the transports and the products). Every bank map of the
certificate is native between the words of the table:

* the vacua of a current in both orientations (`nativeE_vac`): the compressed placed vacuum and the flagged vacuum;
* the natural unitaries of the oriented currents (`nativeE_phi`): the identity, and the bent actual state of the
  inverse current;
* the products of oriented currents (`nativeE_prodN`): the compressed placed product after the natural unitaries;
* the letter transports (`nativeE_letterTransport`, compressions of placed gadgets), their folds along words
  (`nativeE_fold`), and the transports of oriented currents through words (`nativeE_transN`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Even.Cert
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

/-! ### Vacua -/

/-- **The vacua of a current are native** (Section 14): on the letter the compressed placed vacuum divided by its
scale, on the genuine dual the flagged vacuum. -/
theorem nativeE_vac (s : Bool) (M : TableBank DL DR s) (o : Bool) :
    NativeE E [] [(E.bankN s M, o)] (fun y _ => vacN E s (E.bankN s M) o (y.headD 0)) := by
  cases o
  · have h : NativeE E [] [(E.bankN s M, false)] (fun y i => E.K.complexEmbedding (bankVacMap E s M y i)) := by
      cases s
      · exact NativeE.compress [] [(E.bankN false M, false)] (E.vacGadgetL M)
      · exact NativeE.compress [] [(E.bankN true M, false)] (E.vacGadgetR M)
    refine (h.smul (bankVacScale (DL := DL) (DR := DR) s M)⁻¹).congr fun y i vy vi => ?_
    obtain ⟨a, rfl, -⟩ := valid_singleton_eq vy
    rw [valid_nil_eq vi]
    simp only [vacN, Bool.false_eq_true, ite_false, cvacN_bank, canonVac, List.headD_cons]
  · have hst : E.ActualState [(E.bankN s M, true)] (bankVacState E s M) := by
      cases s
      · exact E.vacStateL_actual M
      · exact E.vacStateR_actual M
    refine ((NativeE.state hst).smul (star (bankVacScale (DL := DL) (DR := DR) s M)⁻¹)).congr fun y i vy _ => ?_
    obtain ⟨a, rfl, -⟩ := valid_singleton_eq vy
    have hb : bankVacState E s M [a] = star (bankVacMap E s M [a] []) := by
      cases s <;> rfl
    simp only [vacN, ite_true, cvacN_bank, canonVac, List.headD_cons, hb, E.star_emb, star_mul', star_inv₀]

/-! ### The natural unitaries of the oriented currents -/

/-- The dual of a one-letter word flips the bar. -/
theorem dualWord_single (n : ℕ) (b : Bool) : WordNode.dualWord [(n, b)] = [(n, !b)] := by
  simp [WordNode.dualWord]

/-- **The natural unitary of an oriented current is native** (Section 14): the identity on the letter, and on the
genuine dual the bent actual state of the inverse current. -/
theorem nativeE_phi (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) (o : Bool) :
    NativeE E [(E.bankN s M, o)] [(repN BD s (E.bankN s M) o, false)] (phiL BD s (E.bankN s M) o) := by
  cases o
  · refine (NativeE.id [(E.bankN s M, false)]).congr fun y w vy vw => ?_
    obtain ⟨b, rfl, -⟩ := valid_singleton_eq vy
    obtain ⟨a, rfl, -⟩ := valid_singleton_eq vw
    simp only [phiL, phiN, Bool.false_eq_true, ite_false, List.headD_cons, List.cons.injEq, and_true]
    by_cases h : b = a <;> simp [h]
  · obtain ⟨e, c, hc, hact, hU⟩ := BD.actual s M
    have hrep : repN BD s (E.bankN s M) true = E.bankN s (BD.dual s M) := by
      simp only [repN, ite_true, dualN_bank]
    rw [hrep]
    refine NativeE.bend_iff.2 ?_
    rw [dualWord_single, Bool.not_true, List.singleton_append]
    refine ((NativeE.state hact).smul ((dualScale BD s M)⁻¹ * c)).congr fun o i vo vi => ?_
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, o = [a, b] ∧ a < E.dim (E.bankN s M) ∧ b < E.dim (E.bankN s (BD.dual s M)) := by
      rcases vo with _ | ⟨ha, _ | ⟨hb, rest⟩⟩
      cases rest
      exact ⟨_, _, rfl, ha, hb⟩
    have hb' : b < E.dim (E.bankN s M) := lt_of_lt_of_eq hb (BD.dim_dual s M)
    show (dualScale BD s M)⁻¹ * c * E.K.complexEmbedding (e [a, b]) = phiN BD s (E.bankN s M) true b a
    rw [phiN_bank_true, dualMap, hU a b ha hb', mul_assoc]

/-! ### Products -/

/-- **The exact product of two currents is native** (Section 14): the compressed placed product divided by its
scale. -/
theorem nativeE_lprod (s : Bool) (M₁ M₂ : TableBank DL DR s) :
    NativeE E [(E.bankN s M₁, false), (E.bankN s M₂, false)]
      [(lprodOutN E s (E.bankN s M₁) (E.bankN s M₂), false)] (lprodN E s (E.bankN s M₁) (E.bankN s M₂)) := by
  rw [lprodOutN_bank, lprodN_bank]
  have h : NativeE E [(E.bankN s M₁, false), (E.bankN s M₂, false)] [(E.bankN s (E.tableProd s M₁ M₂), false)]
      (fun y x => E.K.complexEmbedding (labelProdMap E s M₁ M₂ y x)) := by
    cases s
    · exact NativeE.compress _ _ (E.productGadgetL M₁ M₂)
    · exact NativeE.compress _ _ (E.productGadgetR M₁ M₂)
  exact (h.smul (labelProdScale E s M₁ M₂)⁻¹).congr fun y x _ _ => rfl

/-- **The product of two oriented currents is native** (Section 14). -/
theorem nativeE_prodN (Mi : MirrorData D.residuePalette) (BD : BankDuals E) (s : Bool) (M₁ : TableBank DL DR s)
    (o₁ : Bool) (M₂ : TableBank DL DR s) (o₂ : Bool) :
    NativeE E [(E.bankN s M₁, o₁), (E.bankN s M₂, o₂)]
      [(prodOutN BD s (E.bankN s M₁) o₁ (E.bankN s M₂) o₂, false)]
      (prodN BD s (E.bankN s M₁) o₁ (E.bankN s M₂) o₂) := by
  have h₁ := nativeE_phi BD s M₁ o₁
  have h₂ := nativeE_phi BD s M₂ o₂
  have ht := h₁.tensor Mi h₂
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : TableBank DL DR s, repN BD s (E.bankN s M₁) o₁ = E.bankN s N₁ := by
    cases o₁
    · exact ⟨M₁, rfl⟩
    · exact ⟨BD.dual s M₁, by simp only [repN, ite_true, dualN_bank]⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : TableBank DL DR s, repN BD s (E.bankN s M₂) o₂ = E.bankN s N₂ := by
    cases o₂
    · exact ⟨M₂, rfl⟩
    · exact ⟨BD.dual s M₂, by simp only [repN, ite_true, dualN_bank]⟩
  have hp := nativeE_lprod (E := E) s N₁ N₂
  rw [← hN₁, ← hN₂] at hp
  exact ht.comp hp

/-! ### Transports -/

/-- **A letter transport is native** (Section 14): a nonzero multiple of a compression of a placed gadget. -/
theorem nativeE_letterTransport (s : Bool) (y : Letter) (hy : y.1 ∈ E.oldLetters) (N : ℕ)
    (hN : N ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    NativeE E [y, (N, false)] [(E.letterTr y N, false), y]
      (fun o i => E.K.complexEmbedding (E.letterTransportEntry y N o i)) := by
  obtain ⟨G, c, -, hG⟩ := E.letterTransportEntry_actual s y hy N hN
  refine ((NativeE.compress _ _ G).smul (E.K.complexEmbedding c)).congr fun o i vo vi => ?_
  rw [hG o i vo vi, map_mul]

/-- Summing the indicator of a valid index `l` against `g` gives `g l`. -/
theorem sumOver_ite_eq_left {W : Word} {l : List ℕ} (hl : Valid E.dim W l) (g : List ℕ → ℂ) :
    sumOver E.dim W (fun m => (if l = m then (1 : ℂ) else 0) * g m) = g l := by
  rw [sumOver_eq_sum_wordAssign]
  obtain ⟨t₀, rfl⟩ := exists_wordAssign_of_valid hl
  rw [Fintype.sum_eq_single t₀ (fun t ht => by
    rw [ite_eq_right (fun e => ht (WordAssign.toList_injective W e).symm), zero_mul]), ite_eq_left rfl, one_mul]

/-- A sum over the indices of a word of length at least two splits off its first two letters. -/
theorem sumOver_cons_cons {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) (y N : Letter) (X : Word) (F : List ℕ → M) :
    sumOver dim (y :: N :: X) F =
      ∑ b : Fin (dim y.1), ∑ m : Fin (dim N.1), sumOver dim X (fun l => F (b.val :: m.val :: l)) := rfl

/-- **The transport of a current through a word is native** (Section 14): the fold of the letter transports. -/
theorem nativeE_fold (Mi : MirrorData D.residuePalette) (s : Bool) :
    ∀ (X : Word), (∀ a ∈ X, a.1 ∈ E.oldLetters) → ∀ (M : ℕ),
      M ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s →
      NativeE E (X ++ [(M, false)]) ([(trW E.letterTr X M, false)] ++ X) (foldN E X M)
  | [], _, M, _ => by
    refine (NativeE.id [(M, false)]).congr fun o i vo vi => ?_
    obtain ⟨n, rfl, -⟩ := valid_singleton_eq vo
    obtain ⟨a, rfl, -⟩ := valid_singleton_eq vi
    simp only [foldN, TransportLabel.transportFold_nil, List.cons.injEq, and_true]
    split_ifs <;> simp
  | y :: X, hX, M, hM => by
    have hXold : ∀ a ∈ X, a.1 ∈ E.oldLetters := fun a ha => hX a (List.mem_cons_of_mem _ ha)
    have ih := nativeE_fold Mi s X hXold M hM
    have hN := TransportLabel.trW_mem E.letterTr _ (fun y' M' hM' => E.letterTr_mem s y' M' hM') X M hM
    have hβ := nativeE_letterTransport s y (hX y List.mem_cons_self) _ hN
    have h₁ := (NativeE.id [y]).tensor Mi ih
    have h₂ := hβ.tensor Mi (NativeE.id X)
    have hc := h₁.comp h₂
    refine hc.congr fun o i vo vi => ?_
    obtain ⟨n, b', o', rfl, -, -, vo'⟩ : ∃ n b' o', o = n :: b' :: o' ∧ n < E.dim (trW E.letterTr (y :: X) M) ∧
        b' < E.dim y.1 ∧ Valid E.dim X o' := by
      rcases vo with _ | ⟨hn, _ | ⟨hb, rest⟩⟩
      exact ⟨_, _, _, rfl, hn, hb, rest⟩
    obtain ⟨b, i', rfl, hb, -⟩ : ∃ b i', i = b :: i' ∧ b < E.dim y.1 ∧ Valid E.dim (X ++ [(M, false)]) i' := by
      rcases vi with _ | ⟨hb, rest⟩
      exact ⟨_, _, rfl, hb, rest⟩
    show sumOver E.dim (y :: (trW E.letterTr X M, false) :: X) (fun m =>
        E.K.complexEmbedding (E.letterTransportEntry y (trW E.letterTr X M) [n, b'] (m.take 2)) *
          (if o' = m.drop 2 then 1 else 0) * ((if m.take 1 = [b] then 1 else 0) * foldN E X M (m.drop 1) i')) =
      foldN E (y :: X) M (n :: b' :: o') (b :: i')
    simp only [sumOver_cons_cons]
    have inner : ∀ (b'' : Fin (E.dim y.1)) (m' : Fin (E.dim (trW E.letterTr X M))),
        sumOver E.dim X (fun l => E.K.complexEmbedding (E.letterTransportEntry y (trW E.letterTr X M) [n, b']
          ((b''.val :: m'.val :: l).take 2)) * (if o' = (b''.val :: m'.val :: l).drop 2 then 1 else 0) *
            ((if (b''.val :: m'.val :: l).take 1 = [b] then 1 else 0) *
              foldN E X M ((b''.val :: m'.val :: l).drop 1) i')) =
        (if b''.val = b then 1 else 0) * (E.K.complexEmbedding (E.letterBeta y (trW E.letterTr X M) n b' b''.val m'.val) *
          foldN E X M (m'.val :: o') i') := by
      intro b'' m'
      rw [← sumOver_ite_eq_left vo' (fun l => (if b''.val = b then (1 : ℂ) else 0) *
        (E.K.complexEmbedding (E.letterBeta y (trW E.letterTr X M) n b' b''.val m'.val) * foldN E X M (m'.val :: l) i'))]
      refine sumOver_congr E.dim X fun l _ => ?_
      show E.K.complexEmbedding (E.letterBeta y (trW E.letterTr X M) n b' b''.val m'.val) * (if o' = l then 1 else 0) *
          ((if [b''.val] = [b] then 1 else 0) * foldN E X M (m'.val :: l) i') = _
      simp only [List.cons.injEq, and_true]
      split_ifs <;> ring
    simp only [inner]
    rw [Finset.sum_eq_single ⟨b, hb⟩ (fun b'' _ hb'' => Finset.sum_eq_zero fun m' _ => by
      rw [ite_eq_right (fun e => hb'' (Fin.ext e)), zero_mul]) (by simp)]
    simp only [ite_true, one_mul, foldN, TransportLabel.transportFold_cons, map_sum, map_mul]

/-- **The transport of an oriented current through a word is native** (Section 14): the fold after the natural
unitary of the current. -/
theorem nativeE_transN (Mi : MirrorData D.residuePalette) (BD : BankDuals E) (X : Word)
    (hX : ∀ a ∈ X, a.1 ∈ E.oldLetters) (s : Bool) (M : TableBank DL DR s) (o : Bool) :
    NativeE E (X ++ [(E.bankN s M, o)]) ([(transOutN BD X s (E.bankN s M) o, false)] ++ X)
      (transN BD X s (E.bankN s M) o) := by
  have hrep := repN_mem BD s (E.bankN s M) ⟨M, rfl⟩ o
  have hf := nativeE_fold Mi s X hX _ hrep
  have ht := (NativeE.id X).tensor Mi (nativeE_phi BD s M o)
  exact ht.comp hf

end SymPlGH.Decision.Even.Exist
