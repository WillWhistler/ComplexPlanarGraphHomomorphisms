module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QUnitTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The tables of the matrix parts of the plain roles of type Q

The input resolution can be folded back through successive plain roles to the first reader, at the blocks of
type Q (Lemma 17.27).

The strand matrix of a plain role read at its faces is a gate of the strand lists times the value of its letters, and
its block is the gate times a matrix from which the letters are read off where the gate does not vanish. A matrix part
of this form, at the twist zero of its nonzero entries, has its table equal to the gate times the value of the letters
(`qM₀TableK_eq_gate_posVal`). The reader slots the plain roles read are not carriers (`plainRd_qCar`), so their
letters, gates and conditions are those of the twist (`twFrRL_plainRd`, `swapGate_tw`, `blockGate_tw`), and the tables
of the line swaps and of the collected blocks at the twist zero are their strand matrices (`qM₀TableK_swap`,
`qM₀TableK_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Ribbon Strand
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## Gated letters -/

section Gated

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {Kc : KronCoords n J₀} {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ}
  {C : QCoordsK Kc} {Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ}
  {τOf : ∀ k (_ _ : J₀), WordIdx C.dim₀ (out k) → WordIdx C.dim₀ (inp k) → Fin 2}
  (h : BitBlocks Kc Ψk C Bt τOf) {G : Type} [DecidableEq G] {kq sd : ℕ} [NeZero sd] {s : Fin n → ℕ}
  (crd : G × Fin kq ↪ Fin sd) (gr₀ : ∀ x, Fin (C.dim₀ x) → G) (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin kq)
  (hpos : ∀ x, 0 < s x)
  (hinj : ∀ x i j, C.lab₀ x i = C.lab₀ x j → gr₀ x i = gr₀ x j → tup₀ x i = tup₀ x j → i = j)
  {K : Type} [Field K] (κ : K →+* ℂ)

set_option hygiene false in
local notation "SG" w:max o:max => toListS s w (tupCoordsQ s gr₀ tup₀ crd w o)

open Classical in
include hpos hinj in
/-- **The table of a gated matrix part at the twist zero is the gate times the value of its letters**: when the
sector-blind matrix part is the gate of the strand lists times a matrix `U` (`hblk`), the letters are read off from
`U` where the gate does not vanish (`hread`), the twist of the nonzero entries is zero (`hsec`) and they fit the label
paths (`hfit`). -/
theorem qM₀TableK_eq_gate_posVal {m nk : ℕ} (cond : List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin nk × Fin nk) (M : Fin m → Matrix (Fin nk) (Fin nk) K)
    (gate : List (Fin sd) → List (Fin sd) → K) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k))
    (U : Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (inp k)) ℂ)
    (hblk : ∀ o i, blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i = κ (gate (SG (out k) o) (SG (inp k) i)) * U o i)
    (hread : ReadOff κ cond pos M (fun o i => if gate (SG (out k) o) (SG (inp k) i) = 0 then 0 else U o i)
      (fun o => SG (out k) o) (fun i => SG (inp k) i))
    (hsec : ∀ o i, blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i ≠ 0 → τOf k (p 0) (p (Fin.last _)) o i = 0)
    (hfit : ∀ o i, blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i ≠ 0 →
      Fits₀Of C.lab₀ (out k) q o ∧ Fits₀Of C.lab₀ (inp k) p i)
    (y : WordIdx (strandDim (d := sd) s) (out k)) (x : WordIdx (strandDim (d := sd) s) (inp k)) :
    qM₀TableK (tupFrame₀ C.lab₀ crd s gr₀ tup₀) κ (QSplitK.ofBlocks h) k p q 0 y x =
      gate (toListS s (out k) y) (toListS s (inp k) x) *
        posVal cond pos M (toListS s (out k) y) (toListS s (inp k) x) := by
  set B := fun o i => blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i with hB
  set V : Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (inp k)) ℂ :=
    fun o i => if gate (SG (out k) o) (SG (inp k) i) = 0 then 0 else U o i with hV
  have hV0 : ∀ o i, V o i ≠ 0 → B o i ≠ 0 := by
    intro o i hne
    simp only [hV] at hne
    split_ifs at hne with hg
    · exact absurd rfl hne
    · simp only [hB, hblk]
      exact mul_ne_zero ((map_ne_zero κ).2 hg) hne
  have hblk0 : ∀ o i, Fits₀Of C.lab₀ _ q o → Fits₀Of C.lab₀ _ p i →
      (QSplitK.ofBlocks h).blk₀ k p q 0 o i = B o i := by
    intro o i ho hi
    simp only [QSplitK.blk₀, hB]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ho, hi⟩),
      ofBlocks_M₀_eq_blind Bt τOf h k (p 0) (p (Fin.last _)) 0 o i]
    split_ifs with hτ
    · rfl
    · by_contra hne
      exact hτ (hsec o i (Ne.symm hne))
  have e := conj_tupFrame₀_eq_posVal C.lab₀ crd s gr₀ tup₀ κ p q V M hread (fun o i hne => hfit o i (hV0 o i hne))
    (tupCoordsQ_inj_fits C.lab₀ crd s gr₀ tup₀ hpos hinj _ q)
    (tupCoordsQ_inj_fits C.lab₀ crd s gr₀ tup₀ hpos hinj _ p) y x
  have hfac : (wordFrame (tupFrame₀ C.lab₀ crd s gr₀ tup₀) (out k) q * (QSplitK.ofBlocks h).blk₀ k p q 0 *
      (wordFrame (tupFrame₀ C.lab₀ crd s gr₀ tup₀) (inp k) p)ᴴ) y x =
      κ (gate (toListS s (out k) y) (toListS s (inp k) x)) * (wordFrame (tupFrame₀ C.lab₀ crd s gr₀ tup₀) (out k) q *
        V * (wordFrame (tupFrame₀ C.lab₀ crd s gr₀ tup₀) (inp k) p)ᴴ) y x := by
    rw [conj_tupFrame₀_apply, conj_tupFrame₀_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hc
    · rw [hblk0 o i hc.1.1 hc.2.1, hc.1.2, hc.2.2]
      simp only [hB, hblk, hV]
      split_ifs with hg
      · simp [hg]
      · rfl
    · rw [mul_zero]
  unfold qM₀TableK qConjBlkK
  rw [Matrix.map_apply, hfac, e, ← map_mul, liftK_map]

end Gated

namespace Ribbon

/-! ## The reader slots of the plain roles -/

section PlainSlots

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} {d : ℕ} {J₀ : Type}

/-- **The reader slots of the plain roles are not carriers.** -/
theorem plainRd_qCar (sl : Slot N T.letters T.signature.coupons) (hs : PlainRd ρ sl) : qCar ρ sl = false := by
  rcases hs with ⟨m, j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : ρ.letter (.odd true) ≠ ρ.letter (CompiledLetter.ofLine m) := fun h => by
      have := ρ.letter_injective h
      cases this
    have h2 : ρ.letter (.odd false) ≠ ρ.letter (CompiledLetter.ofLine m) := fun h => by
      have := ρ.letter_injective h
      cases this
    simp [qCar, h1, h2]
  · rfl

/-- **The reader letters of the plain roles are those of the twist.** -/
theorem twFrRL_plainRd (secR : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Fin n × Fin n → Fin 2)
    (τ : Fin 2) (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
    (sl : Slot N T.letters T.signature.coupons) (hs : PlainRd ρ sl) :
    twFrRL (qCar ρ) secR τ frRL sl = frRL sl := by
  funext v h l
  simp [twFrRL, plainRd_qCar ρ sl hs]

end PlainSlots

/-! ## The line swaps and the collected blocks -/

section Roles

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2)
  (secR : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Fin n × Fin n → Fin 2)
  {Kc : KronCoords T.letters J₀} {C : QCoordsK Kc} {kt : ℕ}
  (Ψk : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    Matrix (WordIdx Kc.dim ((withReaders T.signature).output a.1))
      (WordIdx Kc.dim ((withReaders T.signature).input a.1)) ℂ)
  (Bt : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx C.μx ((withReaders T.signature).output a.1))
      (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
  (τOf : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
      Fin 2)
  (hbb : ∀ t, BitBlocks Kc (Ψk t) C (Bt t) (τOf t))
  (gr₀ : ∀ x, Fin (C.dim₀ x) → G) (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (sOf ρ x) → Fin n)
  (hinj₀ : ∀ x i j, C.lab₀ x i = C.lab₀ x j → gr₀ x i = gr₀ x j → tup₀ x i = tup₀ x j → i = j)
  (κ : Lp.K →+* ℂ)

open scoped Notation.SO_strands Notation.CFG

/-- At a reader of a line letter, the twisted reader frame is the untwisted frame. -/
theorem twFrRL_line (τ : Fin 2) (m : LineLetter N) (j : Fin 4) :
    twFrRL (qCar ρ) secR τ frRL (.reader (ρ.letter (CompiledLetter.ofLine m)) j) =
      frRL (.reader (ρ.letter (CompiledLetter.ofLine m)) j) :=
  twFrRL_plainRd ρ secR τ frRL _ (Or.inl ⟨m, j, rfl⟩)

/-- At a grade reader of the strand letter, the twisted grade reader frame is the untwisted frame. -/
theorem twFrRL_gradeA (τ : Fin 2) (j : Fin 4) :
    twFrRL (qCar ρ) secR τ frRL (.gradeReader (ρ.letter .even) j) = frRL (.gradeReader (ρ.letter .even) j) :=
  twFrRL_plainRd ρ secR τ frRL _ (Or.inr ⟨j, rfl⟩)

/-- **The gate of a line swap is that of the twist.** -/
theorem swapGate_tw (τ : Fin 2) (ℓ ℓ' : LineLetter N) (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    swapGate ρ lineR crd (twFrRL (qCar ρ) secR τ frRL) ℓ ℓ' t refs l = swapGate ρ lineR crd frRL ℓ ℓ' t refs l := by
  funext ys xs
  simp only [swapGate, rdDiag, twFrRL_line]

/-- **The gate of a collected block is that of the twist.** -/
theorem blockGate_tw (τ : Fin 2)
    (cL : ∀ ℓ : LineLetter N, J₀ → Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ))))
    (w : W) (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    blockGate ρ lineR crd (twFrRL (qCar ρ) secR τ frRL) plainML cL w t refs l =
      blockGate ρ lineR crd frRL plainML cL w t refs l := by
  funext ys xs
  simp only [blockGate, rdDiag, twFrRL_gradeA]

open Classical in
include hinj₀ in
/-- **The table of the matrix part of a line swap at the twist zero is its strand matrix** (the hypothesis `hphys` of
`qM₀C_coupon` there), under the hypotheses of `swap_atomMatAtP_posVal` on its letters, when its sector-blind matrix
part is its gate and the sign of its crossings times `U` (`hblk`), its letter is read off from `U` where the gate does
not vanish (`hread`), the twist of its nonzero entries is zero (`hsec`) and they fit the label paths (`hfit`). -/
theorem qM₀TableK_swap (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ ℓ' : LineLetter N) (refs : TagRefs)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (Mg : G → Fin 1 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : plainML (.swap ℓ ℓ') (p 0) = gradedL crd (blockL id fun h => Mg h 0))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hLT : ∀ (j : Fin 4) v h l', h ≠ 1 → frRL (.reader (ρ.letter (.ofLine ℓ')) j) v h l' = 0)
    (cs : LineLetter N → J₀ → Fin sd × Fin sd)
    (hL : ∀ m v l' z, (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨0, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').1) ∧ (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨1, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').2))
    (U : Matrix (WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
      (WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))) ℂ)
    (hblk : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) (p 0)
        (p (Fin.last _)) o i =
      κ (swapGate ρ lineR crd frRL ℓ ℓ' t refs (p 0) (SO _ o) (SO _ i) * swapSg par (SO _ i)) * U o i)
    (hread : ReadOff κ (SwapCond crd 1 (cs ℓ (p 0)).1 (cs ℓ (p 0)).2 (cs ℓ' (lineR ℓ (p 0))).2) (swapPos crd) (Mg 1)
      (fun o i => if swapGate ρ lineR crd frRL ℓ ℓ' t refs (p 0) (SO _ o) (SO _ i) * swapSg par (SO _ i) = 0 then 0
        else U o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) (p 0) (p (Fin.last _)) o i = 0)
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) := by
  ext y x
  have e := qM₀TableK_eq_gate_posVal (hbb t) crd gr₀ tup₀ (sOf_pos ρ) hinj₀ κ _ _ (Mg 1)
    (fun ys xs => swapGate ρ lineR crd frRL ℓ ℓ' t refs (p 0) ys xs * swapSg par xs) _ p q U hblk hread hsec hfit y x
  have hRd' : ∀ s v h l', PlainRd ρ s → (twFrRL (qCar ρ) secR 0 frRL s v h l').IsDiag := fun s v h l' hs => by
    rw [twFrRL_plainRd ρ secR 0 frRL s hs]
    exact hRd s v h l' hs
  have hLT' : ∀ (j : Fin 4) v h l', h ≠ 1 →
      twFrRL (qCar ρ) secR 0 frRL (.reader (ρ.letter (.ofLine ℓ')) j) v h l' = 0 := fun j v h l' hh => by
    rw [twFrRL_line]
    exact hLT j v h l' hh
  have hL' : ∀ m v l' z, (rdDiag crd (twFrRL (qCar ρ) secR 0 frRL) (.reader (ρ.letter (.ofLine m)) ⟨0, by norm_num⟩)
      v l' z ≠ 0 → z = (cs m l').1) ∧ (rdDiag crd (twFrRL (qCar ρ) secR 0 frRL)
      (.reader (ρ.letter (.ofLine m)) ⟨1, by norm_num⟩) v l' z ≠ 0 → z = (cs m l').2) := fun m v l' z => by
    simp only [rdDiag, twFrRL_line]
    exact hL m v l' z
  rw [e, swap_atomMatAtP_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par hinj ℓ ℓ' t refs (p 0) Mg hPl
    hRd' hLT' cs hL' y x, swapGate_tw, mul_assoc]

end Roles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
