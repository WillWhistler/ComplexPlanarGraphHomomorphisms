module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QRoleTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The tables of the matrix parts of the edge, the line exchanges and the readers of type Q

The ordinary graded interchange gives exactly the product of these six entries times the signs of the eight
crossings, at the blocks of type Q (Lemma 17.27).

The strand matrices of an edge and of a line exchange are a sign of the input strands times the value of their
letters, read off from the block multiplied entrywise by that sign. For a sign that squares to one, the table of a
matrix part whose letters are read off from the sector-blind matrix part multiplied by the sign is the sign times the
value of the letters at the twist (`qM₀TableK_eq_sign_posVal`). So the tables of the edge and of the line exchanges at
a twist are their strand matrices at the letters of the twist (`qM₀TableK_edge`, `qM₀TableK_exch`). The reader letters
at a twist have the form of reader letters with the carrier restricted (`twFrRL_reader`), so the table of a reader is
its strand matrix at the letters of the twist (`qM₀TableK_reader`; at the twist zero without a carrier,
`qM₀TableK_reader_zero`).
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

/-! ## Signed letters -/

section Signed

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {Kc : KronCoords n J₀} {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ}
  {C : QCoordsK Kc} {Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ}
  {τOf : ∀ k (_ _ : J₀), WordIdx C.dim₀ (out k) → WordIdx C.dim₀ (inp k) → Fin 2}
  (h : BitBlocks Kc Ψk C Bt τOf) {G : Type} [DecidableEq G] {kq sd : ℕ} [NeZero sd] {s : Fin n → ℕ}
  (crd : G × Fin kq ↪ Fin sd) (gr₀ : ∀ x, Fin (C.dim₀ x) → G) (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin kq)
  (hpos : ∀ x, 0 < s x)
  (hinj : ∀ x i j, C.lab₀ x i = C.lab₀ x j → gr₀ x i = gr₀ x j → tup₀ x i = tup₀ x j → i = j)
  {K : Type} [Field K] (κ : K →+* ℂ)

open scoped Ribbon.Notation.SO_2

include hpos hinj in
/-- **The table of a matrix part with letters read off from its signed sector-blind part** is the sign times the
value of the letters at the twist, for a sign of the input strand lists that squares to one. -/
theorem qM₀TableK_eq_sign_posVal {m nk : ℕ} (cond : List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin nk × Fin nk) (c : Fin m) (f : Fin nk × Fin nk → Fin 2)
    (M : Fin m → Matrix (Fin nk) (Fin nk) K) (sg : List (Fin sd) → K) (hsg : ∀ xs, sg xs * sg xs = 1)
    (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k))
    (hread : ReadOff κ cond pos M
      (fun o i => κ (sg (SO (inp k) i)) * blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i)
      (fun o => SO (out k) o) (fun i => SO (inp k) i))
    (hsec : ∀ o i, blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i ≠ 0 →
      τOf k (p 0) (p (Fin.last _)) o i = f (pos c (SO (out k) o) (SO (inp k) i)))
    (hfit : ∀ o i, blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i ≠ 0 →
      Fits₀Of C.lab₀ (out k) q o ∧ Fits₀Of C.lab₀ (inp k) p i)
    (τ : Fin 2) (y : WordIdx (strandDim (d := sd) s) (out k)) (x : WordIdx (strandDim (d := sd) s) (inp k)) :
    qM₀TableK (tupFrame₀ C.lab₀ crd s gr₀ tup₀) κ (QSplitK.ofBlocks h) k p q τ y x =
      sg (toListS s (inp k) x) * posVal cond pos (twistLetters c f τ M) (toListS s (out k) y)
        (toListS s (inp k) x) := by
  classical
  have hsg0 : ∀ xs, κ (sg xs) ≠ 0 := fun xs h0 => by
    have := congrArg κ (hsg xs)
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  set B := fun o i => blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i with hB
  set X : Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (inp k)) ℂ :=
    fun o i => if τOf k (p 0) (p (Fin.last _)) o i = τ then B o i else 0 with hX
  set X' : Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (inp k)) ℂ :=
    fun o i => κ (sg (SO (inp k) i)) * X o i with hX'
  have hX0 : ∀ o i, X o i ≠ 0 → B o i ≠ 0 := by
    intro o i hne h0
    apply hne
    simp only [hX, hB] at h0 ⊢
    simp [h0]
  have hX'0 : ∀ o i, X' o i ≠ 0 → B o i ≠ 0 := fun o i hne => hX0 o i (right_ne_zero_of_mul hne)
  have hblk : (QSplitK.ofBlocks h).blk₀ k p q τ = X := by
    ext o i
    simp only [QSplitK.blk₀, hX, hB]
    have e0 := ofBlocks_M₀_eq_blind Bt τOf h k (p 0) (p (Fin.last _)) τ o i
    rw [e0]
    split_ifs with hf hτ hτ
    · rfl
    · rfl
    · by_contra hne
      exact hf (hfit o i (Ne.symm hne))
    · rfl
  have hr : ReadOff κ cond pos (twistLetters c f τ M) (fun o i => X' o i) (fun o => SO (out k) o)
      (fun i => SO (inp k) i) := by
    have hr0 := readOff_twist κ hread c f (τOf k (p 0) (p (Fin.last _)))
      (fun o i hne => hsec o i (right_ne_zero_of_mul hne)) τ
    have e : (fun o i => if τOf k (p 0) (p (Fin.last _)) o i = τ then
        κ (sg (SO (inp k) i)) * blindM Ψk Bt τOf k (p 0) (p (Fin.last _)) o i else 0) = fun o i => X' o i := by
      funext o i
      simp only [hX', hX, hB]
      split_ifs <;> simp
    rw [e] at hr0
    exact hr0
  have e := conj_tupFrame₀_eq_posVal C.lab₀ crd s gr₀ tup₀ κ p q X' (twistLetters c f τ M) hr
    (fun o i hne => hfit o i (hX'0 o i hne))
    (tupCoordsQ_inj_fits C.lab₀ crd s gr₀ tup₀ hpos hinj _ q)
    (tupCoordsQ_inj_fits C.lab₀ crd s gr₀ tup₀ hpos hinj _ p) y x
  have hfac : (wordFrame (tupFrame₀ C.lab₀ crd s gr₀ tup₀) (out k) q * X' *
      (wordFrame (tupFrame₀ C.lab₀ crd s gr₀ tup₀) (inp k) p)ᴴ) y x =
      κ (sg (toListS s (inp k) x)) * (wordFrame (tupFrame₀ C.lab₀ crd s gr₀ tup₀) (out k) q * X *
        (wordFrame (tupFrame₀ C.lab₀ crd s gr₀ tup₀) (inp k) p)ᴴ) y x := by
    rw [conj_tupFrame₀_apply, conj_tupFrame₀_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hc
    · simp only [hX', hc.2.2]
    · rw [mul_zero]
  have hfin : (wordFrame (tupFrame₀ C.lab₀ crd s gr₀ tup₀) (out k) q * X *
      (wordFrame (tupFrame₀ C.lab₀ crd s gr₀ tup₀) (inp k) p)ᴴ) y x =
      κ (sg (toListS s (inp k) x) * posVal cond pos (twistLetters c f τ M) (toListS s (out k) y)
        (toListS s (inp k) x)) := by
    rw [map_mul, ← e, hfac, ← mul_assoc, ← map_mul, hsg, map_one, one_mul]
  unfold qM₀TableK qConjBlkK
  rw [Matrix.map_apply, hblk, hfin, liftK_map]

end Signed

namespace Ribbon

/-! ## The edge and the line exchanges -/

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

include hinj₀ in
/-- **The table of the matrix part of an edge at a twist is its strand matrix at the letters of the twist** (the
hypothesis `hphys` of `qM₀C_coupon` there), when its letters are read off from its sector-blind matrix part multiplied
by the sign of its crossings (`hread`), the twist is read off the carrier (`hsec`) and its nonzero entries fit the
label paths (`hfit`). -/
theorem qM₀TableK_edge (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) (refs : TagRefs)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b))))) (τ : Fin 2)
    (hread : ReadOff κ (EdgeCond crd (cfgTrX tagTr lineR trXL (.edge b) t refs (p 0))) (edgePos crd)
      (fun j => frCfg frL t refs (Slot.edge b j) (p 0))
      (fun o i => κ (edgeSign par (SO _ i)) *
        blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs)
        (p 0) (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) (p 0) (p (Fin.last _)) o i =
        secF (Slot.edge b (if b then 2 else 1)) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0)
          ((edgePos crd) (if b then 2 else 1) (SO _ o) (SO _ i)))
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) := by
  ext y x
  have e := qM₀TableK_eq_sign_posVal (hbb t) crd gr₀ tup₀ (sOf_pos ρ) hinj₀ κ
    (EdgeCond crd (cfgTrX tagTr lineR trXL (.edge b) t refs (p 0))) (edgePos crd) (if b then 2 else 1)
    (secF (Slot.edge b (if b then 2 else 1)) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0))
    (fun j => frCfg frL t refs (Slot.edge b j) (p 0)) (edgeSign par) (edgeSign_mul_self par)
    (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs)
    p q hread hsec hfit τ y x
  rw [e, atomMatAtP_eq ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par t (p 0) _
      (notPlain_role ρ roleOf hinj (.edge b) rfl refs),
    edge_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par κ hinj b t refs (p 0) y x,
    twistLetters_frCfg (qCar ρ) secF τ frL t refs (fun j => Slot.edge b j) _ (p 0)
      (fun j => by cases b <;> fin_cases j <;> simp [qCar])]

include hinj₀ in
/-- **The table of the matrix part of a line exchange at a twist is its strand matrix at the letters of the twist** (the
hypothesis `hphys` of `qM₀C_coupon` there), when its letters are read off from its sector-blind matrix part multiplied
by the sign of its crossings (`hread`), the twist is read off the carrier (`hsec`) and its nonzero entries fit the
label paths (`hfit`). -/
theorem qM₀TableK_exch (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ : LineLetter N) (b : Bool) (refs : TagRefs)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))) (τ : Fin 2)
    (hread : ReadOff κ (ExchCond crd (cfgTrX tagTr lineR trXL (.exch ℓ b) t refs (p 0)) 1) (exchPos crd)
      (fun j => frCfg frL t refs (Slot.exch ℓ b j) (p 0))
      (fun o i => κ (exchSg par (SO _ i)) *
        blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs)
        (p 0) (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) (p 0) (p (Fin.last _)) o i =
        secF (Slot.exch ℓ b (if b then 2 else 1)) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0)
          ((exchPos crd) (if b then 2 else 1) (SO _ o) (SO _ i)))
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) := by
  ext y x
  have e := qM₀TableK_eq_sign_posVal (hbb t) crd gr₀ tup₀ (sOf_pos ρ) hinj₀ κ
    (ExchCond crd (cfgTrX tagTr lineR trXL (.exch ℓ b) t refs (p 0)) 1) (exchPos crd) (if b then 2 else 1)
    (secF (Slot.exch ℓ b (if b then 2 else 1)) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0))
    (fun j => frCfg frL t refs (Slot.exch ℓ b j) (p 0)) (exchSg par) (exchSg_mul_self par)
    (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs)
    p q hread hsec hfit τ y x
  rw [e, atomMatAtP_eq ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par t (p 0) _
      (notPlain_role ρ roleOf hinj (.exch ℓ b) rfl refs),
    exch_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par κ hinj ℓ b t refs (p 0) y x,
    twistLetters_frCfg (qCar ρ) secF τ frL t refs (fun j => Slot.exch ℓ b j) _ (p 0)
      (fun j => by cases b <;> fin_cases j <;> simp [qCar])]

/-- Reader atoms are not plain. -/
alias notPlain_reader := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.notPlainAtom_reader

/-- Restricting the zero matrix to a sector gives zero. -/
theorem secRestrict_zero {m : ℕ} {K : Type} [Field K] (f : Fin m × Fin m → Fin 2) (τ : Fin 2) :
    secRestrict f τ (0 : Matrix (Fin m) (Fin m) K) = 0 := by
  ext μ ν
  simp [secRestrict]

/-- **The reader letters at a twist** have the form of the reader letters, with the letter of a carrier slot
restricted to the twist. -/
theorem twFrRL_reader (x : Fin T.letters) (v : Fin d) (l : J₀) (D : Fin 4 → Matrix (Fin n) (Fin n) Lp.K) (g : G)
    (hR : ∀ (j : Fin 4) (h : G), frRL (.reader x j) v h l = if h = g then D j else 0) (τ : Fin 2) (j : Fin 4) (h : G) :
    twFrRL (qCar ρ) secR τ frRL (.reader x j) v h l =
      if h = g then (if qCar ρ (.reader x j) then secRestrict (secR (.reader x j) v g l) τ (D j) else D j) else 0 := by
  unfold twFrRL
  rw [hR j h]
  by_cases hh : h = g
  · subst hh
    simp
  · simp [hh, secRestrict_zero]

end Roles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
