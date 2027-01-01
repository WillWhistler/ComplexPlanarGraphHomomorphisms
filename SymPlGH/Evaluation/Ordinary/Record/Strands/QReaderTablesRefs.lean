module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QRoleTablesSigned
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The tables of the matrix parts of the readers at any references, type Q

The readers are placed at the half-edges, at the blocks of type Q (Lemma 17.27).

A reader reads the first tag of the configuration of its references. The strand matrix of a reader atom at any
references with letters at one transition is the value of its letters (`reader_atomMatAt_gen_refs`,
`reader_atomMatAt_posVal_refs`), so the table of the matrix part of a reader at any references at a twist is its strand
matrix at the letters of the twist (`qM₀TableK_reader_refs`; at the twist zero without a carrier,
`qM₀TableK_reader_zero_refs`): the hypothesis `hphys` at the reader atoms of the good codes.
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

namespace Ribbon

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section ReaderRefs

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

omit [Fintype G] [NeZero n] in
/-- The table of a reader atom at its references. -/
theorem reader_atomMatAt_gen_refs (x : Fin T.letters) {kt : ℕ} (t : Fin kt → Fin d) (r : TagRefs) (l : J₀)
    (D : Fin 4 → Matrix (Fin n) (Fin n) Lp.K) (g : G)
    (hR : ∀ (j : Fin 4) (h : G), frRL (.reader x j) (refConfig (List.ofFn t, List.ofFn t) (r)).1 h l =
      if h = g then D j else 0)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (x' : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (hy : (toListS (sOf ρ) _ y).length = sOf ρ x) (hx : (toListS (sOf ρ) _ x').length = sOf ρ x) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.natAdd T.signature.coupons x, r) y x' =
      ∏ j : Fin (sOf ρ x), gradedL crd (moveL g g (D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩))
        (at' (toListS (sOf ρ) _ y) j) (at' (toListS (sOf ρ) _ x') j) := by
  have hk := readerAtom_kernel ρ roleOf crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l)
    (plainAt plainML l) σc par x
    (refConfig (List.ofFn t, List.ofFn t) (r)) y x'
  refine hk.trans ?_
  rw [kern_parMats par (sOf ρ x) _ _ _ hy hx]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hL : readerSlotLetters crd (frRAt frRL l) x (refConfig (List.ofFn t, List.ofFn t) (r)) j =
      gradedL crd (moveL g g (D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)) := by
    unfold readerSlotLetters
    rw [readerL_eq_moveL crd _ g fun h hh => by simp only [frRAt, hR, hh, ↓reduceIte]]
    simp only [frRAt, hR, ↓reduceIte]
  rw [hL]

/-- The position value of a reader atom at its references. -/
theorem reader_atomMatAt_posVal_refs (x : Fin T.letters) {kt : ℕ} (t : Fin kt → Fin d) (r : TagRefs) (l : J₀)
    (D : Fin 4 → Matrix (Fin n) (Fin n) Lp.K) (g : G)
    (hR : ∀ (j : Fin 4) (h : G), frRL (.reader x j) (refConfig (List.ofFn t, List.ofFn t) (r)).1 h l =
      if h = g then D j else 0)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (x' : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.natAdd T.signature.coupons x, r) y x' =
      posVal (ReaderCond crd g (sOf ρ x)) (readerPos crd (sOf ρ x)) (fun j => D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x') := by
  classical
  have hy : (toListS (sOf ρ) _ y).length = sOf ρ x := by
    rw [length_toListS, withReaders_output_reader T.signature x]
    simp [strandLen]
  have hx : (toListS (sOf ρ) _ x').length = sOf ρ x := by
    rw [length_toListS, withReaders_input_reader T.signature x]
    simp [strandLen]
  rw [reader_atomMatAt_gen_refs ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par x t r l D g hR _ _ hy hx,
    ← readerVal_eq_posVal crd g D _ _ _ hy hx, readerVal]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gradedL_moveL_any]

include hinj₀ in
/-- **The table of the matrix part of a reader at a twist is its strand matrix at the letters of the twist** (the
hypothesis `hphys` of `qM₀C_coupon` at a reader), for a reader with a carrier strand `c`, when its letters `D` at the
transition `g` (`hR`) are read off from its sector-blind matrix part (`hread`), the twist is read off the carrier
(`hsec`) and its nonzero entries fit the label paths (`hfit`). -/
theorem qM₀TableK_reader_refs (x : Fin T.letters) (r : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))) (τ : Fin 2)
    (D : Fin 4 → Matrix (Fin n) (Fin n) Lp.K) (g : G)
    (hR : ∀ (j : Fin 4) (h : G), frRL (.reader x j) (CFG t r).1 h (p 0) = if h = g then D j else 0)
    (c : Fin (sOf ρ x))
    (hc : ∀ j : Fin (sOf ρ x), qCar ρ (.reader x ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) = true ↔ j = c)
    (hread : ReadOff κ (ReaderCond crd g (sOf ρ x)) (readerPos crd (sOf ρ x))
      (fun j => D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.natAdd T.signature.coupons x, r) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.natAdd T.signature.coupons x, r) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.natAdd T.signature.coupons x, r) (p 0) (p (Fin.last _)) o i =
        secR (.reader x ⟨c % 4, Nat.mod_lt _ (by norm_num)⟩) (CFG t r).1 g (p 0)
          (readerPos crd (sOf ρ x) c (SO _ o) (SO _ i)))
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.natAdd T.signature.coupons x, r) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.natAdd T.signature.coupons x, r) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh
        plainML σc par t (p 0) (Fin.natAdd T.signature.coupons x, r) := by
  ext y x'
  have e := qM₀TableK_eq_posVal (hbb t) crd gr₀ tup₀ (sOf_pos ρ) hinj₀ κ (ReaderCond crd g (sOf ρ x))
    (readerPos crd (sOf ρ x)) c (secR (.reader x ⟨c % 4, Nat.mod_lt _ (by norm_num)⟩) (CFG t r).1 g (p 0))
    (fun j => D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) (Fin.natAdd T.signature.coupons x, r) p q hread
    hsec hfit τ y x'
  rw [e, atomMatAtP_eq ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par t (p 0) _ (notPlain_reader roleOf x _),
    reader_atomMatAt_posVal_refs ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par x t r (p 0)
      (fun j => if qCar ρ (.reader x j) then secRestrict (secR (.reader x j) (CFG t r).1 g (p 0)) τ (D j)
        else D j) g (twFrRL_reader ρ frRL secR x _ (p 0) D g hR τ) y x']
  congr 1
  funext j
  unfold twistLetters
  by_cases hj : j = c
  · subst hj
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true ((hc j).2 rfl))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hj),
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hj ((hc j).1 h))]

include hinj₀ in
/-- **The table of the matrix part of a reader without a carrier at the twist zero is its strand matrix**, when its
letters `D` at the transition `g` (`hR`) are read off from its sector-blind matrix part (`hread`), its twist is zero
(`hsec`) and its nonzero entries fit the label paths (`hfit`). -/
theorem qM₀TableK_reader_zero_refs (x : Fin T.letters) (r : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (D : Fin 4 → Matrix (Fin n) (Fin n) Lp.K) (g : G)
    (hR : ∀ (j : Fin 4) (h : G), frRL (.reader x j) (CFG t r).1 h (p 0) = if h = g then D j else 0)
    (hc0 : ∀ j : Fin 4, qCar ρ (.reader x j) = false)
    (hread : ReadOff κ (ReaderCond crd g (sOf ρ x)) (readerPos crd (sOf ρ x))
      (fun j => D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.natAdd T.signature.coupons x, r) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.natAdd T.signature.coupons x, r) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.natAdd T.signature.coupons x, r) (p 0) (p (Fin.last _)) o i = 0)
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.natAdd T.signature.coupons x, r) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) (hpos : 0 < sOf ρ x) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.natAdd T.signature.coupons x, r) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL) frSh
        plainML σc par t (p 0) (Fin.natAdd T.signature.coupons x, r) := by
  ext y x'
  have e := qM₀TableK_eq_posVal (hbb t) crd gr₀ tup₀ (sOf_pos ρ) hinj₀ κ (ReaderCond crd g (sOf ρ x))
    (readerPos crd (sOf ρ x)) ⟨0, hpos⟩ (fun _ => 0)
    (fun j => D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) (Fin.natAdd T.signature.coupons x, r) p q hread
    hsec hfit 0 y x'
  have hR' : ∀ (j : Fin 4) (h : G),
      twFrRL (qCar ρ) secR 0 frRL (.reader x j) (CFG t r).1 h (p 0) = if h = g then D j else 0 :=
    fun j h => by
      rw [twFrRL_reader ρ frRL secR x _ (p 0) D g hR 0 j h, hc0 j]
      simp
  rw [e, twistLetters_zero, atomMatAtP_eq ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par t (p 0) _
      (notPlain_reader roleOf x _),
    reader_atomMatAt_posVal_refs ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par x t r (p 0) D g hR' y x']

end ReaderRefs

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
