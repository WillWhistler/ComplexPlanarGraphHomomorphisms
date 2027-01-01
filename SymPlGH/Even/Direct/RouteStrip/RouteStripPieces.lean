module

public import SymPlGH.Even.Direct.GateTypedValue
public import SymPlGH.Even.Direct.Cut.CutCupRange
public import SymPlGH.Even.Direct.CupDiagUnit
public import SymPlGH.Even.Direct.CapDiagUnit
public import SymPlGH.Even.Direct.Route.RouteRailSel
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Evaluation.Odd.Record.RowsSkip

/-!
# The pieces of the strip gates at a datum: cups, caps and rails read at one slot

See Lemma 14.23 (a genuine cup intertwines each selection with its mate, Lemma 13.19), Lemma 14.24 (the reader
squares are applied at each travelling argument) and Lemma 14.32 (the cup of a letter restricted to a pair of blocks is
a nonzero multiple of an isomorphism, Lemma 13.23).

The readers of a two-letter word at optional positions reading one letter are the reader of that letter, passed through
the first letter for the second (`selAtO_pair_some_none`, `selAtO_pair_none_some`). When the readers at two different
slots kill a map out of the word (`hkill`), the reader of the first letter at a slot and the reader of the second
letter at the same slot agree on it (`selAtO_outEq_of_kill`); likewise into the word (`selAtO_inEq_of_kill`). A map
with the reader square of its letter carries the reader of the letter across its strand
(`selAtO_square_of_letterSquare`).

The cup and cap coupons of a datum letter on their words (`datumCupE`, `datumCapE`) have the genuine cup and cap
beside the regular coordinates as values at the unit (`unitOf_datumCupE`, `unitOf_datumCapE`), and a coupon whose matrix
passes the reference and has the reader square of its letter carries the reader of the letter
(`squareProp_castCoupon_swap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Readers

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The selection of a two-letter word at the first letter only, in closed form. -/
theorem selAtO_pair_some_none (a b : Fin R.letters) (i : ℕ) :
    R.selAtO laws [a, b] (optPos [some i, none]) = firstOn (R.readerAt a i) (WordIdx R.letterDim [b]) := by
  simp [RecordDatum.selAtO, RecordDatum.readerAtO, optPos, RecordDatum.firstOn_one, passOn_one]

/-- The selection of a two-letter word at the second letter only, in closed form. -/
theorem selAtO_pair_none_some (c a : Fin R.letters) (i : ℕ) :
    R.selAtO laws [c, a] (optPos [none, some i]) = passOn (R.refPassage laws c) (firstOn (R.readerAt a i) Unit) := by
  simp [RecordDatum.selAtO, RecordDatum.readerAtO, optPos, RecordDatum.firstOn_one, passOn_one]

/-- The selection of a two-letter word at both letters is the full selection. -/
theorem selAtO_pair_some_some (a b : Fin R.letters) (i j : ℕ) :
    R.selAtO laws [a, b] (optPos [some i, some j]) = R.selAt laws [a, b] (fun k => if k = 0 then i else j) := by
  rw [selAt_pair laws a b]
  simp [RecordDatum.selAtO, RecordDatum.readerAtO, optPos, passOn_one]

/-- The passed reader of the second letter of a two-letter word is the sum of the selections at the slots of the
first. -/
theorem passOn_readerAt_eq_sum (a b : Fin R.letters) (n : ℕ) :
    passOn (R.refPassage laws a) (firstOn (R.readerAt b n) Unit) =
      ∑ i : Fin (R.readerCount a), R.selAt laws [a, b] (fun k => if k = 0 then i.val else n) := by
  simp only [selAt_pair laws a b, ite_true, one_ne_zero, ite_false]
  rw [← Matrix.sum_mul, ← RecordDatum.firstOn_sum, sum_readerAt laws a, RecordDatum.firstOn_one, Matrix.one_mul]

/-- The diagonal selection vanishes beyond the readers of the first letter. -/
theorem selAt_pair_diag_eq_zero_left {a b : Fin R.letters} {n : ℕ} (hn : ¬ n < R.readerCount a) :
    R.selAt laws [a, b] (fun k => if k = 0 then n else n) = 0 := by
  rw [selAt_pair laws a b]
  simp [RecordDatum.readerAt, hn, firstOn_zero]

/-- The diagonal selection vanishes beyond the readers of the second letter. -/
theorem selAt_pair_diag_eq_zero_right {a b : Fin R.letters} {n : ℕ} (hn : ¬ n < R.readerCount b) :
    R.selAt laws [a, b] (fun k => if k = 0 then n else n) = 0 := by
  rw [selAt_pair laws a b]
  simp [RecordDatum.readerAt, hn, firstOn_zero, passOn_zero]

variable {laws}

/-- **The readers of the two letters at one slot agree on a map killed by the readers at different slots** (Section 14):
both are the selection of the pair at that slot. -/
theorem selAtO_outEq_of_kill {a b : Fin R.letters} {W : Type} [Fintype W]
    (U : Matrix (R.Reg × WordIdx R.letterDim [a, b]) W L.K)
    (hkill : ∀ i j : ℕ, i ≠ j → R.selAt laws [a, b] (fun k => if k = 0 then i else j) * U = 0) (n : ℕ) :
    R.selAtO laws [a, b] (optPos [some n, none]) * U = R.selAtO laws [a, b] (optPos [none, some n]) * U := by
  have h1 : firstOn (R.readerAt a n) (WordIdx R.letterDim [b]) * U =
      R.selAt laws [a, b] (fun k => if k = 0 then n else n) * U := by
    rw [RecordDatum.firstOn_readerAt_eq_sum laws a b n, Matrix.sum_mul]
    by_cases hn : n < R.readerCount b
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · intro j _ hj
        exact hkill n j.val fun h => hj (Fin.ext h.symm)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [selAt_pair_diag_eq_zero_right laws hn, Matrix.zero_mul]
      refine Finset.sum_eq_zero fun j _ => hkill n j.val fun h => hn (h ▸ j.isLt)
  have h2 : passOn (R.refPassage laws a) (firstOn (R.readerAt b n) Unit) * U =
      R.selAt laws [a, b] (fun k => if k = 0 then n else n) * U := by
    rw [passOn_readerAt_eq_sum laws a b n, Matrix.sum_mul]
    by_cases hn : n < R.readerCount a
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · intro i _ hi
        exact hkill i.val n fun h => hi (Fin.ext h)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [selAt_pair_diag_eq_zero_left laws hn, Matrix.zero_mul]
      refine Finset.sum_eq_zero fun i _ => hkill i.val n fun h => hn (h ▸ i.isLt)
  rw [selAtO_pair_some_none, selAtO_pair_none_some, h1, h2]

/-- **The readers of the two letters at one slot agree before a map killed by the readers at different slots**
(Section 14). -/
theorem selAtO_inEq_of_kill {a b : Fin R.letters} {W : Type} [Fintype W]
    (U : Matrix W (R.Reg × WordIdx R.letterDim [a, b]) L.K)
    (hkill : ∀ i j : ℕ, i ≠ j → U * R.selAt laws [a, b] (fun k => if k = 0 then i else j) = 0) (n : ℕ) :
    U * R.selAtO laws [a, b] (optPos [some n, none]) = U * R.selAtO laws [a, b] (optPos [none, some n]) := by
  have h1 : U * firstOn (R.readerAt a n) (WordIdx R.letterDim [b]) =
      U * R.selAt laws [a, b] (fun k => if k = 0 then n else n) := by
    rw [RecordDatum.firstOn_readerAt_eq_sum laws a b n, Matrix.mul_sum]
    by_cases hn : n < R.readerCount b
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · intro j _ hj
        exact hkill n j.val fun h => hj (Fin.ext h.symm)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [selAt_pair_diag_eq_zero_right laws hn, Matrix.mul_zero]
      refine Finset.sum_eq_zero fun j _ => hkill n j.val fun h => hn (h ▸ j.isLt)
  have h2 : U * passOn (R.refPassage laws a) (firstOn (R.readerAt b n) Unit) =
      U * R.selAt laws [a, b] (fun k => if k = 0 then n else n) := by
    rw [passOn_readerAt_eq_sum laws a b n, Matrix.mul_sum]
    by_cases hn : n < R.readerCount a
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · intro i _ hi
        exact hkill i.val n fun h => hi (Fin.ext h)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [selAt_pair_diag_eq_zero_left laws hn, Matrix.mul_zero]
      refine Finset.sum_eq_zero fun i _ => hkill i.val n fun h => hn (h ▸ i.isLt)
  rw [selAtO_pair_some_none, selAtO_pair_none_some, h1, h2]

/-- **A map with the reader square of its letter carries the reader of the letter across its strand** (Lemma 14.24). -/
theorem selAtO_square_of_letterSquare {a b c : Fin R.letters}
    (U : Matrix (R.Reg × WordIdx R.letterDim [c, a]) (R.Reg × WordIdx R.letterDim [a, b]) L.K)
    (hU : LetterSquare laws U) (n : ℕ) :
    U * R.selAtO laws [a, b] (optPos [some n, none]) = R.selAtO laws [c, a] (optPos [none, some n]) * U := by
  rw [selAtO_pair_some_none, selAtO_pair_none_some]
  exact hU n

end Readers

section Coupons

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The cap coupon of a datum letter on its words**, `[bᵛ, b] → []` (beside `datumCupE`). -/
def datumCapE (b : Fin R.letters) : OExpr R.signature [R.dual b, b] [] :=
  castTarget (datumCap_output R b) (castSource (datumCap_input R b)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCap R b)))

variable {R}

/-- **The value at the unit of the cup coupon of a letter** at a consistent label: the genuine cup beside the regular
coordinates. -/
theorem unitOf_datumCupE (laws : R.Laws) (b : Fin R.letters)
    (ℓ : Expr.Labels R.Perms R.readerCount (datumCupE R b))
    (hc : R.ConsistentNode laws (datumCupE R b) ℓ) :
    R.unitOf laws (datumCupE R b) ℓ = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCupMat R b :=
  eq_of_heq (unitOf_castCup laws b (datumCup_output R b) (datumCup_input R b) ℓ hc)

/-- **The value at the unit of the cap coupon of a letter** at a consistent label: the genuine cap beside the regular
coordinates. -/
theorem unitOf_datumCapE (laws : R.Laws) (b : Fin R.letters)
    (ℓ : Expr.Labels R.Perms R.readerCount (datumCapE R b))
    (hc : R.ConsistentNode laws (datumCapE R b) ℓ) :
    R.unitOf laws (datumCapE R b) ℓ = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R b := by
  obtain ⟨g₀, hU, hc₀⟩ := unitOf_couponCast laws (datumCap R b) (datumCap_output R b) (datumCap_input R b) ℓ
  exact eq_of_heq (hU.trans (unitOf_datumCap laws b g₀ (hc₀ hc)))

/-- **A coupon whose matrix passes the reference and has the reader square of its letter carries the reader of the
letter** (Lemmas 13.19 and 14.24), on its words `[a, b] → [c, a]`. -/
theorem squareProp_castCoupon_swap (laws : R.Laws) (k : Fin R.signature.coupons) {a b c : Fin R.letters}
    (hin : R.signature.input k = [a, b]) (hout : R.signature.output k = [c, a])
    (B : Matrix (WordIdx R.letterDim [c, a]) (WordIdx R.letterDim [a, b]) L.K) (hB : HEq (R.signatureMat k) B)
    (hpass : PassesReference [a, b] [c, a] B) (hsq : LetterSquare laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B)) (n : ℕ) :
    SquareProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) := by
  intro ℓ hc
  obtain ⟨g₀, hU, hc₀⟩ := unitOf_couponCast laws k hout hin ℓ
  have hnat : R.NaturalCoupon laws k :=
    naturalCoupon_of_passes laws k (passesReference_of_heq hin.symm hout.symm B (R.signatureMat k) hB.symm hpass)
  have key : ∀ {u v : List (Fin R.letters)}, u = [a, b] → v = [c, a] →
      ∀ M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K, HEq M B →
      HEq (conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) M)
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) := by
    intro u v hu hv M hM
    subst hu hv
    obtain rfl := eq_of_heq hM
    rw [conjugate_eq_of_passes laws hpass]
  have hU' : R.unitOf laws (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) ℓ =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B := by
    refine eq_of_heq (hU.trans ?_)
    rw [unitOf_coupon_natural laws k hnat g₀ (hc₀ hc)]
    exact key hin hout _ hB
  rw [hU']
  exact selAtO_square_of_letterSquare _ hsq n

end Coupons

section Datum

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc in
/-- **The reader of a letter and that of its dual at one slot agree on its genuine cup** (Lemmas 13.19 and 14.23). -/
theorem outEqProp_datumCupE (laws : (C.datum f conj).Laws) (b : Fin (2 * names.length)) (n : ℕ) :
    OutEqProp (C.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (datumCupE (C.datum f conj) b) :=
  fun ℓ hcn => by
    rw [unitOf_datumCupE laws b ℓ hcn]
    exact selAtO_outEq_of_kill _ (fun i j hij => C.cupDiag_ne hf hc laws b i j hij) n

include hf hc in
/-- **The readers of a letter and its dual at different slots kill its genuine cup** (Lemmas 13.19 and 14.23). -/
theorem killProp_datumCupE (laws : (C.datum f conj).Laws) (b : Fin (2 * names.length)) (i j : ℕ) (hij : i ≠ j) :
    KillProp (C.datum f conj) laws (optPos [some i, some j]) _ _ (datumCupE (C.datum f conj) b) :=
  fun ℓ hcn => by
    rw [unitOf_datumCupE laws b ℓ hcn, selAtO_pair_some_some laws b ((C.datum f conj).dual b) i j]
    exact C.cupDiag_ne hf hc laws b i j hij

include hf hc in
/-- **The reader of a letter and that of its dual at one slot agree before its genuine cap**
(Lemmas 13.19 and 14.23). -/
theorem inEqProp_datumCapE (laws : (C.datum f conj).Laws) (b : Fin (2 * names.length)) (n : ℕ) :
    InEqProp (C.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (datumCapE (C.datum f conj) b) :=
  fun ℓ hcn => by
    rw [unitOf_datumCapE laws b ℓ hcn]
    exact selAtO_inEq_of_kill _ (fun i j hij => C.capDiag_ne hf hc laws b i j hij) n

include hf hc in
/-- **The readers of a line letter and its dual at one slot factor through its genuine cup**
(Lemmas 13.23 and 14.32): by
the cut cup (`MultLines.exists_cutCup_range`), when the letter meets every block on the left at the slot; out of the
range of the slots the readers vanish. -/
theorem factorProp_datumCupE (laws : (C.datum f conj).Laws) {M : MoritaLines (C.datum f conj) laws}
    {hsize : ∀ c, 0 < M.size c} (ML : MultLines M hsize) (b : Fin (2 * names.length)) (hb : M.isLine b)
    (hb' : M.isLine ((C.datum f conj).dual b))
    (hrow : ∀ (i : Fin ((C.datum f conj).readerCount b)) c, ∃ c', 0 < M.mult b i c c') (n : ℕ) :
    FactorProp (C.datum f conj) laws (optPos [some n, some n]) _ _ (datumCupE (C.datum f conj) b) := by
  intro ℓ hcn
  rw [unitOf_datumCupE laws b ℓ hcn, selAtO_pair_some_some laws b ((C.datum f conj).dual b) n n]
  by_cases hn : n < (C.datum f conj).readerCount b
  · by_cases hn' : n < (C.datum f conj).readerCount ((C.datum f conj).dual b)
    · have hdim : (C.datum f conj).letterDim ((C.datum f conj).dual b) = (C.datum f conj).letterDim b :=
        C.dim_dual b
      have hzig : ∀ a a' : Fin ((C.datum f conj).letterDim b),
          ∑ w : Fin ((C.datum f conj).letterDim ((C.datum f conj).dual b)),
            letterCupMat (C.datum f conj) b (a, w, ()) () *
              (Matrix.of fun (_ : Unit) (q : WordIdx (C.datum f conj).letterDim [(C.datum f conj).dual b, b]) =>
                if q.1.val = q.2.1.val then (1 : L.K) else 0) () (w, a', ()) =
            if a = a' then 1 else 0 := by
        intro a a'
        simp only [letterCupMat, Matrix.of_apply, C.cupsGenuine hf b, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (finCongr hdim.symm a)]
        · simp [Fin.ext_iff]
        · intro w _ hw
          rw [ite_eq_right (fun h => hw (Fin.ext (by simp [h])))]
        · intro h
          exact absurd (Finset.mem_univ _) h
      obtain ⟨Z₀, hZ₀⟩ := ML.exists_cutCup_range hb hb' ⟨n, hn⟩ ⟨n, hn'⟩ rfl (hrow ⟨n, hn⟩)
        (letterCupMat (C.datum f conj) b) (fun p q => laws.cup_natural b p q) _ hzig
        (fun j hj => C.cupDiag_ne hf hc laws b n j (Ne.symm hj))
      have hS : (C.datum f conj).selAt laws [b, (C.datum f conj).dual b]
          ((C.datum f conj).posOf [⟨b, ⟨n, hn⟩⟩, ⟨(C.datum f conj).dual b, ⟨n, hn'⟩⟩]) =
          (C.datum f conj).selAt laws [b, (C.datum f conj).dual b] (fun k => if k = 0 then n else n) := by
        rw [selAt_pair laws b ((C.datum f conj).dual b), selAt_pair laws b ((C.datum f conj).dual b)]
        simp [RecordDatum.posOf]
      rw [hS] at hZ₀
      exact ⟨Z₀, hZ₀⟩
    · rw [selAt_pair_diag_eq_zero_right laws (a := b) (b := (C.datum f conj).dual b) hn']
      exact ⟨0, by rw [Matrix.zero_mul]⟩
  · rw [selAt_pair_diag_eq_zero_left laws (a := b) (b := (C.datum f conj).dual b) hn]
    exact ⟨0, by rw [Matrix.zero_mul]⟩

end Datum

end SymPlGH.Record.Direct
