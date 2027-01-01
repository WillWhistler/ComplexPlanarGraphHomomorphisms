module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapSameStates

/-!
# The kernel test of the cap order from the window states of finitely many classes

See Lemmas 15.23 and 15.17.

The atoms below the root fall into finitely many classes, each read by its own window reading over its own shared data.
With the window states at every atom of a finite set in each class, the sets together summing to a self-adjoint
idempotent at which the window traces are those at the root up to two nonzero factors, the kernel of the two passed
states before a cap at the root does not vanish exactly when, inside one class, two atoms at which the two prefixes do
not vanish reach one atom along their left words, with the same window pieces and window densities pairing to a nonzero
value (`VerShared.sum_spineK0_ne_zero_iff_classStates`): the window operators of two atoms of different classes are
multiples of the actions at the atoms they reach, which lie under orthogonal cuts, so their trace vanishes. The
disjunction over the triples of atoms of every class decides it (`VerShared.exists_kpProgram_of_classStates`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Classes

variable {κ : Type} [Fintype κ] (V : κ → VerShared R laws) (H : ∀ K, (V K).WindowReading)

/-- **The kernel at the root over finitely many classes** (Lemma 15.23): the kernel of the two
passed states before the `j`-th cap does not vanish exactly when, in one class, two atoms of its set at which the two
prefixes do not vanish reach one atom, with the same window pieces and window densities pairing to a nonzero value. -/
theorem sum_spineK0_ne_zero_iff_classStates (hs : R.Snake) (hb : R.StandardBends)
    (hself : R.star R.root = R.root) (S : ∀ K, Finset (H K).Atom) (c₀ : R.Reg → L.K) (hc₀s : R.star c₀ = c₀)
    (hc₀i : R.prod c₀ c₀ = c₀) (hc₀ : c₀ = ∑ K, ∑ a ∈ S K, (H K).cut a)
    (hact : ∀ (K K' : κ), K ≠ K' → ∀ (k : (H K).Atom) (k' : (H K').Atom) (M : List (Fin (V K).pieces))
      (M' : List (Fin (V K').pieces)) {v : List (Fin R.letters)} (hY : M.map (V K).base = v)
      (hY' : M'.map (V K').base = v) (B : (H K).NS M) (B' : (H K').NS M'), (H K).Neutral k M B →
      (H K').Neutral k' M' B' →
        Matrix.trace (castM hY hY ((H K).actM k M B) * castM hY' hY' ((H K').actM k' M' B')) = 0)
    (left : ∀ K, (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin (V K).pieces))
    (sel : ∀ K, ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin (V K).pieces))
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop)
    (pairAt : ∀ K, (H K).Atom → (H K).Atom → List (Fin (V K).pieces) → (e : Expr R.signature [] []) →
      Expr.Labels R.Perms R.readerCount e → ℕ → Overlap.RawProductPair (V K).pieceAlphabet (V K).blockCount)
    (Q : Fin R.signature.coupons → Prop)
    (hst : ∀ K, ∀ a ∈ S K, (V K).CapWindowStatesAt (H K) (left K) (sel K) dom (pairAt K) Q a)
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []) (hdom : dom t c)
    (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c) (hnat : R.CapsNatural laws c) (hQc : R.CapsUse Q c)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ) (hj : j < R.capCount c)
    (htop : R.topLabel _ ℓ = 1) (htop' : R.topLabel _ ℓ' = 1)
    (hl : R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1)
    (hl' : R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1) (ρ₀ ρ₁ : L.K) (hρ₀ : ρ₀ ≠ 0) (hρ₁ : ρ₁ ≠ 0)
    (h16 : ρ₀ * Matrix.trace (R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
        R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ' (j + 1)) =
      ρ₁ * Matrix.trace (R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
        R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ' (j + 1))) :
    (∑ s, ∑ s', R.spineK0 laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)) ≠ 0 ↔
      ∃ K, ∃ a ∈ S K, ∃ a' ∈ S K, ∃ k : (H K).Atom,
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart ((H K).cut a) s) (j + 1)) ∧
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ' (R.cutStart ((H K).cut a') s) (j + 1)) ∧
        (H K).trm a (left K _ ℓ j) = some k ∧ (H K).trm a' (left K _ ℓ' j) = some k ∧
        (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j =
          (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ'.2.1) (Expr.comp (Bend.readAll t) c) ℓ' j ∧
        ∑ s, ∑ s', star (windowDensityC (S := (V K).pieceAlphabet) (V K).blockCoeff
            (pairAt K a k (left K _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j) (capWindowPos _ ℓ j)
            ((V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s') *
          windowDensityC (S := (V K).pieceAlphabet) (V K).blockCoeff
            (pairAt K a' k (left K _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j) (capWindowPos _ ℓ' j)
            ((V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s' ≠ 0 := by
  classical
  have hj1 : j + 1 < R.capCount (Expr.comp (Bend.readAll t) c) := by simp only [RecordDatum.capCount]; omega
  have hiff : Matrix.trace (R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
      R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ' (j + 1)) ≠ 0 ↔
      Matrix.trace (R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
        R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ' (j + 1)) ≠ 0 := by
    constructor
    · intro h h0
      apply h
      have h' := h16
      rw [h0, mul_zero] at h'
      exact (mul_eq_zero.mp h'.symm).resolve_left hρ₁
    · intro h h0
      apply h
      have h' := h16
      rw [h0, mul_zero] at h'
      exact (mul_eq_zero.mp h').resolve_left hρ₀
  let Sg : Finset (Σ K, (H K).Atom) := Finset.univ.sigma S
  let f : (Σ K, (H K).Atom) → R.Reg → L.K := fun x => (H x.1).cut x.2
  have hc₀' : c₀ = ∑ x ∈ Sg, f x := by
    rw [hc₀, Finset.sum_sigma]
  have hlive : ∀ (K : κ) (a : (H K).Atom) (m : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c))
      (hm : R.lastLab (Expr.comp (Bend.readAll t) c) m (j + 1) = 1) (X : Matrix _ _ L.K),
      Matrix.trace (R.spineWin laws ((H K).cut a) (Expr.comp (Bend.readAll t) c) m (j + 1) * X) ≠ 0 →
      ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) m (R.cutStart ((H K).cut a) s) (j + 1) := by
    intro K a m hm X h
    by_contra hd
    apply h
    rw [R.spineWin_eq_zero_of_dead laws (Bend.readAll t) hc m j hj hm hd, Matrix.zero_mul, Matrix.trace_zero]
  have hlive' : ∀ (K : κ) (a : (H K).Atom) (m : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c))
      (hm : R.lastLab (Expr.comp (Bend.readAll t) c) m (j + 1) = 1) (X : Matrix _ _ L.K),
      Matrix.trace (X * R.spineWin laws ((H K).cut a) (Expr.comp (Bend.readAll t) c) m (j + 1)) ≠ 0 →
      ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) m (R.cutStart ((H K).cut a) s) (j + 1) := by
    intro K a m hm X h
    by_contra hd
    apply h
    rw [R.spineWin_eq_zero_of_dead laws (Bend.readAll t) hc m j hj hm hd, Matrix.mul_zero, Matrix.trace_zero]
  rw [R.sum_spineK0_eq_trace_spineWin laws hs hb hself _ ℓ ℓ' hj1 hl hl', map_ne_zero L.complexEmbedding, hiff,
    R.trace_spineWin_sum_ne_zero_iff laws Sg f (fun x _ => (H x.1).cut_star x.2) (fun x _ => (H x.1).cut_idem x.2)
      hc₀s hc₀i hc₀' (Bend.readAll t) hc ℓ ℓ' j hj]
  constructor
  · rintro ⟨⟨K, a⟩, hx, ⟨K', a'⟩, hx', h⟩
    have ha : a ∈ S K := (Finset.mem_sigma.mp hx).2
    have ha' : a' ∈ S K' := (Finset.mem_sigma.mp hx').2
    have hl1 := hlive K a ℓ hl _ h
    have hl2 := hlive' K' a' ℓ' hl' _ h
    obtain ⟨k, hY, B, lam, htr, hlk, hB, hlam, hW, hX⟩ := hst K a ha t c hdom ht hc hnat hQc ℓ j hj htop hl hl1
    obtain ⟨k', hY', B', lam', htr', -, hB', hlam', hW', hX'⟩ :=
      hst K' a' ha' t c hdom ht hc hnat hQc ℓ' j hj htop' hl' hl2
    by_cases hKK : K = K'
    · subst hKK
      obtain ⟨rfl, hM, hpair⟩ := ((V K).trace_witness_ne_zero_iff (H K) hY hY' hB hB' hlk (ne_zero_of_emb_pos hlam)
        (ne_zero_of_emb_pos hlam') hW hW' (R.adj_spineWin laws _ _ ℓ (j + 1)) _ _ _ _ hX hX').mp h
      exact ⟨K, a, ha, a', ha', k, hl1, hl2, htr, htr', hM, hpair⟩
    · exfalso
      apply h
      simp only [f] at hW hW' ⊢
      rw [hW, hW', Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        hact K K' hKK k k' _ _ hY hY' B B' hB hB', smul_zero, smul_zero]
  · rintro ⟨K, a, ha, a', ha', k, hl1, hl2, htr, htr', hM, hpair⟩
    obtain ⟨k₁, hY, B, lam, htr₁, hlk, hB, hlam, hW, hX⟩ := hst K a ha t c hdom ht hc hnat hQc ℓ j hj htop hl hl1
    obtain ⟨k₂, hY', B', lam', htr₂, -, hB', hlam', hW', hX'⟩ :=
      hst K a' ha' t c hdom ht hc hnat hQc ℓ' j hj htop' hl' hl2
    obtain rfl : k₁ = k := Option.some.inj (htr₁.symm.trans htr)
    obtain rfl : k₂ = k₁ := Option.some.inj (htr₂.symm.trans htr')
    exact ⟨⟨K, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ha⟩, ⟨K, a'⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ha'⟩,
      ((V K).trace_witness_ne_zero_iff (H K) hY hY' hB hB' hlk (ne_zero_of_emb_pos hlam)
        (ne_zero_of_emb_pos hlam') hW hW' (R.adj_spineWin laws _ _ ℓ (j + 1)) _ _ _ _ hX hX').mpr ⟨rfl, hM, hpair⟩⟩

end Classes

section ClassPrograms

variable {κ : Type} [Fintype κ] (V : κ → VerShared R laws) (H : ∀ K, (V K).WindowReading)
  [hfin : ∀ K, Fintype (H K).Atom] {d : ℕ}

local notation "IE" => prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))
local notation "LE" => listBitEncoding (finBitEncoding d)

/-- **The kernel test at the root from the window states of finitely many classes** (Lemma 15.23):
as `exists_kpProgram_of_states`, with a window reading, a set of atoms, printers and pairing programs for
every class, the sets summing to `c₀`, and the actions at atoms of different classes orthogonal; the disjunction over
the triples of atoms of every class (`sum_spineK0_ne_zero_iff_classStates`). -/
theorem exists_kpProgram_of_classStates (hs : R.Snake) (hb : R.StandardBends) (hself : R.star R.root = R.root)
    (S : ∀ K, Finset (H K).Atom) (c₀ : R.Reg → L.K) (hc₀s : R.star c₀ = c₀) (hc₀i : R.prod c₀ c₀ = c₀)
    (hc₀ : c₀ = ∑ K, ∑ a ∈ S K, (H K).cut a)
    (hact : ∀ (K K' : κ), K ≠ K' → ∀ (k : (H K).Atom) (k' : (H K').Atom) (M : List (Fin (V K).pieces))
      (M' : List (Fin (V K').pieces)) {v : List (Fin R.letters)} (hY : M.map (V K).base = v)
      (hY' : M'.map (V K').base = v) (B : (H K).NS M) (B' : (H K').NS M'), (H K).Neutral k M B →
      (H K').Neutral k' M' B' →
        Matrix.trace (castM hY hY ((H K).actM k M B) * castM hY' hY' ((H K').actM k' M' B')) = 0)
    (left : ∀ K, (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin (V K).pieces))
    (sel : ∀ K, ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin (V K).pieces))
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop)
    (pairAt : ∀ K, (H K).Atom → (H K).Atom → List (Fin (V K).pieces) → (e : Expr R.signature [] []) →
      Expr.Labels R.Perms R.readerCount e → ℕ → RawProductPair (V K).pieceAlphabet (V K).blockCount)
    (Q : Fin R.signature.coupons → Prop)
    (hst : ∀ K, ∀ a ∈ S K, (V K).CapWindowStatesAt (H K) (left K) (sel K) dom (pairAt K) Q a)
    (ρ₀ ρ₁ : L.K) (hρ₀ : ρ₀ ≠ 0) (hρ₁ : ρ₁ ≠ 0)
    (h16 : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 →
          ρ₀ * Matrix.trace (R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
              R.spineWin laws c₀ (Expr.comp (Bend.readAll t) c) ℓ' (j + 1)) =
            ρ₁ * Matrix.trace (R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ (j + 1) *
              R.spineWin laws R.root (Expr.comp (Bend.readAll t) c) ℓ' (j + 1)))
    (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
    (pt : Program ((ℕ × (List ExprToken × List (Fin d))) × ℕ) Bool (prodBitEncoding IE NB) BB)
    (eA : ∀ K, (H K).Atom → ℕ)
    (hpt : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 → ∀ K, ∀ a ∈ S K,
          (pt.run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)), eA K a) = true ↔
            ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart ((H K).cut a) s) (j + 1)))
    (lp : ∀ K, Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin (V K).pieces)) IE
      (listBitEncoding (finBitEncoding (V K).pieces)))
    (hlp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 → ∀ K,
          (lp K).run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)) = left K _ ℓ j)
    (wp : ∀ K, Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin (V K).pieces)) IE
      (listBitEncoding (finBitEncoding (V K).pieces)))
    (hwp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 → ∀ K,
          (wp K).run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
            (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j)
    (qp : ∀ K, (H K).Atom → (H K).Atom → (H K).Atom →
      Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool (prodBitEncoding IE LE) BB)
    (hqp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 → ∀ K, ∀ a ∈ S K, ∀ a' ∈ S K, ∀ k : (H K).Atom,
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart ((H K).cut a) s) (j + 1)) →
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ' (R.cutStart ((H K).cut a') s) (j + 1)) →
        (H K).trm a (left K _ ℓ j) = some k → (H K).trm a' (left K _ ℓ' j) = some k →
        (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j =
          (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ'.2.1) (Expr.comp (Bend.readAll t) c) ℓ' j →
        ((qp K a a' k).run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)),
            Expr.encode code hr _ ℓ') = true ↔
          ∑ s, ∑ s', star (windowDensityC (S := (V K).pieceAlphabet) (V K).blockCoeff
              (pairAt K a k (left K _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j) (capWindowPos _ ℓ j)
              ((V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s') *
            windowDensityC (S := (V K).pieceAlphabet) (V K).blockCoeff
              (pairAt K a' k (left K _ ℓ' j) (Expr.comp (Bend.readAll t) c) ℓ' j) (capWindowPos _ ℓ' j)
              ((V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j) s s'
                ≠ 0)) :
    ∃ kp : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool (prodBitEncoding IE LE) BB,
      ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
        Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
        ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
          R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
          R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 →
            (kp.run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)),
                Expr.encode code hr _ ℓ') = true ↔
              (∑ s, ∑ s', R.spineK0 laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) ℓ' (R.rootStart s')
                (j + 1)) ≠ 0) := by
  classical
  choose aut haut using fun K (a : (H K).Atom) => (H K).toWindowAtoms.exists_trmCodeProgram a
  let rp : ∀ K, (H K).Atom → Program (ℕ × (List ExprToken × List (Fin d)))
      (Fin (Fintype.card (H K).Atom + 1)) IE (finBitEncoding (Fintype.card (H K).Atom + 1)) :=
    fun K a => (aut K a).comp (lp K)
  let progs : List (Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool
      (prodBitEncoding IE LE) BB) :=
    (Finset.univ : Finset κ).toList.flatMap fun K =>
      (((S K) ×ˢ (S K)) ×ˢ (Finset.univ : Finset (H K).Atom)).toList.map fun x =>
        kpTriple (H K) pt (eA K) (rp K) (wp K) (qp K) x.1.1 x.1.2 x.2
  refine ⟨anyOfPrograms progs, ?_⟩
  intro w t c hdom ht hc hnat hQc ℓ ℓ' j hj htop htop' hl hl'
  have hrp : ∀ (m : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (K : κ) (b k : (H K).Atom),
      R.topLabel _ m = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) m (j + 1) = 1 →
      ((rp K b).run (j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ m)) =
        (H K).toWindowAtoms.optCode (some k) ↔ (H K).trm b (left K _ m j) = some k) := by
    intro m K b k htm hlm
    simp only [rp, Program.comp_run]
    rw [hlp t c hdom ht hc hnat hQc m j hj htm hlm K, haut K b]
    exact (H K).toWindowAtoms.optCode.injective.eq_iff
  rw [sum_spineK0_ne_zero_iff_classStates V H hs hb hself S c₀ hc₀s hc₀i hc₀ hact left sel dom pairAt Q hst t c
    hdom ht hc hnat hQc ℓ ℓ' j hj htop htop' hl hl' ρ₀ ρ₁ hρ₀ hρ₁
    (h16 t c hdom ht hc hnat hQc ℓ ℓ' j hj htop htop' hl hl'), anyOfPrograms_run]
  constructor
  · rintro ⟨_, hp, hrun⟩
    obtain ⟨K, -, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨⟨a, a'⟩, k⟩, hmem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hpair, -⟩ := Finset.mem_product.mp (Finset.mem_toList.mp hmem)
    obtain ⟨ha, ha'⟩ := Finset.mem_product.mp hpair
    rw [kpTriple_run] at hrun
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrun
    have hl1 := (hpt t c hdom ht hc hnat hQc ℓ j hj htop hl K a ha).mp h1
    have hl2 := (hpt t c hdom ht hc hnat hQc ℓ' j hj htop' hl' K a' ha').mp h2
    have hk1 := (hrp ℓ K a k htop hl).mp h3
    have hk2 := (hrp ℓ' K a' k htop' hl').mp h4
    have hM : (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j =
        (V K).capWindowPiecesOf (sel K (Bend.readAll t) ℓ'.2.1) (Expr.comp (Bend.readAll t) c) ℓ' j := by
      rw [← hwp t c hdom ht hc hnat hQc ℓ j hj htop hl K, ← hwp t c hdom ht hc hnat hQc ℓ' j hj htop' hl' K]
      exact h5
    exact ⟨K, a, ha, a', ha', k, hl1, hl2, hk1, hk2, hM,
      (hqp t c hdom ht hc hnat hQc ℓ ℓ' j hj htop htop' hl hl' K a ha a' ha' k hl1 hl2 hk1 hk2 hM).mp h6⟩
  · rintro ⟨K, a, ha, a', ha', k, hl1, hl2, hk1, hk2, hM, hpair⟩
    refine ⟨_, List.mem_flatMap.mpr ⟨K, Finset.mem_toList.mpr (Finset.mem_univ K), List.mem_map.mpr
      ⟨((a, a'), k), Finset.mem_toList.mpr
        (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, ha'⟩, Finset.mem_univ k⟩), rfl⟩⟩, ?_⟩
    rw [kpTriple_run]
    refine ⟨(hpt t c hdom ht hc hnat hQc ℓ j hj htop hl K a ha).mpr hl1,
      (hpt t c hdom ht hc hnat hQc ℓ' j hj htop' hl' K a' ha').mpr hl2, (hrp ℓ K a k htop hl).mpr hk1,
      (hrp ℓ' K a' k htop' hl').mpr hk2, ?_,
      (hqp t c hdom ht hc hnat hQc ℓ ℓ' j hj htop htop' hl hl' K a ha a' ha' k hl1 hl2 hk1 hk2 hM).mpr hpair⟩
    rw [hwp t c hdom ht hc hnat hQc ℓ j hj htop hl K, hwp t c hdom ht hc hnat hQc ℓ' j hj htop' hl' K]
    exact hM

end ClassPrograms

end VerShared

end SymPlGH.Evaluation.Odd.Record
