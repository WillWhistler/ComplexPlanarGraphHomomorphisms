module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapContraction
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowOverlap

/-!
# Reading a prefix of genuine caps at an atom

Theorem 15.20 and Lemma 15.23 (the density after the caps of a prefix is the density of the partial overlap
of the tree state with the consumed cap blocks, on the remaining positions).

Along a prefix of genuine caps, the density on the surviving word is, at an atom `e`, a positive multiple of the action
of a neutral state at `e` whose reading is the density of the partial overlap of the tree spinor with the consumed
blocks, on the remaining positions of a nest (`CapPrefixInv`). Before any cap this is the reading of the tree state
(`capPrefixInv_nil`); contracting one more cap whose transported normalized density is read as the density of a stored
block keeps it, with that block consumed at the positions of the cap (`capPrefixInv_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open VerificationData
open VerShared (exists_parity_of_pure)
open VerShared (idxParity)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base}

/-- **The two laws of a reading at an atom used along a prefix**: the reading at `e` of the middle trace of a state
against a placed state is the graded middle partial trace of the product of their readings, and the reading of a
neutral state at `e` is even. -/
structure PrefixReading (Ch : W.LocalCharts rd) (e : W.Atom)
    (op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) : Prop where
  op_midTrace : ∀ (Lw M Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (M.map Ch.ty))}
    {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map Ch.ty))}, W.NeutralAt e (U := []) y → W.NeutralAt e (U := []) x →
      op (Lw ++ Rw) (W.midTraceP Ch.ty Lw M Rw y x) =
        V.mptr Lw M Rw (VerificationData.midOp Lw Rw M (op M y) * op (Lw ++ M ++ Rw) x)
  op_even : ∀ (U : List (Fin V.pieces)) {x : R.OMap [] (W.wword (U.map Ch.ty))}, W.NeutralAt e (U := []) x →
    ∀ r c, op U x r c ≠ 0 → idxParity r = idxParity c

/-- **The prefix invariant at an atom**: the consumed blocks `bl` and the remaining positions `orig` of the word `U₀`
form a nest carrying `U`, and the density `D` on `U` is, at `e`, a positive multiple of the action of a neutral state at
`e` whose reading is the density of the partial overlap of `ψ` with the consumed blocks, on the remaining positions. -/
def CapPrefixInv (Ch : W.LocalCharts rd) (e : W.Atom)
    (op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ)
    (U₀ : List (Fin V.pieces)) (ψ : Overlap.Assignment (S := V.pieceAlphabet) U₀ → ℂ) (U : List (Fin V.pieces))
    (D : R.OMap (U.map base) (U.map base)) (bl : List (Fin V.blockCount × List ℕ)) (orig : List ℕ) : Prop :=
  CapNest U₀.length (bl.map Prod.snd) orig ∧ orig.map (fun q => U₀[q]?) = U.map some ∧
    ∃ (x : R.OMap [] (W.wword (U.map Ch.ty))) (c : L.K), W.NeutralAt e (U := []) x ∧
      (∃ r : ℝ, 0 < r ∧ L.complexEmbedding c = r) ∧ ocut R e.1 D = c • ocut R e.1 (W.act Ch U x) ∧
      op U x = Matrix.vecMulVec (V.blockVec U₀ ψ bl orig U) (Star.star (V.blockVec U₀ ψ bl orig U))

/-- **The prefix invariant before any cap**: the density of the tree state read as the partial overlap with no
consumed block on all the positions. -/
theorem capPrefixInv_nil (Ch : W.LocalCharts rd) (e : W.Atom)
    (op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ)
    (U₀ : List (Fin V.pieces)) (ψ : Overlap.Assignment (S := V.pieceAlphabet) U₀ → ℂ)
    (D : R.OMap (U₀.map base) (U₀.map base)) {x : R.OMap [] (W.wword (U₀.map Ch.ty))} (c : L.K)
    (hx : W.NeutralAt e (U := []) x) (hc : ∃ r : ℝ, 0 < r ∧ L.complexEmbedding c = r)
    (hD : ocut R e.1 D = c • ocut R e.1 (W.act Ch U₀ x))
    (hread : op U₀ x = Matrix.vecMulVec (V.blockVec U₀ ψ [] (List.range U₀.length) U₀)
      (Star.star (V.blockVec U₀ ψ [] (List.range U₀.length) U₀))) :
    CapPrefixInv Ch e op U₀ ψ U₀ D [] (List.range U₀.length) :=
  ⟨CapNest.nil, map_getElem?_range U₀, x, c, hx, hc, hD, hread⟩

section Step

variable {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
  (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hT : TransportFacts Ch) (hw3 : W3Facts Ch) {z : R.Reg → L.K} (hrf : ReadingFacts Ch z)

include hW hC hRd hrb hri hra snake hb hlsupp hT hw3 hrf in
/-- **One more cap keeps the prefix invariant** (by `capPrefix_step`): contracting a genuine cap `[b, a]` after
`Lw`, live from `e`, returning to the atom `k` reached after `Lw`, with positive Gram `a₀` at `k`, whose transported
normalized density is read at `e` as the density of the stored block `b'`, keeps the invariant, with `b'` consumed at
the two positions of the cap. -/
theorem capPrefixInv_step {e : W.Atom} (hez : R.prod e.1 z = e.1)
    {op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hop : PrefixReading Ch e op)
    (b a : Fin V.pieces) (hba : base a = R.dual (base b)) (k f f' : W.Atom) (Lw Rw : List (Fin V.pieces))
    (hek : W.trm rd e Lw = some k) (hret : W.trm rd k [b, a] = some k)
    (hlive : W.trm rd e (Lw ++ [b, a] ++ Rw) = some f) (hlive' : W.trm rd e (Lw ++ Rw) = some f')
    (a₀ : L.K) (ha₀ : ∃ r : ℝ, 0 < r ∧ L.complexEmbedding a₀ = r)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []))
    (b' : Fin V.blockCount)
    (hprint : op [b, a] (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) =
      Matrix.vecMulVec (fun s : WordIdx V.spin [b, a] => V.blockCoeff b' (wordIdxNats s))
        (Star.star fun s : WordIdx V.spin [b, a] => V.blockCoeff b' (wordIdxNats s)))
    {U₀ : List (Fin V.pieces)} {ψ : Overlap.Assignment (S := V.pieceAlphabet) U₀ → ℂ}
    {D : R.OMap ((Lw ++ [b, a] ++ Rw).map base) ((Lw ++ [b, a] ++ Rw).map base)}
    {bl : List (Fin V.blockCount × List ℕ)} {orig : List ℕ}
    (hinv : CapPrefixInv Ch e op U₀ ψ (Lw ++ [b, a] ++ Rw) D bl orig) :
    CapPrefixInv Ch e op U₀ ψ (Lw ++ Rw)
      (ocomp laws (oadj laws (capJ laws rd b a hba Lw Rw)) (ocomp laws D (capJ laws rd b a hba Lw Rw)))
      (bl ++ [(b', (orig.drop Lw.length).take 2)]) (orig.take Lw.length ++ orig.drop (Lw.length + 2)) := by
  obtain ⟨hnest, horig, x, c, hx, ⟨r, hr, hcr⟩, hD, hread⟩ := hinv
  obtain ⟨r₀, hr₀, ha₀r⟩ := ha₀
  have ha₀ne : a₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha₀r
    exact hr₀.ne' (Complex.ofReal_eq_zero.mp ha₀r.symm)
  obtain ⟨hD', hx'⟩ := capPrefix_step hW hC hRd hrb hri hra snake hb hlsupp hT hw3 hrf b a hba e k f f' Lw Rw hez hek
    hret hlive hlive' a₀ ha₀ne hgram D c hx hD
  have hzN : W.NeutralAt k (U := []) (W.capDensity Ch b a hba k a₀) :=
    ⟨capDensity_neutral hW hRd hrb hri hra hw3 b a hba k a₀, capDensity_ocut Ch b a hba k a₀⟩
  obtain ⟨hyN, hye, -⟩ := hT.spec Lw hek hzN.1 hzN.2
  have hy : W.NeutralAt e (U := []) (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) := ⟨hyN, hye⟩
  obtain ⟨p, hp⟩ := exists_parity_of_pure (fun s : WordIdx V.spin [b, a] => V.blockCoeff b' (wordIdxNats s))
    (fun r' c' h => by rw [← hprint] at h; exact hop.op_even [b, a] hy r' c' h)
  obtain ⟨d, hd⟩ := exists_parity_of_pure (V.blockVec U₀ ψ bl orig (Lw ++ [b, a] ++ Rw))
    (fun r' c' h => by rw [← hread] at h; exact hop.op_even _ hx r' c' h)
  obtain ⟨-, horig'⟩ := map_getElem?_split U₀ orig Lw [b, a] Rw horig
  refine ⟨?_, horig', _, c * a₀, hx', ⟨r * r₀, mul_pos hr hr₀, by rw [map_mul, hcr, ha₀r, Complex.ofReal_mul]⟩,
    hD', ?_⟩
  · rw [List.map_append, List.map_singleton]
    exact CapNest.snoc Lw.length 2 hnest
  · rw [hop.op_midTrace Lw [b, a] Rw hy hx, hprint, hread, V.mptr_midOp_vecMulVec Lw [b, a] Rw _ _ p hp]
    exact V.blockVec_snoc_density U₀ ψ bl orig Lw [b, a] Rw b' hnest horig p
      (fun c' hc' => (spinParity_eq_idxParity c').trans (hp c' hc')) d hd

end Step

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
