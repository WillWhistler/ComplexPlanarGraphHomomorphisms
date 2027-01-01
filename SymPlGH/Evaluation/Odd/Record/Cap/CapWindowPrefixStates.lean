module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPairAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowReached
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixAtom
public import SymPlGH.Evaluation.Odd.Record.WindowFusedReading
public import SymPlGH.Evaluation.Odd.Record.WindowPrefixRead
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingPrefix
public import SymPlGH.Evaluation.Odd.Record.TermAdjointsCaps
public import SymPlGH.Evaluation.Odd.Record.OpenEndFused
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The window states at the reached atoms from the prefix induction

Theorem 15.20 and Lemma 15.23 (the tree density and the cup systems; the window operator `M_z = s_z s_z^*`
before a cap), Lemma 15.17 (the transport through a piece, `h Y = Y k`).

* `VerShared.capWindowStatesAt_of_surviving`: the window states at an atom from the prefix densities, the window
  witness being taken along the surviving word before the window, the left word reaching the same atom.
* The data of the first caps of a cap system of genuine caps at an atom (`WholeLifts.CapChainData`: each cap returns
  to the atom reached before it, the words with and without it are live, its Gram is positive), and the agreement of
  the original prefixes with the surviving prefixes before every surviving position: they reach the same atoms and
  transport alike (`WholeLifts.PrefixAgree`, `WholeLifts.prefixAgree_capChain`), a successful cap having identity
  transport.
* `WholeLifts.capWindowStatesAt_prefix`: the window states at an atom below `h` from the prefix invariant run in the
  reading `y ↦ ρ_k(τ_left⁻¹ y)` at the atom `k` reached along the left word, the blocks printed at the atom being
  moved to `k` by the automaton of the stored blocks.
* `WholeLifts.capChainData_of_spineNZ`: the data of the caps from the nonvanishing of the spine at a column of the cut
  by the atom (Lemma 15.23: a cap whose link readers disagree vanishes, the cup and its adjoint give a positive
  multiple of the projection): the prefix survives the cut (`WholeLifts.ocut_spinePrefix_ne_zero_of_spineNZ`), so every
  word along it is live, every cap returns to the atom reached before it (else its state vanishes there, distinct
  atoms being orthogonal) and its Gram is positive.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open VerShared (opCoords)

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The window states at an atom from the prefix densities along the surviving word** (Lemma 15.23, with the
transport of Lemma 15.17): at every prefix as in `CapWindowStatesAt`, let `Ls M Rw` be the surviving word, `M` the
pieces of the window, the surviving word `Ls` before the window reaching from `e` the atom `k` that the left word
`left` reaches; let the window operator at `e` be a positive multiple of the closure of the action at `e` of a neutral
state `x` on `Ls M Rw`, live at `e`, the remaining positions `orig` of a nest carrying `Ls M Rw` with the window
positions in the middle, and let the reading at `k` of the inverse transport of `x` along `Ls` be the density of the
partial overlap of the raw product pair `pairAt e k left` on `orig`: then the window states hold at `e`. -/
theorem capWindowStatesAt_of_surviving (H : V.WindowReading) (hs : R.Snake) (hb : R.StandardBends)
    (left : (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin V.pieces))
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin V.pieces))
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop)
    (pairAt : H.Atom → H.Atom → List (Fin V.pieces) → (e : Expr R.signature [] []) →
      Expr.Labels R.Perms R.readerCount e → ℕ → Overlap.RawProductPair V.pieceAlphabet V.blockCount)
    (Q : Fin R.signature.coupons → Prop) (e : H.Atom)
    (hpre : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart (H.cut e) s) (j + 1)) →
        ∃ (Ls Rw : List (Fin V.pieces)) (k : H.Atom)
          (hY : (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j).map V.base =
            layerWinW (R.spineNode (Expr.comp (Bend.readAll t) c) (j + 1)).2)
          (x : H.NS (Ls ++
            V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j ++ Rw))
          (c₀ : L.K) (orig : List ℕ),
          H.trm e (left _ ℓ j) = some k ∧ H.trm e Ls = some k ∧
          H.trm e (Ls ++
            V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j ++ Rw) ≠ none ∧
          H.Neutral e _ x ∧ (∃ r : ℝ, 0 < r ∧ L.complexEmbedding c₀ = r) ∧
          R.spineWin laws (H.cut e) (Expr.comp (Bend.readAll t) c) ℓ (j + 1) =
            c₀ • castM hY hY (R.capsAround (Ls.map V.base)
                ((V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j).map V.base)
                (Rw.map V.base) *
              R.sandwich laws (R.revDual (Ls.map V.base)) (R.revDual (Rw.map V.base))
                (castM (V.map_base_append3 Ls _ Rw) (V.map_base_append3 Ls _ Rw) (H.actM e _ x)) *
              R.adj (R.capsAround (Ls.map V.base)
                ((V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j).map V.base)
                (Rw.map V.base))) ∧
          CapNest (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).1.length
            ((pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).2.2.map Prod.snd) orig ∧
          orig.map (fun q => (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).1[q]?) =
            (Ls ++
              V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j ++ Rw).map some ∧
          capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j =
            (orig.drop Ls.length).take
              (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j).length ∧
          H.om k _ (H.trInv Ls x) = opCoords _ (Matrix.vecMulVec
            (V.blockVec (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).1
              (productValueC V.blockCoeff (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).2.1)
              (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).2.2 orig _)
            (star (V.blockVec (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).1
              (productValueC V.blockCoeff (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).2.1)
              (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).2.2 orig _)))) :
    V.CapWindowStatesAt H left sel dom pairAt Q e := by
  intro w t c hdom ht hc hnat hQc ℓ j hj htop hlast hnz
  obtain ⟨Ls, Rw, k, hY, x, c₀, orig, htrl, htr, hlive, hx, hc₀, hwin, hnest, horig, hpos, hread⟩ :=
    hpre t c hdom ht hc hnat hQc ℓ j hj htop hlast hnz
  obtain ⟨B, lam, hB, hlam, hW, hX⟩ := V.window_witness_reached H hs hb e k Ls _ Rw htr hlive x hx hY _
    c₀ hc₀ hwin (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).1
    (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).2.1
    (pairAt e k (left _ ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j).2.2 orig hnest horig hread
  refine ⟨k, hY, B, lam, htrl, H.trm_mid_ne_none htr hlive, hB, hlam, hW, ?_⟩
  rw [hX, hpos]

/-- **The readers of the selected pieces fix every tree state of the domain cut by `z`**: `Θ_U (z u) = z u` for the
tree state `u` of an input of `dom` and the pieces `U` that its readers select (Lemma 15.24 at the readers `rd`). -/
def TreeCutFixed (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces) (rd : R.PieceReaders V.base)
    (z : R.Reg → L.K)
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop) : Prop :=
  ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c))
      (hU : (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map V.base = w),
      ocomp laws (readerWord laws rd (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1))
          (ocast R rfl hU.symm (ocut R z (Record.termOf R laws (Bend.readAll t) ℓ.2.1))) =
        ocast R rfl hU.symm (ocut R z (Record.termOf R laws (Bend.readAll t) ℓ.2.1))

end VerShared

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The data of the caps along a prefix -/

/-- **The data of one genuine cap at an atom** (Section 15): the pieces `[b, a]` of the cap after the
pieces `Lw` and before `Rw`, the atom `k` reached after `Lw` to which the cap returns, the words with and without the
cap live from `e`, and the positive Gram `a₀` of the cap state at `k`. -/
def CapStepData (V : VerShared R laws) (rd : R.PieceReaders V.base) (e : W.Atom) (Lw Rw : List (Fin V.pieces))
    (b a : Fin V.pieces) : Prop :=
  ∃ (hba : V.base a = R.dual (V.base b)) (k f f' : W.Atom) (a₀ : L.K),
    W.trm rd e Lw = some k ∧ W.trm rd k [b, a] = some k ∧
    W.trm rd e (Lw ++ [b, a] ++ Rw) = some f ∧ W.trm rd e (Lw ++ Rw) = some f' ∧
    (∃ r : ℝ, 0 < r ∧ L.complexEmbedding a₀ = r) ∧
    ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])

/-- **The data of the first `n` caps of a chain of layers at an atom**, the current word of pieces being `U`: at every
layer `(1_l ⊗ X ⊗ 1_r) ; rest`, `U` is `Lw ++ [b, a] ++ Rw` with `|Lw| = |l|`, the cap on `[b, a]` has its data at
`e`, and the rest has its data on `Lw ++ Rw`. -/
def CapChainData (V : VerShared R laws) (rd : R.PieceReaders V.base) (e : W.Atom) :
    ∀ {u v : List (Fin R.letters)} (_c : Expr R.signature u v), Expr.Labels R.Perms R.readerCount _c →
      List (Fin V.pieces) → ℕ → Prop
  | _, _, .comp (.tensor (.tensor (.id l) _) (.id _)) rest, ℓ, U, n + 1 =>
      ∃ (Lw Rw : List (Fin V.pieces)) (b a : Fin V.pieces), U = Lw ++ [b, a] ++ Rw ∧ Lw.length = l.length ∧
        CapStepData V rd e Lw Rw b a ∧ CapChainData V rd e rest ℓ.2.2 (Lw ++ Rw) n
  | _, _, _, _, _, _ => True

/-- **The original prefixes agree with the surviving prefixes** (Lemma 15.17; the gap-member calculation with the
original prefixes): for every surviving position `orig[i]` of the original word `U₀`, the original prefix before it and
the surviving prefix `U.take i` reach the same atom from `e` and transport every neutral map at the end alike. -/
def PrefixAgree {V : VerShared R laws} {rd : R.PieceReaders V.base} (Ch : W.LocalCharts rd) (e : W.Atom)
    (U₀ U : List (Fin V.pieces)) (orig : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < orig.length), W.trm rd e (U₀.take orig[i]) = W.trm rd e (U.take i) ∧
    ∀ {k : W.Atom}, W.trm rd e (U.take i) = some k → ∀ {U' U'' : List W.T}
      {f : R.OMap (W.wword U') (W.wword U'')}, W.NeutralMap f → ocut R k.1 f = f →
        W.transportPath Ch (U₀.take orig[i]) f = W.transportPath Ch (U.take i) f

variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **Before any cap the original and surviving prefixes are the same.** -/
theorem prefixAgree_range (e : W.Atom) (U₀ : List (Fin V.pieces)) :
    PrefixAgree Ch e U₀ U₀ (List.range U₀.length) := by
  intro i hi
  rw [List.getElem_range]
  exact ⟨rfl, fun {_} _ {_ _} {_} _ _ => rfl⟩

/-- **Deleting a successful cap keeps the agreement of the prefixes** (by `trm_transportPath_deleteCap`: a deleted cap
has identity transport, Lemma 15.17). -/
theorem prefixAgree_deleteCap (hW : W.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hT : TransportFacts Ch) {e : W.Atom}
    {U₀ Lw Rw : List (Fin V.pieces)} {b a : Fin V.pieces} {orig : List ℕ}
    (hlen : orig.length = Lw.length + 2 + Rw.length) (hstep : CapStepData V rd e Lw Rw b a)
    (hagree : PrefixAgree Ch e U₀ (Lw ++ [b, a] ++ Rw) orig) :
    PrefixAgree Ch e U₀ (Lw ++ Rw) (orig.take Lw.length ++ orig.drop (Lw.length + 2)) := by
  obtain ⟨hba, k, -, -, a₀, hek, hret, -, -, ⟨r, hr, ha₀r⟩, hgram⟩ := hstep
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha₀r
    exact hr.ne' (Complex.ofReal_eq_zero.mp ha₀r.symm)
  intro i hi
  have hlt : Lw.length ≤ orig.length := by omega
  have hlen' : (orig.take Lw.length ++ orig.drop (Lw.length + 2)).length = Lw.length + Rw.length := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  by_cases hil : i < Lw.length
  · have hget : (orig.take Lw.length ++ orig.drop (Lw.length + 2))[i] = orig[i]'(by omega) := by
      rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
    have htake : (Lw ++ Rw).take i = (Lw ++ [b, a] ++ Rw).take i := by
      rw [List.take_append_of_le_length hil.le, List.append_assoc, List.take_append_of_le_length hil.le]
    rw [hget, htake]
    exact hagree i (by omega)
  · have hget : (orig.take Lw.length ++ orig.drop (Lw.length + 2))[i] = orig[i + 2]'(by omega) := by
      rw [List.getElem_append_right (by simp only [List.length_take]; omega), List.getElem_drop]
      congr 1
      simp only [List.length_take]
      omega
    have htake : (Lw ++ Rw).take i = Lw ++ Rw.take (i - Lw.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    have htake' : (Lw ++ [b, a] ++ Rw).take (i + 2) = Lw ++ [b, a] ++ Rw.take (i - Lw.length) := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), List.take_append,
        List.take_of_length_le (by simp; omega), List.append_assoc]
      congr 3
      simp
      omega
    obtain ⟨hdel, htr⟩ := trm_transportPath_deleteCap hW hRd hrb hri hT Lw (Rw.take (i - Lw.length)) b a hba e k hek
      hret a₀ ha₀ hgram
    obtain ⟨h1, h2⟩ := hagree (i + 2) (by omega)
    rw [hget, htake]
    rw [htake'] at h1 h2
    refine ⟨h1.trans hdel, fun {k'} hk' {U' U''} {f} hf hfk => ?_⟩
    exact (h2 (hdel.trans hk') hf hfk).trans (htr hk' hf hfk)

/-- **The blocks printed for the first `n` caps at an atom** (Theorem 15.20 and Lemma 15.23: the stored block of the
transported normalized density of each cap): at every layer `(1_l ⊗ X ⊗ 1_r) ; rest` and every split
`U = Lw ++ [b, a] ++ Rw` with `|Lw| = |l|`, whenever the cap returns to the atom `k` reached after `Lw` with Gram
`a₀`, the block `blk 0` lies on `[b, a]` and the reading `op` reads the transport along `Lw` of the normalized density
of the cap as its density; and so on for the rest on `Lw ++ Rw` with the blocks from `blk 1`. -/
def CapChainPrints {rd : R.PieceReaders V.base} (Ch : W.LocalCharts rd) (e : W.Atom)
    (op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    (ℕ → Fin V.blockCount) → ∀ {u v : List (Fin R.letters)} (_c : Expr R.signature u v),
      Expr.Labels R.Perms R.readerCount _c → List (Fin V.pieces) → ℕ → Prop
  | blk, _, _, .comp (.tensor (.tensor (.id l) _) (.id _)) rest, ℓ, U, n + 1 =>
      (∀ (Lw Rw : List (Fin V.pieces)) (b a : Fin V.pieces) (hba : V.base a = R.dual (V.base b)) (k : W.Atom)
          (a₀ : L.K), U = Lw ++ [b, a] ++ Rw → Lw.length = l.length → W.trm rd e Lw = some k →
        W.trm rd k [b, a] = some k →
        ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
          a₀ • ocut R k.1 (oid laws []) →
        V.blockSites (blk 0) = [b, a] ∧
          op [b, a] (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) =
            Matrix.vecMulVec (fun s : WordIdx V.spin [b, a] => V.blockCoeff (blk 0) (wordIdxNats s))
              (Star.star fun s : WordIdx V.spin [b, a] => V.blockCoeff (blk 0) (wordIdxNats s))) ∧
      ∀ (Lw Rw : List (Fin V.pieces)) (b a : Fin V.pieces), U = Lw ++ [b, a] ++ Rw → Lw.length = l.length →
        CapChainPrints Ch e op (fun i => blk (i + 1)) rest ℓ.2.2 (Lw ++ Rw) n
  | _, _, _, _, _, _, _ => True

/-- **The data and the printed blocks of the caps give the chain of the prefix invariant** (`CapChainAt`). -/
theorem capChainAt_of_prints {rd : R.PieceReaders V.base} (Ch : W.LocalCharts rd) (e : W.Atom)
    (op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c →
      ∀ (blk : ℕ → Fin V.blockCount) (ℓ : Expr.Labels R.Perms R.readerCount c) (U : List (Fin V.pieces)) (n : ℕ),
        CapChainData V rd e c ℓ U n → CapChainPrints Ch e op blk c ℓ U n → CapChainAt Ch e op blk c ℓ U n := by
  intro u c hc
  induction hc with
  | done => intro _ _ _ _ _ _; trivial
  | @cap l r k hk rest hlk _ ih =>
    intro blk ℓ U n hd hp
    rcases n with _ | n
    · trivial
    obtain ⟨Lw, Rw, b, a, hU, hl, ⟨hba, k', f, f', a₀, hek, hret, hlive, hlive', ha₀, hgram⟩, hrest⟩ := hd
    obtain ⟨hp1, hp2⟩ := hp
    exact ⟨Lw, Rw, b, a, hU, hl, ⟨hba, k', f, f', a₀, hek, hret, hlive, hlive', ha₀, hgram,
      (hp1 Lw Rw b a hba k' a₀ hU hl hek hret hgram).2⟩, ih _ ℓ.2.2 (Lw ++ Rw) n hrest (hp2 Lw Rw b a hU hl)⟩

/-- **The printed blocks of the caps, transported along a path** (Theorem 15.20: the reading at the reached atom of the
inverse transport; Lemma 15.17): when the blocks printed at `e` are stored blocks at `e`, read at `e` as the
transported normalized densities of the caps, their images under the automaton along a path `Lp` from `e` reaching `k`
are read by the reading `y ↦ ρ_k(τ_Lp⁻¹ y)` in the same way. -/
theorem capChainPrints_transport (hW : W.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (hT8 : TransportFacts Ch) (hw3 : W3Facts Ch)
    (hAT : AtomTransport V Ch) {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
    {par : W.Atom → Fin V.pieces → ℕ → ZMod 2} {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e}
    {bound : ℕ} {F : W.Atom → Prop} (T : W.StoredTable CL X Ch V.spin par ρT bound F)
    (hρT : ∀ e, F e → (ρT e).Laws) (hA : W.CarriesActual CL X Ch)
    (hTS : W.TransportStateLaws Ch) (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    {e k : W.Atom} (hFe : F e) (Lp : List (Fin V.pieces)) (hek : W.trm rd e Lp = some k) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c →
      ∀ (blk : ℕ → Fin V.blockCount) (ℓ : Expr.Labels R.Perms R.readerCount c) (U : List (Fin V.pieces)) (n : ℕ),
        (∀ i < n, ∃ b₀ : Fin T.count, blk i = ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₀) ∧
          T.member b₀ = e) →
        CapChainPrints Ch e (ρT e).op blk c ℓ U n →
        CapChainPrints Ch e (fun U y => (ρT k).op U (W.transportPathInv Ch Lp (U := []) y))
          (fun i => blockPath (V.blockStepOf T ι) Lp (blk i)) c ℓ U n := by
  intro u c hc
  induction hc with
  | done => intro _ _ _ _ _ _; trivial
  | @cap l r kc hk rest hlk _ ih =>
    intro blk ℓ U n hst hp
    rcases n with _ | n
    · trivial
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨fun Lw Rw b a hba k' a₀ hU hl hek' hret hgram => ?_, fun Lw Rw b a hU hl =>
      ih (fun i => blk (i + 1)) ℓ.2.2 (Lw ++ Rw) n (fun i hi => hst (i + 1) (by omega)) (hp2 Lw Rw b a hU hl)⟩
    obtain ⟨hs0, hop0⟩ := hp1 Lw Rw b a hba k' a₀ hU hl hek' hret hgram
    obtain ⟨b₀, hb0, hm0⟩ := hst 0 (Nat.succ_pos n)
    have hpath := V.blockPath_stored T ι hρT hA hW hrb hra hTS hAT.neutral_inv
      hAT.inv_transport hAT.transport_inv hFa Lp hm0 hek
    have hzN : W.NeutralAt k' (U := []) (W.capDensity Ch b a hba k' a₀) :=
      ⟨capDensity_neutral hW hRd hrb hri hra hw3 b a hba k' a₀, capDensity_ocut Ch b a hba k' a₀⟩
    obtain ⟨hyN, hye, -⟩ := hT8.spec Lw hek' hzN.1 hzN.2
    have hsb : [b, a] = T.sites b₀ := by
      rw [← hs0, hb0, hsites, T.fitSites_castAdd]
    have hcb : (fun s : WordIdx V.spin [b, a] => V.blockCoeff (blk 0) (wordIdxNats s)) =
        fun s : WordIdx V.spin [b, a] => T.coeff b₀ (wordIdxNats s) := by
      rw [hb0, hcoeff, T.fitCoeff_castAdd]
    have key := T.op_transportPathInv_of_density hρT hA hW hrb hra hTS hAT.neutral_inv
      hAT.inv_transport hAT.transport_inv Lp hm0 hek (hFa Lp hFe hek) hsb ⟨hyN, hye⟩ (by rw [hop0, hcb])
    have hτb : blockPath (V.blockStepOf T ι) Lp (blk 0) =
        ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) (T.pathInv Lp k b₀)) := by
      rw [hb0, hpath]
    refine ⟨?_, ?_⟩
    · show V.blockSites (blockPath (V.blockStepOf T ι) Lp (blk 0)) = [b, a]
      rw [hτb, hsites, T.fitSites_castAdd, T.sites_pathInv, ← hsb]
    · dsimp only
      rw [hτb, hcoeff, T.fitCoeff_castAdd]
      exact key

/-- The input word of a letter cap has two letters. -/
theorem length_input_of_isLetterCap {k : Fin R.signature.coupons} (hk : R.IsLetterCap k) :
    (R.signature.input k).length = 2 := by
  rw [signature_cap_input k (not_lt_coupons_of_isLetterCap hk) (not_lt_cups_of_isLetterCap hk)]
  rfl

/-- **Along the data of the first `n` caps the original and surviving prefixes agree** (Lemma 15.17;
the cap deletions of
the gap-member calculation): from a word `U` over the input word of a cap system of letter caps at the remaining
positions `orig` of the original word `U₀`, with the prefixes agreeing, the positions remaining after the first `n`
caps carry a surviving word over the word after the `n` caps, with the prefixes agreeing. -/
theorem prefixAgree_capChain (hW : W.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hT : TransportFacts Ch) {e : W.Atom}
    (U₀ : List (Fin V.pieces)) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ) (U : List (Fin V.pieces)) (orig : List ℕ),
        U.map V.base = u → orig.map (fun q => U₀[q]?) = U.map some → PrefixAgree Ch e U₀ U orig →
        CapChainData V rd e c ℓ U n →
        ∃ U' : List (Fin V.pieces), U'.map V.base = (R.spinePrefix c n).1 ∧
          (R.capRemainPos c ℓ orig n).map (fun q => U₀[q]?) = U'.map some ∧
          PrefixAgree Ch e U₀ U' (R.capRemainPos c ℓ orig n) := by
  intro u c hc
  induction hc with
  | done =>
    intro ℓ n U orig hU horig hagree _
    exact ⟨U, hU, horig, hagree⟩
  | @cap l r k hk rest hlk _ ih =>
    intro ℓ n U orig hU horig hagree hdata
    rcases n with _ | n
    · exact ⟨U, hU, horig, hagree⟩
    obtain ⟨Lw, Rw, b, a, rfl, hLw, hstep, hrest⟩ := hdata
    have hlen : orig.length = Lw.length + 2 + Rw.length := by
      have h := congrArg List.length horig
      simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h
      omega
    obtain ⟨-, horig'⟩ := map_getElem?_split U₀ orig Lw [b, a] Rw horig
    have hagree' := prefixAgree_deleteCap hW hRd hrb hri hT hlen hstep hagree
    have hin : (R.signature.input k).length = 2 := length_input_of_isLetterCap hlk
    have hU' : (Lw ++ Rw).map V.base = l ++ [] ++ r := by
      have h1 : Lw.map V.base ++ ([b, a].map V.base ++ Rw.map V.base) = l ++ (R.signature.input k ++ r) := by
        simpa only [List.map_append, List.append_assoc] using hU
      obtain ⟨hl, h2⟩ := List.append_inj h1 (by rw [List.length_map, hLw])
      obtain ⟨-, hr⟩ := List.append_inj h2 (by rw [List.length_map, hin]; rfl)
      rw [List.map_append, hl, hr, List.append_nil]
    have e1 : R.capRemainPos (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) ℓ orig (n + 1) =
        R.capRemainPos rest ℓ.2.2 (orig.take Lw.length ++ orig.drop (Lw.length + 2)) n := by
      show R.capRemainPos rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (R.signature.input k).length)) n = _
      rw [hin, hLw]
    rw [e1]
    exact ih ℓ.2.2 n (Lw ++ Rw) _ hU' horig' hagree' hrest

end RecordDatum.WholeLifts

/-! ### The layer of the window -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The length of the left word of the `n`-th layer** of a chain of layers `(1_l ⊗ X ⊗ 1_r) ; rest`. -/
def capLayerLeft : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → ℕ → ℕ
  | _, _, .comp (.tensor (.tensor (.id l) _) (.id _)) _, 0 => l.length
  | _, _, .comp (.tensor (.tensor (.id _) _) (.id _)) rest, n + 1 => capLayerLeft rest n
  | _, _, _, _ => 0

/-- **The window of the `n`-th cap of a cap system of letter caps** (Section 15): its two positions follow the first
`capLayerLeft c n` positions remaining after the first `n` caps. -/
theorem capVertices_getElem_window : ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []},
    R.CapsUse R.IsLetterCap c → ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (orig : List ℕ) (n : ℕ),
      n < R.capCount c →
        ((capVertices c ℓ orig)[n]?).elim [] CapVertex.positions =
          ((R.capRemainPos c ℓ orig n).drop (R.capLayerLeft c n)).take 2 := by
  intro u c hc
  induction hc with
  | done =>
    intro ℓ orig n hn
    simp [RecordDatum.capCount] at hn
  | @cap l r k hk rest hlk _ ih =>
    intro ℓ orig n hn
    obtain ⟨labels, he⟩ := capVertices_cap k hk rest ℓ orig
    rw [he]
    have hin : (R.signature.input k).length = 2 := WholeLifts.length_input_of_isLetterCap hlk
    rcases n with _ | n
    · show (orig.drop l.length).take (R.signature.input k).length = (orig.drop l.length).take 2
      rw [hin]
    · exact ih ℓ.2.2 _ n (by simpa [RecordDatum.capCount] using hn)

/-- **The window of the `n`-th cap of `m ; c`** (Section 15): its positions follow the first `capLayerLeft c n`
positions remaining after the first `n` caps of the cap system. -/
theorem capWindowPos_comp_eq {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : R.CapsUse R.IsLetterCap c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) {n : ℕ}
    (hn : n < R.capCount c) :
    capWindowPos (Expr.comp m c) ℓ n =
      ((R.capRemainPos c ℓ.2.2 (List.range w.length) n).drop (R.capLayerLeft c n)).take 2 :=
  capVertices_getElem_window hc ℓ.2.2 _ n hn

variable (laws : R.Laws)

/-- The window form of the caps around a cap layer, read on equal words. -/
theorem capsAround_sandwich_cast {l u r l' u' r' : List (Fin R.letters)} (hl : l = l') (hu : u = u') (hr : r = r')
    (hw : (l ++ u) ++ r = (l' ++ u') ++ r')
    (Y : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) L.K) :
    R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) Y * R.adj (R.capsAround l u r) =
      castM hu.symm hu.symm (R.capsAround l' u' r' * R.sandwich laws (R.revDual l') (R.revDual r') (castM hw hw Y) *
        R.adj (R.capsAround l' u' r')) := by
  subst hl hu hr
  rfl

/-- **The window form at the node of the `j`-th cap of a cap system of letter caps** (Section 15): on a word of pieces
split as `Ls M Rw` over the word after the first `j` caps, `Ls` of the length of the left word of the layer and `M` of
length two, the window form of an operator is the bend `Ccap · sandwich_{Ls^v Rw^v}(Y) · Ccap^*` around `M`. -/
theorem layerWinY_spineNode_split {p : ℕ} (base : Fin p → Fin R.letters) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c → ∀ (j : ℕ),
      j < R.capCount c → ∀ (Ls M Rw : List (Fin p))
        (hw : (R.spinePrefix c j).1 = (Ls.map base ++ M.map base) ++ Rw.map base)
        (_ : Ls.length = R.capLayerLeft c j) (_ : M.length = 2)
        (hY : M.map base = layerWinW (R.spineNode c j).2)
        (Y : Matrix (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1)
          (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1) L.K),
        R.layerWinY laws (R.spineNode c j).2 Y =
          castM hY hY (R.capsAround (Ls.map base) (M.map base) (Rw.map base) *
            R.sandwich laws (R.revDual (Ls.map base)) (R.revDual (Rw.map base)) (castM hw hw Y) *
            R.adj (R.capsAround (Ls.map base) (M.map base) (Rw.map base))) := by
  intro u c hc
  induction hc with
  | done =>
    intro j hj
    simp [RecordDatum.capCount] at hj
  | @cap l r k hk rest hlk _ ih =>
    intro j hj Ls M Rw hw hLs hM hY Y
    rcases j with _ | j
    · have hin : (R.signature.input k).length = 2 := WholeLifts.length_input_of_isLetterCap hlk
      change (l ++ R.signature.input k) ++ r = (Ls.map base ++ M.map base) ++ Rw.map base at hw
      change Ls.length = l.length at hLs
      have h1 : l ++ (R.signature.input k ++ r) = Ls.map base ++ (M.map base ++ Rw.map base) := by
        simpa only [List.append_assoc] using hw
      obtain ⟨hl, h2⟩ := List.append_inj h1 (by rw [List.length_map, hLs])
      obtain ⟨hu, hr⟩ := List.append_inj h2 (by rw [List.length_map, hM, hin])
      exact capsAround_sandwich_cast laws hl hu hr hw Y
    · exact ih j (by simpa [RecordDatum.capCount] using hj) Ls M Rw hw hLs hM hY Y

/-- **The window operator before the `j`-th cap of `m ; c` at a cut** (Lemma 15.23: `M_z` closes the outside of
`t_j(z) t_j(z)^*`): for a self-adjoint idempotent `z` and the top label `1`, the window form at the node of the cap of
the cut density `z T T^*` of the prefix `T`. -/
theorem spineWin_comp_eq_layerWinY {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) {j : ℕ} (hj : j < R.capCount c)
    (htop : R.topLabel _ ℓ = 1) {z : R.Reg → L.K} (hzs : R.star z = z) (hzz : R.prod z z = z) :
    R.spineWin laws z (Expr.comp m c) ℓ (j + 1) =
      R.layerWinY laws (R.spineNode c j).2 (atUnit (R.regAlgebra laws) (ocut R z
        (ocomp laws (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (j + 1)).2
            (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)))
          (oadj laws (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (j + 1)).2
            (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1))))))) := by
  have htop' : R.topLabel (R.spinePrefix (Expr.comp m c) (j + 1)).2
      (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)) = 1 :=
    (R.topLabel_spinePrefix _ ℓ (j + 1)).trans htop
  have hT : atUnit (R.regAlgebra laws) (ocut R z (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (j + 1)).2
      (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)))) =
      R.termX laws (R.spinePrefix (Expr.comp m c) (j + 1)).2 (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)) *
        R.cutMat z := by
    rw [atUnit_ocut, ← R.pass_termOf_one laws _ _ htop' z]
    congr 1
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    simp [cutMat, Matrix.kroneckerMap_apply]
  have key : R.termX laws (R.spinePrefix (Expr.comp m c) (j + 1)).2 (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)) *
      R.cutMat z *
      R.adj (R.termX laws (R.spinePrefix (Expr.comp m c) (j + 1)).2 (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1))) =
      atUnit (R.regAlgebra laws) (ocut R z
        (ocomp laws (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (j + 1)).2
            (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)))
          (oadj laws (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (j + 1)).2
            (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)))))) := by
    rw [← hT, atUnit_ocut, atUnit_ocut, atUnit_ocomp, atUnit_oadj, Matrix.mul_assoc]
    rfl
  exact (R.layerWin_spineNode laws hzs hzz hc j hj _).trans (congrArg (R.layerWinY laws (R.spineNode c j).2) key)

omit laws in
/-- Two recasts of a matrix along equalities of its words compose. -/
theorem castM_castM {u u' u'' : List (Fin R.letters)} (h₁ : u = u') (h₂ : u' = u'')
    (Y : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) :
    castM h₂ h₂ (castM h₁ h₁ Y) = castM (h₁.trans h₂) (h₁.trans h₂) Y := by
  subst h₁ h₂
  rfl

end RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **The window operator before a cap from the prefix invariant** (Lemma 15.23, with the cut density of the prefix the
action of a neutral state): if the cut by `z` of the density `T T^*` of the prefix before the `j`-th cap, on the
surviving word `Ls M Rw`, is `c` times the cut action of `x`, then the window operator at `z` is `c` times the bend
`Ccap · sandwich_{Ls^v Rw^v}(z act(x)) · Ccap^*` around the window `M`. -/
theorem spineWin_eq_capsAround_act {w : List (Fin R.letters)} (m : Expr R.signature [] w)
    {c : Expr R.signature w []} (hc : R.CapsUse R.IsLetterCap c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    {j : ℕ} (hj : j < R.capCount c) (htop : R.topLabel _ ℓ = 1) {z : R.Reg → L.K} (hzs : R.star z = z)
    (hzz : R.prod z z = z) (Ls M Rw : List (Fin V.pieces))
    (hU : (Ls ++ M ++ Rw).map V.base = (R.spinePrefix c j).1)
    (hLs : Ls.length = R.capLayerLeft c j) (hM : M.length = 2)
    (hY : M.map V.base = layerWinW (R.spineNode (Expr.comp m c) (j + 1)).2) (cc : L.K)
    (x : R.OMap [] (W.wword ((Ls ++ M ++ Rw).map Ch.ty)))
    (hD : ocut R z (ocast R hU.symm hU.symm
        (ocomp laws (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (j + 1)).2
            (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)))
          (oadj laws (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (j + 1)).2
            (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)))))) =
      cc • ocut R z (W.act Ch (Ls ++ M ++ Rw) x)) :
    R.spineWin laws z (Expr.comp m c) ℓ (j + 1) =
      cc • castM hY hY (R.capsAround (Ls.map V.base) (M.map V.base) (Rw.map V.base) *
        R.sandwich laws (R.revDual (Ls.map V.base)) (R.revDual (Rw.map V.base))
          (castM (V.map_base_append3 Ls M Rw) (V.map_base_append3 Ls M Rw)
            (atUnit (R.regAlgebra laws) (ocut R z (W.act Ch (Ls ++ M ++ Rw) x)))) *
        R.adj (R.capsAround (Ls.map V.base) (M.map V.base) (Rw.map V.base))) := by
  have e1 : atUnit (R.regAlgebra laws) (ocut R z
      (ocomp laws (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (j + 1)).2
          (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)))
        (oadj laws (Record.termOf R laws (R.spinePrefix (Expr.comp m c) (j + 1)).2
          (R.spinePrefixLabels (Expr.comp m c) ℓ (j + 1)))))) =
      castM hU hU (cc • atUnit (R.regAlgebra laws) (ocut R z (W.act Ch (Ls ++ M ++ Rw) x))) := by
    rw [← atUnit_smul, ← hD, castM_atUnit, ocut_ocast, ocast_ocast]
    rfl
  rw [R.spineWin_comp_eq_layerWinY laws m hc.is_cap_system ℓ hj htop hzs hzz]
  refine (congrArg (R.layerWinY laws (R.spineNode c j).2) e1).trans ?_
  rw [VerificationData.castM_smul, R.layerWinY_spineNode_smul laws hc.is_cap_system j hj cc,
    R.layerWinY_spineNode_split laws V.base hc j hj Ls M Rw (hU.symm.trans (V.map_base_append3 Ls M Rw)) hLs hM hY,
    castM_castM]
  rfl

end RecordDatum.WholeLifts

/-! ### The pieces of the assembly -/

section Lists

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The consumed blocks of a pair, transported**: the first `j` blocks of the caps at the indices `J`, every block
number moved by `τ`, are the first `j` caps at their positions with the moved indices. -/
theorem capBlockListTwP_take_map [Monoid G] {m : ℕ} (J : ℕ → Fin m) (τ : Fin m → Fin m) {w : List (Fin n)}
    {c : Expr S w []} (hc : IsCapSystem c) (ℓ : Expr.Labels G readers c) (j : ℕ) :
    ((capBlockListTwP (fun i _ => J i) c ℓ).take j).map (Prod.map τ id) =
      ((capVertices c ℓ (List.range w.length)).take j).mapIdx fun i x => (τ (J i), x.positions) := by
  unfold capBlockListTwP
  rw [← capVerticesTw_fst hc ℓ (List.range w.length) (List.replicate w.length 1)]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

end Lists

/-- **The pieces at the positions of a window**: when the remaining positions `orig` of `U₀` carry the word `U`, the
pieces of `U₀` at the positions `orig[l], …, orig[l + n - 1]` are those of `U` after its first `l` pieces. -/
theorem filterMap_window {α : Type} (U₀ : List α) (orig : List ℕ) (U : List α)
    (h : orig.map (fun q => U₀[q]?) = U.map some) (l m : ℕ) :
    ((orig.drop l).take m).filterMap (fun q => U₀[q]?) = (U.drop l).take m := by
  have h' : ((orig.drop l).take m).map (fun q => U₀[q]?) = ((U.drop l).take m).map some := by
    rw [List.map_take, List.map_drop, h, ← List.map_drop, ← List.map_take]
  have e1 : ((orig.drop l).take m).filterMap (fun q => U₀[q]?) =
      (((orig.drop l).take m).map (fun q => U₀[q]?)).filterMap id := by
    rw [List.filterMap_map]
    rfl
  rw [e1, h', List.filterMap_map]
  exact List.filterMap_some

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The window of the `j`-th cap of a cap system of letter caps lies over the inputs of its coupon**, and the word
after the first `j` caps has room for it. -/
theorem window_spinePrefix {p : ℕ} (base : Fin p → Fin R.letters) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c → ∀ (j : ℕ),
      j < R.capCount c → ∀ (U : List (Fin p)), U.map base = (R.spinePrefix c j).1 →
        R.capLayerLeft c j + 2 ≤ U.length ∧
          ((U.drop (R.capLayerLeft c j)).take 2).map base = layerWinW (R.spineNode c j).2 := by
  intro u c hc
  induction hc with
  | done =>
    intro j hj
    simp [RecordDatum.capCount] at hj
  | @cap l r k hk rest hlk _ ih =>
    intro j hj U hU
    rcases j with _ | j
    · have hin : (R.signature.input k).length = 2 := WholeLifts.length_input_of_isLetterCap hlk
      change U.map base = (l ++ R.signature.input k) ++ r at hU
      have hlen := congrArg List.length hU
      simp only [List.length_map, List.length_append] at hlen
      refine ⟨by show l.length + 2 ≤ U.length; omega, ?_⟩
      show ((U.drop l.length).take 2).map base = R.signature.input k
      rw [List.map_take, List.map_drop, hU, List.append_assoc, List.drop_left' (by rfl : l.length = l.length),
        ← hin, List.take_left' rfl]
    · exact ih j (by simpa [RecordDatum.capCount] using hj) U hU

end RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd} {h : R.Reg → L.K}

/-- **The atom reached among the atoms below `h`** along a word from which an atom is reached. -/
theorem exists_trmBelow_of_trm (hclose : ClosedBelow W rd h) {i : AtomsBelow W h} {U : List (Fin V.pieces)}
    {k : W.Atom} (hk : W.trm rd i.1 U = some k) :
    ∃ k' : AtomsBelow W h, trmBelow hclose i U = some k' ∧ k'.1 = k := by
  have hv := trmBelow_val hclose i U
  rw [hk] at hv
  obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨k', hk', rfl⟩

/-- **Two paths reaching one atom with the same transport have the same inverse transport** on the states at the
start (`AtomTransport`). -/
theorem transportPathInv_eq_of_transportPath (hL : WindowLawsFused W V Ch h) {e k : W.Atom}
    {L₁ L₂ : List (Fin V.pieces)} (h₁ : W.trm rd e L₁ = some k) (h₂ : W.trm rd e L₂ = some k)
    (hag : ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
      W.transportPath Ch L₁ f = W.transportPath Ch L₂ f)
    {U : List W.T} {g : R.OMap [] (W.wword U)} (hg : W.NeutralAt e (U := []) g) :
    W.transportPathInv Ch L₁ (U := []) g = W.transportPathInv Ch L₂ (U := []) g := by
  have hy := neutralAt_transportPathInv_fused hL h₂ hg
  have e1 : W.transportPath Ch L₁ (U := []) (W.transportPathInv Ch L₂ (U := []) g) = g :=
    (hag hy.1 hy.2).trans (hL.hT.transport_inv h₂ hg)
  calc W.transportPathInv Ch L₁ (U := []) g
      = W.transportPathInv Ch L₁ (U := []) (W.transportPath Ch L₁ (U := []) (W.transportPathInv Ch L₂ (U := []) g)) :=
        (congrArg (W.transportPathInv Ch L₁ (U := [])) e1).symm
    _ = W.transportPathInv Ch L₂ (U := []) g := hL.hT.inv_transport h₁ hy

/-! ### The window states from the prefix induction -/

/-- **The window states at an atom below `h` from the prefix induction** (Section 15): for a cap system
of letter caps after a flat tree state read on every letter, before the `j`-th cap at an atom `e` where the prefix does
not vanish, let the atom `k` be reached along the original prefix `left` before the window. Run the prefix invariant
in the reading `y ↦ ρ_k(τ_left⁻¹ y)` at `e`: the tree state read at `k` after the inverse transport as the density of
the transported tree blocks (`hdata`, the reading at the reached atom), and every cap printed at `e` by a stored
block transported along `left` by the automaton (`capChainPrints_transport`). The surviving word before the window
reaches `k` with the same transport (`prefixAgree_capChain`, the cap deletions), so the window witness at `k`
(`VerShared.capWindowStatesAt_of_surviving`) reads the window density of the printed pair at `e` transported
to `k` (`VerShared.windowPairSel`). -/
theorem capWindowStatesAt_prefix (hL : WindowLawsFused W V Ch h)
    (ρ : ∀ i : AtomsBelow W h, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws)
    {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
    {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}
    (T : W.StoredTable CL X Ch V.spin par ρT bound F) (hρT : ∀ e, F e → (ρT e).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    (hFb : ∀ i : AtomsBelow W h, F i.1)
    (hρop : ∀ (i : AtomsBelow W h) (U : List (Fin V.pieces)) (x : R.OMap [] (W.wword (U.map Ch.ty))),
      (ρT i.1).op U x = (ρ i).op U x)
    (hA : W.CarriesActual CL X Ch) (hTS : W.TransportStateLaws Ch) (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (hsites : ∀ b, V.blockSites (ι b) = T.fitSites b) (hcoeff : ∀ b, V.blockCoeff (ι b) = T.fitCoeff b)
    (hp : R.PivotalBends')
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hT8 : TransportFacts Ch) (hw3 : W3Facts Ch) {z : R.Reg → L.K} (hrf : ReadingFacts Ch z)
    (hzC : R.IsCentral z) (hzs : R.star z = z) (hzz : R.prod z z = z)
    (hez : ∀ e : AtomsBelow W h, R.prod e.1.1 z = e.1.1)
    (left : (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin V.pieces))
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin V.pieces))
    (dom : ∀ {w : List (Fin R.letters)}, Expr R.signature [] w → Expr R.signature w [] → Prop)
    (Q : Fin R.signature.coupons → Prop) (Jx Jcx : AtomsBelow W h → V.InputIdxFn)
    {pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces}
    (hdom : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), dom t c →
      R.CapsUse Q c → R.CapsUse R.IsLetterCap c ∧ ∀ ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t),
        sel (Bend.readAll t) ℓ = treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ)
    (hfix : V.TreeCutFixed pa rd z dom)
    (hleft : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w [])
      (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ),
      left (Expr.comp (Bend.readAll t) c) ℓ j =
        (sel (Bend.readAll t) ℓ.2.1).take ((capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j).headD 0))
    (hdata : ∀ (e : AtomsBelow W h) {w : List (Fin R.letters)} (t : Expr R.signature [] w)
      (c : Expr R.signature w []), dom t c → ∀ (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c),
      R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
        R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart e.1.1 s) (j + 1)) →
        ∃ (hU₀ : (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map V.base = w)
          (x₀ : R.OMap [] (W.wword ((treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map
            Ch.ty))) (c₀ : L.K),
          W.NeutralAt e.1 (U := []) x₀ ∧ (∃ r : ℝ, 0 < r ∧ L.complexEmbedding c₀ = r) ∧
          ocut R e.1.1 (ocast R hU₀.symm hU₀.symm (ocomp laws (Record.termOf R laws (Bend.readAll t) ℓ.2.1)
              (oadj laws (Record.termOf R laws (Bend.readAll t) ℓ.2.1)))) =
            c₀ • ocut R e.1.1
              (W.act Ch (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1) x₀) ∧
          (∀ (k : AtomsBelow W h) (Lp : List (Fin V.pieces)), W.trm rd e.1 Lp = some k.1 →
            (ρ k).op _ (W.transportPathInv Ch Lp (U := []) x₀) = Matrix.vecMulVec
              (V.blockVec (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
                (productValueC V.blockCoeff ((treeBlockListP R.slotAct
                  (fun n _ => Jx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n)
                  (Bend.readAll t) ℓ.2.1).map (Prod.map (blockPath (V.blockStepOf T ι) Lp) id)))
                [] (List.range w.length) (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1))
              (Star.star (V.blockVec (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
                (productValueC V.blockCoeff ((treeBlockListP R.slotAct
                  (fun n _ => Jx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n)
                  (Bend.readAll t) ℓ.2.1).map (Prod.map (blockPath (V.blockStepOf T ι) Lp) id)))
                [] (List.range w.length) (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1)))) ∧
          CapChainData V rd e.1 c ℓ.2.2 (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1) j ∧
          (∀ U : List (Fin V.pieces), (R.capRemainPos c ℓ.2.2 (List.range w.length) j).map
              (fun q => (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1)[q]?) = U.map some →
            W.trm rd e.1 U ≠ none) ∧
          CapChainPrints Ch e.1 (ρT e.1).op
            (fun i => Jcx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ i) c ℓ.2.2
            (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1) j ∧
          ∀ i < j, ∃ b₀ : Fin T.count,
            Jcx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ i =
              ι (Fin.castAdd (Fintype.card (BoundedWord V.pieces bound)) b₀) ∧ T.member b₀ = e.1)
    (e : AtomsBelow W h) :
    V.CapWindowStatesAt (windowReadingFused W V Ch h hL ρ hρ) left sel dom
      (V.windowPairSel sel Jx Jcx (V.blockStepOf T ι)) Q e := by
  refine V.capWindowStatesAt_of_surviving (windowReadingFused W V Ch h hL ρ hρ) hL.snake hL.hb left sel dom _ Q e ?_
  intro w t c hdomtc ht hc hnat hQc ℓ j hj htop hlast hnz
  obtain ⟨hcapL, hselEq⟩ := hdom t c hdomtc hQc
  obtain ⟨hU₀, x₀, c₀, hx₀, hc₀, hD₀, htreeT, hcd, hliveU, hprints, hstored⟩ :=
    hdata e t c hdomtc ht hc hnat hQc ℓ j hj htop hlast hnz
  obtain ⟨s, hs⟩ := hnz
  obtain ⟨htm, hones⟩ := RecordDatum.layersOne_of_spineNZ hc hnat (Bend.readAll t) ℓ j htop hlast _ hs
  have hsel : sel (Bend.readAll t) ℓ.2.1 = treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1 :=
    hselEq ℓ.2.1
  -- the surviving word after `j` caps and the agreement of the prefixes
  have hlenU₀ : (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).length = w.length := by
    have h' := congrArg List.length hU₀
    rwa [List.length_map] at h'
  have horig₀ : (List.range w.length).map
      (fun q => (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1)[q]?) =
      (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map some := by
    rw [← hlenU₀]
    exact map_getElem?_range _
  have hag₀ : PrefixAgree Ch e.1 (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1)
      (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1) (List.range w.length) := by
    rw [← hlenU₀]
    exact prefixAgree_range e.1 _
  obtain ⟨Uc, hUc, horigc, hagree⟩ := prefixAgree_capChain hL.hW hL.hR hL.hrb hL.hri hT8
    (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1) hcapL ℓ.2.2 j
    (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1) (List.range w.length) hU₀ horig₀ hag₀ hcd
  obtain ⟨hroom, hwinL⟩ := R.window_spinePrefix V.base hcapL j hj Uc hUc
  have hlenc : (R.capRemainPos c ℓ.2.2 (List.range w.length) j).length = Uc.length := by
    have h' := congrArg List.length horigc
    rwa [List.length_map, List.length_map] at h'
  have hlj : R.capLayerLeft c j < (R.capRemainPos c ℓ.2.2 (List.range w.length) j).length := by omega
  obtain ⟨hagL, hagT⟩ := hagree (R.capLayerLeft c j) hlj
  -- the left word is the original prefix before the window
  have hleftEq : left (Expr.comp (Bend.readAll t) c) ℓ j =
      (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).take
        (R.capRemainPos c ℓ.2.2 (List.range w.length) j)[R.capLayerLeft c j] := by
    rw [hleft, hsel, R.capWindowPos_comp_eq (Bend.readAll t) hcapL ℓ hj]
    congr 1
    rw [List.headD_eq_head?_getD, List.head?_take, List.head?_drop]
    simp [List.getElem?_eq_getElem hlj]
  -- the atom reached along the surviving prefix and the left word
  obtain ⟨k, hkLs⟩ : ∃ k, W.trm rd e.1 (Uc.take (R.capLayerLeft c j)) = some k := by
    have hl := hliveU Uc horigc
    rw [← List.take_append_drop (R.capLayerLeft c j) Uc, trm_append_bind] at hl
    cases h1 : W.trm rd e.1 (Uc.take (R.capLayerLeft c j)) with
    | none => rw [h1] at hl; exact absurd rfl hl
    | some k => exact ⟨k, rfl⟩
  have hekLeft : W.trm rd e.1 (left (Expr.comp (Bend.readAll t) c) ℓ j) = some k := by
    rw [hleftEq, hagL]
    exact hkLs
  obtain ⟨kB, hkB, rfl⟩ := exists_trmBelow_of_trm hL.hclose hekLeft
  -- the transported reading at `e`
  have hopk : PrefixReading Ch kB.1 (ρ kB).op :=
    ⟨fun Lw M Rw _ _ hy hx => AtomReading.op_midTraceP hL.hW (hρ kB) Lw M Rw hy hx,
      fun U _ hx => AtomReading.op_even (hρ kB) U hx⟩
  have hop' := prefixReading_transportPathInv hL hekLeft hopk
  -- the transported tree and the transported caps
  have hread₀' := htreeT kB _ hekLeft
  have hprintsT := capChainPrints_transport hL.hW hL.hR hL.hrb hL.hri hL.hra hT8 hw3 hL.hT
    T hρT hA hTS ι hsites hcoeff hFa (hFb e) (left (Expr.comp (Bend.readAll t) c) ℓ j) hekLeft hcapL _ ℓ.2.2 _ j
    hstored hprints
  have hopEq : (fun (U : List (Fin V.pieces)) (y : R.OMap [] (W.wword (U.map Ch.ty))) => (ρT kB.1).op U
      (W.transportPathInv Ch (left (Expr.comp (Bend.readAll t) c) ℓ j) (U := []) y)) =
      fun (U : List (Fin V.pieces)) (y : R.OMap [] (W.wword (U.map Ch.ty))) =>
        (ρ kB).op U (W.transportPathInv Ch (left (Expr.comp (Bend.readAll t) c) ℓ j) (U := []) y) :=
    funext fun U => funext fun _ => hρop kB U _
  rw [hopEq] at hprintsT
  have hchain' := capChainAt_of_prints Ch e.1 _ hcapL _ ℓ.2.2 _ j hcd hprintsT
  -- the prefix invariant in the transported reading
  obtain ⟨U, hU, hinv⟩ := capPrefixInv_record hL.hW hL.hC hL.hR hL.hrb hL.hri hL.hra
    hL.snake hL.hb hp hlsupp hT8 hw3 hrf hzC hzs hzz (hez e) hop' hcapL hnat ℓ htop htm j hones _ _ hU₀ x₀ c₀ hx₀
    hc₀ hD₀ hread₀' _ hchain' (hfix t c hdomtc ℓ hU₀)
  -- its surviving word is that of the chain
  have hUUc : U = Uc := List.map_injective_iff.mpr (Option.some_injective _) (hinv.2.1.symm.trans horigc)
  subst hUUc
  -- the window pieces
  have hMeq : V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j =
      (U.drop (R.capLayerLeft c j)).take 2 := by
    unfold VerShared.capWindowPiecesOf
    rw [R.capWindowPos_comp_eq (Bend.readAll t) hcapL ℓ hj, hsel]
    exact filterMap_window _ _ U horigc _ 2
  have hY : (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j).map V.base =
      layerWinW (R.spineNode (Expr.comp (Bend.readAll t) c) (j + 1)).2 := by
    rw [hMeq]
    exact hwinL
  have hM2 : (V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j).length = 2 := by
    rw [hMeq, List.length_take, List.length_drop]
    omega
  obtain ⟨Ls, Rw, hdec, hLs⟩ : ∃ Ls Rw : List (Fin V.pieces),
      U = Ls ++ V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j ++ Rw ∧
        Ls.length = R.capLayerLeft c j :=
    ⟨U.take (R.capLayerLeft c j), U.drop (R.capLayerLeft c j + 2),
      by rw [hMeq, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop],
      by rw [List.length_take]; omega⟩
  -- the surviving prefix reaches the atom of the left word, with the same transport
  have h' : U.take (R.capLayerLeft c j) = Ls := by
    rw [hdec, List.append_assoc, List.take_left' hLs]
  have hkLs' : W.trm rd e.1 Ls = some kB.1 := by
    rw [← h']
    exact hkLs
  have hagLs : ∀ {U' U'' : List W.T} {f : R.OMap (W.wword U') (W.wword U'')}, W.NeutralMap f →
      ocut R kB.1.1 f = f → W.transportPath Ch Ls f =
        W.transportPath Ch (left (Expr.comp (Bend.readAll t) c) ℓ j) f := by
    intro U' U'' f hf hfk
    rw [hleftEq, ← h']
    exact (hagT hkLs hf hfk).symm
  have hliveU' := hliveU U horigc
  subst hdec
  obtain ⟨hnest, horigP, x, cc, hx, hcc, hD, hω⟩ := omega_transportPathInv_of_capPrefixInv (ρ kB) hinv
  -- the printed pair at `e`, transported to `kB`
  have hpair : V.windowPairSel (Atom := (windowReadingFused W V Ch h hL ρ hρ).Atom) sel Jx Jcx (V.blockStepOf T ι)
      e kB (left (Expr.comp (Bend.readAll t) c) ℓ j) (Expr.comp (Bend.readAll t) c) ℓ j =
      (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1,
        ((treeBlockListP R.slotAct
            (fun n _ => Jx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n)
            (Bend.readAll t) ℓ.2.1).map
          (Prod.map (blockPath (V.blockStepOf T ι) (left (Expr.comp (Bend.readAll t) c) ℓ j)) id),
          ((capVertices c ℓ.2.2 (List.range w.length)).take j).mapIdx fun i y =>
            (blockPath (V.blockStepOf T ι) (left (Expr.comp (Bend.readAll t) c) ℓ j)
              (Jcx e ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ i), y.positions))) := by
    unfold VerShared.windowPairSel
    rw [V.selPrefixRaw_comp sel (Jx e) (Jcx e) ht hc ℓ j]
    simp only [transportRaw]
    rw [hsel, capBlockListTwP_take_map _ _ hc ℓ.2.2 j]
  have htrInv : W.transportPathInv Ch Ls (U := []) x =
      W.transportPathInv Ch (left (Expr.comp (Bend.readAll t) c) ℓ j) (U := []) x :=
    transportPathInv_eq_of_transportPath hL hkLs' hekLeft hagLs hx
  refine ⟨Ls, Rw, kB, hY, x, cc, R.capRemainPos c ℓ.2.2 (List.range w.length) j, hkB, ?_, ?_, hx, hcc, ?_, ?_, ?_,
    ?_, ?_⟩
  · obtain ⟨k', hk', hk'1⟩ := exists_trmBelow_of_trm hL.hclose hkLs'
    exact hk'.trans (congrArg some (Subtype.ext hk'1))
  · intro hnone
    have hv := trmBelow_val hL.hclose e
      (Ls ++ V.capWindowPiecesOf (sel (Bend.readAll t) ℓ.2.1) (Expr.comp (Bend.readAll t) c) ℓ j ++ Rw)
    change trmBelow hL.hclose e _ = none at hnone
    rw [hnone] at hv
    exact hliveU' hv.symm
  · exact spineWin_eq_capsAround_act (Bend.readAll t) hcapL ℓ hj htop e.1.2.2.1 e.1.2.2.2.1 Ls _ Rw hU hLs hM2 hY
      cc x hD
  · rw [hpair]
    exact hnest
  · rw [hpair]
    exact horigP
  · rw [R.capWindowPos_comp_eq (Bend.readAll t) hcapL ℓ hj, hLs, hM2]
  · rw [hpair]
    show (ρ kB).omega [] _ (cplx (W.transportPathInv Ch Ls (U := []) x)) = _
    rw [htrInv]
    exact hω

end RecordDatum.WholeLifts

/-! ### The data of the caps from a nonzero spine -/

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {h : R.Reg → L.K}

/-- A recast of a nonzero opened map is nonzero. -/
theorem ocast_ne_zero_of_ne {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    (hf : f ≠ 0) : ocast R hu hv f ≠ 0 := by
  subst hu hv
  exact hf

/-- **A central cut surviving a composite with a bimodule map survives the inner map** (`g (z f) = z (g f)`). -/
theorem ocut_ne_zero_of_ocomp {u v w : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    {g : R.OMap v w} {f : R.OMap u v} (hg : R.LeftLinear g) (hg' : R.LeftComm laws g)
    (hgf : ocut R z (ocomp laws g f) ≠ 0) : ocut R z f ≠ 0 := by
  intro h0
  apply hgf
  rw [← ocomp_ocut_right laws hz g f hg hg', h0, ocomp_zero_right]

/-- **A state fixed by the readers of a word and surviving the cut by an atom below `h` lives along the word** (the
readers of a word along which the path of the atom dies vanish at the atom). -/
theorem trm_ne_none_of_ocut (hrb : ∀ a, R.OBimod laws (rd a)) (hclose : ClosedBelow W rd h)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd a) ≠ 0 →
      W.reach rd a e ≠ none)
    {e : W.Atom} (heh : R.prod e.1 h = e.1) (U : List (Fin V.pieces)) {S : R.OMap [] (U.map V.base)}
    (hS : ocomp laws (readerWord laws rd U) S = S) (h0 : ocut R e.1 S ≠ 0) : W.trm rd e U ≠ none := by
  intro hnone
  apply h0
  rw [← hS, ocut_ocomp, ocut_readerWord_of_trm_none_below hrb hclose hreach e heh U hnone, ocomp_zero_left]

/-- **The cap state cut at the atom before the cap is its cut at the atom after it** (`k Y_M = Y_M k'`, and a bimodule
state is balanced). -/
theorem ocut_capState_trm (hrb : ∀ a, R.OBimod laws (rd a)) {k k' : W.Atom} (b a : Fin V.pieces)
    (hba : V.base a = R.dual (V.base b)) (hk : W.trm rd k [b, a] = some k') :
    ocut R k.1 (capState laws rd b a hba) = ocut R k'.1 (capState laws rd b a hba) := by
  have e1 : ocut R k.1 (capState laws rd b a hba) = rcut laws k'.1 (capState laws rd b a hba) := by
    unfold capState
    rw [ocut_ocomp, W.trm_some rd k [b, a] k' hk, rcut_ocomp k'.2.1.1 _ _ (obimod_capCup b a hba)]
  rw [e1, rcut_eq_ocut_of_state k'.2.1.1 (obimod_capState hrb b a hba)]

/-- **The cap state vanishes at an atom from which the cap does not return** (distinct atoms are orthogonal). -/
theorem ocut_capState_eq_zero (hrb : ∀ a, R.OBimod laws (rd a)) {k k' : W.Atom} (b a : Fin V.pieces)
    (hba : V.base a = R.dual (V.base b)) (hk : W.trm rd k [b, a] = some k') (hne : ¬k' = k) :
    ocut R k.1 (capState laws rd b a hba) = 0 := by
  have horth : R.prod k.1 k'.1 = 0 :=
    (W.atom_orth k.2 k'.2).resolve_left fun h' => hne (Subtype.ext h'.symm)
  rw [← k.2.2.2.1, ← ocut_ocut laws, ocut_capState_trm hrb b a hba hk, ocut_ocut laws, horth]
  ext p q
  simp [ocut, leftMul_zero]

/-- **The cut of the physical cap at an atom** whose path along the pieces before the cap reaches `k` is the physical
cap with the cap state cut at `k` (`e Y_L = Y_L k`). -/
theorem ocut_capJ (hrb : ∀ a, R.OBimod laws (rd a)) {e k : W.Atom} (b a : Fin V.pieces)
    (hba : V.base a = R.dual (V.base b)) (Lw Rw : List (Fin V.pieces)) (hek : W.trm rd e Lw = some k) :
    ocut R e.1 (capJ laws rd b a hba Lw Rw) = ocast R (by simp) (by simp)
      (otensor laws (otensor laws (readerWord laws rd Lw) (ocut R k.1 (capState laws rd b a hba)))
        (readerWord laws rd Rw)) := by
  unfold capJ
  rw [ocut_ocast, ← otensor_ocut_left laws e.2.1.1, ← otensor_ocut_left laws e.2.1.1,
    W.trm_some rd e Lw k hek, otensor_rcut_left laws k.2.1.1 _ _ (obimod_capState hrb b a hba).1]

/-- **The adjoint of the physical cap vanishes at an atom** when the cap state vanishes at the atom reached along the
pieces before the cap. -/
theorem ocut_oadj_capJ_eq_zero (hrb : ∀ a, R.OBimod laws (rd a)) {e k : W.Atom} (b a : Fin V.pieces)
    (hba : V.base a = R.dual (V.base b)) (Lw Rw : List (Fin V.pieces)) (hek : W.trm rd e Lw = some k)
    (h0 : ocut R k.1 (capState laws rd b a hba) = 0) :
    ocut R e.1 (oadj laws (capJ laws rd b a hba Lw Rw)) = 0 := by
  have hJ : R.OBimod laws (capJ laws rd b a hba Lw Rw) :=
    obimod_ocast _ _ (obimod_otensor (obimod_otensor (obimod_readerWord_of laws hrb Lw)
      (obimod_capState hrb b a hba)) (obimod_readerWord_of laws hrb Rw))
  have e1 : ocut R e.1 (oadj laws (capJ laws rd b a hba Lw Rw)) =
      oadj laws (ocut R e.1 (capJ laws rd b a hba Lw Rw)) := by
    rw [oadj_ocut laws e.2.1.1 _ hJ.2.1, e.2.2.1]
  rw [e1, ocut_capJ hrb b a hba Lw Rw hek, h0, otensor_zero_right, otensor_zero_left, ocast_zero, oadj_zero]

/-- **The data of a genuine cap at an atom below `h` from the nonvanishing of the state after it** (Section 15): for a
state `S` fixed by the readers of `Lw ++ [b, a] ++ Rw` whose contraction by the physical cap survives the cut by the
atom `e`, the word is live from `e`, the cap returns to the atom `k` reached along `Lw` (else the cap state vanishes at
`k`, the atoms before and after the cap being orthogonal), the cap state survives at `k` with a positive Gram, and the
word without the cap is live. -/
theorem capStepData_of_ocut (hW : W.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hsplit : W.Split) (hclose : ClosedBelow W rd h)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd a) ≠ 0 →
      W.reach rd a e ≠ none)
    {e : W.Atom} (heh : R.prod e.1 h = e.1) (Lw Rw : List (Fin V.pieces)) (b a : Fin V.pieces)
    (hba : V.base a = R.dual (V.base b)) (S : R.OMap [] ((Lw ++ [b, a] ++ Rw).map V.base))
    (hS : ocomp laws (readerWord laws rd (Lw ++ [b, a] ++ Rw)) S = S)
    (h1 : ocut R e.1 (ocomp laws (oadj laws (capJ laws rd b a hba Lw Rw)) S) ≠ 0) :
    CapStepData V rd e Lw Rw b a := by
  have hJ : R.OBimod laws (capJ laws rd b a hba Lw Rw) :=
    obimod_ocast _ _ (obimod_otensor (obimod_otensor (obimod_readerWord_of laws hrb Lw)
      (obimod_capState hrb b a hba)) (obimod_readerWord_of laws hrb Rw))
  have hJa := obimod_oadj laws hJ
  have h0 : ocut R e.1 S ≠ 0 := ocut_ne_zero_of_ocomp e.2.1.1 hJa.1 hJa.2.1 h1
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp (trm_ne_none_of_ocut hrb hclose hreach heh _ hS h0)
  have hf' := hf
  rw [trm_append, trm_append] at hf'
  cases hek : W.trm rd e Lw with
  | none => simp [hek] at hf'
  | some k =>
    rw [hek, Option.bind_some] at hf'
    cases hret : W.trm rd k [b, a] with
    | none => simp [hret] at hf'
    | some k' =>
      rw [hret, Option.bind_some] at hf'
      have hkk : k' = k := by
        by_contra hne
        apply h1
        rw [ocut_ocomp, ocut_oadj_capJ_eq_zero hrb b a hba Lw Rw hek (ocut_capState_eq_zero hrb b a hba hret hne),
          ocomp_zero_left]
      subst hkk
      have hσ : ocut R k'.1 (capState laws rd b a hba) ≠ 0 := by
        intro hσ0
        apply h1
        rw [ocut_ocomp, ocut_oadj_capJ_eq_zero hrb b a hba Lw Rw hek hσ0, ocomp_zero_left]
      obtain ⟨a₀, hgram, hpos⟩ := exists_capState_gram_pos hW hRd hrb hsplit b a hba k' hσ
      refine ⟨hba, k', f, f, a₀, hek, hret, hf, ?_, hpos, hgram⟩
      rw [trm_append, hek, Option.bind_some]
      exact hf'

/-- **The surviving word of a nonzero prefix is live**: a state fixed by the readers of `U`, followed by the prefix of
a chain of top label `1` and surviving the cut by an atom below `h`, lives along `U`. -/
theorem trm_ne_none_of_prefix (hrb : ∀ a, R.OBimod laws (rd a)) (hclose : ClosedBelow W rd h)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd a) ≠ 0 →
      W.reach rd a e ≠ none)
    {e : W.Atom} (heh : R.prod e.1 h = e.1) {u : List (Fin R.letters)} (c : Expr R.signature u [])
    (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ) (htop : R.topLabel c ℓ = 1) (U : List (Fin V.pieces))
    (hU : U.map V.base = u) (T : R.OMap [] u)
    (hTfix : ocomp laws (readerWord laws rd U) (ocast R rfl hU.symm T) = ocast R rfl hU.symm T)
    (hnz : ocut R e.1 (ocomp laws (Record.termOf R laws (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ n)) T) ≠ 0) :
    W.trm rd e U ≠ none := by
  have htop' : R.topLabel (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ n) = 1 := by
    rw [R.topLabel_spinePrefix]
    exact htop
  have hT0 := ocut_ne_zero_of_ocomp e.2.1.1 (R.term_leftLinear laws _ _)
    (VerificationData.leftComm_termOf_one _ _ htop') hnz
  refine trm_ne_none_of_ocut hrb hclose hreach heh U hTfix ?_
  rw [ocut_ocast]
  exact ocast_ne_zero_of_ne _ _ hT0

/-- **The data of the caps along a nonzero prefix** (Section 15): a left-linear state `T` on the current word `U`,
fixed by its readers, followed by the prefix of depth `n` of a natural cap system of letter caps whose first `n`
layers carry the labels `1`, surviving the cut by an atom `e` below `h`: the first `n` caps have their data at `e`, and
the word surviving them is live from `e`. -/
theorem capChainData_of_prefix (hW : W.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
    (hp : R.PivotalBends') (hsplit : W.Split) (hclose : ClosedBelow W rd h)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd a) ≠ 0 →
      W.reach rd a e ≠ none)
    {e : W.Atom} (heh : R.prod e.1 h = e.1) (U₀ : List (Fin V.pieces)) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c → R.CapsNatural laws c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ), R.LayersOne c ℓ n →
      ∀ (U : List (Fin V.pieces)) (hU : U.map V.base = u) (T : R.OMap [] u), R.LeftLinear T →
        ocomp laws (readerWord laws rd U) (ocast R rfl hU.symm T) = ocast R rfl hU.symm T →
      ∀ orig : List ℕ, orig.map (fun q => U₀[q]?) = U.map some →
        ocut R e.1 (ocomp laws (Record.termOf R laws (R.spinePrefix c n).2 (R.spinePrefixLabels c ℓ n)) T) ≠ 0 →
        CapChainData V rd e c ℓ U n ∧ ∀ U' : List (Fin V.pieces),
          (R.capRemainPos c ℓ orig n).map (fun q => U₀[q]?) = U'.map some → W.trm rd e U' ≠ none := by
  intro u c hcap
  induction hcap with
  | done =>
    intro _ ℓ n hones U hU T _ hTfix orig horig hnz
    have htop : R.topLabel (Expr.id [] : Expr R.signature [] []) ℓ = 1 := by cases n <;> exact hones
    refine ⟨trivial, fun U' hU' => ?_⟩
    have hUU : U' = U := List.map_injective_iff.mpr (Option.some_injective _) (hU'.symm.trans horig)
    subst hUU
    exact trm_ne_none_of_prefix hrb hclose hreach heh _ ℓ n htop U' hU T hTfix hnz
  | @cap l r k hk rest hPk hrestU ih =>
    intro hnat ℓ n hones U hU T hTl hTfix orig horig hnz
    cases n with
    | zero =>
      have htop : R.topLabel (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) ℓ = 1 := hones
      refine ⟨trivial, fun U' hU' => ?_⟩
      have hUU : U' = U := List.map_injective_iff.mpr (Option.some_injective _) (hU'.symm.trans horig)
      subst hUU
      exact trm_ne_none_of_prefix hrb hclose hreach heh _ ℓ 0 htop U' hU T hTfix hnz
    | succ m =>
      obtain ⟨h0, h1, h2, h3, h4, h5, hones'⟩ := hones
      obtain ⟨⟨-, hXn⟩, hnat'⟩ := hnat
      have hin : R.signature.input k = [R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] :=
        signature_cap_input k (not_lt_coupons_of_isLetterCap hPk) (not_lt_cups_of_isLetterCap hPk)
      have hlen2 : (R.signature.input k).length = 2 := by rw [hin]; rfl
      -- the pieces of the cap
      have hlenU : U.length = l.length + 2 + r.length := by
        have h' := congrArg List.length hU
        simp only [List.length_map, List.length_append, hlen2] at h'
        omega
      obtain ⟨Lw, b, a, Rw, rfl, hlen⟩ : ∃ (Lw : List (Fin V.pieces)) (b a : Fin V.pieces)
          (Rw : List (Fin V.pieces)), U = Lw ++ [b, a] ++ Rw ∧ Lw.length = l.length := by
        have hdl : (U.drop l.length).length = 2 + r.length := by
          rw [List.length_drop]
          omega
        rcases hD : U.drop l.length with _ | ⟨b, _ | ⟨a, Rw⟩⟩
        · rw [hD, List.length_nil] at hdl
          omega
        · rw [hD, List.length_cons, List.length_nil] at hdl
          omega
        · refine ⟨U.take l.length, b, a, Rw, ?_, ?_⟩
          · calc U = U.take l.length ++ U.drop l.length := (List.take_append_drop _ _).symm
              _ = U.take l.length ++ [b, a] ++ Rw := by rw [hD]; simp
          · rw [List.length_take]
            omega
      have hU' : Lw.map V.base ++ ([b, a].map V.base ++ Rw.map V.base) = l ++ (R.signature.input k ++ r) := by
        simpa only [List.map_append, List.append_assoc] using hU
      obtain ⟨hl, hU''⟩ := List.append_inj hU' (by rw [List.length_map, hlen])
      obtain ⟨hm, hr⟩ := List.append_inj hU'' (by rw [hlen2]; rfl)
      have hxa : V.base a = R.capLetterOf k hPk := by
        have h' := congrArg (fun z : List (Fin R.letters) => z[1]?) (hm.trans hin)
        simpa using h'
      have hxb : V.base b = R.dual (R.capLetterOf k hPk) := by
        have h' := congrArg (fun z : List (Fin R.letters) => z[0]?) (hm.trans hin)
        simpa using h'
      have hba : V.base a = R.dual (V.base b) := by rw [hxa, hxb, hp.1]
      have hv : (Lw ++ Rw).map V.base = l ++ [] ++ r := by rw [List.map_append, hl, hr, List.append_nil]
      have hκ : HEq (Record.termOf R laws (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])
          ℓ.2.1.2.1.2.2) (ocap laws (V.base a)) := by
        rw [hxa]
        exact termOf_letterCap_heq k hPk hk hXn _ h4
      have hT1l : R.LeftLinear (ocomp laws (midOp laws l (Record.termOf R laws
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2) r) T) :=
        R.leftLinear_compNode laws (leftLinear_otensor laws _ _) T
      have hT1fix := readerWord_capJ_adj_link hrb hri hra hp b a hba Lw Rw _ hκ hl hr hm hU hv T hTfix
      have hdens : ocomp laws (Record.termOf R laws (R.spinePrefix (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
            (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) (m + 1)).2
          (R.spinePrefixLabels (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
            (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) ℓ (m + 1))) T =
          ocomp laws (Record.termOf R laws (R.spinePrefix rest m).2 (R.spinePrefixLabels rest ℓ.2.2 m))
            (ocomp laws (midOp laws l (Record.termOf R laws
              (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2) r) T) := by
        rw [ocomp_assoc]
        exact congrArg (fun F => ocomp laws F T)
          (R.termOf_capPrefix_succ laws (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) rest m ℓ
            h0 h1 h2 h3 h4 h5 (topLabel_of_layersOne hrestU.is_cap_system ℓ.2.2 m hones'))
      have hnz' : ocut R e.1 (ocomp laws (Record.termOf R laws (R.spinePrefix rest m).2
          (R.spinePrefixLabels rest ℓ.2.2 m)) (ocomp laws (midOp laws l (Record.termOf R laws
            (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2) r) T)) ≠ 0 := by
        rw [← hdens]
        exact hnz
      obtain ⟨-, horig'⟩ := map_getElem?_split U₀ orig Lw [b, a] Rw horig
      obtain ⟨hdata', hlive'⟩ := ih hnat' ℓ.2.2 m hones' (Lw ++ Rw) hv _ hT1l hT1fix _ horig' hnz'
      -- the state after the cap survives the cut, so the cap has its data at `e`
      have htopR : R.topLabel (R.spinePrefix rest m).2 (R.spinePrefixLabels rest ℓ.2.2 m) = 1 := by
        rw [R.topLabel_spinePrefix]
        exact topLabel_of_layersOne hrestU.is_cap_system ℓ.2.2 m hones'
      have hT1 := ocut_ne_zero_of_ocomp e.2.1.1 (R.term_leftLinear laws _ _)
        (VerificationData.leftComm_termOf_one _ _ htopR) hnz'
      have hstep : CapStepData V rd e Lw Rw b a := by
        refine capStepData_of_ocut hW hRd hrb hsplit hclose hreach heh Lw Rw b a hba (ocast R rfl hU.symm T) hTfix ?_
        rw [capJ_adj_link_letterCap hrb hra hp b a hba Lw Rw k hPk hk hXn _ h4 hl hr hm hU hv T hTfix, ocut_ocast]
        exact ocast_ne_zero_of_ne _ _ hT1
      have e1 : R.capRemainPos (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) ℓ orig (m + 1) =
          R.capRemainPos rest ℓ.2.2 (orig.take Lw.length ++ orig.drop (Lw.length + 2)) m := by
        show R.capRemainPos rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (R.signature.input k).length)) m = _
        rw [hlen2, hlen]
      refine ⟨⟨Lw, Rw, b, a, rfl, hlen, hstep, hdata'⟩, ?_⟩
      rw [e1]
      exact hlive'

/-- **A nonzero spine at a column of the cut by an atom keeps the prefix at the atom** (Section 15): for a natural
cap system after a flat tree state read on every letter, at labels with the root `1` and the last label `1`, when the
state of the spine at depth `j + 1` survives at a column of `L_e` for an atom `e`, the top label of the tree state and
the labels of the first `j` layers are `1`, and the prefix of depth `j`, after the tree state, survives the cut by `e`
(the spine is the value of the prefix). -/
theorem ocut_spinePrefix_ne_zero_of_spineNZ {e : W.Atom} {w : List (Fin R.letters)} {t : Expr R.signature [] w}
    {c : Expr R.signature w []} (hc : IsCapSystem c) (hnat : R.CapsNatural laws c)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ) (hj : j ≤ R.capCount c)
    (htop : R.topLabel _ ℓ = 1) (hlast : R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1)
    (hnz : ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart e.1 s) (j + 1)) :
    R.topLabel (Bend.readAll t) ℓ.2.1 = 1 ∧ R.LayersOne c ℓ.2.2 j ∧
      ocut R e.1 (ocomp laws (Record.termOf R laws (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ.2.2 j))
        (Record.termOf R laws (Bend.readAll t) ℓ.2.1)) ≠ 0 := by
  obtain ⟨s, hs⟩ := hnz
  obtain ⟨htm, hones⟩ := RecordDatum.layersOne_of_spineNZ hc hnat (Bend.readAll t) ℓ j htop hlast _ hs
  -- the spine is the value of the prefix
  have hk : j + 1 ≤ R.capCount (Expr.comp (Bend.readAll t) c) := by
    show j + 1 ≤ R.capCount c + 1
    omega
  have hd : R.depthLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 := depthLab_of_layersOne hc ℓ.2.2 j hones
  have hX := (R.spineNZ_iff_termX laws _ ℓ _ (j + 1) hk hd).mp hs
  have htopP : R.topLabel (R.spinePrefix (Expr.comp (Bend.readAll t) c) (j + 1)).2
      (R.spinePrefixLabels (Expr.comp (Bend.readAll t) c) ℓ (j + 1)) = 1 := by
    rw [R.topLabel_spinePrefix]
    exact htop
  -- the prefix survives the cut by `e`
  have hcut : ocut R e.1 (Record.termOf R laws (R.spinePrefix (Expr.comp (Bend.readAll t) c) (j + 1)).2
      (R.spinePrefixLabels (Expr.comp (Bend.readAll t) c) ℓ (j + 1))) ≠ 0 := by
    intro h0
    apply hX
    have hpass : atUnit (R.regAlgebra laws) (ocut R e.1 (Record.termOf R laws
        (R.spinePrefix (Expr.comp (Bend.readAll t) c) (j + 1)).2
        (R.spinePrefixLabels (Expr.comp (Bend.readAll t) c) ℓ (j + 1)))) =
        R.termX laws (R.spinePrefix (Expr.comp (Bend.readAll t) c) (j + 1)).2
          (R.spinePrefixLabels (Expr.comp (Bend.readAll t) c) ℓ (j + 1)) * R.cutMat e.1 := by
      rw [atUnit_ocut, cutMat_eq_kron]
      have h' := R.term_twistedLeft laws (R.spinePrefix (Expr.comp (Bend.readAll t) c) (j + 1)).2
        (R.spinePrefixLabels (Expr.comp (Bend.readAll t) c) ℓ (j + 1)) e.1
      rw [htopP, laws.slotAction_one, Matrix.one_mulVec, leftMulR_eq] at h'
      exact h'.symm
    have hz : R.termX laws (R.spinePrefix (Expr.comp (Bend.readAll t) c) (j + 1)).2
        (R.spinePrefixLabels (Expr.comp (Bend.readAll t) c) ℓ (j + 1)) * R.cutMat e.1 = 0 := by
      rw [← hpass, h0]
      ext p q
      simp [atUnit]
    exact (mul_cutMat_eq_zero_iff _ e.1).mp hz s
  -- the prefix after the tree state
  have hdens : Record.termOf R laws (R.spinePrefix (Expr.comp (Bend.readAll t) c) (j + 1)).2
      (R.spinePrefixLabels (Expr.comp (Bend.readAll t) c) ℓ (j + 1)) =
      ocomp laws (Record.termOf R laws (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ.2.2 j))
        (Record.termOf R laws (Bend.readAll t) ℓ.2.1) :=
    termOf_comp_of_top (Bend.readAll t) (R.spinePrefix c j).2 (ℓ.1, ℓ.2.1, R.spinePrefixLabels c ℓ.2.2 j) (by
      change R.topLabel (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ.2.2 j) *
        R.topLabel (Bend.readAll t) ℓ.2.1 = ℓ.1
      rw [R.topLabel_spinePrefix, topLabel_of_layersOne hc ℓ.2.2 j hones, htm, one_mul]
      exact htop.symm)
  rw [hdens] at hcut
  exact ⟨htm, hones, hcut⟩

/-- **A nonzero spine at a column of the cut by an atom gives the data of the caps at the atom** (Section 15): for a
natural cap system of letter caps after a flat tree state read on every letter, at labels with the root `1` and the
last label `1`, when the state of the spine at depth `j + 1` survives at a column of `L_e` for an atom `e` below `h`,
the prefix of depth `j` after the tree state survives the cut by `e` (`ocut_spinePrefix_ne_zero_of_spineNZ`), so the
first `j` caps have their data at `e` and the word surviving them is live from `e`. -/
theorem capChainData_of_spineNZ (hW : W.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
    (hp : R.PivotalBends') (hsplit : W.Split) (hclose : ClosedBelow W rd h)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd a) ≠ 0 →
      W.reach rd a e ≠ none)
    {e : W.Atom} (heh : R.prod e.1 h = e.1) {z : R.Reg → L.K} (hzC : R.IsCentral z) (hez : R.prod e.1 z = e.1)
    {w : List (Fin R.letters)} {t : Expr R.signature [] w} {c : Expr R.signature w []}
    (hcap : R.CapsUse R.IsLetterCap c)
    (hnat : R.CapsNatural laws c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ)
    (hj : j ≤ R.capCount c) (htop : R.topLabel _ ℓ = 1)
    (hlast : R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1)
    {pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces}
    (hU₀ : (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map V.base = w)
    (hfix₀ : ocomp laws (readerWord laws rd (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1))
        (ocast R rfl hU₀.symm (ocut R z (Record.termOf R laws (Bend.readAll t) ℓ.2.1))) =
      ocast R rfl hU₀.symm (ocut R z (Record.termOf R laws (Bend.readAll t) ℓ.2.1)))
    (hnz : ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart e.1 s) (j + 1)) :
    CapChainData V rd e c ℓ.2.2 (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1) j ∧
      ∀ U : List (Fin V.pieces), (R.capRemainPos c ℓ.2.2 (List.range w.length) j).map
          (fun q => (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1)[q]?) = U.map some →
        W.trm rd e U ≠ none := by
  obtain ⟨htm, hones, hcut⟩ := ocut_spinePrefix_ne_zero_of_spineNZ hcap.is_cap_system hnat ℓ j hj htop hlast hnz
  -- the tree state cut by `z` keeps the prefix at `e`, below `z`
  have hYt : R.Twisted laws 1
      (atUnit (R.regAlgebra laws) (Record.termOf R laws (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ.2.2 j))) := by
    have h' := R.twisted_termX laws (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ.2.2 j)
    rw [R.topLabel_spinePrefix, topLabel_of_layersOne hcap.is_cap_system ℓ.2.2 j hones] at h'
    exact h'
  have hcut' : ocut R e.1 (ocomp laws (Record.termOf R laws (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ.2.2 j))
      (ocut R z (Record.termOf R laws (Bend.readAll t) ℓ.2.1))) ≠ 0 := by
    rw [ocomp_ocut_twisted laws hzC (Record.termOf R laws (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ.2.2 j)) _
      (R.term_leftLinear laws _ _) hYt
      (by rw [laws.slotAction_one, Matrix.one_mulVec]), ocut_ocut laws, hez]
    exact hcut
  have hlen0 : (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).length = w.length := by
    have h' := congrArg List.length hU₀
    rwa [List.length_map] at h'
  have horig₀ : (List.range w.length).map
      (fun q => (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1)[q]?) =
      (treeSel R.slotAct (R.pieceOfTable pa) (Bend.readAll t) ℓ.2.1).map some := by
    rw [← hlen0]
    exact map_getElem?_range _
  exact capChainData_of_prefix hW hRd hrb hri hra hp hsplit hclose hreach heh _ hcap hnat ℓ.2.2 j hones _ hU₀
    (ocut R z (Record.termOf R laws (Bend.readAll t) ℓ.2.1)) (leftLinear_ocut laws hzC (R.term_leftLinear laws _ _))
    hfix₀ _ horig₀ hcut'

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
