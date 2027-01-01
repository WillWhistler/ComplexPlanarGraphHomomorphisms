module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictTable
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictionary
public import SymPlGH.Evaluation.Odd.Record.Cap.CapContraction
public import SymPlGH.Evaluation.Odd.Record.Cap.CapDeletion
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePrefixFacts
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFacts
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPositions
public import SymPlGH.Evaluation.Odd.Record.DatumMirrorExpr
public import SymPlGH.Evaluation.Odd.Record.TermAdjointsCaps
public import SymPlGH.Evaluation.Odd.Record.CapsUse
public import SymPlGH.Evaluation.Odd.Record.BlockIndexPrintedOn

@[expose] public section

attribute [local simp] Function.swap

/-!
# The stored blocks of the caps at an atom on the shared data

Theorem 15.20 (the block densities are actual normalized projection states, stored once on
finitely many rays), Lemma 15.23 (the prefix test along the caps), Lemma 15.17 (the transport through a piece;
the atoms reached along a word), Lemma 15.24 (the transport lookups).

The normalized density `z = a₀⁻¹ k bend_M(σσ^†)` of a cap returning to the atom `k` with Gram `a₀ ≠ 0` is a normalized
projection state at `k` (`normProj_capDensity`). On the shared data, for a table of stored blocks over a family `F` of
atoms closed along the transport, the stored block at an atom `e` of the family of the transport along a path of a
stored block at its end is reached by the lookups of the table through the pieces of the path, the first piece last
(`StoredTable.backLookup`, `StoredTable.backLookup_spec`). The block of a cap at `e` is read from the word of pieces
before its first input and its two pieces (`StoredTable.capBlockOf`): when the cap returns to the atom `k` reached
before it with a nonzero Gram, the stored block at `k` of its normalized density (`StoredTable.CapTableAt`, a finite
table on `k` and the two pieces) looked up back to `e`, through `ι` (`StoredTable.capBlockOf_spec`); the fitted block
on the two pieces otherwise, so the block of every cap lies on its pieces (`StoredTable.sites_capBlockOf`,
`StoredTable.capBlocks_fit`). Read on a word of pieces at the positions of each cap, these are the block indices of
the caps at `e` (`StoredTable.capStoredIdx`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

/-- **The largest arity of a coupon type of a signature**: the longest output or input word of its coupons. -/
def couponArityBound {n : ℕ} (S : CouponSignature n) : ℕ :=
  max (Finset.univ.sup fun k : Fin S.coupons => (S.output k).length)
    (Finset.univ.sup fun k : Fin S.coupons => (S.input k).length)

/-- **The group of a cap of a cap system is within the arity bound**: its positions are at most the inputs of its
coupon. -/
theorem positions_length_le_couponArityBound_caps {n : ℕ} {S : CouponSignature n} {G : Type}
    {readers : Fin n → ℕ} {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels G readers c) (orig : List ℕ), ∀ y ∈ capVertices c ℓ orig,
      y.positions.length ≤ couponArityBound S := by
  induction hc with
  | done =>
    intro ℓ orig y hy
    have e0 : capVertices (Expr.id [] : Expr S [] []) ℓ orig = [] := rfl
    rw [e0] at hy
    simp at hy
  | @cap l r k hk rest _ ih =>
    intro ℓ orig y hy
    obtain ⟨labels, he⟩ := capVertices_cap (G := G) (readers := readers) k hk rest ℓ orig
    rw [he] at hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · calc ((orig.drop l.length).take (S.input k).length).length ≤ (S.input k).length := List.length_take_le _ _
        _ ≤ Finset.univ.sup (fun k : Fin S.coupons => (S.input k).length) :=
            Finset.le_sup (f := fun k : Fin S.coupons => (S.input k).length) (Finset.mem_univ _)
        _ ≤ couponArityBound S := le_max_right _ _
    · exact ih ℓ.2.2 _ y hy'

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- A letter cap of the signature has two inputs, within its largest arity. -/
theorem input_length_le_couponArityBound (k : Fin R.signature.coupons) :
    (R.signature.input k).length ≤ couponArityBound R.signature :=
  (Finset.le_sup (f := fun k : Fin R.signature.coupons => (R.signature.input k).length) (Finset.mem_univ k)).trans
    (le_max_right _ _)

section Density

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
variable (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
  (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hw3 : W3Facts Ch) {z : R.Reg → L.K} (hrf : ReadingFacts Ch z)

include hA hW hC hRd hrb hri hra snake hb hlsupp hw3 hrf in
/-- **The normalized density of a returning cap is a normalized projection state** (Section 15): at the
atom `k` to which the cap returns, with Gram `a₀ ≠ 0`, the state `a₀⁻¹ k bend_M(σσ^†)` of the cap state `σ`
is actual, neutral, idempotent, of unit trace and of unit norm. -/
theorem normProj_capDensity (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom)
    (hret : W.trm rd k [b, a] = some k) (a₀ : L.K) (ha₀ : a₀ ≠ 0)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])) :
    W.NormProj CL X Ch k [b, a] (W.capDensity Ch b a hba k a₀) := by
  have hσ : W.BendActual CL X Ch [b, a] (capState laws rd b a hba) :=
    hA.bend hW hC hrb hra [b, a] (w := capCup laws b a hba) (OPinAdj.ocast _ _ (OPinAdj.ocup CL X (base b)))
      (obimod_ocomp (obimod_capCup b a hba) (obimod_oadj laws (obimod_capCup b a hba)))
  exact normProj_of_bendDensity hW hC hRd hrb hri hra snake hlsupp hret hσ (obimod_capState hrb b a hba)
    (readerWord_capState hrb hri b a hba) ha₀ hgram (capDensity_neutral hW hRd hrb hri hra hw3 b a hba k a₀)
    (capDensity_stateMul hW hC hRd hrb hri hra snake hlsupp hw3 hrf b a hba k hret a₀ ha₀ hgram)
    (capDensity_counit hW hC hRd hrb hri hra snake hb hlsupp hw3 b a hba k hret a₀ ha₀ hgram)

end Density

variable {S : VerShared R laws} {rd : R.PieceReaders S.base} {Ch : W.LocalCharts rd}
variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {par : W.Atom → Fin S.pieces → ℕ → ZMod 2}
  {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty S.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

namespace StoredTable

variable (T : W.StoredTable CL X Ch S.spin par ρT bound F)

/-! ### The lookups back along a path -/

/-- **The lookups back along a path** (Section 15): from a block at the end of the pieces `Lw` read
from `e`, the lookups of the table through the pieces, the first piece last; the identity past a dead reader. -/
def backLookup : W.Atom → List (Fin S.pieces) → Fin T.count → Fin T.count
  | _, [] => id
  | e, u :: Lw =>
    match W.reach rd u e with
    | some e' => T.lookup u e ∘ backLookup e' Lw
    | none => id

/-- If the piece `u` reaches `e'` from the atom `e`, the back lookup of `u :: Lw` at `e` is the
    lookup of `u` at `e` applied to the back lookup of `Lw` at `e'`. -/
theorem backLookup_cons_of_reach {e e' : W.Atom} {u : Fin S.pieces} (Lw : List (Fin S.pieces))
    (h : W.reach rd u e = some e') (b : Fin T.count) :
    T.backLookup e (u :: Lw) b = T.lookup u e (T.backLookup e' Lw b) := by
  simp only [backLookup, h, Function.comp_apply]

variable (hρT : ∀ e, F e → (ρT e).Laws) (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
  (hra : ∀ a, oadj laws (rd a) = rd a) (hTS : W.TransportStateLaws Ch)

include hρT hA hW hrb hra hTS in
/-- **The lookup of the transport of a normalized projection state** (Section 15): for atoms `e` and `e'`
of the family with `e'` reached from `e` through `u`, and a block at `e'` whose coefficients are the stored column at
`e'` of a normalized projection state `y`, the lookup through `u` is a block at `e` on the same word whose coefficients
are the stored column at `e` of the transport of `y` through `u`; the state of the block is `y`, by the faithfulness of
the reading. -/
theorem lookup_of_normProj {u : Fin S.pieces} {e e' : W.Atom} (he : F e) (he' : F e')
    (hr : W.reach rd u e = some e') {M : List (Fin S.pieces)} {y : R.OMap [] (W.wword (M.map Ch.ty))}
    (hy : W.NormProj CL X Ch e' M y) {b : Fin T.count} (hm : T.member b = e') (hs : T.sites b = M)
    (hc : ∀ s : WordIdx S.spin M, T.coeff b (wordIdxNats s) = W.storedCol Ch (ρT e') M y s) :
    T.member (T.lookup u e b) = e ∧ T.sites (T.lookup u e b) = M ∧
      ∀ s : WordIdx S.spin M, T.coeff (T.lookup u e b) (wordIdxNats s) =
        W.storedCol Ch (ρT e) M (W.transport Ch u (U := []) y) s := by
  subst hs
  have hreach : W.reach rd u e = some (T.member b) := by rw [hm, hr]
  obtain ⟨hlm, hls, hlc, -⟩ := T.lookup_spec hρT hA hW hrb hra hTS u he hreach
  have hN : W.NormProj CL X Ch e' (T.sites b) (T.state b) := hm ▸ T.state_normProj b
  have hcol : W.storedCol Ch (ρT e') (T.sites b) (T.state b) = W.storedCol Ch (ρT e') (T.sites b) y := by
    funext s
    rw [← hc s, T.coeff_eq b s, hm]
  have hst : T.state b = y :=
    (ρT e').op_injective (hρT e' he') (T.sites b) hN.neutralAt hy.neutralAt (by
      rw [(op_normProj hW (hρT e' he') hN).1, (op_normProj hW (hρT e' he') hy).1, hcol])
  refine ⟨hlm, hls, fun s => ?_⟩
  rw [hlc s, hst]

include hρT hA hW hrb hra hTS in
/-- **The lookups back along a path give the stored block of the transported state** (Section 15):
for an atom `e` of a family closed along the transport, and a block at the atom `k` reached from `e`
along `Lw` whose coefficients are the stored column at `k` of a normalized projection state `z`, the lookups back along
`Lw` give a block at `e` on the same word whose coefficients are the stored column at `e` of the transport of `z` along
`Lw`. -/
theorem backLookup_spec
    (hFa : ∀ (L' : List (Fin S.pieces)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    {M : List (Fin S.pieces)} :
    ∀ (Lw : List (Fin S.pieces)) {e k : W.Atom}, F e → W.trm rd e Lw = some k →
      ∀ {z : R.OMap [] (W.wword (M.map Ch.ty))}, W.NormProj CL X Ch k M z →
      ∀ {b : Fin T.count}, T.member b = k → T.sites b = M →
        (∀ s : WordIdx S.spin M, T.coeff b (wordIdxNats s) = W.storedCol Ch (ρT k) M z s) →
        T.member (T.backLookup e Lw b) = e ∧ T.sites (T.backLookup e Lw b) = M ∧
          ∀ s : WordIdx S.spin M, T.coeff (T.backLookup e Lw b) (wordIdxNats s) =
            W.storedCol Ch (ρT e) M (W.transportPath Ch (U := []) Lw z) s := by
  intro Lw
  induction Lw with
  | nil =>
    intro e k _ hek z _ b hm hs hc
    rw [trm_nil, Option.some.injEq] at hek
    subst hek
    exact ⟨hm, hs, hc⟩
  | cons u Lw ih =>
    intro e k he hek z hz b hm hs hc
    rw [trm_cons, Option.bind_eq_some_iff] at hek
    obtain ⟨e', hr, hk⟩ := hek
    have he' : F e' := hFa [u] he (by rw [trm_cons, hr]; rfl)
    obtain ⟨hm', hs', hc'⟩ := ih he' hk hz hm hs hc
    rw [T.backLookup_cons_of_reach Lw hr b]
    exact T.lookup_of_normProj hρT hA hW hrb hra hTS he he' hr (normProj_transportPath hA hW hrb hra hTS Lw hk hz)
      hm' hs' hc'

/-! ### The block of a cap at an atom -/

/-- **The stored block of the normalized density of a cap at an atom** (Section 15): a block at `k` on `[b, a]`
whose coefficients are the stored column at `k` of the normalized density of the cap of the pieces `b a`, with its Gram
`a₀` at `k`. -/
def CapTableAt (k : W.Atom) (b a : Fin S.pieces) (b' : Fin T.count) : Prop :=
  T.member b' = k ∧ T.sites b' = [b, a] ∧ ∃ (hba : S.base a = R.dual (S.base b)) (a₀ : L.K),
    ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []) ∧
    ∀ s : WordIdx S.spin [b, a],
      T.coeff b' (wordIdxNats s) = W.storedCol Ch (ρT k) [b, a] (W.capDensity Ch b a hba k a₀) s

open Classical in
/-- **The fitted block on two pieces**: through `ι`, a block of the fitted table on `[b, a]`; `b₀` when there is
none. -/
def fitBlockOn (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount) (b a : Fin S.pieces) :
    Fin S.blockCount :=
  if h : ∃ b', T.fitSites b' = [b, a] then ι h.choose else b₀

open Classical in
/-- **The block of a cap at an atom** (Section 15): from the word of pieces `pre` before the cap
and its two pieces, read from `e`, the stored block at the atom `k` reached along `pre` of the normalized density of the
cap (`CapTableAt`), looked up back to `e` along `pre`, through `ι`; the fitted block on the two pieces when the word
dies or there is no such block (the default completion of a block that is not used); `b₀` when a piece is missing. -/
def capBlockOf (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount) (e : W.Atom)
    (pre : List (Fin S.pieces)) (ob oa : Option (Fin S.pieces)) : Fin S.blockCount :=
  match W.trm rd e pre, ob, oa with
  | some k, some b, some a =>
    if h : ∃ b', T.CapTableAt k b a b' then
      ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) (T.backLookup e pre h.choose))
    else T.fitBlockOn ι b₀ b a
  | none, some b, some a => T.fitBlockOn ι b₀ b a
  | _, _, _ => b₀

open Classical in
/-- **The fitted block on a word of pieces**: through `ι`, a block of the fitted table on the word when it is within
the bound; `b₀` otherwise. -/
def fitBlockOnWord (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount) (M : List (Fin S.pieces)) :
    Fin S.blockCount :=
  if h : M.length ≤ bound then ι (T.fitSites_of_le M h).choose else b₀

/-- **The block of a cap at its positions in a word** (Section 15): for two positions, the block of the cap read from
the word before its first position and the pieces at its two positions; for any other number of positions, the fitted
block on the pieces there. -/
def capBlockAt (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount) (e : W.Atom)
    (U₀ : List (Fin S.pieces)) (P : List ℕ) : Fin S.blockCount :=
  if P.length = 2 then T.capBlockOf ι b₀ e (U₀.take (P[0]?.getD 0)) (U₀[P[0]?.getD 0]?) (U₀[P[1]?.getD 0]?)
  else T.fitBlockOnWord ι b₀ (P.filterMap fun q => U₀[q]?)

/-- The block of a cap at two positions. -/
theorem capBlockAt_pair (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount) (e : W.Atom)
    (U₀ : List (Fin S.pieces)) (i j : ℕ) :
    T.capBlockAt ι b₀ e U₀ [i, j] = T.capBlockOf ι b₀ e (U₀.take i) U₀[i]? U₀[j]? := by
  simp [capBlockAt]

/-- **The block indices of the caps at an atom** (Section 15): the cap `n` of a cap system on the word `U` has the
block of the cap at its positions in `U`. -/
def capStoredIdx (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount) (e : W.Atom) : S.CapIndexFn :=
  fun U _ c ℓ n => T.capBlockAt ι b₀ e U (VerificationData.capPositions c ℓ n)

/-- The lookup through a piece keeps the word of a block. -/
theorem sites_lookup (u : Fin S.pieces) (e : W.Atom) (b : Fin T.count) : T.sites (T.lookup u e b) = T.sites b := by
  unfold lookup
  split_ifs with h
  · exact h.2.choose_spec.2.1
  · rfl

/-- The lookups back along a path keep the word of a block. -/
theorem sites_backLookup :
    ∀ (e : W.Atom) (Lw : List (Fin S.pieces)) (b : Fin T.count), T.sites (T.backLookup e Lw b) = T.sites b
  | _, [], _ => rfl
  | e, u :: Lw, b => by
    cases hr : W.reach rd u e with
    | none => simp only [backLookup, hr, id]
    | some e' => rw [T.backLookup_cons_of_reach Lw hr b, T.sites_lookup, sites_backLookup e' Lw b]

/-- **The fitted block on two pieces lies on them**, within the bound. -/
theorem sites_fitBlockOn (ι : Fin T.fitCount ≃ Fin S.blockCount) (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b)
    (h2 : 2 ≤ bound) (b₀ : Fin S.blockCount) (b a : Fin S.pieces) : S.blockSites (T.fitBlockOn ι b₀ b a) = [b, a] := by
  have hex : ∃ b', T.fitSites b' = [b, a] := T.fitSites_of_le [b, a] h2
  unfold fitBlockOn
  rw [dite_eq_left hex, hsites]
  exact hex.choose_spec

/-- **The block of a cap with its two pieces lies on them**, within the bound: the stored block of the cap keeps the
word `[b, a]` along the lookups, and so does the fitted block. -/
theorem sites_capBlockOf (ι : Fin T.fitCount ≃ Fin S.blockCount) (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b)
    (h2 : 2 ≤ bound) (b₀ : Fin S.blockCount) (e : W.Atom) (pre : List (Fin S.pieces)) (b a : Fin S.pieces) :
    S.blockSites (T.capBlockOf ι b₀ e pre (some b) (some a)) = [b, a] := by
  rcases htrm : W.trm rd e pre with _ | k
  · simp only [capBlockOf, htrm]
    exact T.sites_fitBlockOn ι hsites h2 b₀ b a
  · simp only [capBlockOf, htrm]
    split_ifs with h
    · rw [hsites, T.fitSites_castAdd, T.sites_backLookup, h.choose_spec.2.1]
    · exact T.sites_fitBlockOn ι hsites h2 b₀ b a

/-- **The blocks of the caps fit their pieces** (Section 15): for a cap system of letter caps within the
largest arity on a word `U` at the positions `orig` of the original word `U₀`, the block of every cap at its positions
lies on the pieces there. -/
theorem capBlocks_fit (ι : Fin T.fitCount ≃ Fin S.blockCount) (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b)
    (hB : couponArityBound R.signature ≤ bound) (b₀ : Fin S.blockCount) (e : W.Atom) (U₀ : List (Fin S.pieces)) :
    ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}, R.CapsUse R.IsLetterCap c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (U : List (Fin S.pieces)) (orig : List ℕ), U.map S.base = u →
        orig.map (fun q => U₀[q]?) = U.map some →
        ∀ y ∈ capVertices c ℓ orig, y.positions.map (fun q => U₀[q]?) =
          (S.blockSites (T.capBlockAt ι b₀ e U₀ y.positions)).map some := by
  intro u c hcap
  induction hcap with
  | done =>
    intro ℓ U orig _ _ y hy
    have e0 : capVertices (Expr.id [] : Expr R.signature [] []) ℓ orig = [] := rfl
    rw [e0] at hy
    simp at hy
  | @cap l r k hk rest hPk _ ih =>
    intro ℓ U orig hUw horig y hy
    have hin : R.signature.input k = [R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] :=
      signature_cap_input k (not_lt_coupons_of_isLetterCap hPk) (not_lt_cups_of_isLetterCap hPk)
    have hin2 : (R.signature.input k).length = 2 := by rw [hin]; rfl
    have h2 : 2 ≤ bound := hin2 ▸ (input_length_le_couponArityBound k).trans hB
    have hUw' : U.map S.base = l ++ ([R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] ++ r) := by
      rw [hUw, hin, List.append_assoc]
    obtain ⟨Lw, U₁, rfl, hLw, hU₁⟩ := List.map_eq_append_iff.mp hUw'
    obtain ⟨B, Rw, rfl, hB', hRw⟩ := List.map_eq_append_iff.mp hU₁
    obtain ⟨b, B₁, rfl, -, hB₁⟩ := List.map_eq_cons_iff.mp hB'
    obtain ⟨a, B₂, rfl, -, hB₂⟩ := List.map_eq_cons_iff.mp hB₁
    obtain rfl : B₂ = [] := List.map_eq_nil_iff.mp hB₂
    have hlen : Lw.length = l.length := by rw [← hLw, List.length_map]
    obtain ⟨labels, hcv⟩ := capVertices_cap (G := R.Perms) (readers := R.readerCount) k hk rest ℓ orig
    rw [hin2, ← hlen] at hcv
    have horig3 : orig.map (fun q => U₀[q]?) = (Lw ++ [b, a] ++ Rw).map some := by
      rw [horig, List.append_assoc]
    obtain ⟨hP, horig'⟩ := map_getElem?_split U₀ orig Lw [b, a] Rw horig3
    rw [hcv] at hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · -- the first cap
      have hP2 : ((orig.drop Lw.length).take 2).map (fun q => U₀[q]?) = [some b, some a] := hP
      obtain ⟨x, P₁, hPx, hx, hP₁⟩ := List.map_eq_cons_iff.mp hP2
      obtain ⟨x', P₂, hPx', hx', hP₂⟩ := List.map_eq_cons_iff.mp hP₁
      obtain rfl : P₂ = [] := List.map_eq_nil_iff.mp hP₂
      subst hPx'
      have hcb : T.capBlockAt ι b₀ e U₀ [x, x'] = T.capBlockOf ι b₀ e (U₀.take x) (some b) (some a) := by
        rw [T.capBlockAt_pair, hx, hx']
      show ((orig.drop Lw.length).take 2).map (fun q => U₀[q]?) =
        (S.blockSites (T.capBlockAt ι b₀ e U₀ ((orig.drop Lw.length).take 2))).map some
      rw [hPx, hcb, T.sites_capBlockOf ι hsites h2 b₀ e _ b a]
      simp [hx, hx']
    · exact ih ℓ.2.2 (Lw ++ Rw) _ (by rw [List.map_append, hLw, hRw, List.append_nil]) horig' y hy'

/-- **The fitted block on a word within the bound lies on it.** -/
theorem sites_fitBlockOnWord (ι : Fin T.fitCount ≃ Fin S.blockCount)
    (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b) (b₀ : Fin S.blockCount) {M : List (Fin S.pieces)}
    (hM : M.length ≤ bound) : S.blockSites (T.fitBlockOnWord ι b₀ M) = M := by
  unfold fitBlockOnWord
  rw [dite_eq_left hM, hsites]
  exact (T.fitSites_of_le M hM).choose_spec

/-- **The block of a cap at positions in a word lies on the pieces there**: for positions within the word and within
the bound, the pieces at the positions are the word of the block. -/
theorem capBlockAt_fit (ι : Fin T.fitCount ≃ Fin S.blockCount) (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b)
    (b₀ : Fin S.blockCount) (e : W.Atom) (U₀ : List (Fin S.pieces)) {P : List ℕ} (hP : ∀ q ∈ P, q < U₀.length)
    (hPb : P.length ≤ bound) :
    P.map (fun q => U₀[q]?) = (S.blockSites (T.capBlockAt ι b₀ e U₀ P)).map some := by
  by_cases h2 : P.length = 2
  · obtain ⟨i, j, rfl⟩ : ∃ i j, P = [i, j] := by
      match P, h2 with
      | [i, j], _ => exact ⟨i, j, rfl⟩
    have hi : i < U₀.length := hP i (by simp)
    have hj : j < U₀.length := hP j (by simp)
    rw [T.capBlockAt_pair, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      T.sites_capBlockOf ι hsites (h2 ▸ hPb) b₀ e _ _ _]
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  · have hmap : P.map (fun q => U₀[q]?) = (P.filterMap fun q => U₀[q]?).map some :=
      map_getElem?_eq_filterMap _ _ hP
    have hlen : (P.filterMap fun q => U₀[q]?).length ≤ bound := by
      have := congrArg List.length hmap
      simp only [List.length_map] at this
      omega
    unfold capBlockAt
    rw [ite_eq_right h2, T.sites_fitBlockOnWord ι hsites b₀ hlen, hmap]

/-- **The blocks of the caps of every shaped input fit its word of pieces** (Section 15): read by a table of
pieces, the block of every cap at its positions lies on the pieces there, the groups of the caps being within the
bound. -/
theorem capStoredIdx_fit (ι : Fin T.fitCount ≃ Fin S.blockCount) (hsites : ∀ b, S.blockSites (ι b) = T.fitSites b)
    (hB : couponArityBound R.signature ≤ bound) (b₀ : Fin S.blockCount) (e : W.Atom)
    (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces) (x : ShapedInput R) :
    ∀ kp ∈ capBlockListTwP (fun n _ => T.capStoredIdx ι b₀ e (S.pieceWordAt pa x) x.caps x.capLabels n) x.caps
      x.capLabels, kp.2.map (fun q => (S.pieceWordAt pa x)[q]?) = (S.blockSites kp.1).map some := by
  intro kp hkp
  obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.mp hkp
  set vs := capVerticesTw x.caps x.capLabels (List.range x.word.length) (List.replicate x.word.length 1)
  have hpos : VerificationData.capPositions x.caps x.capLabels n = (vs[n]).1.positions := by
    simp [VerificationData.capPositions, vs, List.getElem?_eq_getElem hn]
  have hmem : (vs[n]).1 ∈ capVertices x.caps x.capLabels (List.range x.word.length) := by
    rw [← capVerticesTw_fst x.isCaps x.capLabels (List.range x.word.length) (List.replicate x.word.length 1)]
    exact List.mem_map.mpr ⟨_, List.getElem_mem hn, rfl⟩
  have hlt : ∀ q ∈ (vs[n]).1.positions, q < (S.pieceWordAt pa x).length := by
    intro q hq
    have hq' : q ∈ (capVertices x.caps x.capLabels (List.range x.word.length)).flatMap CapVertex.positions :=
      List.mem_flatMap.mpr ⟨_, hmem, hq⟩
    rw [(capVertices_positions x.isCaps x.capLabels _ (List.length_range)).mem_iff, List.mem_range] at hq'
    rwa [S.pieceWordAt_length pa x]
  have hb := (positions_length_le_couponArityBound_caps x.isCaps x.capLabels _ _ hmem).trans hB
  show (vs[n]).1.positions.map (fun q => (S.pieceWordAt pa x)[q]?) =
    (S.blockSites (T.capBlockAt ι b₀ e (S.pieceWordAt pa x) (VerificationData.capPositions x.caps x.capLabels n))).map
      some
  rw [hpos]
  exact T.capBlockAt_fit ι hsites b₀ e _ hlt hb

variable (hC : Ch.Laws) (hRd : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (snake : R.Snake) (hb : R.StandardBends)
  (hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hw3 : W3Facts Ch) {z : R.Reg → L.K} (hrf : ReadingFacts Ch z)

include hρT hA hW hrb hra hTS hC hRd hri snake hb hlsupp hw3 hrf in
/-- **The block of a returning cap is the stored block of its transported normalized density**
(Section 15): for an atom `e` of a family closed along the transport, when the word `pre` reaches from `e` an atom `k`
to which the cap of the pieces `b a` returns with Gram `a₀ ≠ 0`, the block of the cap is, through `ι`, a block at `e`
on `[b, a]` whose coefficients are the stored column at `e` of the transport along `pre` of the normalized density of
the cap. -/
theorem capBlockOf_spec (h2 : 2 ≤ bound) (ι : Fin T.fitCount ≃ Fin S.blockCount) (b₀ : Fin S.blockCount)
    (hFa : ∀ (L' : List (Fin S.pieces)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    {e k : W.Atom} (hFe : F e) {pre : List (Fin S.pieces)} (hek : W.trm rd e pre = some k) {b a : Fin S.pieces}
    (hba : S.base a = R.dual (S.base b)) (hret : W.trm rd k [b, a] = some k) {a₀ : L.K} (ha₀ : a₀ ≠ 0)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])) :
    ∃ b₁ : Fin T.count, T.capBlockOf ι b₀ e pre (some b) (some a) =
        ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) b₁) ∧ T.member b₁ = e ∧ T.sites b₁ = [b, a] ∧
      ∀ s : WordIdx S.spin [b, a], T.coeff b₁ (wordIdxNats s) =
        W.storedCol Ch (ρT e) [b, a] (W.transportPath Ch (U := []) pre (W.capDensity Ch b a hba k a₀)) s := by
  classical
  have hNP := normProj_capDensity hA hW hC hRd hrb hri hra snake hb hlsupp hw3 hrf b a hba k hret a₀ ha₀ hgram
  have hex : ∃ b', T.CapTableAt k b a b' := by
    obtain ⟨b', hm, hs, hc⟩ := T.complete k (hFa pre hFe hek) [b, a] h2 _ hNP
    exact ⟨b', hm, hs, hba, a₀, hgram, hc⟩
  have hdef : T.capBlockOf ι b₀ e pre (some b) (some a) =
      ι (Fin.castAdd (Fintype.card (BoundedWord S.pieces bound)) (T.backLookup e pre hex.choose)) := by
    unfold capBlockOf
    rw [hek]
    exact dite_eq_left hex
  obtain ⟨hm, hs, _hba₁, a₁, hgram₁, hc⟩ := hex.choose_spec
  have ha : a₁ = a₀ := smul_left_injective L.K (VerificationInput.ocut_oid_nil_ne_zero laws k.2.2.2.2.1)
    (hgram₁.symm.trans hgram)
  subst ha
  obtain ⟨hm', hs', hc'⟩ := T.backLookup_spec hρT hA hW hrb hra hTS hFa pre hFe hek hNP hm hs hc
  exact ⟨_, hdef, hm', hs', hc'⟩

end StoredTable

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
