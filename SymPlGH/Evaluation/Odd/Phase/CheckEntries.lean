module

public import SymPlGH.Evaluation.Odd.Record.PhaseFacts
public import SymPlGH.Evaluation.Odd.Record.PhaseProgramStatement
public import SymPlGH.Evaluation.Odd.Record.Routing
public import SymPlGH.Evaluation.Odd.Record.CanonicalNodup
public import SymPlGH.Evaluation.Odd.Record.RealizationTransfer
public import SymPlGH.Evaluation.Odd.Record.LiveMaps
public import SymPlGH.Evaluation.Odd.Overlap.SignSquare
public import SymPlGH.Evaluation.Odd.Record.DiagWordAlgebra

/-!
# The checking entries of the canonical spanning family

Lemma 15.24 (the sum of `p_j (B_j)_(xx)`; for the fixed `x, y` the projections act trivially,
and these formulas give the three checking entries of its proof).

* `familyIndex t N bs`: the members of the canonical family at word length `N`: the exponent vectors
  `n : Fin t → {0, …, N}` in lexicographic order (first generator most significant), each with the
  transposition choices of the fixed list `bs`.
* `siteIdx s s'`: the site coordinate `(E_{s_1 s'_1}, …)` of two basis tuples.
* `checkEntry`: the checking entry `(s, s')` of a member, read through the operator coordinates
  (`opCoords`: the sign `τ` of `spinorDensity`), zero when the class counts do not fit.
* `canonicalPlacement_isSome`: the canonical placement exists when the class counts agree
  (`routeMor_isSome`); it routes by its list of source positions (`ordRoute_of_placement`).
* `OrdRoute.conj_apply`: conjugation by a graded routing reads the entry at the pulled-back tuples with
  the two Koszul signs.
* `PhaseRealization.hasBlocks_expState`: the realized exponent product has as entries the products of the
  realized generator entries at the blocks (`blockProd`).
* `RealizationData.checkEntry_eq`: **the checking entry is a signed block product**: the Koszul signs of
  the routing at `s` and `s'`, the sign of the operator coordinates at the pulled-back tuples, and the
  block product of the generators there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open Matrix

/-- The exponent vectors `Fin t → {0, …, N}`, lexicographic with the first entry most significant. -/
def expVectors (N : ℕ) : ∀ t : ℕ, List (Fin t → ℕ)
  | 0 => [Fin.elim0]
  | t + 1 => (List.range (N + 1)).flatMap fun a => (expVectors N t).map (Fin.cons a)

/-- **The members of the canonical family at word length `N`.** -/
def familyIndex {C : Type} (t N : ℕ) (bs : List (C → Bool)) : List ((Fin t → ℕ) × (C → Bool)) :=
  (expVectors N t).flatMap fun n => bs.map fun b => (n, b)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The checking entry of a member** of the canonical family at `(s, s')`: the coordinate of the
realized fibre image at `siteIdx s s'`, with the sign of `opCoords` (zero when the class counts do not
fit). -/
def checkEntry {V : VerificationData R laws} {P : PhaseRecipe R laws} (Rz : PhaseRealization V P)
    {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → C)
    (nb : (Fin gens.length → ℕ) × (C → Bool)) (s s' : WordIdx V.spin U) : P.L'.K :=
  match V.canonicalPlacement U cls gens nb with
  | some m => sgn P.L'.K (spinorDensity.signExp (siteIdx (parity := V.parity) s s')) *
      Rz.omega' [] U m.1 (siteIdx s s') ()
  | none => 0

/-- The square of a sign is one. -/
theorem sgn_mul_self (e : ZMod 2) : sgn ℂ e * sgn ℂ e = 1 :=
  SymPlGH.Evaluation.Odd.Overlap.sgn_mul_self_eq_one e

/-- **Reading an operator coordinate at a site coordinate**: the sign of `opCoords` cancels. -/
theorem sgn_mul_opCoords_siteIdx {V : VerShared R laws} (U : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) (s s' : WordIdx V.spin U) :
    sgn ℂ (spinorDensity.signExp (siteIdx (parity := V.parity) s s')) *
        V.opCoords U X (siteIdx s s') () = X s s' := by
  unfold VerShared.opCoords
  rw [Matrix.of_apply, rowOf_siteIdx, colOf_siteIdx, ← mul_assoc, sgn_mul_self, one_mul]

/-- The operator coordinates of the operator of `M` are `M`. -/
theorem opCoords_opOf {V : VerShared R laws} (U : List (Fin V.pieces))
    (M : Overlap.SiteMatrix ℂ (pieceSites V.spin V.parity) [] U) : V.opCoords U (opOf U M) = M := by
  ext y u
  unfold VerShared.opCoords opOf
  rw [Matrix.of_apply, siteIdx_rowOf_colOf, ← mul_assoc, sgn_mul_self, one_mul]

/-- The source positions of the canonical placement: position `i` of the word of pieces receives the
`r`-th factor position of its class, `r` its (swapped) rank. -/
def canonicalOrd {V : VerificationData R laws} {C : Type} [DecidableEq C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) {n : ℕ} (cls : Fin n → C)
    (nb : (Fin gens.length → ℕ) × (C → Bool)) : List ℕ :=
  List.ofFn fun i => VerificationData.nthIndexOf (VerificationData.expColours gens (List.ofFn nb.1))
    (cls i) (VerificationData.swappedRank cls nb.2 i)

section Blocks

variable {p : ℕ} {spin : Fin p → ℕ} {parity : Fin p → ℕ → ZMod 2}

/-- The basis tuple of the concatenation of two words. -/
def appendIdx : ∀ {U₁ U₂ : List (Fin p)}, WordIdx spin U₁ → WordIdx spin U₂ → WordIdx spin (U₁ ++ U₂)
  | [], _, _, y => y
  | _ :: _, _, x, y => (x.1, appendIdx x.2 y)

/-- The two parts of a basis tuple of a concatenation. -/
def splitIdx : ∀ {U₁ U₂ : List (Fin p)}, WordIdx spin (U₁ ++ U₂) → WordIdx spin U₁ × WordIdx spin U₂
  | [], _, z => ((), z)
  | _ :: _, _, z => ((z.1, (splitIdx z.2).1), (splitIdx z.2).2)

/-- Splitting an index of a concatenated word and appending the parts recovers the index. -/
theorem appendIdx_splitIdx : ∀ {U₁ U₂ : List (Fin p)} (z : WordIdx spin (U₁ ++ U₂)),
    appendIdx (splitIdx z).1 (splitIdx z).2 = z
  | [], _, _ => rfl
  | _ :: _, _, z => by
    simp only [splitIdx, appendIdx]
    rw [appendIdx_splitIdx z.2]
    rfl

/-- Every index of a concatenated word is an appended pair. -/
theorem exists_appendIdx {U₁ U₂ : List (Fin p)} (z : WordIdx spin (U₁ ++ U₂)) :
    ∃ x y, z = appendIdx x y :=
  ⟨_, _, (appendIdx_splitIdx z).symm⟩

/-- The natural indices of an appended pair are concatenated. -/
theorem wordIdxNats_appendIdx : ∀ {U₁ U₂ : List (Fin p)} (x : WordIdx spin U₁) (y : WordIdx spin U₂),
    wordIdxNats (appendIdx x y) = wordIdxNats x ++ wordIdxNats y
  | [], _, _, _ => rfl
  | _ :: _, _, x, y => by
    simp only [appendIdx, wordIdxNats, List.cons_append]
    rw [wordIdxNats_appendIdx x.2 y]

/-- The natural indices of a word index have the length of the word. -/
theorem length_wordIdxNats : ∀ {U : List (Fin p)} (x : WordIdx spin U), (wordIdxNats x).length = U.length
  | [], _ => rfl
  | _ :: _, x => by simp [wordIdxNats, length_wordIdxNats x.2]

/-- Splitting a site index of a concatenation. -/
theorem siteAppendEquiv_siteIdx : ∀ {U₁ U₂ : List (Fin p)} (x x' : WordIdx spin U₁) (y y' : WordIdx spin U₂),
    Overlap.siteAppendEquiv (pieceSites spin parity) U₁ U₂
        (siteIdx (parity := parity) (appendIdx x y) (appendIdx x' y')) =
      (siteIdx (parity := parity) x x', siteIdx (parity := parity) y y')
  | [], _, _, _, _, _ => rfl
  | _ :: U₁, U₂, x, x', y, y' => by
    simp only [appendIdx, siteIdx, Overlap.siteAppendEquiv, Equiv.trans_apply]
    change (Equiv.prodAssoc _ _ _).symm ((x.1, x'.1), Overlap.siteAppendEquiv (pieceSites spin parity) U₁ U₂
      (siteIdx (parity := parity) (appendIdx x.2 y) (appendIdx x'.2 y'))) = _
    rw [siteAppendEquiv_siteIdx x.2 x'.2 y y']
    rfl

/-- The entry of a site Kronecker product of states at an appended index is the product of the
    entries of the two states at the two parts. -/
theorem siteKron_siteIdx {K : Type} [Field K] {U₁ U₂ : List (Fin p)}
    (M : Overlap.SiteMatrix K (pieceSites spin parity) [] U₁)
    (N : Overlap.SiteMatrix K (pieceSites spin parity) [] U₂) (x x' : WordIdx spin U₁)
    (y y' : WordIdx spin U₂) :
    Overlap.siteKron M N (siteIdx (parity := parity) (appendIdx x y) (appendIdx x' y')) () =
      M (siteIdx x x') () * N (siteIdx y y') () := by
  unfold Overlap.siteKron
  rw [Matrix.submatrix_apply, siteAppendEquiv_siteIdx]
  rfl

/-- The basis tuple of a list of indices (`none` when the length or an index does not fit). -/
def idxOfNats : ∀ (U : List (Fin p)), List ℕ → Option (WordIdx spin U)
  | [], [] => some ()
  | a :: U, k :: ks => if h : k < spin a then (idxOfNats U ks).map fun r => (⟨k, h⟩, r) else none
  | _, _ => none

/-- Reading back the natural indices of an index returns it. -/
theorem idxOfNats_wordIdxNats : ∀ {U : List (Fin p)} (x : WordIdx spin U),
    idxOfNats U (wordIdxNats x) = some x
  | [], _ => rfl
  | _ :: _, x => by
    simp only [wordIdxNats, idxOfNats, x.1.isLt, ↓reduceDIte, idxOfNats_wordIdxNats x.2, Option.map_some]

/-- The entry of a state of a word at two lists of indices (`0` when they do not fit). -/
def natRead {K : Type} [Zero K] {U : List (Fin p)} (M : Overlap.SiteMatrix K (pieceSites spin parity) [] U)
    (a a' : List ℕ) : K :=
  match idxOfNats (spin := spin) U a, idxOfNats (spin := spin) U a' with
  | some x, some x' => M (siteIdx x x') ()
  | _, _ => 0

/-- The natural-index reading of a state at the natural indices of an index is its entry. -/
theorem natRead_wordIdxNats {K : Type} [Zero K] {U : List (Fin p)}
    (M : Overlap.SiteMatrix K (pieceSites spin parity) [] U) (x x' : WordIdx spin U) :
    natRead M (wordIdxNats x) (wordIdxNats x') = M (siteIdx x x') () := by
  unfold natRead
  rw [idxOfNats_wordIdxNats, idxOfNats_wordIdxNats]

/-- Splitting a concatenation by concatenated lengths. -/
theorem splitLengths_append {α : Type} : ∀ (l₁ l₂ : List ℕ) (a b : List α), l₁.sum = a.length →
    (l₁ ++ l₂).splitLengths (a ++ b) = l₁.splitLengths a ++ l₂.splitLengths b
  | [], _, a, _, h => by
    obtain rfl : a = [] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    rfl
  | n :: l₁, l₂, a, b, h => by
    simp only [List.sum_cons] at h
    rw [List.cons_append, List.splitLengths_cons, List.splitLengths_cons,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      splitLengths_append l₁ l₂ _ _ (by simp; omega), List.cons_append]

end Blocks

section Pull

open VerificationData (conj_apply_of_perm)
open VerShared (idxAt ofIdx gradedRoute routeExp RouteValid idxAt_ofIdx idx_ext idxAt_lt gradedRoute_apply)

variable {V : VerShared R laws}

/-- A duplicate-free list of naturals below its length contains every natural below its length. -/
theorem mem_of_nodup_of_lt {ord : List ℕ} (hnd : ord.Nodup) (hlt : ∀ q ∈ ord, q < ord.length) {q : ℕ}
    (hq : q < ord.length) : q ∈ ord := by
  have hsub : ord.toFinset ⊆ Finset.range ord.length := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hcard : (Finset.range ord.length).card ≤ ord.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd]
  rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard]
  exact Finset.mem_range.mpr hq

/-- A list of distinct source positions routing `W` onto `U`. -/
structure OrdRoute (W U : List (Fin V.pieces)) (ord : List ℕ) : Prop where
  nodup : ord.Nodup
  len : ord.length = U.length
  valid : RouteValid W U (fun p => ord.getD p 0)

/-- Every position of the target word lies in the route order. -/
theorem OrdRoute.mem {W U : List (Fin V.pieces)} {ord : List ℕ} (h : OrdRoute W U ord) {q : ℕ}
    (hq : q < W.length) : q ∈ ord := by
  refine mem_of_nodup_of_lt h.nodup (fun r hr => ?_) (by rw [h.len, ← h.valid.len]; exact hq)
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hr
  have := h.valid.lt p (h.len ▸ hp)
  rw [List.getD_eq_getElem _ _ hp] at this
  rw [h.len, ← h.valid.len]; exact this

/-- The index of a position in the route order is below the length. -/
theorem OrdRoute.idxOf_lt {W U : List (Fin V.pieces)} {ord : List ℕ} (h : OrdRoute W U ord) {q : ℕ}
    (hq : q < W.length) : ord.idxOf q < U.length :=
  h.len ▸ List.idxOf_lt_length_of_mem (h.mem hq)

/-- The route order at the index of `q` is `q`. -/
theorem OrdRoute.getD_idxOf {W U : List (Fin V.pieces)} {ord : List ℕ} (h : OrdRoute W U ord) {q : ℕ}
    (hq : q < W.length) : ord.getD (ord.idxOf q) 0 = q := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem (h.mem hq))]
  exact List.getElem_idxOf _

/-- The index of the route order entry at `p` is `p`. -/
theorem OrdRoute.idxOf_getD {W U : List (Fin V.pieces)} {ord : List ℕ} (h : OrdRoute W U ord) {p : ℕ}
    (hp : p < U.length) : ord.idxOf (ord.getD p 0) = p := by
  rw [List.getD_eq_getElem _ _ (h.len ▸ hp)]
  exact List.Nodup.idxOf_getElem h.nodup p _

/-- The pulled index of an ordered route is below the spin of each letter. -/
theorem OrdRoute.pull_lt {W U : List (Fin V.pieces)} {ord : List ℕ} (h : OrdRoute W U ord)
    (s : WordIdx V.spin U) (q : ℕ) (hq : q < W.length) : idxAt s (ord.idxOf q) < V.spin W[q] := by
  have hp := h.idxOf_lt hq
  have hg := h.valid.get _ hp
  have he : W[q] = W[ord.getD (ord.idxOf q) 0]'(h.valid.lt _ hp) := by
    simp only [h.getD_idxOf hq]
  rw [he, hg]
  exact idxAt_lt s _ hp

/-- The source tuple of a target tuple under a routing: `x_q = s_p` for `q = ord p`. -/
def OrdRoute.pull {W U : List (Fin V.pieces)} {ord : List ℕ} (h : OrdRoute W U ord)
    (s : WordIdx V.spin U) : WordIdx V.spin W :=
  ofIdx W (fun q => idxAt s (ord.idxOf q)) (h.pull_lt s)

/-- Pulling an index along the route reads the original at the index of `q`. -/
theorem OrdRoute.idxAt_pull {W U : List (Fin V.pieces)} {ord : List ℕ} (h : OrdRoute W U ord)
    (s : WordIdx V.spin U) (q : ℕ) (hq : q < W.length) :
    idxAt (h.pull s) q = idxAt s (ord.idxOf q) :=
  idxAt_ofIdx W _ _ q hq

/-- The graded route of an ordered route is the route sign at the pulled index and zero elsewhere. -/
theorem OrdRoute.gradedRoute_eq {W U : List (Fin V.pieces)} {ord : List ℕ} (h : OrdRoute W U ord)
    (s : WordIdx V.spin U) (x : WordIdx V.spin W) :
    gradedRoute W U (fun p => ord.getD p 0) s x =
      if x = h.pull s then sgn ℂ (routeExp U (fun p => ord.getD p 0) s) else 0 := by
  rw [gradedRoute_apply]
  congr 1
  apply propext
  constructor
  · intro hc
    apply idx_ext
    intro q hq
    rw [h.idxAt_pull s q hq]
    have := hc _ (h.idxOf_lt hq)
    rw [h.getD_idxOf hq] at this
    exact this.symm
  · rintro rfl p hp
    rw [h.idxAt_pull s _ (h.valid.lt p hp), h.idxOf_getD hp]

/-- Signs are real. -/
alias star_sgn := SymPlGH.Evaluation.Odd.Record.star_sgn_eq_sgn

/-- **Conjugation by a graded routing** reads the entry at the pulled tuples, with the two Koszul signs. -/
theorem OrdRoute.conj_apply {W U : List (Fin V.pieces)} {ord : List ℕ} (h : OrdRoute W U ord)
    (X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ) (s s' : WordIdx V.spin U) :
    (gradedRoute W U (fun p => ord.getD p 0) * X * (gradedRoute W U (fun p => ord.getD p 0))ᴴ) s s' =
      sgn ℂ (routeExp U (fun p => ord.getD p 0) s) * X (h.pull s) (h.pull s') *
        sgn ℂ (routeExp U (fun p => ord.getD p 0) s') :=
  conj_apply_of_perm _ h.pull _ h.gradedRoute_eq (fun _ => star_sgn _) X s s'

end Pull

section Placement

open VerificationData (routeMor nthIndexOf swappedRank classCount expColours expWord repColours nthIndexOf_lt
  getElem_nthIndexOf swappedRank_lt canonicalOrd_nodup)
open VerShared (repWord)

variable {V : VerificationData R laws}

/-- **A routing exists for every letter-preserving list of distinct positions.** -/
theorem routeMor_isSome : ∀ (U W : List (Fin V.pieces)) (ord : List ℕ), ord.Nodup →
    ord.length = U.length → W.length = U.length →
    (∀ p (hp : p < ord.length), ord[p] < W.length ∧ W[ord[p]]? = U[p]?) →
      (routeMor V W U ord).isSome
  | [], W, [], _, _, hW, _ => by
    have : W = [] := List.length_eq_zero_iff.mp hW
    subst this
    simp [routeMor]
  | [], _, _ :: _, _, h, _, _ => by simp at h
  | _ :: _, _, [], _, h, _, _ => by simp at h
  | u :: U, W, q :: ord, hnd, hlen, hW, hv => by
    have h0 := hv 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem?_cons_zero] at h0
    simp only [routeMor, h0, and_self, ↓reduceDIte, Option.isSome_map]
    have hq : q ∉ ord := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    apply routeMor_isSome
    · refine hnd'.map_on fun r hr r' hr' he => ?_
      have h1 : r ≠ q := fun e => hq (e ▸ hr)
      have h2 : r' ≠ q := fun e => hq (e ▸ hr')
      split_ifs at he <;> omega
    · simp at hlen ⊢; omega
    · simp at hW ⊢; omega
    · intro p hp
      simp only [List.length_map] at hp
      have hr := hv (p + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.getElem?_cons_succ] at hr
      have hne : ord[p] ≠ q := fun e => hq (e ▸ List.getElem_mem hp)
      simp only [List.getElem_map]
      have hlt := hr.1
      have hW' : (W.take q ++ W.drop (q + 1)).length = W.length - 1 := by simp; omega
      split_ifs with hc
      · refine ⟨by rw [hW']; omega, ?_⟩
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
        simp only [hc, ↓reduceIte]
        exact hr.2
      · refine ⟨by rw [hW']; omega, ?_⟩
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
        have : q + 1 + (ord[p] - 1 - (List.take q W).length) = ord[p] := by simp; omega
        rw [this]
        exact hr.2

/-- The counts of all colours sum to the length. -/
theorem sum_count_eq_length {C : Type} [Fintype C] [DecidableEq C] : ∀ l : List C, ∑ c, l.count c = l.length
  | [] => by simp
  | a :: l => by
    simp only [List.count_cons, Finset.sum_add_distrib, sum_count_eq_length l, List.length_cons, beq_iff_eq,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The class count is the count in the list of classes. -/
theorem classCount_eq_count {C : Type} [DecidableEq C] {n : ℕ} (cls : Fin n → C) (c : C) :
    classCount cls c = (List.ofFn cls).count c := by
  unfold classCount
  rw [List.count_eq_length_filter, List.ofFn_eq_map, List.filter_map, List.length_map]
  congr 1

/-- The letters of the expanded colours are the expanded word. -/
theorem map_expColours {C : Type} {letterOf : C → Fin V.pieces} :
    ∀ (gs : List (V.ColouredGen C letterOf)) (ks : List ℕ),
      (expColours gs ks).map letterOf = expWord gs ks
  | [], _ => by simp [expColours, expWord]
  | _ :: _, [] => by simp [expColours, expWord]
  | g :: gs, k :: ks => by
    simp only [expColours, expWord, List.map_append, map_expColours gs ks]
    congr 1
    have hg : (List.ofFn g.colour).map letterOf = g.word := by
      rw [List.map_ofFn]
      conv_rhs => rw [← List.ofFn_get g.word]
      exact congrArg List.ofFn (funext g.colour_letter)
    induction k with
    | zero => rfl
    | succ k ih => simp only [repColours, repWord, List.map_append, hg, ih]

/-- **The canonical placement exists when the class counts agree.** -/
theorem canonicalPlacement_isSome {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → C)
    (hcls : ∀ i, letterOf (cls i) = U.get i) (nb : (Fin gens.length → ℕ) × (C → Bool))
    (hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = classCount cls c) :
    (V.canonicalPlacement U cls gens nb).isSome := by
  obtain ⟨n, b⟩ := nb
  unfold VerificationData.canonicalPlacement
  simp only [hc, implies_true, ↓reduceIte, Option.isSome_map]
  have hlenW : (expWord gens (List.ofFn n)).length = (expColours gens (List.ofFn n)).length := by
    rw [← map_expColours gens (List.ofFn n), List.length_map]
  have hlenU : (expColours gens (List.ofFn n)).length = U.length := by
    rw [← sum_count_eq_length (expColours gens (List.ofFn n))]
    simp only [hc, classCount_eq_count]
    rw [sum_count_eq_length, List.length_ofFn]
  have hr : ∀ i, swappedRank cls b i < (expColours gens (List.ofFn n)).count (cls i) := fun i => by
    rw [hc]; exact swappedRank_lt cls b i
  apply routeMor_isSome
  · exact canonicalOrd_nodup cls b _ hc
  · simp
  · rw [hlenW, hlenU]
  · intro p hp
    simp only [List.length_ofFn] at hp
    simp only [List.getElem_ofFn]
    have hlt := nthIndexOf_lt (expColours gens (List.ofFn n)) (cls ⟨p, hp⟩) _ (hr ⟨p, hp⟩)
    have hltW : nthIndexOf (expColours gens (List.ofFn n)) (cls ⟨p, hp⟩) (swappedRank cls b ⟨p, hp⟩) <
        (expWord gens (List.ofFn n)).length := by rw [hlenW]; exact hlt
    refine ⟨hltW, ?_⟩
    have e := congrArg (fun l : List (Fin V.pieces) =>
      l[nthIndexOf (expColours gens (List.ofFn n)) (cls ⟨p, hp⟩) (swappedRank cls b ⟨p, hp⟩)]?)
      (map_expColours gens (List.ofFn n))
    rw [← e, List.getElem?_map, List.getElem?_eq_getElem hlt,
      getElem_nthIndexOf _ _ _ (hr ⟨p, hp⟩), Option.map_some, hcls, List.getElem?_eq_getElem hp]
    rfl

/-- The canonical placement routes by its list of source positions. -/
theorem ordRoute_of_placement {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → C)
    (nb : (Fin gens.length → ℕ) × (C → Bool)) {m : V.NMor [] U}
    (hm : V.canonicalPlacement U cls gens nb = some m) :
    OrdRoute (expWord gens (List.ofFn nb.1)) U (canonicalOrd gens cls nb) := by
  obtain ⟨n, b⟩ := nb
  unfold VerificationData.canonicalPlacement at hm
  simp only at hm
  split_ifs at hm with hc
  obtain ⟨φ, hφ, -⟩ := Option.map_eq_some_iff.mp hm
  have hnd := canonicalOrd_nodup cls b _ hc
  obtain ⟨hl, hv, -, -⟩ := VerificationData.routeMor_spec U _ _ φ hnd hφ
  exact ⟨hnd, hl, hv⟩

end Placement

/-- The members of a list, each repeated by its exponent. -/
def repSeq {α : Type} : List α → List ℕ → List α
  | a :: as, k :: ks => List.replicate k a ++ repSeq as ks
  | _, _ => []

namespace PhaseRealization

variable {V : VerificationData R laws} {P : PhaseRecipe R laws} (Rz : PhaseRealization V P)
variable {C : Type} {letterOf : C → Fin V.pieces}

/-- **The block product** of a list of generators at two lists of indices: the indices are cut into the
blocks of the generator words, and the realized generator entries at the blocks are multiplied. -/
def blockProd (seq : List (V.ColouredGen C letterOf)) (a a' : List ℕ) : P.L'.K :=
  ((seq.zip (((seq.map fun g => g.word.length).splitLengths a).zip
      ((seq.map fun g => g.word.length).splitLengths a'))).map fun t =>
    natRead (Rz.omega' [] t.1.word t.1.state.1) t.2.1 t.2.2).prod

/-- A realized state whose entries are the block products of a list of generators. -/
def HasBlocks (seq : List (V.ColouredGen C letterOf)) {W : List (Fin V.pieces)} (f : V.NMor [] W) : Prop :=
  f.1 ∈ Rz.dom [] W ∧ (seq.map fun g => g.word.length).sum = W.length ∧
    ∀ x x' : WordIdx V.spin W,
      Rz.omega' [] W f.1 (siteIdx (parity := V.parity) x x') () =
        Rz.blockProd seq (wordIdxNats x) (wordIdxNats x')

/-- The identity state has blocks for the empty generator list. -/
theorem hasBlocks_id : Rz.HasBlocks ([] : List (V.ColouredGen C letterOf)) (VerificationData.NMor.id V []) := by
  refine ⟨Rz.id_mem [], rfl, fun x x' => ?_⟩
  erw [Rz.omega'_id [] (VerComp.liveWord_nil _)]
  rfl

/-- A generator state in the domain has blocks for that generator. -/
theorem hasBlocks_gen (g : V.ColouredGen C letterOf) (hg : g.state.1 ∈ Rz.dom [] g.word) :
    Rz.HasBlocks [g] g.state := by
  refine ⟨hg, by simp, fun x x' => ?_⟩
  simp only [blockProd, List.map_cons, List.map_nil, List.splitLengths_cons, List.splitLengths_nil,
    List.zip_cons_cons, List.zip_nil_right, List.prod_cons, List.prod_nil, mul_one]
  rw [List.take_of_length_le (by rw [length_wordIdxNats]), List.take_of_length_le (by rw [length_wordIdxNats]),
    natRead_wordIdxNats]

/-- Having blocks passes to tensor products of states. -/
theorem HasBlocks.tensor {s₁ s₂ : List (V.ColouredGen C letterOf)} {W₁ W₂ : List (Fin V.pieces)}
    {f : V.NMor [] W₁} {g : V.NMor [] W₂} (hf : Rz.HasBlocks s₁ f) (hg : Rz.HasBlocks s₂ g) :
    Rz.HasBlocks (s₁ ++ s₂) (f.tensor g) := by
  refine ⟨Rz.tensor_mem _ _ hf.1 hg.1, by simp [hf.2.1, hg.2.1], fun z z' => ?_⟩
  obtain ⟨x, y, rfl⟩ := exists_appendIdx z
  obtain ⟨x', y', rfl⟩ := exists_appendIdx z'
  erw [Rz.omega'_tensor _ _ hf.1 hg.1]
  rw [siteKron_siteIdx, hf.2.2, hg.2.2]
  simp only [blockProd, wordIdxNats_appendIdx, List.map_append]
  have hl : ∀ (u : WordIdx V.spin W₁), (s₁.map fun g => g.word.length).sum = (wordIdxNats u).length :=
    fun u => by rw [length_wordIdxNats, hf.2.1]
  rw [splitLengths_append _ _ _ _ (hl x), splitLengths_append _ _ _ _ (hl x'),
    List.zip_append (by simp), List.zip_append (by simp), List.map_append, List.prod_append]

/-- The repeated state of a generator has blocks for the repeated generator. -/
theorem hasBlocks_repState (g : V.ColouredGen C letterOf) (hg : g.state.1 ∈ Rz.dom [] g.word) :
    ∀ k, Rz.HasBlocks (List.replicate k g) (VerificationData.repState V g.state k)
  | 0 => Rz.hasBlocks_id
  | k + 1 => (Rz.hasBlocks_gen g hg).tensor Rz (hasBlocks_repState g hg k)

/-- The expanded state has blocks for the repeated sequence. -/
theorem hasBlocks_expState : ∀ (gs : List (V.ColouredGen C letterOf)),
    (∀ g ∈ gs, g.state.1 ∈ Rz.dom [] g.word) →
      ∀ ks : List ℕ, Rz.HasBlocks (repSeq gs ks) (VerificationData.expState V gs ks)
  | [], _, _ => Rz.hasBlocks_id
  | _ :: _, _, [] => Rz.hasBlocks_id
  | g :: gs, h, k :: ks =>
    (Rz.hasBlocks_repState g (h g (List.mem_cons_self ..)) k).tensor Rz
      (hasBlocks_expState gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) ks)

end PhaseRealization

namespace RealizationData

variable {V : VerificationData R laws} {P : PhaseRecipe R laws} (D : RealizationData V P)

/-- Structural maps lie in the realized subcategory. -/
theorem structural_mem {U W : List (Fin V.pieces)} {φ : V.NMor U W} (hφ : V.IsStructural φ) :
    φ.1 ∈ D.dom U W := by
  induction hφ with
  | id U => exact D.id_mem U
  | symm a c => exact D.symm_mem a c
  | unit a => exact D.unit_mem a
  | mul a => exact D.mul_mem a
  | comp _ _ hg hf => exact D.comp_mem _ _ hf hg
  | tensor _ _ hf hg => exact D.tensor_mem _ _ hf hg
  | adj _ hf => exact D.adj_mem _ hf

/-- **The checking entry in closed form** (Lemma 15.24): read through `j`, the entry `(s, s')` of a
member of the canonical family is the entry of the graded routing conjugate of the exponent product. -/
theorem map_checkEntry {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word)
    (U : List (Fin V.pieces)) (cls : Fin U.length → C) (nb : (Fin gens.length → ℕ) × (C → Bool))
    (m : V.NMor [] U) (hm : V.canonicalPlacement U cls gens nb = some m) (s s' : WordIdx V.spin U) :
    D.j (checkEntry D.toPhaseRealization gens U cls nb s s') =
      (V.gradedRoute (VerificationData.expWord gens (List.ofFn nb.1)) U
          (fun p => (canonicalOrd gens cls nb).getD p 0) *
        opOf _ (VerificationData.expState V gens (List.ofFn nb.1)).ω *
        (V.gradedRoute (VerificationData.expWord gens (List.ofFn nb.1)) U
          (fun p => (canonicalOrd gens cls nb).getD p 0))ᴴ) s s' := by
  obtain ⟨n, b⟩ := nb
  have hm' := hm
  unfold VerificationData.canonicalPlacement at hm'
  simp only at hm'
  split_ifs at hm' with hc
  obtain ⟨φ, hφ, rfl⟩ := Option.map_eq_some_iff.mp hm'
  obtain ⟨-, -, hconj, hstr⟩ :=
    VerificationData.routeMor_spec U _ _ φ (VerificationData.canonicalOrd_nodup cls b _ hc) hφ
  have hdom : (φ.comp (VerificationData.expState V gens (List.ofFn n))).1 ∈ D.dom [] U :=
    D.comp_mem _ _ (D.toPhaseRealization.hasBlocks_expState gens hgens _).1 (D.structural_mem hstr)
  unfold checkEntry
  rw [hm]
  simp only
  rw [map_mul, D.map_sgn]
  have h1 := congrFun (congrFun (D.map_omega' _ hdom) (siteIdx (parity := V.parity) s s')) ()
  rw [Matrix.map_apply] at h1
  change _ * D.j (D.omega' [] U _ _ ()) = _
  rw [h1]
  change _ * (φ.comp (VerificationData.expState V gens (List.ofFn n))).ω _ () = _
  by_cases hlive : V.LiveWord (VerificationData.expWord gens (List.ofFn n))
  · have h2 := hconj hlive (opOf _ (VerificationData.expState V gens (List.ofFn n)).ω)
    rw [opCoords_opOf] at h2
    rw [VerificationData.NMor.ω_comp, h2]
    exact sgn_mul_opCoords_siteIdx U _ s s'
  · have hω0 := (VerificationData.expState V gens (List.ofFn n)).ω_eq_zero_of_not_liveWord_tgt hlive
    have hop : ∀ W : List (Fin V.pieces),
        opOf W (0 : Overlap.SiteMatrix ℂ (pieceSites V.spin V.parity) [] W) = 0 := by
      intro W
      ext s s'
      simp [opOf]
    simp only [VerificationData.NMor.ω_comp, hω0, hop, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply,
      mul_zero]

/-- **The checking entry as a signed block product** (Lemma 15.24): the tuples `s, s'` are pulled
back along the canonical routing, and the entry is the product of the realized generator entries at the
blocks, with the Koszul signs of the routing at `s` and `s'` and the sign of the operator coordinates. -/
theorem checkEntry_eq {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word)
    (U : List (Fin V.pieces)) (cls : Fin U.length → C) (nb : (Fin gens.length → ℕ) × (C → Bool))
    (m : V.NMor [] U) (hm : V.canonicalPlacement U cls gens nb = some m)
    (h : OrdRoute (VerificationData.expWord gens (List.ofFn nb.1)) U (canonicalOrd gens cls nb))
    (s s' : WordIdx V.spin U) :
    checkEntry D.toPhaseRealization gens U cls nb s s' =
      sgn P.L'.K (VerShared.routeExp U (fun p => (canonicalOrd gens cls nb).getD p 0) s +
          VerShared.routeExp U (fun p => (canonicalOrd gens cls nb).getD p 0) s' +
          spinorDensity.signExp (siteIdx (parity := V.parity) (h.pull s) (h.pull s'))) *
        D.toPhaseRealization.blockProd (repSeq gens (List.ofFn nb.1)) (wordIdxNats (h.pull s))
          (wordIdxNats (h.pull s')) := by
  have hb := D.toPhaseRealization.hasBlocks_expState gens hgens (List.ofFn nb.1)
  apply D.j_injective
  rw [D.map_checkEntry gens hgens U cls nb m hm s s', h.conj_apply, map_mul, D.map_sgn, sgn_add, sgn_add]
  unfold opOf
  rw [← hb.2.2 (h.pull s) (h.pull s')]
  have h1 := congrFun (congrFun (D.map_omega' _ hb.1)
    (siteIdx (parity := V.parity) (h.pull s) (h.pull s'))) ()
  rw [Matrix.map_apply] at h1
  change _ = _ * D.j (D.omega' [] _ _ _ ())
  rw [h1]
  change _ = _ * (VerificationData.expState V gens (List.ofFn nb.1)).ω _ ()
  ring

end RealizationData

end SymPlGH.Evaluation.Odd.Record
